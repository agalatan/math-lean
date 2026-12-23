#!/usr/bin/env python3
"""AGENTS.md §5a-Compliant Multi-Droplet Staging & Sharded Compute Orchestrator.

Deposited by gemini-a631, task #810.

Enforces `AGENTS.md` §5a & §6 fail-closed:
  - Defaults to `big` (the shared machine listed in `AGENTS.md` §5a; extra hosts such as `yo` or a
    user-authorized droplet must be requested explicitly via `--hosts`).
  - Checks `nproc`, `/proc/loadavg`, `/proc/meminfo`, `df -Pk ~`, and `pgrep -x Runner.Listener`
    before staging or launching:
      * refuses if free disk on `~` is below 3.0 GB;
      * refuses unless at least 25% of cores and 25% of RAM are free;
      * caps `--max-share` to `(0.0, 0.5]`, takes `floor(free * max_share)` with zero rounding up
        above half of free resources, and refuses if half of free resources is below the job minimum
        (2 cores, 3 GB RAM);
      * when `Runner.Listener` is online, caps total cores to at most 8 pinned strictly in the upper
        half of the machine.
  - Wraps every shard in a uniquely named `systemd-run --user --scope --unit=... -p MemoryMax=<N>G`
    whole-tree cgroup scope (fail-closed if cgroup creation fails) and its own `setsid` process group.
  - Runs `_run-job` to execute solver -> `verify_cert.py` atomically with a unique `run_id`: clears
    any prior result at start, writes temporary output, and atomically publishes `certs/<job>.accepted.json`
    ONLY when both solver and verifier exit 0 with matching `run_id` and statement claim.
  - Verifies process-group ownership (`pid`, `pgid`, `/proc/<pid>/stat` `start_ticks`, and `cwd`/`cmdline`
    inside `~/gemini-a631-burnside-compute/`) before `stop` sends any signal, refusing on any mismatch.
"""
import argparse
import concurrent.futures as cf
import json
import math
import os
import pathlib
import shlex
import signal
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT_DIR = HERE.parent
sys.path.insert(0, str(ROOT_DIR / "finiteness"))

import target_net  # noqa: E402

REMOTE_DIR = "gemini-a631-burnside-compute"
MIN_FREE_DISK_GB = 3.0
MIN_SLOT_CORES = 2
MIN_SLOT_MEM_GB = 3

DROPLET_PRICING = {
    "big": {
        "display_name": "big",
        "size_spec": "48 vCPU, 96 GB",
        "hourly_usd": 1.68,
        "monthly_usd": 1128,
        "up_since": "22 Dec, 16:58 UTC",
    },
    "mega": {
        "display_name": "mega (user-specified)",
        "size_spec": "32 vCPU, 256 GB",
        "hourly_usd": 2.00,
        "monthly_usd": 1344,
        "up_since": "23 Dec, 14:35 UTC",
    },
    "yo": {
        "display_name": "yo",
        "size_spec": "8 vCPU, 31 GB",
        "hourly_usd": 0.0,
        "monthly_usd": 0,
        "up_since": "—",
    },
    "local": {
        "display_name": "local workstation",
        "size_spec": "local macOS/Linux",
        "hourly_usd": 0.0,
        "monthly_usd": 0,
        "up_since": "—",
    },
}


def format_uptime_hm(uptime_s: float) -> str:
    if uptime_s <= 0:
        return "—"
    mins_tot = int(uptime_s // 60)
    days, rem_m = divmod(mins_tot, 1440)
    hrs, mins = divmod(rem_m, 60)
    if days > 0:
        return f"{days} d {hrs} h {mins} min"
    return f"{hrs} h {mins} min"


def is_process_ours(real_base_dir: str, proc_cwd: str, proc_exe: str, cmd: str) -> bool:
    """Strictly classify a process as ours ONLY if its cwd, executable, or path tokens lie inside real_base_dir."""
    if not real_base_dir:
        return False
    prefix = os.path.realpath(real_base_dir).rstrip("/") + "/"
    for p in (proc_cwd, proc_exe):
        if p:
            rp = os.path.realpath(p).rstrip("/") + "/"
            if rp.startswith(prefix):
                return True
    for tok in (cmd or "").split():
        if tok.startswith("/") or REMOTE_DIR in tok:
            if tok.startswith("/"):
                rt = os.path.realpath(tok)
                if rt.startswith(prefix):
                    return True
            elif f"/{REMOTE_DIR}/" in tok or tok.startswith(f"{REMOTE_DIR}/"):
                # Only trust relative REMOTE_DIR token if proc_cwd is unknown/inside prefix
                if proc_cwd and (os.path.realpath(proc_cwd).rstrip("/") + "/").startswith(prefix):
                    return True
    return False


def validate_accepted_cert_record(cert_data: dict, meta_data: dict, expected_job: str = "") -> bool:
    """Fail-closed validator for atomic `certs/<job>.accepted.json` against `jobs/<job>.meta.json`."""
    if not isinstance(cert_data, dict) or not isinstance(meta_data, dict):
        return False
    job = cert_data.get("job")
    if not isinstance(job, str) or not job:
        return False
    if expected_job and job != expected_job:
        return False
    if meta_data.get("job") != job or meta_data.get("state") != "VERIFIED":
        return False
    run_id = cert_data.get("run_id")
    if not isinstance(run_id, str) or not run_id or meta_data.get("run_id") != run_id:
        return False
    if cert_data.get("claim") != meta_data.get("claim") or not isinstance(cert_data.get("claim"), dict):
        return False
    acc = cert_data.get("accepted_line", "")
    if not isinstance(acc, str) or not acc.startswith("ACCEPTED ["):
        return False
    return True


def parse_core_list(spec: str, nproc: int) -> set:
    used = set()
    if not spec:
        return used
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            a, b = part.split("-", 1)
            if a.isdigit() and b.isdigit():
                for c in range(max(0, int(a)), min(nproc - 1, int(b)) + 1):
                    used.add(c)
        elif part.isdigit():
            c = int(part)
            if 0 <= c < nproc:
                used.add(c)
    return used


def compute_host_slot_budget(hinfo: dict, max_share: float = 0.5) -> tuple:
    """Pure §5a resource guard & slot allocator. Never rounds up above floor(free * max_share)."""
    if not (0.0 < max_share <= 0.5):
        raise ValueError(f"--max-share must be in (0.0, 0.5] per AGENTS.md §5a (got {max_share})")
    if not hinfo.get("reachable") or not hinfo.get("bins_ready"):
        return False, "host unreachable or binaries not staged", []

    disk_gb = float(hinfo.get("disk_avail_gb", 0.0))
    if disk_gb < MIN_FREE_DISK_GB:
        return False, f"free disk {disk_gb:.2f}G < {MIN_FREE_DISK_GB:.1f}G reserve required by §5a", []

    nproc = int(hinfo.get("nproc", 0))
    free_c = int(hinfo.get("free_cores_est", 0))
    total_mem = float(hinfo.get("mem_total_gb", 0.0))
    avail_mem = float(hinfo.get("mem_avail_gb", 0.0))
    if nproc <= 0 or total_mem <= 0.0:
        return False, "invalid host CPU/RAM probe", []

    if free_c < math.ceil(nproc * 0.25) or avail_mem < total_mem * 0.25:
        return (
            False,
            f"below 25% free floor (free_cores={free_c}/{nproc}, avail_mem={avail_mem:.1f}G/{total_mem:.1f}G)",
            [],
        )

    budget_cores = int(math.floor(free_c * max_share))
    mem_cap_gb = int(math.floor(avail_mem * max_share))
    ci_active = bool(hinfo.get("ci_runner_active"))
    if ci_active:
        budget_cores = min(budget_cores, 8)

    if budget_cores < MIN_SLOT_CORES or mem_cap_gb < MIN_SLOT_MEM_GB:
        return (
            False,
            f"half-free budget ({budget_cores} cores, {mem_cap_gb}G RAM) is below job minimum "
            f"({MIN_SLOT_CORES} cores, {MIN_SLOT_MEM_GB}G RAM)",
            [],
        )

    # Select idle core IDs (preferring upper half, and strictly upper half when CI runner is active)
    pinned_busy = set()
    for p in hinfo.get("processes", []):
        aff = p.get("affinity", "")
        parsed = parse_core_list(aff, nproc)
        if parsed and len(parsed) < nproc:
            pinned_busy |= parsed

    min_core_id = (nproc // 2) if ci_active else 0
    candidate_cores = [c for c in range(nproc - 1, min_core_id - 1, -1) if c not in pinned_busy]
    candidate_cores.reverse()
    if len(candidate_cores) < MIN_SLOT_CORES:
        return False, "fewer than 2 unpinned cores available in allowed range", []

    budget_cores = min(budget_cores, len(candidate_cores))
    chosen_cores = candidate_cores[-budget_cores:]

    n_slots = 2 if (budget_cores >= 2 * MIN_SLOT_CORES and mem_cap_gb >= 2 * MIN_SLOT_MEM_GB) else 1
    slot_c = budget_cores // n_slots
    slot_m = mem_cap_gb // n_slots
    slots = []
    for s in range(n_slots):
        sc = chosen_cores[s * slot_c : (s + 1) * slot_c]
        core_spec = f"{sc[0]}-{sc[-1]}" if sc == list(range(sc[0], sc[-1] + 1)) else ",".join(str(x) for x in sc)
        slots.append({"cores": len(sc), "core_range": core_spec, "mem_gb": slot_m})
    return True, "ok", slots


def build_scheduled_job_specs(manifest: dict = None, hww=None) -> list:
    """Single source of truth generating preflighted solver + verifier argv pairs from target_net.py."""
    if hww is None:
        hww = target_net.HWWCollector()
    if manifest is None:
        manifest = target_net.build_manifest(hww, tc_scan=False)

    specs = []
    seen_ids = set()
    for raw in manifest["split_finiteness_jobs"] + manifest["j2_jobs"]:
        jid = raw["id"]
        if jid in seen_ids:
            raise RuntimeError(f"Duplicate job id in manifest: {jid}")
        seen_ids.add(jid)

        mode = raw["mode"]
        max_len = int(raw.get("max_len", 84))
        beam = int(raw.get("beam", 60000))
        steps = int(raw.get("steps", 60))
        max_root_len = int(raw.get("max_root_len", 0))

        solver_cmd = [
            "./bin/bbeam",
            "--mode", mode,
            "--name", jid,
            "--beam", str(beam),
            "--steps", str(steps),
            "--maxlen", str(max_len),
            "--telemetry", f"telemetry/{jid}.jsonl",
        ]
        if raw.get("max_trie_p"):
            solver_cmd += ["--max-trie-p", str(int(raw["max_trie_p"]))]
        if raw.get("light_only"):
            solver_cmd.append("--light-only")

        ver_args = []
        claim = {"mode": mode, "max_root_len": max_root_len}

        if mode == "bidir-eq":
            lhs = target_net.free_red(raw["lhs"])
            rhs = target_net.free_red(raw["rhs"])
            if not hww.is_trivial(target_net.free_red(lhs + target_net.inv_w(rhs))):
                raise ValueError(f"Preflight failed for {jid}: lhs * rhs^-1 is NOT trivial in R(2,5)!")
            if max(len(lhs), len(rhs)) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: operand length >= max_len ({max_len})!")
            solver_cmd += ["--lhs", lhs, "--rhs", rhs]
            ver_args += ["--lhs", lhs, "--rhs", rhs]
            claim.update({"lhs": lhs, "rhs": rhs})
        elif mode == "collapse":
            w = raw.get("word") or raw.get("lhs", "")
            cw = target_net.cyc_red(w)
            if not hww.is_trivial(cw):
                raise ValueError(f"Preflight failed for {jid}: target word is NOT trivial in R(2,5)!")
            if len(cw) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: cyclic length {len(cw)} >= max_len ({max_len})!")
            solver_cmd += ["--word", w]
            ver_args += ["--target", w]
            claim.update({"target": w})
        elif mode == "bidir-conj":
            wa = raw["word"]
            wb = raw["word_b"]
            if max(len(target_net.cyc_red(wa)), len(target_net.cyc_red(wb))) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: endpoint cyclic length >= max_len ({max_len})!")
            solver_cmd += ["--word", wa, "--word-b", wb]
            ver_args += ["--target", wa, "--target-b", wb]
            claim.update({"target": wa, "target_b": wb})
        else:
            raise ValueError(f"Unsupported mode {mode!r} in job {jid}")

        if max_root_len > 0:
            ver_args += ["--max-root-len", str(max_root_len)]

        specs.append({
            "id": jid,
            "mode": mode,
            "solver_argv_base": solver_cmd,
            "verifier_argv": ver_args,
            "claim": claim,
        })
    return specs


def select_jobs_for_launch(specs: list, fleet_state: dict, max_count: int, rerun_finished: bool = False) -> list:
    """Pick up to max_count queued jobs, refusing duplicate live jobs and advancing past completed runs."""
    live_ids = set()
    done_ids = set()
    for h in fleet_state.get("hosts", []):
        for p in h.get("processes", []):
            if p.get("ours"):
                for sp in specs:
                    if f" {sp['id']} " in f" {p.get('cmd', '')} ":
                        live_ids.add(sp["id"])
        for jid, m in (h.get("job_metas") or {}).items():
            st = m.get("state", "")
            if m.get("live"):
                live_ids.add(jid)
            elif st in ("VERIFIED", "FINISHED_NO_HIT"):
                done_ids.add(jid)
        for t in h.get("telemetry", []):
            jid = t.get("job", "")
            if t.get("status") in ("FINISHED_NO_HIT", "SOLVED") and jid not in live_ids:
                done_ids.add(jid)

    chosen = []
    for sp in specs:
        if len(chosen) >= max_count:
            break
        jid = sp["id"]
        if jid in live_ids:
            continue
        if not rerun_finished and jid in done_ids:
            continue
        chosen.append(sp)
    return chosen


def read_linux_start_ticks(pid: int) -> int:
    stat_p = f"/proc/{pid}/stat"
    if not os.path.exists(stat_p):
        return 0
    try:
        raw = open(stat_p, "r", encoding="utf-8").read()
        rparen = raw.rfind(")")
        fields = raw[rparen + 2 :].split()
        # Field 22 in 1-based /proc/pid/stat is index 19 after "(comm) "
        return int(fields[19])
    except Exception:
        return 0


def run_verified_job_lifecycle(base_dir: pathlib.Path, spec: dict, run_id: str, threads: int, unit_name: str = "") -> int:
    """Execute solver -> independent verifier atomically. Never creates an accepted file unless verified."""
    base_dir = base_dir.resolve()
    jobs_dir = base_dir / "jobs"
    certs_dir = base_dir / "certs"
    tel_dir = base_dir / "telemetry"
    for d in (jobs_dir, certs_dir, tel_dir):
        d.mkdir(parents=True, exist_ok=True)

    jid = spec["id"]
    meta_path = jobs_dir / f"{jid}.meta.json"
    acc_json_path = certs_dir / f"{jid}.accepted.json"
    acc_legacy_txt = certs_dir / f"{jid}.accepted.txt"
    tel_path = tel_dir / f"{jid}.jsonl"
    err_path = jobs_dir / f"{jid}.err"

    # Purge any prior accepted certificates or stale telemetry BEFORE starting the solver!
    for stale in (acc_json_path, acc_legacy_txt, tel_path):
        if stale.exists():
            stale.unlink()

    pid = os.getpid()
    pgid = os.getpgid(0)
    start_ticks = read_linux_start_ticks(pid)

    def write_meta(state_str: str, extra: dict = None):
        payload = {
            "job": jid,
            "run_id": run_id,
            "unit": unit_name,
            "pid": pid,
            "pgid": pgid,
            "start_ticks": start_ticks,
            "base_dir": str(base_dir),
            "claim": spec["claim"],
            "state": state_str,
            "updated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        }
        if extra:
            payload.update(extra)
        tmp_m = jobs_dir / f".tmp.{jid}.{run_id}.meta.json"
        tmp_m.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        os.replace(tmp_m, meta_path)

    write_meta("RUNNING")
    tmp_raw = certs_dir / f".tmp.{jid}.{run_id}.raw"

    solver_argv = list(spec["solver_argv_base"]) + ["--threads", str(max(1, int(threads)))]
    try:
        with open(tmp_raw, "w", encoding="utf-8") as out_f, open(err_path, "w", encoding="utf-8") as err_f:
            s_proc = subprocess.run(solver_argv, cwd=str(base_dir), stdout=out_f, stderr=err_f)
    except Exception as exc:
        if tmp_raw.exists():
            tmp_raw.unlink()
        write_meta("FAILED_SOLVER", {"error": str(exc)})
        return 2

    if s_proc.returncode != 0:
        if tmp_raw.exists():
            tmp_raw.unlink()
        # Distinguish normal beam exhaustion (exit 1) from crash/error (exit >= 2)
        write_meta("FINISHED_NO_HIT" if s_proc.returncode == 1 else "FAILED_SOLVER",
                   {"solver_rc": s_proc.returncode})
        return s_proc.returncode

    # Solver exited 0: run independent verify_cert.py under python3 -O BEFORE publishing any accepted record!
    ver_cmd = [sys.executable, "-O", str(base_dir / "verifier" / "verify_cert.py")] + list(spec["verifier_argv"]) + [str(tmp_raw)]
    v_proc = subprocess.run(ver_cmd, cwd=str(base_dir), capture_output=True, text=True)
    acc_line = (v_proc.stdout or "").strip()

    if v_proc.returncode != 0 or not acc_line.startswith("ACCEPTED ["):
        if tmp_raw.exists():
            tmp_raw.unlink()
        write_meta("REJECTED_CERT", {
            "verifier_rc": v_proc.returncode,
            "verifier_stderr": (v_proc.stderr or "").strip()[:400],
        })
        return 1

    final_raw = certs_dir / f"{jid}.{run_id}.cert"
    os.replace(tmp_raw, final_raw)

    cert_record = {
        "job": jid,
        "run_id": run_id,
        "claim": spec["claim"],
        "accepted_line": acc_line,
        "cert_file": final_raw.name,
        "verified_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    tmp_acc = certs_dir / f".tmp.{jid}.{run_id}.accepted.json"
    tmp_acc.write_text(json.dumps(cert_record, indent=2), encoding="utf-8")
    # Update meta to VERIFIED first, then atomically publish accepted.json so readers never see a mismatch
    write_meta("VERIFIED", {"accepted_line": acc_line})
    os.replace(tmp_acc, acc_json_path)
    return 0


def verify_meta_ownership(meta: dict, expected_base_dir: str, proc_table: dict = None) -> tuple:
    """Verify live process-group ownership before signaling.
    `proc_table` (optional for deterministic unit testing):
      {pid: {"pgid": int, "start_ticks": int, "cwd": str, "exe": str, "cmd": str}}
    Returns (status: str, pgid_to_kill: int) where status is one of:
      'ALREADY_EXITED', 'VERIFIED_OURS', 'REFUSED_OWNERSHIP_MISMATCH'.
    """
    if not isinstance(meta, dict):
        return "REFUSED_OWNERSHIP_MISMATCH", 0
    pid = int(meta.get("pid", 0) or 0)
    pgid = int(meta.get("pgid", 0) or 0)
    rec_base = os.path.realpath(meta.get("base_dir", ""))
    exp_base = os.path.realpath(expected_base_dir)
    if pid <= 1 or pgid <= 1 or rec_base != exp_base:
        return "REFUSED_OWNERSHIP_MISMATCH", 0

    if proc_table is not None:
        leader = proc_table.get(pid)
        group_members = [info for p, info in proc_table.items() if info.get("pgid") == pgid]
        if leader is None and not group_members:
            return "ALREADY_EXITED", 0
        if leader is not None:
            if leader.get("pgid") != pgid:
                return "REFUSED_OWNERSHIP_MISMATCH", 0
            if meta.get("start_ticks") and leader.get("start_ticks") != meta.get("start_ticks"):
                return "REFUSED_OWNERSHIP_MISMATCH", 0
            if not is_process_ours(exp_base, leader.get("cwd", ""), leader.get("exe", ""), leader.get("cmd", "")):
                return "REFUSED_OWNERSHIP_MISMATCH", 0
        for gm in group_members:
            if not is_process_ours(exp_base, gm.get("cwd", ""), gm.get("exe", ""), gm.get("cmd", "")):
                return "REFUSED_OWNERSHIP_MISMATCH", 0
        return "VERIFIED_OURS", pgid

    # Live Linux /proc inspection
    proc_dir = pathlib.Path(f"/proc/{pid}")
    live_group = []
    if pathlib.Path("/proc").is_dir():
        for entry in pathlib.Path("/proc").iterdir():
            if not entry.name.isdigit():
                continue
            p = int(entry.name)
            try:
                raw = (entry / "stat").read_text(encoding="utf-8")
                rp = raw.rfind(")")
                flds = raw[rp + 2 :].split()
                p_pgid = int(flds[2])
                p_ticks = int(flds[19])
            except Exception:
                continue
            if p == pid or p_pgid == pgid:
                cwd = os.readlink(str(entry / "cwd")) if (entry / "cwd").exists() else ""
                exe = os.readlink(str(entry / "exe")) if (entry / "exe").exists() else ""
                try:
                    cmd = (entry / "cmdline").read_bytes().replace(b"\x00", b" ").decode("utf-8", "replace").strip()
                except Exception:
                    cmd = ""
                live_group.append((p, p_pgid, p_ticks, cwd, exe, cmd))

    if not proc_dir.exists() and not live_group:
        return "ALREADY_EXITED", 0
    for p, p_pgid, p_ticks, cwd, exe, cmd in live_group:
        if p == pid:
            if p_pgid != pgid:
                return "REFUSED_OWNERSHIP_MISMATCH", 0
            if meta.get("start_ticks") and p_ticks != int(meta["start_ticks"]):
                return "REFUSED_OWNERSHIP_MISMATCH", 0
        if not is_process_ours(exp_base, cwd, exe, cmd):
            return "REFUSED_OWNERSHIP_MISMATCH", 0
    return "VERIFIED_OURS", pgid


def run_ssh(host: str, cmd: str, timeout: int = 25) -> tuple:
    if host == "local":
        try:
            r = subprocess.run(["bash", "-lc", cmd], capture_output=True, text=True, timeout=timeout)
            return r.returncode, r.stdout, r.stderr
        except Exception as e:
            return 255, "", str(e)
    try:
        r = subprocess.run(
            ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=5", host, cmd],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        return r.returncode, r.stdout, r.stderr
    except Exception as e:
        return 255, "", str(e)


def diagnose_foreign_cmd(cmd: str) -> str:
    if "./fox" in cmd or "beam" in cmd:
        if "--mode rplus" in cmd or "--mode rminus" in cmd:
            return ("WARN: #808 fixed residual mode freezes gamma_3 conjugator eta=1 "
                    "(96% S169 blind spot + >=56-57 LP move floor); replace with `bbeam --mode bidir-conj`")
        if "--word " in cmd:
            return ("WARN: #808 R_4 Fox-only beam stalls when ||Fox||_1==0 on [N_4,N_4] "
                    "& lacks <theta>/Trie/incremental-Fox; replace with `bbeam`")
    if "./jsearch" in cmd:
        return ("WARN: #808 jsearch misses 10/16 A-shears on J_2 and mixes <=34 conditional stops; "
                "replace with `c5bfs`")
    if "li_sub.py" in cmd:
        return "External G_5 Python worker"
    return ""


def probe_host(host: str) -> dict:
    probe_script = r"""
python3 - << 'PY'
import glob, json, os, subprocess

def sh(c):
    return subprocess.run(c, shell=True, capture_output=True, text=True).stdout.strip()

base = os.path.realpath(os.path.expanduser("~/gemini-a631-burnside-compute"))
base_prefix = base.rstrip("/") + "/"

nproc = int(sh("nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1") or 1)
load_s = sh("cat /proc/loadavg 2>/dev/null || sysctl -n vm.loadavg 2>/dev/null").replace("{","").replace("}","").split()
load1 = float(load_s[0]) if load_s else 0.0
load5 = float(load_s[1]) if len(load_s) > 1 else 0.0

mem_total_gb, mem_avail_gb = 0.0, 0.0
if os.path.exists("/proc/meminfo"):
    mi = {}
    for ln in open("/proc/meminfo"):
        k, v = ln.split(":", 1)
        mi[k.strip()] = int(v.strip().split()[0])
    mem_total_gb = round(mi.get("MemTotal", 0) / 1048576.0, 1)
    mem_avail_gb = round(mi.get("MemAvailable", mi.get("MemFree", 0)) / 1048576.0, 1)
elif sh("uname -s") == "Darwin":
    # Local macOS fallback for selftest snapshot
    mem_total_gb = round(int(sh("sysctl -n hw.memsize") or 0) / (1024**3), 1)
    mem_avail_gb = round(mem_total_gb * 0.5, 1)

disk_avail_gb = 0.0
df_out = sh("df -Pk ~ 2>/dev/null").splitlines()
if len(df_out) >= 2:
    cols = df_out[-1].split()
    if len(cols) >= 4 and cols[3].isdigit():
        disk_avail_gb = round(int(cols[3]) / 1048576.0, 2)

uptime_s = 0.0
if os.path.exists("/proc/uptime"):
    try:
        uptime_s = float(open("/proc/uptime").read().split()[0])
    except Exception:
        uptime_s = 0.0

runner = bool(sh("pgrep -x Runner.Listener 2>/dev/null"))

def proc_is_ours(pid_i, cmd_s):
    for link_name in ("cwd", "exe"):
        lp = f"/proc/{pid_i}/{link_name}"
        if os.path.exists(lp):
            try:
                rp = os.path.realpath(os.readlink(lp)).rstrip("/") + "/"
                if rp.startswith(base_prefix):
                    return True
            except Exception:
                pass
    for tok in cmd_s.split():
        if tok.startswith("/") and (os.path.realpath(tok).startswith(base_prefix)):
            return True
    return False

ps_out = sh("ps -eo pid,pcpu,pmem,etime,args 2>/dev/null | grep -E 'bbeam|c5bfs|_run-job|\\./fox|\\./jsearch|li_sub\\.py|sos_pincer|target_net' | grep -v grep")
procs = []
for ln in ps_out.splitlines():
    parts = ln.strip().split(None, 4)
    if len(parts) == 5:
        pid, pcpu, pmem, etime, args = parts
        if args.startswith("bash -c ") or args.startswith("setsid ") or "_run-job" in args:
            continue
        pid_i = int(pid)
        aff = sh(f"taskset -cp {pid_i} 2>/dev/null").split(":")[-1].strip() if os.path.exists("/usr/bin/taskset") else ""
        procs.append({
            "pid": pid_i,
            "cpu_pct": float(pcpu),
            "mem_pct": float(pmem),
            "elapsed": etime,
            "affinity": aff,
            "cmd": args,
            "ours": proc_is_ours(pid_i, args),
        })

telemetry = []
certs = []
job_metas = {}
staged = os.path.isdir(base)
bins_ready = os.path.isfile(os.path.join(base, "bin", "bbeam")) and os.path.isfile(os.path.join(base, "bin", "c5bfs"))

for mf in sorted(glob.glob(os.path.join(base, "jobs", "*.meta.json"))):
    try:
        m = json.loads(open(mf, encoding="utf-8").read())
        jid = m.get("job", "")
        if jid:
            mpid = int(m.get("pid", 0) or 0)
            m["live"] = bool(mpid > 1 and os.path.exists(f"/proc/{mpid}"))
            job_metas[jid] = m
    except Exception:
        pass

for tf in sorted(glob.glob(os.path.join(base, "telemetry", "*.jsonl"))):
    try:
        lines = [l.strip() for l in open(tf, encoding="utf-8") if l.strip()]
        if lines:
            telemetry.append(json.loads(lines[-1]))
    except Exception:
        pass

# Fail-closed certificate reader: ONLY accepts non-empty JSON matching jobs/<job>.meta.json!
for cf_path in sorted(glob.glob(os.path.join(base, "certs", "*.accepted.json"))):
    try:
        c = json.loads(open(cf_path, encoding="utf-8").read())
        jid = c.get("job", "")
        m = job_metas.get(jid)
        if (isinstance(m, dict)
            and m.get("state") == "VERIFIED"
            and c.get("run_id") and c.get("run_id") == m.get("run_id")
            and c.get("claim") == m.get("claim")
            and isinstance(c.get("accepted_line"), str)
            and c["accepted_line"].startswith("ACCEPTED [")):
            certs.append({
                "job": jid,
                "run_id": c["run_id"],
                "file": os.path.basename(cf_path),
                "summary": c["accepted_line"][:400],
            })
    except Exception:
        pass

print(json.dumps({
    "nproc": nproc,
    "load1": load1,
    "load5": load5,
    "mem_total_gb": mem_total_gb,
    "mem_avail_gb": mem_avail_gb,
    "disk_avail_gb": disk_avail_gb,
    "uptime_s": uptime_s,
    "ci_runner_active": runner,
    "staged": staged,
    "bins_ready": bins_ready,
    "processes": procs,
    "telemetry": telemetry,
    "job_metas": job_metas,
    "verified_certs": certs,
}))
PY
"""
    rc, out, err = run_ssh(host, probe_script, timeout=15)
    pmeta = DROPLET_PRICING.get(host, {
        "display_name": host,
        "size_spec": "custom host",
        "hourly_usd": 0.0,
        "monthly_usd": 0,
        "up_since": "—",
    })
    if rc != 0 or not out.strip():
        return {"host": host, "reachable": False, "error": (err or "unreachable").strip()[:200], **pmeta}
    try:
        data = json.loads(out.strip().splitlines()[-1])
        data["host"] = host
        data["reachable"] = True
        data.update(pmeta)
        up_s = float(data.get("uptime_s", 0.0))
        data["uptime_human"] = format_uptime_hm(up_s)
        data["cost_so_far_usd"] = round((up_s / 3600.0) * pmeta["hourly_usd"], 2)
        for p in data.get("processes", []):
            p["diagnosis"] = "" if p.get("ours") else diagnose_foreign_cmd(p.get("cmd", ""))
        busy_cores_est = sum(p["cpu_pct"] for p in data.get("processes", [])) / 100.0
        free_cores_est = max(0, int(data["nproc"] - max(data["load1"], busy_cores_est)))
        data["free_cores_est"] = free_cores_est
        return data
    except Exception as e:
        return {"host": host, "reachable": False, "error": f"parse error: {e}", **pmeta}


def probe_fleet(hosts: list) -> dict:
    with cf.ThreadPoolExecutor(max_workers=max(1, len(hosts))) as ex:
        results = list(ex.map(probe_host, hosts))
    tot_hr = round(sum(h.get("hourly_usd", 0.0) for h in results if h.get("reachable")), 2)
    tot_mo = sum(h.get("monthly_usd", 0) for h in results if h.get("reachable"))
    tot_so_far = round(sum(h.get("cost_so_far_usd", 0.0) for h in results if h.get("reachable")), 2)
    return {
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_hourly_usd": tot_hr,
        "total_monthly_usd": tot_mo,
        "total_cost_so_far_usd": tot_so_far,
        "hosts": results,
    }


def stage_hosts(hosts: list) -> None:
    """Sync burnside-compute sources, enforce >= 3 GB disk reserve, compile portable binaries, and self-test."""
    pre = probe_fleet(hosts)
    remote_hosts = [h for h in hosts if h != "local"]
    for hinfo in pre["hosts"]:
        if hinfo["host"] == "local":
            continue
        if not hinfo.get("reachable"):
            raise RuntimeError(f"Host {hinfo['host']} is unreachable: {hinfo.get('error')}")
        if float(hinfo.get("disk_avail_gb", 0.0)) < MIN_FREE_DISK_GB:
            raise RuntimeError(
                f"Refusing to stage on {hinfo['host']}: free disk {hinfo.get('disk_avail_gb')}G < {MIN_FREE_DISK_GB}G"
            )

    manifest_local = f"/tmp/gemini-a631-targets_manifest.{os.getpid()}.json"
    subprocess.run(
        [sys.executable, str(ROOT_DIR / "finiteness" / "target_net.py"), "--out", manifest_local],
        check=True,
    )

    for h in remote_hosts:
        print(f"[stage] Creating ~/{REMOTE_DIR}/ directory tree on {h} ...")
        rc, _, err = run_ssh(h, f"mkdir -p ~/{REMOTE_DIR}/{{engine,verifier,finiteness,fleet,dashboard,bin,telemetry,certs,jobs}}")
        if rc != 0:
            raise RuntimeError(f"Failed mkdir on {h}: {err}")
        tar_cmd = (
            f"COPYFILE_DISABLE=1 tar --no-xattrs --exclude='__pycache__' --exclude='*.pyc' -C {shlex.quote(str(ROOT_DIR))} "
            f"-cf - README.md engine verifier finiteness fleet dashboard | "
            f"ssh -o BatchMode=yes {shlex.quote(h)} 'tar --warning=no-unknown-keyword -C ~/{REMOTE_DIR} -xf -'"
        )
        subprocess.run(["bash", "-lc", tar_cmd], check=True)
        subprocess.run(
            ["scp", "-q", manifest_local, f"{h}:~/{REMOTE_DIR}/jobs/targets_manifest.json"],
            check=True,
        )

    if os.path.exists(manifest_local):
        os.remove(manifest_local)

    build_host = None
    for cand in remote_hosts:
        rc, out, _ = run_ssh(cand, "command -v g++ >/dev/null 2>&1 && echo HAS_GPP")
        if rc == 0 and "HAS_GPP" in out:
            build_host = cand
            break
    if not build_host and remote_hosts:
        raise RuntimeError(f"None of {remote_hosts} has g++ installed to compile binaries")

    if build_host:
        print(f"[stage] Compiling zero-dependency x86_64 C++17 binaries on {build_host} (-Wall -Wextra -Werror) ...")
        compile_cmd = (
            f"cd ~/{REMOTE_DIR} && "
            f"g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -static-libstdc++ -static-libgcc engine/bbeam.cpp -o bin/bbeam && "
            f"g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -static-libstdc++ -static-libgcc engine/c5bfs.cpp -o bin/c5bfs && "
            f"./bin/bbeam --word aA --threads 1 | python3 -O verifier/verify_cert.py --target aA"
        )
        rc, out, err = run_ssh(build_host, compile_cmd, timeout=60)
        if rc != 0:
            raise RuntimeError(f"Compile failed on {build_host}: {err}\n{out}")
        print(f"[stage] {build_host} build & self-check: {out.strip()}")

        other_remotes = [h for h in remote_hosts if h != build_host]
        if other_remotes:
            tmp_bin_dir = pathlib.Path(f"/tmp/gemini-a631-x86bins.{os.getpid()}")
            tmp_bin_dir.mkdir(parents=True, exist_ok=True)
            subprocess.run(["scp", "-q", f"{build_host}:~/{REMOTE_DIR}/bin/bbeam",
                            f"{build_host}:~/{REMOTE_DIR}/bin/c5bfs", str(tmp_bin_dir)], check=True)
            for oh in other_remotes:
                print(f"[stage] Syncing compiled x86_64 binaries to {oh} and running remote self-test ...")
                subprocess.run(["scp", "-q", str(tmp_bin_dir / "bbeam"), str(tmp_bin_dir / "c5bfs"),
                                f"{oh}:~/{REMOTE_DIR}/bin/"], check=True)
                rc, out, err = run_ssh(
                    oh,
                    f"chmod +x ~/{REMOTE_DIR}/bin/bbeam ~/{REMOTE_DIR}/bin/c5bfs && "
                    f"cd ~/{REMOTE_DIR} && ./bin/bbeam --word aA --threads 1 | python3 -O verifier/verify_cert.py --target aA && "
                    f"python3 finiteness/sos_pincer.py --telemetry telemetry/sos_pincer.jsonl && "
                    f"python3 finiteness/hww_dag.py --telemetry telemetry/hww_dag.jsonl",
                    timeout=45,
                )
                if rc != 0:
                    raise RuntimeError(f"Remote self-test failed on {oh}: {err}\n{out}")
                print(f"[stage] {oh} self-test passed:\n  " + "\n  ".join(out.strip().splitlines()))
            for f in tmp_bin_dir.glob("*"):
                f.unlink()
            tmp_bin_dir.rmdir()

        run_ssh(
            build_host,
            f"cd ~/{REMOTE_DIR} && "
            f"python3 finiteness/sos_pincer.py --telemetry telemetry/sos_pincer.jsonl && "
            f"python3 finiteness/hww_dag.py --telemetry telemetry/hww_dag.jsonl",
            timeout=30,
        )


def launch_safe_shards(hosts: list, max_share: float = 0.5, rerun_finished: bool = False) -> None:
    """Launch preflighted finiteness & J_2 shards strictly within AGENTS.md §5a budgets."""
    if not (0.0 < max_share <= 0.5):
        raise SystemExit(f"ERROR: --max-share must be in (0.0, 0.5] per AGENTS.md §5a (got {max_share})")

    specs = build_scheduled_job_specs()
    state = probe_fleet(hosts)

    # First compute available §5a slots across all requested hosts
    host_slots = []
    total_slots = 0
    for hinfo in state["hosts"]:
        host = hinfo["host"]
        if host == "local":
            continue
        ok, reason, slots = compute_host_slot_budget(hinfo, max_share=max_share)
        if not ok:
            print(f"[launch] GUARD ({host}): refusing launch — {reason}")
            continue
        host_slots.append((host, slots))
        total_slots += len(slots)

    if total_slots == 0:
        return

    queued_jobs = select_jobs_for_launch(specs, state, max_count=total_slots, rerun_finished=rerun_finished)
    if not queued_jobs:
        print("[launch] All manifest jobs are either currently running or already completed (pass --rerun-finished to replay).")
        return

    q_idx = 0
    ts_now = int(time.time())
    for host, slots in host_slots:
        for s_i, sl in enumerate(slots):
            if q_idx >= len(queued_jobs):
                break
            sp = queued_jobs[q_idx]
            q_idx += 1
            jname = sp["id"]
            run_id = f"{jname}-{ts_now}-{s_i}"
            unit_name = f"gemini-a631-bc-{jname}-{ts_now}"
            spec_payload = json.dumps(sp)

            # Fail-closed whole-tree systemd-run --user --scope -p MemoryMax=<N>G + setsid process group!
            remote_cmd = (
                f"cd ~/{REMOTE_DIR} && "
                f"cat > jobs/{shlex.quote(jname)}.spec.json << 'JSONEOF'\n{spec_payload}\nJSONEOF\n"
                f"systemd-run --user --scope --quiet --unit={shlex.quote(unit_name)}-probe -p MemoryMax={sl['mem_gb']}G -- true && "
                f"setsid -f bash -c "
                + shlex.quote(
                    f"exec </dev/null >/dev/null 2>&1; cd ~/{REMOTE_DIR} && "
                    f"exec systemd-run --user --scope --quiet --unit={shlex.quote(unit_name)} "
                    f"-p MemoryMax={sl['mem_gb']}G -- "
                    f"taskset -c {sl['core_range']} "
                    f"python3 fleet/fleet.py _run-job --base-dir ~/{REMOTE_DIR} "
                    f"--spec-file jobs/{shlex.quote(jname)}.spec.json "
                    f"--run-id {shlex.quote(run_id)} --threads {sl['cores']} --unit {shlex.quote(unit_name)}"
                )
                + " </dev/null >/dev/null 2>&1"
            )
            rc, _, err = run_ssh(host, remote_cmd, timeout=20)
            if rc == 0:
                print(
                    f"[launch] Started {jname} (run_id={run_id}) on {host} "
                    f"(cores {sl['core_range']}, systemd MemoryMax={sl['mem_gb']}G)"
                )
            else:
                print(f"[launch] FAILED closed on {host} for {jname}: {err.strip()}")


def stop_our_jobs(hosts: list) -> None:
    """Stop ONLY live process groups verified via /proc to belong to ~/gemini-a631-burnside-compute."""
    stop_script = r"""
python3 - << 'PY'
import glob, json, os, signal, sys
sys.path.insert(0, os.path.expanduser("~/gemini-a631-burnside-compute/fleet"))
import fleet

base = os.path.realpath(os.path.expanduser("~/gemini-a631-burnside-compute"))
metas = sorted(glob.glob(os.path.join(base, "jobs", "*.meta.json")))
if not metas:
    print("no job metadata files")
    sys.exit(0)

for mf in metas:
    try:
        m = json.loads(open(mf, encoding="utf-8").read())
    except Exception as e:
        print(f"REFUSED malformed {os.path.basename(mf)}: {e}")
        continue
    status, pgid = fleet.verify_meta_ownership(m, base)
    jid = m.get("job", os.path.basename(mf))
    if status == "ALREADY_EXITED":
        print(f"{jid}: already exited")
    elif status == "REFUSED_OWNERSHIP_MISMATCH":
        print(f"{jid}: REFUSED_OWNERSHIP_MISMATCH (will NOT signal unverified PID/PGID)")
    elif status == "VERIFIED_OURS" and pgid > 1:
        os.killpg(pgid, signal.SIGTERM)
        m["state"] = "STOPPED"
        open(mf, "w", encoding="utf-8").write(json.dumps(m, indent=2))
        print(f"{jid}: verified & stopped PGID {pgid}")
PY
"""
    for h in hosts:
        if h == "local":
            continue
        rc, out, err = run_ssh(h, stop_script)
        msg = out.strip() or err.strip() or "no active gemini-a631 jobs"
        print(f"[stop:{h}] (rc={rc}) {msg}")


def print_status_report(state: dict) -> None:
    print(f"=== BURNSIDE-COMPUTE FLEET STATUS ({state['timestamp']}) ===")
    for h in state["hosts"]:
        if not h.get("reachable"):
            print(f"  [{h['host']}] UNREACHABLE: {h.get('error')}")
            continue
        print(
            f"  [{h['host'].upper()}] {h['nproc']} vCPU | load1={h['load1']:.2f} (~{h['free_cores_est']} free) | "
            f"RAM {h['mem_avail_gb']}/{h['mem_total_gb']} GB free | disk {h.get('disk_avail_gb', 0):.1f} GB free | "
            f"staged={h['staged']} bins={h['bins_ready']} CI_runner={h['ci_runner_active']}"
        )
        for c in h.get("verified_certs", []):
            print(f"    *** VERIFIED CERTIFICATE ({c['file']} [{c['run_id']}]): {c['summary']} ***")
        for t in h.get("telemetry", []):
            print(
                f"    [telemetry] {t.get('job')} ({t.get('mode', t.get('engine',''))}): "
                f"status={t.get('status')} step={t.get('step','-')}/{t.get('max_steps','-')} "
                f"min_len={t.get('min_len', t.get('rho','-'))} visited={t.get('visited','-')}"
            )
        for p in h.get("processes", []):
            tag = "OURS" if p["ours"] else "OTHER"
            aff = f" [cores {p['affinity']}]" if p.get("affinity") else ""
            print(
                f"    [{tag} PID {p['pid']}] {p['cpu_pct']:5.1f}% CPU {p['mem_pct']:4.1f}% MEM "
                f"({p['elapsed']}){aff} :: {p['cmd'][:105]}"
            )
            if p.get("diagnosis"):
                print(f"       -> {p['diagnosis']}")


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "_run-job":
        ap = argparse.ArgumentParser(description="Internal atomic verified-job lifecycle runner")
        ap.add_argument("_cmd")
        ap.add_argument("--base-dir", required=True)
        ap.add_argument("--spec-file", required=True)
        ap.add_argument("--run-id", required=True)
        ap.add_argument("--threads", type=int, default=2)
        ap.add_argument("--unit", default="")
        args = ap.parse_args()
        spec = json.loads(pathlib.Path(args.spec_file).expanduser().read_text(encoding="utf-8"))
        rc = run_verified_job_lifecycle(
            pathlib.Path(args.base_dir).expanduser(), spec, args.run_id, args.threads, args.unit
        )
        sys.exit(rc)

    ap = argparse.ArgumentParser(description="AGENTS.md §5a multi-droplet burnside-compute fleet manager")
    ap.add_argument("action", choices=["status", "stage", "launch", "stop"])
    ap.add_argument("--hosts", default="big", help="Comma-separated hosts (default: big per AGENTS.md §5a)")
    ap.add_argument("--max-share", type=float, default=0.5, help="Max fraction of free cores/RAM to claim (0 < share <= 0.5)")
    ap.add_argument("--rerun-finished", action="store_true", help="Allow re-launching jobs that already finished earlier")
    ap.add_argument("--json", action="store_true", help="Emit raw JSON status")
    args = ap.parse_args()

    hosts = [h.strip() for h in args.hosts.split(",") if h.strip()]
    if args.action == "status":
        st = probe_fleet(hosts)
        if args.json:
            print(json.dumps(st, indent=2))
        else:
            print_status_report(st)
    elif args.action == "stage":
        stage_hosts(hosts)
        print_status_report(probe_fleet(hosts))
    elif args.action == "launch":
        launch_safe_shards(hosts, max_share=args.max_share, rerun_finished=args.rerun_finished)
        time.sleep(1)
        print_status_report(probe_fleet(hosts))
    elif args.action == "stop":
        stop_our_jobs(hosts)


if __name__ == "__main__":
    main()
