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
import fcntl
import json
import math
import os
import pathlib
import shlex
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


def dedupe_hosts(hosts: list) -> list:
    """Deduplicate host list while preserving order so `--hosts big,big` never double-allocates."""
    out = []
    seen = set()
    for h in hosts or []:
        if not isinstance(h, str):
            continue
        hs = h.strip()
        if hs and hs not in seen:
            seen.add(hs)
            out.append(hs)
    return out


def _resolve_under_prefix(path_str: str, base_for_rel: str, prefix: str) -> bool:
    if not path_str:
        return False
    cand = path_str if os.path.isabs(path_str) else (os.path.join(base_for_rel, path_str) if base_for_rel else "")
    if not cand:
        return False
    rc = os.path.realpath(cand)
    return rc == prefix.rstrip("/") or (rc.rstrip("/") + "/").startswith(prefix)


def is_process_ours(real_base_dir: str, proc_cwd: str, proc_exe: str, cmd: str) -> bool:
    """Strictly classify a process as ours ONLY if its executable or invoked program/script lies inside real_base_dir.
    External utilities reading a file inside real_base_dir (e.g. `cat ~/gemini-a631-burnside-compute/README.md`)
    are NEVER classified as ours.
    """
    if not real_base_dir:
        return False
    real_base = os.path.realpath(real_base_dir).rstrip("/")
    prefix = real_base + "/"

    if proc_exe:
        rexe = os.path.realpath(proc_exe).rstrip("/") + "/"
        if rexe.startswith(prefix):
            return True

    cwd_real = os.path.realpath(proc_cwd).rstrip("/") if proc_cwd else ""
    cwd_inside = bool(cwd_real and (cwd_real + "/").startswith(prefix))

    try:
        toks = shlex.split(cmd or "")
    except ValueError:
        toks = (cmd or "").split()
    if not toks:
        return False

    # Strip leading wrappers (taskset / nice / env) if present in cmdline
    idx = 0
    while idx < len(toks):
        b0 = os.path.basename(toks[idx])
        if b0 == "taskset":
            idx += 3 if (idx + 1 < len(toks) and toks[idx + 1].startswith("-")) else 2
        elif b0 in ("nice", "nohup"):
            idx += 2 if (idx + 1 < len(toks) and toks[idx + 1].startswith("-")) else 1
        else:
            break
    if idx >= len(toks):
        return False

    prog = toks[idx]
    prog_base = os.path.basename(prog)

    # Case 1: Direct binary invocation (absolute path under real_base_dir, or relative path when cwd is inside real_base_dir)
    if os.path.isabs(prog):
        if _resolve_under_prefix(prog, "", prefix):
            return True
    elif ("/" in prog) and cwd_inside:
        if _resolve_under_prefix(prog, cwd_real, prefix):
            return True

    # Case 2: Python interpreter whose executed script (first non-flag token) is a .py file inside real_base_dir
    if prog_base.startswith("python"):
        j = idx + 1
        while j < len(toks) and toks[j].startswith("-"):
            # Flags taking a separate argument (-m, -c, -W, -X) abort direct script matching
            if toks[j] in ("-c", "-m", "-W", "-X"):
                return False
            j += 1
        if j < len(toks):
            script_tok = toks[j]
            if script_tok.endswith(".py"):
                if os.path.isabs(script_tok) and _resolve_under_prefix(script_tok, "", prefix):
                    return True
                if not os.path.isabs(script_tok) and cwd_inside and _resolve_under_prefix(script_tok, cwd_real, prefix):
                    return True

    return False


def verifier_argv_from_claim(claim: dict) -> list:
    """Derive exact verify_cert.py CLI arguments solely from a validated statement claim dict."""
    if not isinstance(claim, dict):
        raise ValueError("claim must be a dict")
    mode = claim.get("mode")
    max_root_len = claim.get("max_root_len", 0)
    if not isinstance(max_root_len, int) or isinstance(max_root_len, bool) or max_root_len < 0:
        raise ValueError(f"invalid max_root_len in claim: {max_root_len!r}")

    if mode == "collapse":
        target = claim.get("target")
        if not isinstance(target, str) or not target:
            raise ValueError("collapse claim requires non-empty string 'target'")
        argv = ["--target", target]
    elif mode == "bidir-conj":
        target = claim.get("target")
        target_b = claim.get("target_b")
        if not isinstance(target, str) or not isinstance(target_b, str) or not target:
            raise ValueError("bidir-conj claim requires string 'target' and 'target_b'")
        argv = ["--target", target, "--target-b", target_b]
    elif mode == "bidir-eq":
        lhs = claim.get("lhs")
        rhs = claim.get("rhs")
        if not isinstance(lhs, str) or not isinstance(rhs, str):
            raise ValueError("bidir-eq claim requires string 'lhs' and 'rhs'")
        argv = ["--lhs", lhs, "--rhs", rhs]
    else:
        raise ValueError(f"unsupported claim mode: {mode!r}")

    if max_root_len > 0:
        argv += ["--max-root-len", str(max_root_len)]
    return argv


def validate_accepted_cert_record(
    cert_data: dict, meta_data: dict, expected_job: str = "", expected_claim: dict = None
) -> bool:
    """Fail-closed validator for atomic `certs/<job>.accepted.json` against `jobs/<job>.meta.json` and manifest claim."""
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
    claim = cert_data.get("claim")
    if not isinstance(claim, dict) or claim != meta_data.get("claim"):
        return False
    try:
        verifier_argv_from_claim(claim)
    except ValueError:
        return False
    if expected_claim is not None and claim != expected_claim:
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


def _exact_disk_mem_guards(hinfo: dict) -> tuple:
    """Evaluate 3 GiB disk reserve and 25% free RAM floor using exact unrounded KiB when available."""
    if "disk_avail_kib" in hinfo:
        disk_kib = int(hinfo.get("disk_avail_kib", 0))
        if disk_kib < int(MIN_FREE_DISK_GB * 1048576):
            return False, f"free disk {disk_kib} KiB < {int(MIN_FREE_DISK_GB * 1048576)} KiB (3.0 GiB) reserve"
    else:
        disk_gb = float(hinfo.get("disk_avail_gb", 0.0))
        if disk_gb < MIN_FREE_DISK_GB:
            return False, f"free disk {disk_gb:.3f}G < {MIN_FREE_DISK_GB:.1f}G reserve required by §5a"

    if "mem_total_kib" in hinfo and "mem_avail_kib" in hinfo:
        mt_kib = int(hinfo.get("mem_total_kib", 0))
        ma_kib = int(hinfo.get("mem_avail_kib", 0))
        if mt_kib <= 0:
            return False, "invalid host RAM probe"
        if 4 * ma_kib < mt_kib:
            return False, f"below 25% free RAM floor ({ma_kib} KiB / {mt_kib} KiB)"
    return True, "ok"


def check_stage_host_guard(hinfo: dict) -> tuple:
    """Enforce §5a disk + 25% free floor + half-free >= (2 cores, 3G RAM) before compiling/self-testing on a host."""
    if not hinfo.get("reachable"):
        return False, f"host unreachable: {hinfo.get('error', 'unknown')}", {}
    ok_dm, msg_dm = _exact_disk_mem_guards(hinfo)
    if not ok_dm:
        return False, msg_dm, {}
    nproc = int(hinfo.get("nproc", 0))
    free_c = int(hinfo.get("free_cores_est", 0))
    total_mem = float(hinfo.get("mem_total_gb", 0.0))
    avail_mem = float(hinfo.get("mem_avail_gb", 0.0))
    if "mem_avail_kib" in hinfo:
        avail_mem = int(hinfo["mem_avail_kib"]) / 1048576.0
    if "mem_total_kib" in hinfo:
        total_mem = int(hinfo["mem_total_kib"]) / 1048576.0
    if nproc <= 0 or total_mem <= 0.0:
        return False, "invalid host CPU/RAM probe", {}
    if free_c < math.ceil(nproc * 0.25) or avail_mem < total_mem * 0.25:
        return (
            False,
            f"below 25% free floor for staging (free_cores={free_c}/{nproc}, avail_mem={avail_mem:.2f}G/{total_mem:.2f}G)",
            {},
        )
    half_cores = int(math.floor(free_c * 0.5))
    half_mem = int(math.floor(avail_mem * 0.5))
    if half_cores < MIN_SLOT_CORES or half_mem < MIN_SLOT_MEM_GB:
        return (
            False,
            f"half-free staging budget ({half_cores} cores, {half_mem}G RAM) below minimum "
            f"({MIN_SLOT_CORES} cores, {MIN_SLOT_MEM_GB}G RAM)",
            {},
        )
    ci_active = bool(hinfo.get("ci_runner_active"))
    hi_start = (nproc // 2) if ci_active else 0
    pinned_busy = set()
    for p in hinfo.get("processes", []):
        parsed = parse_core_list(p.get("affinity", ""), nproc)
        if parsed and len(parsed) < nproc:
            pinned_busy |= parsed
    cand_cores = [c for c in range(nproc - 1, hi_start - 1, -1) if c not in pinned_busy]
    if len(cand_cores) < MIN_SLOT_CORES:
        return False, "fewer than 2 unpinned cores available in allowed staging range", {}
    sc = sorted(cand_cores[:MIN_SLOT_CORES])
    core_range = f"{sc[0]}-{sc[-1]}" if sc == list(range(sc[0], sc[-1] + 1)) else ",".join(str(x) for x in sc)
    return True, "ok", {"mem_gb": min(4, half_mem), "core_range": core_range}


def compute_host_slot_budget(hinfo: dict, max_share: float = 0.5) -> tuple:
    """Pure §5a cumulative resource guard & slot allocator.
    Never rounds up above floor(free * max_share), and deducts existing burnside-compute allocations
    from BOTH the cumulative host share and the 8-core CI ceiling.
    """
    if not (0.0 < max_share <= 0.5):
        raise ValueError(f"--max-share must be in (0.0, 0.5] per AGENTS.md §5a (got {max_share})")
    if not hinfo.get("reachable") or not hinfo.get("bins_ready"):
        return False, "host unreachable or binaries not staged", []

    ok_dm, msg_dm = _exact_disk_mem_guards(hinfo)
    if not ok_dm:
        return False, msg_dm, []

    nproc = int(hinfo.get("nproc", 0))
    free_c = int(hinfo.get("free_cores_est", 0))
    total_mem = int(hinfo["mem_total_kib"]) / 1048576.0 if "mem_total_kib" in hinfo else float(hinfo.get("mem_total_gb", 0.0))
    avail_mem = int(hinfo["mem_avail_kib"]) / 1048576.0 if "mem_avail_kib" in hinfo else float(hinfo.get("mem_avail_gb", 0.0))
    if nproc <= 0 or total_mem <= 0.0:
        return False, "invalid host CPU/RAM probe", []

    if free_c < math.ceil(nproc * 0.25) or avail_mem < total_mem * 0.25:
        return (
            False,
            f"below 25% free floor (free_cores={free_c}/{nproc}, avail_mem={avail_mem:.2f}G/{total_mem:.2f}G)",
            [],
        )

    # Measure existing burnside-compute core & RAM reservations on this host
    pinned_busy = set()
    our_pinned_cores = set()
    our_unpinned_cores = 0
    our_busy_cpu_cores = 0.0
    our_proc_mem_gb = 0.0
    our_meta_mem_gb = 0.0

    for p in hinfo.get("processes", []):
        aff = p.get("affinity", "")
        parsed = parse_core_list(aff, nproc)
        is_pinned = bool(parsed and len(parsed) < nproc)
        if is_pinned:
            pinned_busy |= parsed
        if p.get("ours"):
            our_busy_cpu_cores += float(p.get("cpu_pct", 0.0)) / 100.0
            our_proc_mem_gb += (float(p.get("mem_pct", 0.0)) / 100.0) * total_mem
            if is_pinned:
                our_pinned_cores |= parsed
            else:
                our_unpinned_cores += max(1, int(math.ceil(float(p.get("cpu_pct", 0.0)) / 100.0)))

    for m in (hinfo.get("job_metas") or {}).values():
        if isinstance(m, dict) and m.get("live") and m.get("state") == "RUNNING":
            m_cores = parse_core_list(str(m.get("core_range", "")), nproc)
            if m_cores and len(m_cores) < nproc:
                pinned_busy |= m_cores
                our_pinned_cores |= m_cores
            our_meta_mem_gb += float(m.get("mem_gb", 0) or 0)

    existing_our_cores = len(our_pinned_cores) + our_unpinned_cores
    non_our_free = min(float(nproc), float(free_c) + max(our_busy_cpu_cores, float(existing_our_cores)))
    cum_core_allowance = max(0, int(math.floor(non_our_free * max_share)) - existing_our_cores)

    existing_our_mem_gb = max(our_proc_mem_gb, our_meta_mem_gb)
    non_our_avail_mem = min(total_mem, avail_mem + our_proc_mem_gb)
    cum_mem_allowance = max(
        0, int(math.floor(non_our_avail_mem * max_share)) - int(math.ceil(existing_our_mem_gb))
    )

    budget_cores = min(int(math.floor(free_c * max_share)), cum_core_allowance)
    mem_cap_gb = min(int(math.floor(avail_mem * max_share)), cum_mem_allowance)
    ci_active = bool(hinfo.get("ci_runner_active"))
    if ci_active:
        ci_remaining = max(0, 8 - existing_our_cores)
        budget_cores = min(budget_cores, ci_remaining)

    if budget_cores < MIN_SLOT_CORES or mem_cap_gb < MIN_SLOT_MEM_GB:
        return (
            False,
            f"cumulative §5a budget ({budget_cores} new cores after {existing_our_cores} active, {mem_cap_gb}G RAM) "
            f"is below job minimum ({MIN_SLOT_CORES} cores, {MIN_SLOT_MEM_GB}G RAM)",
            [],
        )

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
        if raw.get("req_mirror_aut"):
            solver_cmd += ["--mirror-aut", str(raw["req_mirror_aut"])]

        claim = {"mode": mode, "max_root_len": max_root_len}

        if mode == "bidir-eq":
            lhs = target_net.free_red(raw["lhs"])
            rhs = target_net.free_red(raw["rhs"])
            if not hww.is_trivial(target_net.free_red(lhs + target_net.inv_w(rhs))):
                raise ValueError(f"Preflight failed for {jid}: lhs * rhs^-1 is NOT trivial in R(2,5)!")
            if max(len(lhs), len(rhs)) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: operand length >= max_len ({max_len})!")
            solver_cmd += ["--lhs", lhs, "--rhs", rhs]
            claim.update({"lhs": lhs, "rhs": rhs})
        elif mode == "collapse":
            w = raw.get("word") or raw.get("lhs", "")
            cw = target_net.cyc_red(w)
            if not hww.is_trivial(cw):
                raise ValueError(f"Preflight failed for {jid}: target word is NOT trivial in R(2,5)!")
            if len(cw) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: cyclic length {len(cw)} >= max_len ({max_len})!")
            solver_cmd += ["--word", w]
            claim.update({"target": w})
        elif mode == "bidir-conj":
            wa = raw["word"]
            wb = raw["word_b"]
            if max(len(target_net.cyc_red(wa)), len(target_net.cyc_red(wb))) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: endpoint cyclic length >= max_len ({max_len})!")
            solver_cmd += ["--word", wa, "--word-b", wb]
            claim.update({"target": wa, "target_b": wb})
        else:
            raise ValueError(f"Unsupported mode {mode!r} in job {jid}")

        ver_args = verifier_argv_from_claim(claim)
        search_sig = {
            "claim": claim,
            "beam": beam,
            "steps": steps,
            "max_len": max_len,
            "max_trie_p": int(raw.get("max_trie_p", 5) or 5),
            "light_only": bool(raw.get("light_only", False)),
            "req_mirror_aut": str(raw.get("req_mirror_aut", "")),
        }

        specs.append({
            "id": jid,
            "mode": mode,
            "solver_argv_base": solver_cmd,
            "verifier_argv": ver_args,
            "claim": claim,
            "search_sig": search_sig,
        })
    return specs


def evaluate_job_fleet_status(sp: dict, fleet_state: dict) -> dict:
    """Evaluate a manifest job spec against probed fleet state using ONLY validated lifecycle artifacts
    matching the current manifest `claim` and `search_sig`. Raw telemetry NEVER marks a job completed.
    """
    jid = sp["id"]
    exp_claim = sp.get("claim")
    exp_sig = sp.get("search_sig")
    is_live = False
    matched_cert = None
    finished_no_hit = False
    failed_or_rejected = False

    for h in fleet_state.get("hosts", []):
        hname = h.get("host", "")
        metas = h.get("job_metas") or {}
        m = metas.get(jid)
        for p in h.get("processes", []):
            if p.get("ours") and f" {jid} " in f" {p.get('cmd', '')} ":
                is_live = True
        if isinstance(m, dict) and m.get("live"):
            is_live = True

        # Check verified certificates ONLY when their claim matches current manifest claim!
        for vc in h.get("verified_certs", []):
            if vc.get("job") != jid:
                continue
            vc_claim = vc.get("claim")
            if exp_claim is not None and vc_claim != exp_claim:
                continue
            if isinstance(m, dict) and m.get("state") == "VERIFIED" and m.get("run_id") == vc.get("run_id"):
                if exp_claim is None or m.get("claim") == exp_claim:
                    matched_cert = {"host": hname, **vc}

        if isinstance(m, dict) and not m.get("live"):
            st = m.get("state", "")
            if st == "FINISHED_NO_HIT":
                claim_ok = (exp_claim is None) or (m.get("claim") == exp_claim)
                # Backward-compatible when search_sig is omitted in synthetic unit-test fixtures
                sig_ok = (exp_sig is None) or (m.get("search_sig") is None and m.get("claim") is None) or (
                    m.get("search_sig") == exp_sig if m.get("search_sig") is not None else claim_ok
                )
                if claim_ok and sig_ok:
                    finished_no_hit = True
            elif st in ("REJECTED_CERT", "FAILED_SOLVER"):
                failed_or_rejected = True

    return {
        "live": is_live,
        "verified": matched_cert is not None,
        "verified_cert": matched_cert,
        "finished_no_hit": finished_no_hit and matched_cert is None,
        "failed_or_rejected": failed_or_rejected and not is_live and matched_cert is None,
    }


def select_jobs_for_launch(specs: list, fleet_state: dict, max_count: int, rerun_finished: bool = False) -> list:
    """Pick up to max_count queued jobs, refusing duplicate live jobs, retrying REJECTED_CERT / FAILED_SOLVER
    runs (even if raw solver telemetry says SOLVED), and ignoring obsolete runs whose claim/config changed.
    """
    chosen = []
    for sp in specs:
        if len(chosen) >= max_count:
            break
        ev = evaluate_job_fleet_status(sp, fleet_state)
        if ev["live"]:
            continue
        if not rerun_finished and (ev["verified"] or ev["finished_no_hit"]):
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


def run_verified_job_lifecycle(
    base_dir: pathlib.Path,
    spec: dict,
    run_id: str,
    threads: int,
    unit_name: str = "",
    core_range: str = "",
    mem_gb: int = 0,
) -> int:
    """Execute solver -> independent verifier atomically, deriving verifier_argv strictly from spec['claim']."""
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
            "core_range": core_range,
            "mem_gb": int(mem_gb),
            "pid": pid,
            "pgid": pgid,
            "start_ticks": start_ticks,
            "base_dir": str(base_dir),
            "claim": spec.get("claim"),
            "search_sig": spec.get("search_sig"),
            "state": state_str,
            "updated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        }
        if extra:
            payload.update(extra)
        tmp_m = jobs_dir / f".tmp.{jid}.{run_id}.meta.json"
        tmp_m.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        os.replace(tmp_m, meta_path)

    # Derive verifier CLI arguments strictly from spec["claim"] and fail closed on any spec mismatch!
    try:
        claim = spec["claim"]
        derived_ver_argv = verifier_argv_from_claim(claim)
    except Exception as exc:
        write_meta("FAILED_SOLVER", {"error": f"invalid claim in spec: {exc}"})
        return 2

    if "verifier_argv" in spec and list(spec["verifier_argv"]) != derived_ver_argv:
        write_meta(
            "FAILED_SOLVER",
            {"error": f"claim/verifier_argv mismatch: derived {derived_ver_argv!r} != spec {spec['verifier_argv']!r}"},
        )
        return 2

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

    # Solver exited 0: run independent verify_cert.py under python3 -O using ONLY claim-derived flags!
    ver_cmd = [sys.executable, "-O", str(base_dir / "verifier" / "verify_cert.py")] + derived_ver_argv + [str(tmp_raw)]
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
        "claim": claim,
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
    Requires:
      1. `meta["state"] == "RUNNING"` (completed/failed metadata is NEVER signaled).
      2. Recorded leader `pid` itself is STILL ALIVE, has `leader.pgid == pgid`, positive matching `start_ticks`,
         matching unit in cgroup (when present), and passes strict `is_process_ours` (excluding external readers).
      3. Every live member of `pgid` also passes strict `is_process_ours`.
    Returns (status: str, pgid_to_kill: int) where status is one of:
      'ALREADY_EXITED', 'VERIFIED_OURS', 'REFUSED_OWNERSHIP_MISMATCH'.
    """
    if not isinstance(meta, dict):
        return "REFUSED_OWNERSHIP_MISMATCH", 0
    pid = int(meta.get("pid", 0) or 0)
    pgid = int(meta.get("pgid", 0) or 0)
    meta_ticks = int(meta.get("start_ticks", 0) or 0)
    meta_state = meta.get("state", "RUNNING")
    meta_unit = str(meta.get("unit", "") or "")
    rec_base = os.path.realpath(meta.get("base_dir", "")) if meta.get("base_dir") else ""
    exp_base = os.path.realpath(expected_base_dir)
    if pid <= 1 or pgid <= 1 or rec_base != exp_base:
        return "REFUSED_OWNERSHIP_MISMATCH", 0

    exp_prefix = exp_base.rstrip("/") + "/"
    if proc_table is not None:
        leader = proc_table.get(pid)
        group_members = [info for _p, info in proc_table.items() if info.get("pgid") == pgid]
        if leader is None and not group_members:
            return "ALREADY_EXITED", 0
        # Never signal non-RUNNING metadata or groups whose recorded leader PID has exited!
        if meta_state != "RUNNING" or leader is None or meta_ticks <= 0:
            return "REFUSED_OWNERSHIP_MISMATCH", 0
        if int(leader.get("pgid", 0) or 0) != pgid or int(leader.get("start_ticks", 0) or 0) != meta_ticks:
            return "REFUSED_OWNERSHIP_MISMATCH", 0
        l_cwd = leader.get("cwd", "")
        if not l_cwd or not (os.path.realpath(l_cwd).rstrip("/") + "/").startswith(exp_prefix):
            return "REFUSED_OWNERSHIP_MISMATCH", 0
        if meta_unit and leader.get("cgroup") and meta_unit not in str(leader.get("cgroup")):
            return "REFUSED_OWNERSHIP_MISMATCH", 0
        if not is_process_ours(exp_base, l_cwd, leader.get("exe", ""), leader.get("cmd", "")):
            return "REFUSED_OWNERSHIP_MISMATCH", 0
        for gm in group_members:
            if not is_process_ours(exp_base, gm.get("cwd", ""), gm.get("exe", ""), gm.get("cmd", "")):
                return "REFUSED_OWNERSHIP_MISMATCH", 0
        return "VERIFIED_OURS", pgid

    # Live Linux /proc inspection — fails closed if leader or any PGID member cannot be inspected!
    proc_dir = pathlib.Path(f"/proc/{pid}")
    live_group = []
    leader_entry = None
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
            except OSError:
                if p == pid:
                    return "REFUSED_OWNERSHIP_MISMATCH", 0
                continue
            except Exception:
                if p == pid:
                    return "REFUSED_OWNERSHIP_MISMATCH", 0
                continue
            if p == pid or p_pgid == pgid:
                try:
                    cwd = os.readlink(str(entry / "cwd"))
                    exe = os.readlink(str(entry / "exe"))
                except OSError:
                    # Unreadable cwd/exe (e.g. process owned by root/another user) -> refuse fail-closed!
                    return "REFUSED_OWNERSHIP_MISMATCH", 0
                try:
                    cmd = (entry / "cmdline").read_bytes().replace(b"\x00", b" ").decode("utf-8", "replace").strip()
                except OSError:
                    return "REFUSED_OWNERSHIP_MISMATCH", 0
                try:
                    cg = (entry / "cgroup").read_text(encoding="utf-8", errors="replace")
                except OSError:
                    cg = ""
                rec = (p, p_pgid, p_ticks, cwd, exe, cmd, cg)
                if p == pid:
                    leader_entry = rec
                if p_pgid == pgid:
                    live_group.append(rec)

    if not proc_dir.exists() and leader_entry is None and not live_group:
        return "ALREADY_EXITED", 0
    if meta_state != "RUNNING" or leader_entry is None or meta_ticks <= 0:
        return "REFUSED_OWNERSHIP_MISMATCH", 0

    _lp, l_pgid, l_ticks, l_cwd, l_exe, l_cmd, l_cg = leader_entry
    if l_pgid != pgid or l_ticks != meta_ticks:
        return "REFUSED_OWNERSHIP_MISMATCH", 0
    if not l_cwd or not (os.path.realpath(l_cwd).rstrip("/") + "/").startswith(exp_prefix):
        return "REFUSED_OWNERSHIP_MISMATCH", 0
    if meta_unit and l_cg and (".scope" in l_cg or "gemini-a631" in l_cg) and meta_unit not in l_cg:
        return "REFUSED_OWNERSHIP_MISMATCH", 0
    if not is_process_ours(exp_base, l_cwd, l_exe, l_cmd):
        return "REFUSED_OWNERSHIP_MISMATCH", 0
    for _p, _p_pgid, _p_ticks, cwd, exe, cmd, _cg in live_group:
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

mem_total_kib, mem_avail_kib = 0, 0
mem_total_gb, mem_avail_gb = 0.0, 0.0
if os.path.exists("/proc/meminfo"):
    mi = {}
    for ln in open("/proc/meminfo"):
        k, v = ln.split(":", 1)
        mi[k.strip()] = int(v.strip().split()[0])
    mem_total_kib = int(mi.get("MemTotal", 0))
    mem_avail_kib = int(mi.get("MemAvailable", mi.get("MemFree", 0)))
    mem_total_gb = mem_total_kib / 1048576.0
    mem_avail_gb = mem_avail_kib / 1048576.0
elif sh("uname -s") == "Darwin":
    # Local macOS fallback for selftest snapshot
    mem_total_kib = int(sh("sysctl -n hw.memsize") or 0) // 1024
    mem_avail_kib = mem_total_kib // 2
    mem_total_gb = mem_total_kib / 1048576.0
    mem_avail_gb = mem_avail_kib / 1048576.0

disk_avail_kib = 0
disk_avail_gb = 0.0
df_out = sh("df -Pk ~ 2>/dev/null").splitlines()
if len(df_out) >= 2:
    cols = df_out[-1].split()
    if len(cols) >= 4 and cols[3].isdigit():
        disk_avail_kib = int(cols[3])
        disk_avail_gb = disk_avail_kib / 1048576.0

uptime_s = 0.0
if os.path.exists("/proc/uptime"):
    try:
        uptime_s = float(open("/proc/uptime").read().split()[0])
    except Exception:
        uptime_s = 0.0

runner = bool(sh("pgrep -x Runner.Listener 2>/dev/null"))

def proc_is_ours(pid_i, cmd_s):
    ep = f"/proc/{pid_i}/exe"
    if os.path.exists(ep):
        try:
            if (os.path.realpath(os.readlink(ep)).rstrip("/") + "/").startswith(base_prefix):
                return True
        except Exception:
            pass
    cwd_r = ""
    cp = f"/proc/{pid_i}/cwd"
    if os.path.exists(cp):
        try:
            cwd_r = os.path.realpath(os.readlink(cp)).rstrip("/")
        except Exception:
            cwd_r = ""
    cwd_in = bool(cwd_r and (cwd_r + "/").startswith(base_prefix))
    toks = cmd_s.split()
    if not toks:
        return False
    prog = toks[0]
    pbase = os.path.basename(prog)
    if os.path.isabs(prog) and (os.path.realpath(prog).rstrip("/") + "/").startswith(base_prefix):
        return True
    if ("/" in prog) and cwd_in and (os.path.realpath(os.path.join(cwd_r, prog)).rstrip("/") + "/").startswith(base_prefix):
        return True
    if pbase.startswith("python"):
        j = 1
        while j < len(toks) and toks[j].startswith("-"):
            if toks[j] in ("-c", "-m", "-W", "-X"):
                return False
            j += 1
        if j < len(toks) and toks[j].endswith(".py"):
            st = toks[j] if os.path.isabs(toks[j]) else (os.path.join(cwd_r, toks[j]) if cwd_in else "")
            if st and (os.path.realpath(st).rstrip("/") + "/").startswith(base_prefix):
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
            mticks = int(m.get("start_ticks", 0) or 0)
            is_live = False
            if m.get("state") == "RUNNING" and mpid > 1 and mticks > 0 and os.path.exists(f"/proc/{mpid}/stat"):
                try:
                    sraw = open(f"/proc/{mpid}/stat", encoding="utf-8").read()
                    pticks = int(sraw[sraw.rfind(")") + 2 :].split()[19])
                    pcmd = open(f"/proc/{mpid}/cmdline", "rb").read().replace(b"\x00", b" ").decode("utf-8", "replace").strip()
                    is_live = (pticks == mticks and proc_is_ours(mpid, pcmd))
                except Exception:
                    is_live = False
            m["live"] = is_live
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
        raw_cf = os.path.basename(str(c.get("cert_file", "") or ""))
        raw_cf_full = os.path.join(base, "certs", raw_cf) if raw_cf else ""
        if (isinstance(m, dict)
            and m.get("state") == "VERIFIED"
            and c.get("run_id") and c.get("run_id") == m.get("run_id")
            and isinstance(c.get("claim"), dict)
            and c.get("claim") == m.get("claim")
            and raw_cf_full and os.path.isfile(raw_cf_full) and os.path.getsize(raw_cf_full) > 0
            and isinstance(c.get("accepted_line"), str)
            and c["accepted_line"].startswith("ACCEPTED [")):
            certs.append({
                "job": jid,
                "run_id": c["run_id"],
                "claim": c["claim"],
                "cert_file": raw_cf,
                "file": os.path.basename(cf_path),
                "summary": c["accepted_line"][:400],
            })
    except Exception:
        pass

print(json.dumps({
    "nproc": nproc,
    "load1": load1,
    "load5": load5,
    "mem_total_kib": mem_total_kib,
    "mem_avail_kib": mem_avail_kib,
    "disk_avail_kib": disk_avail_kib,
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
        if up_s > 0.0:
            data["up_since"] = time.strftime("%d %b, %H:%M UTC", time.gmtime(time.time() - up_s))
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
    hosts = dedupe_hosts(hosts)
    with cf.ThreadPoolExecutor(max_workers=max(1, len(hosts))) as ex:
        results = list(ex.map(probe_host, hosts))
    # Bind verified_certs for scheduled manifest jobs strictly to the current manifest claim!
    manifest_claims = {sp["id"]: sp["claim"] for sp in build_scheduled_job_specs()}
    for h in results:
        if not h.get("reachable"):
            continue
        filtered = []
        for c in h.get("verified_certs", []):
            jid = c.get("job", "")
            if jid in manifest_claims and c.get("claim") != manifest_claims[jid]:
                continue
            filtered.append(c)
        h["verified_certs"] = filtered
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
    """Sync burnside-compute sources, enforce §5a disk + 25% CPU/RAM guards, compile atomically, and self-test."""
    hosts = dedupe_hosts(hosts)
    pre = probe_fleet(hosts)
    remote_hosts = [h for h in hosts if h != "local"]
    stage_caps = {}
    for hinfo in pre["hosts"]:
        if hinfo["host"] == "local":
            continue
        ok, reason, caps = check_stage_host_guard(hinfo)
        if not ok:
            raise RuntimeError(f"Refusing to stage on {hinfo['host']}: {reason}")
        stage_caps[hinfo["host"]] = caps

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
        bcaps = stage_caps[build_host]
        bunit = f"gemini-a631-stage-{int(time.time())}-{os.getpid()}"
        print(f"[stage] Compiling zero-dependency x86_64 C++17 binaries on {build_host} (-Wall -Wextra -Werror) ...")
        compile_cmd = (
            f"cd ~/{REMOTE_DIR} && "
            f"systemd-run --user --scope --quiet --unit={shlex.quote(bunit)} -p MemoryMax={bcaps['mem_gb']}G -- "
            f"taskset -c {bcaps['core_range']} bash -c "
            + shlex.quote(
                "g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -static-libstdc++ -static-libgcc "
                "engine/bbeam.cpp -o bin/.bbeam.new && mv -f bin/.bbeam.new bin/bbeam && "
                "g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -static-libstdc++ -static-libgcc "
                "engine/c5bfs.cpp -o bin/.c5bfs.new && mv -f bin/.c5bfs.new bin/c5bfs && "
                "./bin/bbeam --word aA --threads 1 | python3 -O verifier/verify_cert.py --target aA"
            )
        )
        rc, out, err = run_ssh(build_host, compile_cmd, timeout=90)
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
                ocaps = stage_caps[oh]
                ounit = f"gemini-a631-stest-{int(time.time())}-{os.getpid()}"
                print(f"[stage] Syncing compiled x86_64 binaries atomically to {oh} and running remote self-test ...")
                subprocess.run(["scp", "-q", str(tmp_bin_dir / "bbeam"), f"{oh}:~/{REMOTE_DIR}/bin/.bbeam.new"], check=True)
                subprocess.run(["scp", "-q", str(tmp_bin_dir / "c5bfs"), f"{oh}:~/{REMOTE_DIR}/bin/.c5bfs.new"], check=True)
                rc, out, err = run_ssh(
                    oh,
                    f"cd ~/{REMOTE_DIR} && "
                    f"chmod +x bin/.bbeam.new bin/.c5bfs.new && "
                    f"mv -f bin/.bbeam.new bin/bbeam && mv -f bin/.c5bfs.new bin/c5bfs && "
                    f"systemd-run --user --scope --quiet --unit={shlex.quote(ounit)} -p MemoryMax={ocaps['mem_gb']}G -- "
                    f"taskset -c {ocaps['core_range']} bash -c "
                    + shlex.quote(
                        "./bin/bbeam --word aA --threads 1 | python3 -O verifier/verify_cert.py --target aA && "
                        "python3 finiteness/sos_pincer.py --telemetry telemetry/sos_pincer.jsonl && "
                        "python3 finiteness/hww_dag.py --telemetry telemetry/hww_dag.jsonl"
                    ),
                    timeout=60,
                )
                if rc != 0:
                    raise RuntimeError(f"Remote self-test failed on {oh}: {err}\n{out}")
                print(f"[stage] {oh} self-test passed:\n  " + "\n  ".join(out.strip().splitlines()))
            for f in tmp_bin_dir.glob("*"):
                f.unlink()
            tmp_bin_dir.rmdir()

        rc_diag, out_diag, err_diag = run_ssh(
            build_host,
            f"cd ~/{REMOTE_DIR} && "
            f"systemd-run --user --scope --quiet --unit={shlex.quote(bunit)}-diag -p MemoryMax={bcaps['mem_gb']}G -- "
            f"taskset -c {bcaps['core_range']} bash -c "
            + shlex.quote(
                "python3 finiteness/sos_pincer.py --telemetry telemetry/sos_pincer.jsonl && "
                "python3 finiteness/hww_dag.py --telemetry telemetry/hww_dag.jsonl"
            ),
            timeout=45,
        )
        if rc_diag != 0:
            raise RuntimeError(f"Diagnostic self-test failed on {build_host}: {err_diag}\n{out_diag}")


def build_remote_launch_command(
    jname: str, run_id: str, unit_name: str, sl: dict, spec: dict, max_share: float = 0.5
) -> str:
    """Build atomic remote launch command holding a host-side `fcntl.flock` on `jobs/.host_launch.lock`
    across live §5a re-probing, immutable per-run spec write, systemd-run scope launch, and worker `meta.json` ack.
    """
    spec_payload = json.dumps(spec)
    spec_rel = f"jobs/{jname}.{run_id}.spec.json"
    q_spec = shlex.quote(spec_rel)
    q_unit = shlex.quote(unit_name)
    q_run = shlex.quote(run_id)
    q_jname = shlex.quote(jname)
    q_cores = shlex.quote(str(sl["core_range"]))

    inner_worker = (
        f"exec </dev/null >/dev/null 2>&1; cd ~/{REMOTE_DIR} && "
        f"exec systemd-run --user --scope --quiet --unit={q_unit} "
        f"-p MemoryMax={int(sl['mem_gb'])}G -- "
        f"taskset -c {q_cores} "
        f"python3 fleet/fleet.py _run-job --base-dir ~/{REMOTE_DIR} "
        f"--spec-file {q_spec} "
        f"--run-id {q_run} --threads {int(sl['cores'])} --unit {q_unit} "
        f"--core-range {q_cores} --mem-gb {int(sl['mem_gb'])}"
    )

    locked_launch_py = (
        "import fcntl, json, os, subprocess, sys, time\n"
        f'base = os.path.expanduser("~/{REMOTE_DIR}")\n'
        'sys.path.insert(0, os.path.join(base, "fleet"))\n'
        "import fleet\n"
        'os.makedirs(os.path.join(base, "jobs"), exist_ok=True)\n'
        'lf = open(os.path.join(base, "jobs", ".host_launch.lock"), "w")\n'
        "fcntl.flock(lf.fileno(), fcntl.LOCK_EX)\n"
        'hinfo = fleet.probe_host("local")\n'
        f"ok, reason, live_slots = fleet.compute_host_slot_budget(hinfo, max_share={float(max_share)})\n"
        "avail_c = sum(s['cores'] for s in live_slots)\n"
        "avail_m = sum(s['mem_gb'] for s in live_slots)\n"
        f"req_c, req_m = {int(sl['cores'])}, {int(sl['mem_gb'])}\n"
        f"req_set = fleet.parse_core_list({json.dumps(str(sl['core_range']))}, int(hinfo.get('nproc', 1)))\n"
        "busy_set = set()\n"
        "for p in hinfo.get('processes', []):\n"
        "    cs = fleet.parse_core_list(p.get('affinity', ''), int(hinfo.get('nproc', 1)))\n"
        "    if cs and len(cs) < int(hinfo.get('nproc', 1)): busy_set |= cs\n"
        "for m in (hinfo.get('job_metas') or {}).values():\n"
        "    if isinstance(m, dict) and m.get('live') and m.get('state') == 'RUNNING':\n"
        "        busy_set |= fleet.parse_core_list(str(m.get('core_range', '')), int(hinfo.get('nproc', 1)))\n"
        "if (not ok) or avail_c < req_c or avail_m < req_m or (req_set & busy_set):\n"
        "    sys.stderr.write(f'host-lock guard refused concurrent slot: {reason} (avail={avail_c}c/{avail_m}G)\\n')\n"
        "    sys.exit(3)\n"
        f"r = subprocess.run(['setsid', '-f', 'bash', '-c', {json.dumps(inner_worker)}], "
        "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
        "if r.returncode != 0: sys.exit(r.returncode)\n"
        f'mp = os.path.join(base, "jobs", {json.dumps(jname)} + ".meta.json")\n'
        f"rid = {json.dumps(run_id)}\n"
        "ok_ack = False\n"
        "for _ in range(40):\n"
        "    if os.path.exists(mp):\n"
        "        try:\n"
        '            m = json.loads(open(mp, encoding="utf-8").read())\n'
        '            if m.get("run_id") == rid:\n'
        '                ok_ack = m.get("state") in ("RUNNING", "VERIFIED", "FINISHED_NO_HIT")\n'
        "                break\n"
        "        except Exception:\n"
        "            pass\n"
        "    time.sleep(0.1)\n"
        "sys.exit(0 if ok_ack else 1)\n"
    )

    return (
        f"cd ~/{REMOTE_DIR} && "
        f"{{ cat > {q_spec}.tmp << 'JSONEOF'\n{spec_payload}\nJSONEOF\n}} && "
        f"mv -f {q_spec}.tmp {q_spec} && "
        f"cp -f {q_spec} jobs/{q_jname}.spec.json && "
        f"systemd-run --user --scope --quiet --unit={q_unit}-probe -p MemoryMax={int(sl['mem_gb'])}G -- true && "
        f"python3 -c {shlex.quote(locked_launch_py)}"
    )


def launch_safe_shards(hosts: list, max_share: float = 0.5, rerun_finished: bool = False) -> None:
    """Launch preflighted finiteness & J_2 shards strictly within cumulative AGENTS.md §5a budgets."""
    if not (0.0 < max_share <= 0.5):
        raise SystemExit(f"ERROR: --max-share must be in (0.0, 0.5] per AGENTS.md §5a (got {max_share})")

    hosts = dedupe_hosts(hosts)
    lock_path = "/tmp/gemini-a631-burnside-fleet-launch.lock"
    with open(lock_path, "w", encoding="utf-8") as lock_f:
        fcntl.flock(lock_f.fileno(), fcntl.LOCK_EX)
        specs = build_scheduled_job_specs()
        state = probe_fleet(hosts)

        # Compute available cumulative §5a slots across deduplicated hosts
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
                run_id = f"{jname}-{ts_now}-{os.getpid()}-{s_i}"
                unit_name = f"gemini-a631-bc-{jname}-{ts_now}-{s_i}"

                remote_cmd = build_remote_launch_command(jname, run_id, unit_name, sl, sp, max_share=max_share)
                rc, _, err = run_ssh(host, remote_cmd, timeout=25)
                if rc == 0:
                    print(
                        f"[launch] Started & acknowledged {jname} (run_id={run_id}) on {host} "
                        f"(cores {sl['core_range']}, systemd MemoryMax={sl['mem_gb']}G)"
                    )
                else:
                    print(f"[launch] FAILED closed on {host} for {jname}: {err.strip() or 'worker did not acknowledge startup'}")


def stop_our_jobs(hosts: list) -> None:
    """Stop ONLY live RUNNING process groups verified via /proc to belong to ~/gemini-a631-burnside-compute."""
    hosts = dedupe_hosts(hosts)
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
    jid = m.get("job", os.path.basename(mf))
    if m.get("state") != "RUNNING":
        print(f"{jid}: skipped terminal state {m.get('state')!r}")
        continue
    status, pgid = fleet.verify_meta_ownership(m, base)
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
            f"RAM {h['mem_avail_gb']:.1f}/{h['mem_total_gb']:.1f} GB free | disk {h.get('disk_avail_gb', 0):.1f} GB free | "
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
        ap.add_argument("--core-range", default="")
        ap.add_argument("--mem-gb", type=int, default=0)
        args = ap.parse_args()
        spec = json.loads(pathlib.Path(args.spec_file).expanduser().read_text(encoding="utf-8"))
        rc = run_verified_job_lifecycle(
            pathlib.Path(args.base_dir).expanduser(),
            spec,
            args.run_id,
            args.threads,
            args.unit,
            args.core_range,
            args.mem_gb,
        )
        sys.exit(rc)

    ap = argparse.ArgumentParser(description="AGENTS.md §5a multi-droplet burnside-compute fleet manager")
    ap.add_argument("action", choices=["status", "stage", "launch", "stop"])
    ap.add_argument("--hosts", default="big", help="Comma-separated hosts (default: big per AGENTS.md §5a)")
    ap.add_argument("--max-share", type=float, default=0.5, help="Max fraction of free cores/RAM to claim (0 < share <= 0.5)")
    ap.add_argument("--rerun-finished", action="store_true", help="Allow re-launching jobs that already finished earlier")
    ap.add_argument("--json", action="store_true", help="Emit raw JSON status")
    args = ap.parse_args()

    hosts = dedupe_hosts(args.hosts.split(","))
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
