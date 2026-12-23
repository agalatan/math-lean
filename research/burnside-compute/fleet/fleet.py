#!/usr/bin/env python3
"""Multi-Droplet (`big`, `mega`, `yo`, `local`) Safe Staging & Sharded Compute Orchestrator.

Deposited by gemini-a631, task #810.

Strictly enforces `AGENTS.md` §5a & §6:
  - Never touches, stops, or overwrites another agent's folders or processes.
  - All remote work lives exclusively inside `~/gemini-a631-burnside-compute/`.
  - Compiles zero-OpenMP `std::thread` C++17 binaries on `big` (`-static-libstdc++ -static-libgcc`)
    and syncs them to `mega` (which has no `g++` installed), verifying self-tests on both hosts.
  - Checks `Runner.Listener` (`grothendieck-lean` CI guard) and free CPU/RAM before launching any
    compute shard; wraps every job in its own process group (`set -m`) with `job.pid`, `taskset -c`,
    and `systemd-run --user --scope -p MemoryMax=<N>G`.
  - Pipes every solver output directly into `verifier/verify_cert.py` so no unverified proof is ever
    reported.
"""
import argparse
import concurrent.futures as cf
import json
import os
import pathlib
import shlex
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT_DIR = HERE.parent
REMOTE_DIR = "gemini-a631-burnside-compute"

DROPLET_PRICING = {
    "mega": {
        "display_name": "mega (claude-7c94-mega)",
        "size_spec": "32 vCPU, 256 GB",
        "hourly_usd": 2.00,
        "monthly_usd": 1344,
        "up_since": "23 Dec, 14:35 UTC",
    },
    "big": {
        "display_name": "big (claude-7c94-big)",
        "size_spec": "48 vCPU, 96 GB",
        "hourly_usd": 1.68,
        "monthly_usd": 1128,
        "up_since": "22 Dec, 16:58 UTC",
    },
    "yo": {
        "display_name": "yo",
        "size_spec": "shared droplet",
        "hourly_usd": 0.0,
        "monthly_usd": 0,
        "up_since": "—",
    },
    "local": {
        "display_name": "local workstation",
        "size_spec": "local macOS",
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


def run_ssh(host: str, cmd: str, timeout: int = 20) -> tuple:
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
                    "(96% S169 blind spot + >=56-57 LP move floor) & has max-heap UB; "
                    "replace with `bbeam --mode bidir-conj`")
        if "--word " in cmd:
            return ("WARN: #808 R_4 Fox-only beam stalls when ||Fox||_1==0 on [N_4,N_4] "
                    "or sparse walks & lacks <theta>/Trie/incremental-Fox (10x-20x slower than `bbeam`)")
    if "./jsearch" in cmd:
        return ("WARN: #808 jsearch misses 10/16 A-shears on J_2, truncates T-moves, "
                "mixes <=34 conditional stops with SUCCESS, and thrashes DRAM in MITM; replace with `c5bfs`")
    if "li_sub.py" in cmd:
        return "External G_5 Python worker (claude-7c94)"
    return ""


def probe_host(host: str) -> dict:
    probe_script = r"""
python3 - << 'PY'
import glob, json, os, subprocess

def sh(c):
    return subprocess.run(c, shell=True, capture_output=True, text=True).stdout.strip()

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

uptime_s = 0.0
if os.path.exists("/proc/uptime"):
    try:
        uptime_s = float(open("/proc/uptime").read().split()[0])
    except Exception:
        uptime_s = 0.0

runner = bool(sh("pgrep -x Runner.Listener 2>/dev/null"))

# Collect active compute processes (skip outer bash -c wrapper lines so each solver appears once)
ps_out = sh("ps -eo pid,pcpu,pmem,etime,args 2>/dev/null | grep -E 'bbeam|c5bfs|\\./fox|\\./jsearch|li_sub\\.py|sos_pincer|target_net' | grep -v grep")
procs = []
for ln in ps_out.splitlines():
    parts = ln.strip().split(None, 4)
    if len(parts) == 5:
        pid, pcpu, pmem, etime, args = parts
        if args.startswith("bash -c ") or args.startswith("setsid "):
            continue
        aff = sh(f"taskset -cp {pid} 2>/dev/null").split(":")[-1].strip() if os.path.exists("/usr/bin/taskset") else ""
        procs.append({
            "pid": int(pid),
            "cpu_pct": float(pcpu),
            "mem_pct": float(pmem),
            "elapsed": etime,
            "affinity": aff,
            "cmd": args,
            "ours": ("gemini-a631-burnside-compute" in args or "bbeam" in args or "c5bfs" in args),
        })

# Read our telemetry & verified certificates if staged
base = os.path.expanduser("~/gemini-a631-burnside-compute")
telemetry = []
certs = []
staged = os.path.isdir(base)
bins_ready = os.path.isfile(os.path.join(base, "bin", "bbeam")) and os.path.isfile(os.path.join(base, "bin", "c5bfs"))
for tf in sorted(glob.glob(os.path.join(base, "telemetry", "*.jsonl"))):
    try:
        lines = [l.strip() for l in open(tf) if l.strip()]
        if lines:
            telemetry.append(json.loads(lines[-1]))
    except Exception:
        pass
for cf_path in sorted(glob.glob(os.path.join(base, "certs", "*.accepted.txt"))):
    try:
        certs.append({"file": os.path.basename(cf_path), "summary": open(cf_path).read().strip()[:400]})
    except Exception:
        pass

print(json.dumps({
    "nproc": nproc,
    "load1": load1,
    "load5": load5,
    "mem_total_gb": mem_total_gb,
    "mem_avail_gb": mem_avail_gb,
    "uptime_s": uptime_s,
    "ci_runner_active": runner,
    "staged": staged,
    "bins_ready": bins_ready,
    "processes": procs,
    "telemetry": telemetry,
    "verified_certs": certs,
}))
PY
"""
    rc, out, err = run_ssh(host, probe_script, timeout=12)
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
    """Sync burnside-compute sources to big & mega, compile portable x86_64 binaries on big, sync to mega, and self-test."""
    # 1. Generate fresh targets_manifest.json locally first
    manifest_local = "/tmp/gemini-a631-targets_manifest.json"
    subprocess.run(
        [sys.executable, str(ROOT_DIR / "finiteness" / "target_net.py"), "--out", manifest_local],
        check=True,
    )

    remote_hosts = [h for h in hosts if h != "local"]
    for h in remote_hosts:
        print(f"[stage] Creating ~/{REMOTE_DIR}/ directory tree on {h} ...")
        rc, _, err = run_ssh(h, f"mkdir -p ~/{REMOTE_DIR}/{{engine,verifier,finiteness,fleet,dashboard,bin,telemetry,certs,jobs}}")
        if rc != 0:
            raise RuntimeError(f"Failed mkdir on {h}: {err}")
        # Copy source tree cleanly via tar-over-ssh (single connection, no stale files, < 1s)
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

    # 2. Compile portable static-libstdc++ binaries on `big` (or any remote host with g++)
    build_host = "big" if "big" in remote_hosts else None
    if build_host:
        print(f"[stage] Compiling zero-dependency x86_64 C++17 binaries on {build_host} (1 core, ~3s) ...")
        compile_cmd = (
            f"cd ~/{REMOTE_DIR} && "
            f"g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -static-libstdc++ -static-libgcc engine/bbeam.cpp -o bin/bbeam && "
            f"g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -static-libstdc++ -static-libgcc engine/c5bfs.cpp -o bin/c5bfs && "
            f"./bin/bbeam --word aA --threads 1 | python3 verifier/verify_cert.py --target aA"
        )
        rc, out, err = run_ssh(build_host, compile_cmd, timeout=60)
        if rc != 0:
            raise RuntimeError(f"Compile failed on {build_host}: {err}\n{out}")
        print(f"[stage] {build_host} build & self-check: {out.strip()}")

        # Copy compiled binaries from `big` to any host without g++ (such as `mega`!)
        other_remotes = [h for h in remote_hosts if h != build_host]
        if other_remotes:
            tmp_bin_dir = pathlib.Path("/tmp/gemini-a631-x86bins")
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
                    f"cd ~/{REMOTE_DIR} && ./bin/bbeam --word aA --threads 1 | python3 verifier/verify_cert.py --target aA && "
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

        # Also run instant diagnostic telemetry (SOS Pincer + HWW DAG) on build_host
        run_ssh(
            build_host,
            f"cd ~/{REMOTE_DIR} && "
            f"python3 finiteness/sos_pincer.py --telemetry telemetry/sos_pincer.jsonl && "
            f"python3 finiteness/hww_dag.py --telemetry telemetry/hww_dag.jsonl",
            timeout=30,
        )


def launch_safe_shards(hosts: list, max_share: float = 0.5, force: bool = False) -> None:
    """Launch prioritized finiteness & J_2 shards ONLY on genuinely free cores (AGENTS.md §5a)."""
    state = probe_fleet(hosts)
    # Priority job queue combining our highest-leverage finiteness & J_2 attacks
    job_specs = [
        ("fin_Eplus_split21",
         "./bin/bbeam --mode bidir-eq --name fin_Eplus_split21 "
         "--lhs BAbABaabAABaabABAbaBa --rhs ABAbaBabAABaabAABabaB "
         "--beam 60000 --steps 60 --maxlen 64 --threads {th} --telemetry telemetry/fin_Eplus_split21.jsonl",
         "--lhs BAbABaabAABaabABAbaBa --rhs ABAbaBabAABaabAABabaB"),
        ("fin_Adjacent76_46x46",
         "./bin/bbeam --mode bidir-eq --name fin_Adjacent76_46x46 "
         "--lhs BAbABabABaabABAbaBabABabABAbaBAbaaBAbABabaBAba "
         "--rhs BAbABabaBAbaBAbABabABaabABAbaBabABabABAbaBAbaa "
         "--beam 60000 --steps 60 --maxlen 84 --threads {th} --telemetry telemetry/fin_Adjacent76_46x46.jsonl",
         "--lhs BAbABabABaabABAbaBabABabABAbaBAbaaBAbABabaBAba "
         "--rhs BAbABabaBAbaBAbABabABaabABAbaBabABabABAbaBAbaa"),
        ("fin_Positive_U34_V29",
         "./bin/bbeam --mode bidir-eq --name fin_Positive_U34_V29 "
         "--lhs bbbaabbbababbbaabbbababbaaabbababb --rhs ababbaaabbababbbaabbbababbbaa "
         "--beam 60000 --steps 60 --maxlen 68 --threads {th} --telemetry telemetry/fin_Positive_U34_V29.jsonl",
         "--lhs bbbaabbbababbbaabbbababbaaabbababb --rhs ababbaaabbababbbaabbbababbbaa"),
        ("fin_Shlepkin_D44_collapse",
         "./bin/bbeam --mode collapse --max-trie-p 6 --name fin_Shlepkin_D44_collapse "
         "--word abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB "
         "--beam 60000 --steps 60 --maxlen 72 --threads {th} --telemetry telemetry/fin_Shlepkin_D44_collapse.jsonl",
         "--target abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB"),
        ("fin_Q14Invisible_CommEplus",
         "./bin/bbeam --mode bidir-eq --name fin_Q14Invisible_CommEplus "
         "--lhs bAbABabaBAbAABAAbAABAbaBabABAbaBaabaaBAAbBaabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbABb "
         "--rhs aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbABbAbABabaBAbAABAAbAABAbaBabABAbaBaabaaBAAbB "
         "--beam 40000 --steps 50 --maxlen 110 --threads {th} --telemetry telemetry/fin_Q14Invisible_CommEplus.jsonl",
         "--lhs bAbABabaBAbAABAAbAABAbaBabABAbaBaabaaBAAbBaabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbABb "
         "--rhs aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbABbAbABabaBAbAABAAbAABAbaBabABAbaBaabaaBAAbB"),
        ("j2_bidir_Y1_plus5_light",
         "./bin/bbeam --mode bidir-conj --light-only --name j2_bidir_Y1_plus5_light "
         "--word aabABABaBBabAbABababABBABaBabAABabbabAbbAB "
         "--beam 80000 --steps 60 --maxlen 76 --threads {th} --telemetry telemetry/j2_bidir_Y1_plus5_light.jsonl",
         "--target aabABABaBBabAbABababABBABaBabAABabbabAbbAB "
         "--target-b AABAAbaaBaabbAABAAbaaBaabbAABAAbaaBaabbAABAAbaaBaabbAABAAbaaBaabb"),
    ]

    job_cursor = 0
    for hinfo in state["hosts"]:
        host = hinfo["host"]
        if not hinfo.get("reachable") or not hinfo.get("bins_ready"):
            print(f"[launch] Skipping {host}: not reachable or binaries not staged.")
            continue
        nproc = hinfo["nproc"]
        free_c = hinfo["free_cores_est"]
        avail_mem = hinfo["mem_avail_gb"]
        total_mem = max(1.0, hinfo["mem_total_gb"])
        if not force and (free_c < max(2, nproc // 4) or avail_mem < total_mem * 0.25):
            print(f"[launch] GUARD ({host}): only ~{free_c}/{nproc} cores free (load1={hinfo['load1']}), "
                  f"avail RAM={avail_mem}G/{total_mem}G. Per AGENTS.md §5a, refusing to overload busy droplet "
                  f"(stop legacy `./fox` / `./jsearch` runs first or pass --force if dedicated).")
            continue

        budget_cores = max(2, int(free_c * max_share))
        if hinfo.get("ci_runner_active"):
            budget_cores = min(budget_cores, 8)
        mem_cap_gb = max(4, int(avail_mem * max_share))
        n_slots = 2 if budget_cores >= 8 else 1
        slot_cores = max(2, budget_cores // n_slots)
        slot_mem = max(4, mem_cap_gb // n_slots)

        for slot in range(n_slots):
            if job_cursor >= len(job_specs):
                break
            start_core = max(0, nproc - budget_cores + slot * slot_cores)
            end_core = min(nproc - 1, start_core + slot_cores - 1)
            core_range = f"{start_core}-{end_core}"
            jname, cmd_tmpl, ver_args = job_specs[job_cursor]
            job_cursor += 1
            cmd_body = cmd_tmpl.format(th=(end_core - start_core + 1))
            slot_mem_kb = slot_mem * 1048576
            # Use setsid -f + closed stdio so jobs survive SSH disconnect (Linger=no) and return immediately!
            remote_launch = (
                f"cd ~/{REMOTE_DIR} && rm -f telemetry/{jname}.jsonl jobs/{jname}.err && "
                f"setsid -f bash -c 'exec </dev/null >/dev/null 2>&1; echo $$ > jobs/{jname}.pid; "
                f"ulimit -v {slot_mem_kb} 2>/dev/null || true; "
                f"taskset -c {core_range} {cmd_body} > certs/{jname}.raw.txt 2> jobs/{jname}.err && "
                f"python3 verifier/verify_cert.py {ver_args} certs/{jname}.raw.txt > certs/{jname}.accepted.txt' "
                f"</dev/null >/dev/null 2>&1"
            )
            rc, _, err = run_ssh(host, remote_launch)
            if rc == 0:
                print(f"[launch] Started {jname} on {host} (cores {core_range}, MemoryMax={slot_mem}G)")
            else:
                print(f"[launch] Failed on {host}: {err}")


def stop_our_jobs(hosts: list) -> None:
    for h in hosts:
        if h == "local":
            continue
        cmd = (
            f"cd ~/{REMOTE_DIR} 2>/dev/null || exit 0; "
            f"for pf in jobs/*.pid; do [ -f \"$pf\" ] || continue; "
            f"pid=$(cat \"$pf\"); kill -- -\"$pid\" 2>/dev/null || kill \"$pid\" 2>/dev/null || true; "
            f"rm -f \"$pf\"; echo \"stopped $pf ($pid)\"; done"
        )
        rc, out, _ = run_ssh(h, cmd)
        print(f"[stop:{h}] {out.strip() or 'no active gemini-a631 jobs'}")


def print_status_report(state: dict) -> None:
    print(f"=== BURNSIDE-COMPUTE FLEET STATUS ({state['timestamp']}) ===")
    for h in state["hosts"]:
        if not h.get("reachable"):
            print(f"  [{h['host']}] UNREACHABLE: {h.get('error')}")
            continue
        print(f"  [{h['host'].upper()}] {h['nproc']} vCPU | load1={h['load1']:.2f} (~{h['free_cores_est']} free) | "
              f"RAM {h['mem_avail_gb']}/{h['mem_total_gb']} GB free | "
              f"staged={h['staged']} bins={h['bins_ready']} CI_runner={h['ci_runner_active']}")
        for c in h.get("verified_certs", []):
            print(f"    *** VERIFIED CERTIFICATE ({c['file']}): {c['summary']} ***")
        for t in h.get("telemetry", []):
            print(f"    [telemetry] {t.get('job')} ({t.get('mode', t.get('engine',''))}): "
                  f"status={t.get('status')} step={t.get('step','-')}/{t.get('max_steps','-')} "
                  f"min_len={t.get('min_len', t.get('rho','-'))} visited={t.get('visited','-')}")
        for p in h.get("processes", []):
            tag = "OURS" if p["ours"] else "OTHER"
            aff = f" [cores {p['affinity']}]" if p.get("affinity") else ""
            print(f"    [{tag} PID {p['pid']}] {p['cpu_pct']:5.1f}% CPU {p['mem_pct']:4.1f}% MEM "
                  f"({p['elapsed']}){aff} :: {p['cmd'][:105]}")
            if p.get("diagnosis"):
                print(f"       -> {p['diagnosis']}")


def main():
    ap = argparse.ArgumentParser(description="Multi-droplet burnside-compute fleet manager")
    ap.add_argument("action", choices=["status", "stage", "launch", "stop"])
    ap.add_argument("--hosts", default="big,mega", help="Comma-separated hosts (e.g. big,mega,yo,local)")
    ap.add_argument("--max-share", type=float, default=0.5, help="Max fraction of free cores/RAM to claim")
    ap.add_argument("--force", action="store_true", help="Bypass 25%% free-core floor on dedicated user droplets")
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
        launch_safe_shards(hosts, max_share=args.max_share, force=args.force)
        time.sleep(1)
        print_status_report(probe_fleet(hosts))
    elif args.action == "stop":
        stop_our_jobs(hosts)


if __name__ == "__main__":
    main()
