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
      * caps `--max-share` to `(0.0, 0.5]` (up to 0.9 only with `--owner-approved-share`, on hosts
        the user rents for the campaign; the free floor is then what that share leaves over), takes `floor(free * max_share)` with zero rounding up
        above half of free resources, and refuses if half of free resources is below the job minimum
        (2 cores, 3 GB RAM);
      * when `Runner.Listener` is online, caps total cores to at most 8 pinned strictly in the upper
        half of the machine.
  - Wraps every shard in a uniquely named `systemd-run --user --scope --unit=... -p MemoryMax=<N>G`
    whole-tree cgroup scope (fail-closed if cgroup creation fails) and its own `setsid` process group.
  - Runs `_run-job` to execute solver -> `verify_cert.py` atomically with a unique `run_id`: clears stale
    telemetry at start, writes temporary output, and ONLY when both solver and verifier exit 0 with matching
    `run_id` and statement claim publishes an immutable per-run proof record `certs/<job>.<run_id>.proof.json`
    (plus the convenience pointer `certs/<job>.accepted.json`). Proof records are never deleted by later runs.
  - Verifies process-group ownership (`pid`, `pgid`, `/proc/<pid>/stat` `start_ticks`, and `cwd`/`cmdline`
    inside `~/gemini-a631-burnside-compute/`) before `stop` sends any signal, refusing on any mismatch.
"""
import argparse
import concurrent.futures as cf
import fcntl
import hashlib
import inspect
import secrets
import re
import json
import math
import os
import pathlib
import shlex
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT_DIR = HERE.parent
sys.path.insert(0, str(ROOT_DIR / "finiteness"))

import target_net  # noqa: E402
from gems import SIGNED_PERMS_WB2, detect_all_mirror_auts  # noqa: E402

REMOTE_DIR = "gemini-a631-burnside-compute"
ENGINE_SEARCH_VERSION = "bbeam-v12"
C5BFS_ENGINE_VERSION = "c5bfs-v4"
BUILD_MANIFEST_SCHEMA = "build-v1"
CERT_SCHEMA_VERSION = "cert-v2"
STARTING_RESERVATION_TTL_SEC = 60.0
MIN_FREE_DISK_GB = 3.0
MIN_SLOT_CORES = 2
MIN_SLOT_MEM_GB = 3
_CACHED_MANIFEST_CLAIMS = None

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


def is_starting_reservation_active(meta: dict, now_ts: float = None) -> bool:
    """Single shared expiry predicate for pending `STARTING` reservations (used by both `probe_host`
    and `run_verified_job_lifecycle` under `jobs/.host_launch.lock`).
    """
    if not isinstance(meta, dict) or meta.get("state") != "STARTING":
        return False
    try:
        cts = float(meta.get("created_ts", 0.0) or 0.0)
    except Exception:
        return False
    now_v = time.time() if now_ts is None else float(now_ts)
    return cts > 0.0 and -5.0 <= (now_v - cts) < STARTING_RESERVATION_TTL_SEC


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
        if not isinstance(target, str):
            raise ValueError("collapse claim requires string 'target'")
        argv = ["--target", target]
    elif mode == "bidir-conj":
        target = claim.get("target")
        target_b = claim.get("target_b")
        if not isinstance(target, str) or not isinstance(target_b, str):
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
    cert_data: dict,
    meta_data: dict,
    expected_job: str = "",
    expected_claim: dict = None,
    base_dir: pathlib.Path = None,
) -> bool:
    """Fail-closed validator for versioned, SHA-256-bound `certs/<job>.accepted.json` against `jobs/<job>.meta.json`,
    current manifest claim, and (when `base_dir` is provided) independent `verify_cert.py` replay of the `.cert` bytes.
    Unversioned (`cert_schema != CERT_SCHEMA_VERSION`) inherited records are quarantined fail-closed.
    """
    if not isinstance(cert_data, dict) or not isinstance(meta_data, dict):
        return False
    if cert_data.get("cert_schema") != CERT_SCHEMA_VERSION or meta_data.get("cert_schema") != CERT_SCHEMA_VERSION:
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
        derived_argv = verifier_argv_from_claim(claim)
    except ValueError:
        return False
    if cert_data.get("verifier_argv") != derived_argv:
        return False
    if expected_claim is not None and claim != expected_claim:
        return False
    c_sha = cert_data.get("cert_sha256", "")
    v_sha = cert_data.get("verifier_sha256", "")
    if not (isinstance(c_sha, str) and len(c_sha) == 64 and c_sha == meta_data.get("cert_sha256")):
        return False
    if not (isinstance(v_sha, str) and len(v_sha) == 64 and v_sha == meta_data.get("verifier_sha256")):
        return False
    acc = cert_data.get("accepted_line", "")
    if not isinstance(acc, str) or not acc.startswith("ACCEPTED ["):
        return False

    if base_dir is not None:
        base_p = pathlib.Path(base_dir).resolve()
        raw_name = os.path.basename(str(cert_data.get("cert_file", "") or ""))
        cert_p = base_p / "certs" / raw_name
        ver_p = base_p / "verifier" / "verify_cert.py"
        if not raw_name or not cert_p.is_file() or not ver_p.is_file():
            return False
        if hashlib.sha256(cert_p.read_bytes()).hexdigest() != c_sha:
            return False
        # Re-verify intact .cert bytes directly under the CURRENT verifier/verify_cert.py and current claim
        # (preserving `verifier_sha256` provenance in accepted.json without invalidating valid proofs on verifier upgrades!)
        v_res = subprocess.run(
            [sys.executable, "-O", str(ver_p)] + derived_argv + [str(cert_p)],
            cwd=str(base_p),
            capture_output=True,
            text=True,
        )
        if v_res.returncode != 0 or (v_res.stdout or "").strip() != acc:
            return False
    return True


def validate_proof_record(
    proof_rec: dict, expected_job: str = "", expected_claim: dict = None, base_dir: pathlib.Path = None
) -> bool:
    """Validate an immutable per-run `certs/<jid>.<run_id>.proof.json` against its own embedded VERIFIED metadata."""
    if not isinstance(proof_rec, dict):
        return False
    return validate_accepted_cert_record(
        proof_rec, proof_rec.get("meta"), expected_job, expected_claim=expected_claim, base_dir=base_dir
    )


def migrate_legacy_proof_records(base_dir: pathlib.Path, jid: str) -> bool:
    """Caller MUST hold `jobs/.host_launch.lock`. Convert a legacy proof of `jid` (cert-v2 `accepted.json` bound to
    `certs/<jid>.verified_meta.json` or to a VERIFIED `jobs/<jid>.meta.json`) into the immutable per-run record
    `certs/<jid>.<run_id>.proof.json` before any new attempt replaces the active metadata. Never deletes anything.
    Returns True iff a new record was written. Full verifier replay still happens on every read.
    """
    base_p = pathlib.Path(base_dir)
    certs_d = base_p / "certs"
    acc_p = certs_d / f"{jid}.accepted.json"
    if not acc_p.is_file():
        return False
    try:
        acc = json.loads(acc_p.read_text(encoding="utf-8"))
    except Exception:
        return False
    if not isinstance(acc, dict):
        return False
    run_id = acc.get("run_id")
    if acc.get("job") != jid or not isinstance(run_id, str) or not run_id or "/" in run_id:
        return False
    proof_p = certs_d / f"{jid}.{run_id}.proof.json"
    if proof_p.exists():
        # A damaged record can leave the accepted pointer plus active metadata as the
        # last usable binding. Preserve that binding before replacing either of them.
        try:
            stored = json.loads(proof_p.read_text(encoding="utf-8"))
        except (ValueError, OSError):
            stored = None
        if (validate_proof_record(stored, jid, expected_claim=acc.get("claim"))
                and all(stored.get(k) == acc.get(k) for k in ("cert_file", "cert_sha256", "accepted_line", "run_id"))):
            return False
        # Do not edit the existing record. The probe checks the recovery copy independently.
        proof_p = certs_d / f"{jid}.{run_id}.recovery.json"
        if proof_p.exists():
            return False
    candidates = []
    for mp in (certs_d / f"{jid}.verified_meta.json", base_p / "jobs" / f"{jid}.meta.json"):
        try:
            candidates.append(json.loads(mp.read_text(encoding="utf-8")))
        except Exception:
            continue
    for meta in candidates:
        if not (isinstance(meta, dict) and meta.get("state") == "VERIFIED" and meta.get("run_id") == run_id):
            continue
        if not validate_accepted_cert_record(acc, meta, jid):
            continue
        cert_p = certs_d / os.path.basename(str(acc.get("cert_file", "") or ""))
        if not cert_p.is_file() or hashlib.sha256(cert_p.read_bytes()).hexdigest() != acc.get("cert_sha256"):
            continue
        tmp_p = certs_d / f".tmp.{jid}.{run_id}.proof.migrate.json"
        tmp_p.write_text(json.dumps(dict(acc, meta=meta, migrated_from_legacy=True), indent=2), encoding="utf-8")
        _publish_once(tmp_p, proof_p)
        return True
    return False


def acquire_lock_with_deadline(lock_file, timeout_s: float, poll_s: float = 0.05, clock=None, sleep=None) -> bool:
    """Try `flock(LOCK_EX)` until `timeout_s` elapses (never blocks indefinitely). Returns True iff acquired."""
    clock = clock or time.monotonic
    sleep = sleep or time.sleep
    deadline = clock() + max(0.0, float(timeout_s))
    while clock() < deadline:
        try:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sleep(max(0.0, min(poll_s, deadline - clock())))
            continue
        if clock() < deadline:
            return True
        fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)
        return False
    return False


def _has_run_artifact(base: pathlib.Path, jid: str, run_id: str) -> bool:
    return any((base / "certs" / f"{jid}.{run_id}.{ext}").exists() for ext in ("cert", "proof.json", "recovery.json"))


def _publish_once(tmp: pathlib.Path, dest: pathlib.Path) -> None:
    """Atomic no-clobber publication in the same directory, including across interrupted retries."""
    try:
        os.link(tmp, dest)
    finally:
        tmp.unlink(missing_ok=True)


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


def _exact_disk_mem_guards(hinfo: dict, floor: float = 0.25) -> tuple:
    """Evaluate 3 GiB disk reserve and the free RAM floor (25% unless an owner share lowers it,
    `free_floor`) using exact unrounded KiB when available."""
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
        if ma_kib < floor * mt_kib:
            return False, f"below {floor:.0%} free RAM floor ({ma_kib} KiB / {mt_kib} KiB)"
    return True, "ok"


def _reservation_cores(spec, nproc: int) -> set:
    """Parse the whole recorded affinity. Never silently clip or skip a damaged range."""
    if not isinstance(spec, str):
        return set()
    cores = set()
    for part in spec.split(","):
        match = re.fullmatch(r"([0-9]{1,9})(?:-([0-9]{1,9}))?", part)
        if not match:
            return set()
        lo = int(match[1])
        hi = int(match[2] or match[1])
        if not lo <= hi < nproc:
            return set()
        for cpu in range(lo, hi + 1):
            if cpu in cores:
                return set()
            cores.add(cpu)
    return cores


def _reservation_limits(hinfo: dict) -> tuple:
    """Share one check between status, planning, staging and the locked admission guard."""
    nproc = int(hinfo.get("nproc", 0))
    metas = hinfo.get("job_metas") or {}
    invalid = set(hinfo.get("unreadable_reservations") or [])
    cores, memory = set(), 0
    for jid, m in metas.items():
        name = ".stage_active.meta.json" if jid == "__stage__" else f"{jid}.meta.json"
        if not isinstance(m, dict):
            invalid.add(name)
            continue
        if not (m.get("live") or _has_job_writer(hinfo, jid)):
            continue
        cpus = _reservation_cores(m.get("core_range"), nproc)
        limit = m.get("mem_gb")
        # Launch writes integral GiB. Reject booleans, NaN, infinities and
        # partial ranges before any conversion or credit for observed RSS.
        if (type(limit) is not int or not MIN_SLOT_MEM_GB <= limit <= (2**63 - 1) // (1 << 30)
                or len(cpus) < MIN_SLOT_CORES or cores.intersection(cpus)):
            invalid.add(name)
            continue
        cores.update(cpus)
        memory += limit
    # A missing file leaves no entry to check above. The solver names its job.
    for p in hinfo.get("processes", []):
        cmd = p.get("cmd", "")
        if p.get("ours") and "jobs/.pin." in cmd:
            job = re.search(r"(?:^|\s)--name\s+(\S+)", cmd)
            if job and job[1] not in metas:
                invalid.add(f"{job[1]}.meta.json")
    return cores, memory, sorted(invalid)


# AGENTS.md §5a allows half of what is free. On droplets that the user rents for a campaign
# and says so, the controller may take up to MAX_OWNER_SHARE (the CLI then requires
# `--owner-approved-share`). The CI limits (8 cores, upper half) do not depend on the share.
MAX_SHARED_SHARE = 0.5
MAX_OWNER_SHARE = 0.9


def free_floor(max_share: float) -> float:
    """Fraction of cores and RAM that must be free before anything starts: 25% by §5a,
    lowered to what an owner-approved share leaves over."""
    return min(0.25, 1.0 - float(max_share))


def compute_host_unsplit_capacity(hinfo: dict, max_share: float = 0.5, require_bins: bool = True) -> tuple:
    """Compute unsplit remaining cumulative §5a CPU, RAM, and allowed core set on a host.
    Shared by `check_stage_host_guard`, `compute_host_slot_budget`, and `check_locked_launch_eligibility`
    so staging, planning, and locked single-slot launch checks enforce identical cumulative invariants
    without double-splitting integer capacities across two slots.
    """
    if not (0.0 < max_share <= MAX_OWNER_SHARE):
        raise ValueError(f"--max-share must be in (0.0, {MAX_OWNER_SHARE}] (got {max_share})")
    if hinfo.get("ci_runner_active"):
        # A CI runner of the other repository is online: the host is shared again, so the
        # owner's share does not apply (one half, 25% free floor, 8 cores in the upper half).
        max_share = min(max_share, MAX_SHARED_SHARE)
    if not hinfo.get("reachable"):
        return False, f"host unreachable: {hinfo.get('error', 'unknown')}", {}
    reserved, our_meta_mem_gb, invalid = _reservation_limits(hinfo)
    if invalid:
        return False, "unknown reservation limits in " + ", ".join(invalid), {}
    if require_bins and not hinfo.get("bins_ready"):
        return False, "host unreachable or binaries not staged", {}

    ok_dm, msg_dm = _exact_disk_mem_guards(hinfo, free_floor(max_share))
    if not ok_dm:
        return False, msg_dm, {}

    nproc = int(hinfo.get("nproc", 0))
    free_c = int(hinfo.get("free_cores_est", 0))
    total_mem = int(hinfo["mem_total_kib"]) / 1048576.0 if "mem_total_kib" in hinfo else float(hinfo.get("mem_total_gb", 0.0))
    avail_mem = int(hinfo["mem_avail_kib"]) / 1048576.0 if "mem_avail_kib" in hinfo else float(hinfo.get("mem_avail_gb", 0.0))
    if nproc <= 0 or total_mem <= 0.0:
        return False, "invalid host CPU/RAM probe", {}

    floor = free_floor(max_share)
    if free_c < math.ceil(nproc * floor) or avail_mem < total_mem * floor:
        return (
            False,
            f"below {floor:.0%} free floor (free_cores={free_c}/{nproc}, avail_mem={avail_mem:.2f}G/{total_mem:.2f}G)",
            {},
        )

    # Include ALL userland pinned affinities on the host (independent of command name) + our live metadata!
    pinned_busy = set()
    for c_idx in hinfo.get("all_pinned_cores", []):
        if isinstance(c_idx, int) and 0 <= c_idx < nproc:
            pinned_busy.add(c_idx)

    our_pinned_cores = set()
    our_unpinned_cores = 0
    our_busy_cpu_cores = 0.0
    our_proc_mem_gb = 0.0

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

    # A surviving solver can still grow up to MemoryMax. Union affinities so
    # the process and its reservation are charged only once.
    pinned_busy |= reserved
    our_pinned_cores |= reserved

    existing_our_cores = len(our_pinned_cores) + our_unpinned_cores
    # Credit ONLY measured CPU usage attributable to our active processes (capped at existing_our_cores),
    # never unmeasured/idle reservations, before deducting all reservations from the half-free ceiling!
    credited_our_cpu = min(our_busy_cpu_cores, float(existing_our_cores))
    if max_share > MAX_SHARED_SHARE:
        # The owner's share (no CI runner here): our reservations are credited in full. A
        # search uses its cores unevenly, and crediting only the measured load left the last
        # slot of a host unreachable (mega: 21 cores reserved, 19.6 measured, 6 of 7 offered).
        credited_our_cpu = float(existing_our_cores)
    non_our_free = min(float(nproc), float(free_c) + credited_our_cpu)
    # Never more than the host minus what others are measured to use: the free-core probe
    # already counts idle reserved cores as free, so a full credit could otherwise hide
    # unrelated load (48 cores, 24 used by someone else: at most 24 are ours to share).
    foreign_cpu = max(
        sum(float(p.get("cpu_pct", 0.0)) for p in hinfo.get("processes", []) if not p.get("ours")) / 100.0,
        float(hinfo.get("total_cpu_pct", 0.0)) / 100.0 - our_busy_cpu_cores,
        0.0,
    )
    non_our_free = min(non_our_free, max(0.0, float(nproc) - foreign_cpu))
    cum_core_allowance = max(0, int(math.floor(non_our_free * max_share)) - existing_our_cores)

    existing_our_mem_gb = max(our_proc_mem_gb, our_meta_mem_gb)
    non_our_avail_mem = min(total_mem, avail_mem + our_proc_mem_gb)
    cum_mem_allowance = max(
        0, int(math.floor(non_our_avail_mem * max_share)) - int(math.ceil(existing_our_mem_gb))
    )

    budget_cores = min(int(math.floor(free_c * max_share)), cum_core_allowance)
    if max_share > MAX_SHARED_SHARE:
        budget_cores = cum_core_allowance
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
            {},
        )

    min_core_id = (nproc // 2) if ci_active else 0
    candidate_cores = [c for c in range(nproc - 1, min_core_id - 1, -1) if c not in pinned_busy]
    candidate_cores.reverse()
    if len(candidate_cores) < MIN_SLOT_CORES:
        return False, "fewer than 2 unpinned cores available in allowed range", {}

    budget_cores = min(budget_cores, len(candidate_cores))
    return True, "ok", {
        "nproc": nproc,
        "mem_total_gb": total_mem,
        "budget_cores": budget_cores,
        "mem_cap_gb": mem_cap_gb,
        "candidate_cores": candidate_cores,
        "existing_our_cores": existing_our_cores,
    }


def check_stage_host_guard(hinfo: dict, max_share: float = 0.5) -> tuple:
    """Enforce full cumulative §5a disk, 25% free floor, CI 8-core ceiling, and half-free >= (2c, 3G) before staging."""
    if ((hinfo.get("job_metas") or {}).get("__stage__") or {}).get("live"):
        return False, "another staging scope may still be active", {}
    ok, reason, cap = compute_host_unsplit_capacity(hinfo, max_share=max_share, require_bins=False)
    if not ok:
        return False, reason, {}
    sc = sorted(cap["candidate_cores"][-MIN_SLOT_CORES:])
    core_range = f"{sc[0]}-{sc[-1]}" if sc == list(range(sc[0], sc[-1] + 1)) else ",".join(str(x) for x in sc)
    return True, "ok", {"mem_gb": min(4, cap["mem_cap_gb"]), "core_range": core_range}


def compute_host_slot_budget(hinfo: dict, max_share: float = 0.5, slot_cores: int = 0) -> tuple:
    """Pure §5a cumulative resource guard & slot allocator.
    With `slot_cores` > 0 the budget is cut into as many slots of that many cores as fit
    (several searches side by side); otherwise into at most two."""
    ok, reason, cap = compute_host_unsplit_capacity(hinfo, max_share=max_share, require_bins=True)
    if not ok:
        return False, reason, []
    budget_cores = cap["budget_cores"]
    mem_cap_gb = cap["mem_cap_gb"]
    chosen_cores = cap["candidate_cores"][-budget_cores:]

    if slot_cores:
        if slot_cores < MIN_SLOT_CORES:
            raise ValueError(f"--slot-cores must be at least {MIN_SLOT_CORES} (got {slot_cores})")
        # Core slots only. Memory is not split here: the launch gives each search what its
        # limits need (`estimate_mem_gb`) out of `host_mem_gb`, the host's remaining allowance.
        n_slots = min(budget_cores // slot_cores, mem_cap_gb // MIN_SLOT_MEM_GB)
        if n_slots < 1 and (budget_cores < MIN_SLOT_CORES or mem_cap_gb < MIN_SLOT_MEM_GB):
            return False, f"budget ({budget_cores} cores, {mem_cap_gb}G) is below one slot of {slot_cores} cores", []
        slot_c = slot_cores
        slot_m = MIN_SLOT_MEM_GB
        # Cores left over after the whole slots make one smaller slot, for a search that asks
        # for few cores (`cores` in its manifest entry): nothing of the budget stays idle.
        rest = budget_cores - n_slots * slot_c
        rest_cores = chosen_cores[: rest] if rest >= MIN_SLOT_CORES and mem_cap_gb // MIN_SLOT_MEM_GB > n_slots else []
        if n_slots < 1 and not rest_cores:
            return False, f"budget ({budget_cores} cores, {mem_cap_gb}G) is below one slot of {slot_cores} cores", []
        chosen_cores = chosen_cores[rest:]
    else:
        n_slots = 2 if (budget_cores >= 2 * MIN_SLOT_CORES and mem_cap_gb >= 2 * MIN_SLOT_MEM_GB) else 1
        slot_c = budget_cores // n_slots
        slot_m = mem_cap_gb // n_slots
    slots = []
    for s in range(n_slots):
        sc = chosen_cores[s * slot_c : (s + 1) * slot_c]
        core_spec = f"{sc[0]}-{sc[-1]}" if sc == list(range(sc[0], sc[-1] + 1)) else ",".join(str(x) for x in sc)
        slots.append({"cores": len(sc), "core_range": core_spec, "mem_gb": slot_m})
        if slot_cores:
            slots[-1]["host_mem_gb"] = mem_cap_gb
            slots[-1]["slot_cores"] = slot_cores
    if slot_cores and rest_cores:
        slots.append({"cores": len(rest_cores), "core_range": _core_spec(rest_cores), "mem_gb": slot_m,
                      "host_mem_gb": mem_cap_gb, "slot_cores": slot_cores})
    return True, "ok", slots


def _core_spec(sc: list) -> str:
    sc = sorted(sc)
    return f"{sc[0]}-{sc[-1]}" if sc == list(range(sc[0], sc[-1] + 1)) else ",".join(str(x) for x in sc)


_STATIC_BRICK_BASIS_CACHE = {}

_SPECIAL_HEAVY_ROOTS_ASCII = (
    "AABAAbaaBaabb",
    "AABAAbbaaBaab",
    "AABabab",
    "AAbABAbAbb",
    "AABaBab",
    "AABAbABABB",
    "AABAbaBaaB",
    "ABaBBaBBBab",
)

_COMPACT33_EXTRA_HEAVY_ROOTS_ASCII = (
    "AABabb",
    "ABABab",
    "AABBab",
    "AAbbab",
    "ABAbaBB",
    "AABabAB",
)


def _normalize_f2_single_raw(w: str, jid: str, field_name: str) -> str:
    if not isinstance(w, str):
        raise ValueError(f"Preflight failed for {jid}: {field_name} must be a string")
    if not w:
        return ""
    chars = set(w)
    if chars <= set("abAB"):
        return w
    if chars <= set("xyXY"):
        return w.translate(str.maketrans("xyXY", "abAB"))
    raise ValueError(
        f"Preflight failed for {jid}: {field_name} contains invalid or mixed-alphabet characters: {w!r}"
    )


def _normalize_f2_pair_raw(w1: str, f1: str, w2: str, f2: str, jid: str) -> tuple:
    if not isinstance(w1, str) or not isinstance(w2, str):
        raise ValueError(f"Preflight failed for {jid}: {f1} and {f2} must be strings")
    both = w1 + w2
    if not both:
        return "", ""
    chars = set(both)
    if chars <= set("abAB"):
        return w1, w2
    if chars <= set("xyXY"):
        tr = str.maketrans("xyXY", "abAB")
        return w1.translate(tr), w2.translate(tr)
    raise ValueError(
        f"Preflight failed for {jid}: {f1} and {f2} must share a single alphabet ('abAB' or 'xyXY'): {w1!r}, {w2!r}"
    )


def _reduce_f5_vec(basis: dict, vec: tuple) -> tuple:
    v = vec
    for col in sorted(basis):
        c = v[col] % 5
        if c:
            row = basis[col]
            v = tuple((x - c * y) % 5 for x, y in zip(v, row))
    return tuple(x % 5 for x in v)


def _linear_reflections(lhs: str, rhs: str) -> tuple:
    """The same signed involutions exchanging the seeds as bbeam LinearJoins."""
    matches = []
    for image in ["abAB", *(m for m, _ in SIGNED_PERMS_WB2)]:
        tr = str.maketrans("abAB", image)
        if image.translate(tr) == "abAB" and lhs[::-1].translate(tr) == rhs:
            matches.append(image)
    return tuple(matches)


def _get_static_brick_f5_basis(hww, max_trie_p: int, light_only: bool, brick_profile: str = "stock",
                               mirrors: tuple = ()) -> dict:
    if brick_profile not in ("stock", "compact33"):
        raise ValueError(f"Unsupported brick_profile: {brick_profile!r}")
    eff_p = min(max(3, min(6, int(max_trie_p))), 5) if light_only else max(3, min(6, int(max_trie_p)))
    key = (eff_p, bool(light_only), brick_profile, mirrors)
    if key in _STATIC_BRICK_BASIS_CACHE:
        return _STATIC_BRICK_BASIS_CACHE[key]

    import itertools
    c33 = target_net.Central33Collector(hww.rel)
    theta_tr = str.maketrans("bB", "Bb")
    basis = {}

    if eff_p >= 5:
        # By Central33 duality (verified in test_01), the 23 primitive basis roots of length <= 5
        # map to e_0 .. e_22 (and all length <= 5 fifth powers vanish on slots 23..32);
        # at eff_p == 6, the 9 length-6 primitive basis roots additionally map to e_23 .. e_31!
        n_unit = 32 if eff_p >= 6 else 23
        for col in range(n_unit):
            basis[col] = tuple(1 if j == col else 0 for j in range(33))
        extra_reps = set()
    else:
        extra_reps = set()
        for n in range(1, eff_p + 1):
            for tup in itertools.product("abAB", repeat=n):
                w = "".join(tup)
                if target_net.cyc_red(w) != w or w in (w + w)[1:-1]:
                    continue
                fam = {s[i:] + s[:i] for s in (w, target_net.inv_w(w)) for i in range(n)}
                if min(fam) == w:
                    extra_reps.add(w)

    if not light_only:
        heavy_list = list(_SPECIAL_HEAVY_ROOTS_ASCII)
        if brick_profile == "compact33":
            heavy_list.extend(_COMPACT33_EXTRA_HEAVY_ROOTS_ASCII)
        seen_heavy_fams = set()
        for hr in heavy_list:
            roots = (hr, target_net.inv_w(hr).translate(theta_tr))
            reflected = [r[::-1].translate(str.maketrans("abAB", m)) for r in roots for m in mirrors]
            for cand in (*roots, *reflected):
                p = len(cand)
                fam = frozenset(s[i:] + s[:i] for s in (cand, target_net.inv_w(cand)) for i in range(p))
                if fam not in seen_heavy_fams:
                    seen_heavy_fams.add(fam)
                    extra_reps.add(min(fam))

    for u in sorted(extra_reps):
        if len(basis) == 33:
            break
        _, zvec = c33.collect(u * 5)
        rv = _reduce_f5_vec(basis, tuple(zvec))
        if any(rv):
            piv = next(i for i, x in enumerate(rv) if x)
            inv = pow(rv[piv], -1, 5)
            basis[piv] = tuple((x * inv) % 5 for x in rv)

    _STATIC_BRICK_BASIS_CACHE[key] = basis
    return basis


def _in_static_brick_central33_span(
    hww, max_trie_p: int, light_only: bool, diff_word: str, brick_profile: str = "stock", mirrors: tuple = ()
) -> bool:
    c33 = target_net.Central33Collector(hww.rel)
    _, target_z = c33.collect(target_net.free_red(diff_word))
    basis = _get_static_brick_f5_basis(hww, max_trie_p, light_only, brick_profile=brick_profile, mirrors=mirrors)
    return not any(_reduce_f5_vec(basis, tuple(target_z)))


# Measured on big and mega, 24 December 2026 (bbeam-v10): a search holds about 350 to 520
# bytes per visited word and visits 1.2 to 1.5 words per beam entry and step. A rung with a
# 4x beam was killed at a limit of 8G after 16.4 million words.
# Measured on big and mega, 24 December 2026, bbeam v10 and v11, beams of 60,000 to 960,000:
# 345 to 600 bytes of peak memory per visited word, 1.2 to 1.9 visited words per beam entry
# and step, and a peak 4.5 to 8 KB per beam entry above the resident size.
MEM_BYTES_PER_VISITED = 625
VISITED_PER_BEAM_STEP = 1.9
MEM_BYTES_PER_BEAM_ENTRY = 10000
MEM_FIXED_GB = 0.3
BIDIR_EQ_MEM_FACTOR = 0.65
HEAVY_MEM_GB = 16  # from here on a search is placed where most memory is left
MAX_FAILED_TRIES = 3


def estimate_mem_gb(beam: int, steps: int, mode: str = "") -> int:
    """Memory limit for a beam search with these limits: an upper estimate, never a promise."""
    need = ((MEM_BYTES_PER_VISITED * VISITED_PER_BEAM_STEP * int(steps) + MEM_BYTES_PER_BEAM_ENTRY)
            * int(beam) / 1e9 + MEM_FIXED_GB)
    if mode == "bidir-eq" and need >= HEAVY_MEM_GB:
        # Only wide rungs: a base search measured 2.8 GB against a full estimate of 5 GB, too
        # close to cut.
        # Linear equality searches visit less and store shorter words. A 240,000-wide rung of
        # 80 steps ended at 5.7 GB (Eplus_split21); three others at steps 12 to 27 project
        # linearly to 9 to 12 GB, hence 17 GB and not less. Collapse and conjugacy
        # searches keep the full estimate (three of them were OOM-killed under smaller limits).
        need *= BIDIR_EQ_MEM_FACTOR
    return max(MIN_SLOT_MEM_GB, int(math.ceil(need)))


def assign_slots(queued: list, host_slots: list, prefer=None) -> tuple:
    """Give each queued job, in order, a core slot on a host whose remaining memory allowance
    covers the job's estimate. Hosts are tried from the one with least memory left that still
    fits, so that the large-memory host is kept for the searches that need it.
    Returns (assignments as (host, slot index, slot with its memory, spec), jobs that fit nowhere).
    """
    free = {h: list(enumerate(slots)) for h, slots in host_slots}
    mem = {h: int(slots[0].get("host_mem_gb", sum(s["mem_gb"] for s in slots))) for h, slots in host_slots if slots}
    fixed = {h: "host_mem_gb" not in slots[0] for h, slots in host_slots if slots}
    # A whole slot is `slot_cores` wide, also on a host that now offers only a leftover piece:
    # a search without `cores` waits for a whole slot, so that a retry finds the thread count
    # its journal was written under.
    full = {h: max(s.get("slot_cores", s["cores"]) for s in slots) for h, slots in host_slots if slots}
    out, unplaced = [], []
    for sp in queued:
        need = int(sp.get("mem_gb_need", MIN_SLOT_MEM_GB))
        want = int(sp.get("cores") or 0)
        if want:
            # A search that asks for few cores takes the smallest free slot that holds them.
            for h in free:
                free[h].sort(key=lambda e: (e[1]["cores"] < want, e[1]["cores"], e[0]))
        else:
            # Any other search takes a whole slot: the largest free one.
            for h in free:
                free[h].sort(key=lambda e: (-e[1]["cores"], e[0]))
        fits = [h for h in free if free[h]
                and (free[h][0][1]["mem_gb"] if fixed[h] else mem[h]) >= need
                and free[h][0][1]["cores"] >= max(want, 1)
                and (want or fixed[h] or free[h][0][1]["cores"] >= full[h])]
        if not fits:
            unplaced.append(sp)
            continue
        # A search whose last attempt failed goes back to the host that holds its journal
        # (`prefer`), when it fits there: elsewhere it would start again from its first step.
        # A memory-heavy search goes to the host with most memory left, a light one to the host
        # with least: otherwise the small host fills its memory with a few wide searches and its
        # cores stay idle (big, 24 December: 13 cores free, 0G left, 103G unused on mega).
        heavy = need >= HEAVY_MEM_GB and not fixed[fits[0]]
        h = min(fits, key=lambda x: (x != (prefer or {}).get(sp.get("id")), -mem[x] if heavy else mem[x], x))
        idx, sl = free[h].pop(0)
        if not fixed[h]:
            ids = sorted(parse_core_list(sl["core_range"], 1 << 16))
            if want:
                # The search gets exactly the cores it asks for, always the same number: the
                # thread count is part of what a journal resumes under. What is left of the
                # slot stays free as a smaller slot when it is worth offering.
                if len(ids) - want >= MIN_SLOT_CORES:
                    free[h].append((idx + 1000 * (1 + len(out)), dict(sl, cores=len(ids) - want,
                                                                      core_range=_core_spec(ids[want:]))))
                ids = ids[:want]
            sl = dict(cores=len(ids), core_range=_core_spec(ids), mem_gb=need)
            mem[h] -= need
        elif want:
            # A slot of fixed size (no --slot-cores): the search still gets exactly the cores it
            # asks for; the slot keeps its memory and the other cores are not offered again.
            ids = sorted(parse_core_list(sl["core_range"], 1 << 16))[:want]
            sl = dict(sl, cores=len(ids), core_range=_core_spec(ids))
        out.append((h, idx, sl, sp))
    return out, unplaced


CAMPAIGN_FILE = pathlib.Path(__file__).resolve().parent / "campaign.json"
_RUNG_KEYS = {"name", "beam_mul", "steps_add", "max_len_add", "max_mem_gb"}


def expand_campaign(base_jobs: list, campaign: dict) -> list:
    """Manifest entries of a campaign: `extra_jobs` (complete entries, checked by the same
    preflight as every job) and, for each base job, one entry per rung of `rungs`.

    A rung repeats the claim of its base job with a wider beam, more steps and more room for
    the word to grow. Its id is `<base>__<name>` and it carries `after`: the id whose search
    must have ended with no hit before the rung is launched. A rung that ends with no hit says
    nothing about the word, exactly like its base.
    """
    if not isinstance(campaign, dict) or set(campaign) - {"rungs", "extra_jobs", "rung_jobs", "no_rung_jobs"}:
        raise ValueError("campaign: expected an object with keys rungs, rung_jobs, no_rung_jobs, extra_jobs")
    extra = campaign.get("extra_jobs", [])
    rungs = campaign.get("rungs", [])
    if not isinstance(extra, list) or not isinstance(rungs, list):
        raise ValueError("campaign: rungs and extra_jobs must be lists")
    out = [dict(j) for j in extra]
    only = campaign.get("rung_jobs")
    skip = campaign.get("no_rung_jobs", [])  # ids, or prefixes ending in *
    if not isinstance(skip, list) or not all(isinstance(x, str) and x for x in skip):
        raise ValueError("campaign: no_rung_jobs must be a list of ids")
    for raw in list(base_jobs) + list(extra):
        if only is not None and raw["id"] not in only:
            continue
        if any(raw["id"] == x or (x.endswith("*") and raw["id"].startswith(x[:-1])) for x in skip):
            continue
        prev, over = raw["id"], ""
        beam, steps, max_len = int(raw.get("beam", 60000)), int(raw.get("steps", 60)), int(raw.get("max_len", 84))
        for r in rungs:
            if not isinstance(r, dict) or set(r) - _RUNG_KEYS or not re.fullmatch(r"r[0-9]+", str(r.get("name"))):
                raise ValueError(f"campaign: invalid rung {r!r}")
            mul, s_add, l_add = r.get("beam_mul", 1), r.get("steps_add", 0), r.get("max_len_add", 0)
            if any(type(x) is not int for x in (mul, s_add, l_add)) or mul < 1 or s_add < 0 or l_add < 0:
                raise ValueError(f"campaign: invalid rung {r!r}")
            beam, steps, max_len = beam * mul, steps + s_add, max_len + l_add
            e = dict(raw, id=f"{raw['id']}__{r['name']}", beam=beam, steps=steps, max_len=max_len, after=prev)
            if "mem_gb" in raw:
                e["mem_gb"] = int(math.ceil(raw["mem_gb"] * beam * steps
                                            / (int(raw.get("beam", 60000)) * int(raw.get("steps", 60)))))
            # A rung may carry `max_mem_gb`: a rung that would need more, and every rung after it
            # in the chain, is not launched (a 166 GB search holds a host for half a day and
            # leaves its other cores idle). It stays in the manifest: a run of it that is already
            # live, and any proof it finds, is tracked like every other search.
            cap = r.get("max_mem_gb")
            if cap is not None:
                if type(cap) is not int or cap < MIN_SLOT_MEM_GB:
                    raise ValueError(f"campaign: invalid rung {r!r}")
                need = e.get("mem_gb", estimate_mem_gb(beam, steps, str(raw.get("mode", ""))))
                if need > cap:
                    over = f"needs {need}G, above the cap of {cap}G for rung {r['name']}"
            if over:
                e["no_launch"] = over
            out.append(e)
            prev = e["id"]
    return out


def load_campaign(path=None) -> dict:
    p = pathlib.Path(path) if path else CAMPAIGN_FILE
    if not p.exists():
        return {}
    return json.loads(p.read_text(encoding="utf-8"))


def _spec_input_files() -> list:
    """Every file the preflight can read: the code and data of fleet/ and finiteness/, the
    engine's tables (the fallbacks of the HWW collector and Central33), and the HWW table
    candidates wherever they are. A missing candidate is part of the key too."""
    root = pathlib.Path(__file__).resolve().parent.parent
    files = set()
    for d in ("fleet", "finiteness", "engine"):
        files.update(f for f in (root / d).rglob("*") if f.is_file() and "__pycache__" not in f.parts)
    files.update(pathlib.Path(c).resolve() for c in getattr(target_net, "HWW_JSON_CANDIDATES", ()))
    return sorted(files)


def _spec_inputs_digest() -> str:
    h = hashlib.sha256()
    for f in _spec_input_files():
        try:
            data = f.read_bytes()
            h.update(b"F" + str(f).encode() + b"\0" + str(len(data)).encode() + b"\0" + data)
        except OSError:
            h.update(b"M" + str(f).encode() + b"\0")
    return h.hexdigest()


def build_scheduled_job_specs(manifest: dict = None, hww=None, campaign: dict = None) -> list:
    """The preflighted queue. For the committed manifest and campaign the result is kept on the
    controller, keyed by a hash of every input file: the preflight (an exact collection of each
    word in R(2,5), 45 to 60 s with the long words) then runs once per change, not once per
    launch round. Only a result that survives a JSON round trip unchanged is kept."""
    if manifest is not None or hww is not None or campaign is not None:
        return _build_scheduled_job_specs(manifest, hww, campaign)
    try:
        cache = _held_path().with_name(f"specs.{_spec_inputs_digest()[:32]}.json")
        if cache.exists():
            got = json.loads(cache.read_text(encoding="utf-8"))
            if isinstance(got, list) and got:
                return got
    except Exception:
        cache = None
    specs = _build_scheduled_job_specs(None, None, None)
    try:
        if cache is not None and json.loads(json.dumps(specs)) == specs:
            # Other checkouts keep their own entries; only the oldest beyond eight are dropped.
            others = sorted(cache.parent.glob("specs.*.json"), key=lambda f: f.stat().st_mtime, reverse=True)
            for old in others[8:]:
                old.unlink()
            tmp = cache.with_name(f".{cache.name}.{os.getpid()}.tmp")
            tmp.write_text(json.dumps(specs), encoding="utf-8")
            os.replace(tmp, cache)
    except Exception:
        pass
    return specs


def _build_scheduled_job_specs(manifest: dict = None, hww=None, campaign: dict = None) -> list:
    """Single source of truth generating preflighted solver + verifier argv pairs from target_net.py."""
    if hww is None:
        hww = target_net.HWWCollector()
    if campaign is None:
        # The committed campaign belongs to the committed manifest. A caller that supplies
        # its own manifest gets exactly that manifest unless it names a campaign too.
        campaign = load_campaign() if manifest is None else {}
    if manifest is None:
        manifest = target_net.build_manifest(hww, tc_scan=False)

    specs = []
    seen_ids = set()
    base_jobs = manifest["split_finiteness_jobs"] + manifest["j2_jobs"]
    # Priority changes the order of eligible first attempts only. Keep the
    # ordinary chain, proof, hold and host checks in select_jobs_for_launch.
    jobs = base_jobs + expand_campaign(base_jobs, campaign)
    if any(type(j.get("priority", False)) is not bool for j in jobs):
        raise ValueError("priority must be a bool")
    jobs.sort(key=lambda j: not (j.get("priority") and "after" not in j))
    for raw in jobs:
        jid = raw["id"]
        if not isinstance(jid, str) or not re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*", jid):
            raise ValueError(f"Invalid manifest job ID {jid!r}")
        if jid in seen_ids:
            raise RuntimeError(f"Duplicate job id in manifest: {jid}")
        seen_ids.add(jid)

        mode = raw["mode"]
        fold_conj = raw.get("fold_conj", False)
        if type(fold_conj) is not bool or (fold_conj and mode != "bidir-conj"):
            raise ValueError(f"Preflight failed for {jid}: invalid fold_conj setting")
        max_len = int(raw.get("max_len", 84))
        beam = int(raw.get("beam", 60000))
        steps = int(raw.get("steps", 60))
        max_root_len = int(raw.get("max_root_len", 0))
        cfg_trie_p = raw.get("max_trie_p", 5)
        if type(cfg_trie_p) is not int or not 3 <= cfg_trie_p <= 6:
            raise ValueError(f"Preflight failed for {jid}: max_trie_p must be an integer in [3, 6]")
        if max_root_len < 0:
            raise ValueError(f"Preflight failed for {jid}: max_root_len must be nonnegative")
        cfg_light_only = bool(raw.get("light_only", False))
        light_meet = raw.get("light_meet")
        if "light_meet" in raw and not (
                mode == "bidir-conj" and raw.get("light_only") is True and cfg_trie_p == 5
                and isinstance(light_meet, str) and len(light_meet) in (10, 23)
                and re.fullmatch(r"[0-4]+", light_meet)):
            raise ValueError(f"Preflight failed for {jid}: invalid light_meet setting")
        cfg_brick_profile = raw.get("brick_profile", "stock")
        cfg_tail_prune = raw.get("tail_prune", False)
        if type(cfg_brick_profile) is not str or cfg_brick_profile not in ("stock", "compact33"):
            raise ValueError(f"Preflight failed for {jid}: unsupported brick_profile={cfg_brick_profile!r}")
        if type(cfg_tail_prune) is not bool:
            raise ValueError(f"Preflight failed for {jid}: tail_prune must be a bool, got {cfg_tail_prune!r}")
        if cfg_tail_prune and mode != "bidir-eq":
            raise ValueError(f"Preflight failed for {jid}: tail_prune is only valid in bidir-eq mode")
        if cfg_brick_profile == "compact33" and (cfg_light_only or cfg_trie_p != 5):
            raise ValueError(
                f"Preflight failed for {jid}: brick_profile='compact33' requires max_trie_p=5 and light_only=False"
            )

        solver_cmd = [
            "./bin/bbeam",
            "--mode", mode,
            "--name", jid,
            "--beam", str(beam),
            "--steps", str(steps),
            "--maxlen", str(max_len),
            "--telemetry", f"telemetry/{jid}.jsonl",
        ]
        excursion = raw.get("excursion", False)
        if type(excursion) is not bool or (excursion and (mode != "collapse" or steps < 2)):
            raise ValueError(f"Preflight failed for {jid}: invalid excursion setting")
        if excursion:
            # Skip per-child central collection on the long run. The same
            # mandatory preflight and independent claim verifier still apply.
            solver_cmd += ["--excursion", "--zeta", "0"]
        if raw.get("max_trie_p"):
            solver_cmd += ["--max-trie-p", str(cfg_trie_p)]
        if cfg_brick_profile != "stock":
            solver_cmd += ["--brick-profile", cfg_brick_profile]
        if cfg_tail_prune:
            solver_cmd.append("--tail-prune")
        for flag in ("forward_mirror", "pair_guide"):
            enabled = raw.get(flag, False)
            if type(enabled) is not bool or (enabled and mode != "bidir-eq"):
                raise ValueError(f"Preflight failed for {jid}: invalid {flag} setting")
            if enabled:
                solver_cmd.append("--" + flag.replace("_", "-"))
        if cfg_light_only:
            solver_cmd.append("--light-only")
        req_mirror = raw.get("req_mirror_aut", "")
        if "req_mirror_aut" in raw and (mode != "collapse" or not isinstance(req_mirror, str) or not req_mirror):
            raise ValueError(f"Preflight failed for {jid}: req_mirror_aut requires a nonempty name in collapse mode")

        claim = {"mode": mode, "max_root_len": max_root_len}

        # A proof bound (`max_root_len > 0`) is only promised when the solver is restricted to roots within it:
        # `--light-only` disables special heavy families and the dynamic heavy detector, and the static trie depth
        # must not exceed the bound.
        if max_root_len > 0 and not (cfg_light_only and min(cfg_trie_p, 5) <= max_root_len):
            raise ValueError(
                f"Preflight failed for {jid}: max_root_len={max_root_len} requires light_only=True and "
                f"min(max_trie_p, 5) <= max_root_len (got light_only={cfg_light_only}, max_trie_p={cfg_trie_p})"
            )

        if mode == "bidir-eq":
            raw_lhs, raw_rhs = _normalize_f2_pair_raw(raw["lhs"], "lhs", raw["rhs"], "rhs", jid)
            lhs = target_net.free_red(raw_lhs)
            rhs = target_net.free_red(raw_rhs)
            diff_lr = target_net.free_red(lhs + target_net.inv_w(rhs))
            if not hww.is_trivial(diff_lr):
                raise ValueError(f"Preflight failed for {jid}: lhs * rhs^-1 is NOT trivial in R(2,5)!")
            if max(len(lhs), len(rhs)) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: operand length >= max_len ({max_len})!")
            mirrors = () if cfg_light_only else _linear_reflections(lhs, rhs)
            if not _in_static_brick_central33_span(hww, cfg_trie_p, cfg_light_only, diff_lr,
                                                  brick_profile=cfg_brick_profile, mirrors=mirrors):
                raise ValueError(
                    f"Preflight failed for {jid}: Central33 span obstruction for linear move set "
                    f"(max_trie_p={cfg_trie_p}, light_only={cfg_light_only}, brick_profile={cfg_brick_profile})!"
                )
            solver_cmd += ["--lhs", lhs, "--rhs", rhs]
            claim.update({"lhs": lhs, "rhs": rhs})
        elif mode == "collapse":
            if "word" in raw:
                raw_w = raw["word"]
            elif "lhs" in raw:
                raw_w = raw["lhs"]
            else:
                raise ValueError(f"Preflight failed for {jid}: collapse entry requires an explicit 'word' field")
            w = _normalize_f2_single_raw(raw_w, jid, "word")
            cw = target_net.cyc_red(w)
            if not hww.is_trivial(cw):
                raise ValueError(f"Preflight failed for {jid}: target word is NOT trivial in R(2,5)!")
            if len(cw) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: cyclic length {len(cw)} >= max_len ({max_len})!")
            if req_mirror:
                if not any(name == req_mirror for name, _ in detect_all_mirror_auts(cw)):
                    raise ValueError(f"Preflight failed for {jid}: invalid req_mirror_aut {req_mirror!r} for target")
                solver_cmd += ["--mirror-aut", req_mirror]
            if cfg_light_only and not _in_static_brick_central33_span(hww, cfg_trie_p, True, cw):
                raise ValueError(f"Preflight failed for {jid}: Central33 span obstruction under --light-only!")
            solver_cmd += ["--word", w]
            claim.update({"target": w})
        elif mode == "bidir-conj":
            wa, wb = _normalize_f2_pair_raw(raw["word"], "word", raw["word_b"], "word_b", jid)
            cwa = target_net.cyc_red(wa)
            cwb = target_net.cyc_red(wb)
            if light_meet is not None:
                if not (hww.is_trivial(cwa) and hww.is_trivial(cwb)):
                    raise ValueError(f"Preflight failed for {jid}: light_meet requires both words trivial in R")
                solver_cmd += ["--light-meet", light_meet]
            if fold_conj:
                flip_a = str.maketrans("aA", "Aa")
                if any(w[::-1].translate(flip_a) not in w + w for w in (cwa, cwb)):
                    raise ValueError(f"Preflight failed for {jid}: need two theta-fixed cyclic inputs")
                solver_cmd.append("--fold-conj")
            if max(len(cwa), len(cwb)) >= max_len:
                raise ValueError(f"Preflight failed for {jid}: endpoint cyclic length >= max_len ({max_len})!")
            if cfg_light_only and hww.is_trivial(cwa) and hww.is_trivial(cwb):
                diff_ab = target_net.free_red(cwa + target_net.inv_w(cwb))
                if not _in_static_brick_central33_span(hww, cfg_trie_p, True, diff_ab):
                    raise ValueError(f"Preflight failed for {jid}: Central33 span obstruction under --light-only!")
            solver_cmd += ["--word", wa, "--word-b", wb]
            claim.update({"target": wa, "target_b": wb})
        else:
            raise ValueError(f"Unsupported mode {mode!r} in job {jid}")

        ver_args = verifier_argv_from_claim(claim)
        search_sig = {
            "engine_version": ENGINE_SEARCH_VERSION,
            "claim": claim,
            "beam": beam,
            "steps": steps,
            "max_len": max_len,
            "max_trie_p": cfg_trie_p,
            "brick_profile": cfg_brick_profile,
            "tail_prune": cfg_tail_prune,
            "light_only": bool(raw.get("light_only", False)),
            "req_mirror_aut": req_mirror,
        }

        if excursion:
            search_sig.update(excursion=True, zeta=0)
        if fold_conj:
            search_sig.update(fold_conj=True)
        for flag in ("forward_mirror", "pair_guide"):
            if raw.get(flag):
                search_sig[flag] = True
        if light_meet is not None:
            search_sig.update(light_meet=light_meet)

        specs.append({
            "id": jid,
            "mode": mode,
            "solver_argv_base": solver_cmd,
            "verifier_argv": ver_args,
            "claim": claim,
            "search_sig": search_sig,
        })
        if raw.get("engine", "bbeam") == "bbeam":
            specs[-1]["journal"] = True  # resume a killed attempt from its last finished layer
            # The estimate is for words of some tens of letters. A job on a long word states
            # its own need (`mem_gb`); a rung scales it with beam and steps.
            cores_own = raw.get("cores")
            if cores_own is not None:
                if type(cores_own) is not int or cores_own < MIN_SLOT_CORES:
                    raise ValueError(f"Preflight failed for {jid}: cores must be an integer >= {MIN_SLOT_CORES}")
                specs[-1]["cores"] = cores_own
            mem_own = raw.get("mem_gb")
            if mem_own is not None and (type(mem_own) is not int or mem_own < MIN_SLOT_MEM_GB):
                raise ValueError(f"Preflight failed for {jid}: mem_gb must be an integer >= {MIN_SLOT_MEM_GB}")
            specs[-1]["mem_gb_need"] = mem_own or estimate_mem_gb(beam, steps, mode)
        if raw.get("no_launch"):
            specs[-1]["no_launch"] = str(raw["no_launch"])
        after = raw.get("after")
        if after is not None:
            if after not in seen_ids or after == jid:
                raise ValueError(f"Preflight failed for {jid}: 'after' must name an earlier job, got {after!r}")
            specs[-1]["after"] = after
    return specs


def _has_job_writer(h: dict, jid: str) -> bool:
    """A pinned solver can outlive the Python process recorded in the job metadata."""
    meta = (h.get("job_metas") or {}).get(jid)
    if isinstance(meta, dict) and meta.get("writer_uncertain"):
        return True
    return any(p.get("ours") and f" {jid} " in f" {p.get('cmd', '')} " for p in h.get("processes", []))


def evaluate_host_job_status(sp: dict, h: dict) -> dict:
    """Bind a single `(host, job)` record strictly to its own `run_id`, `claim`, and `search_sig`."""
    jid = sp["id"]
    exp_claim = sp.get("claim")
    exp_sig = sp.get("search_sig")
    hname = h.get("host", "")
    metas = h.get("job_metas") or {}
    m = metas.get(jid)

    host_live = _has_job_writer(h, jid) or bool(isinstance(m, dict) and m.get("live"))

    host_cert = None
    for vc in h.get("verified_certs", []):
        if vc.get("job") != jid:
            continue
        if exp_claim is not None and vc.get("claim") != exp_claim:
            continue
        # A proof re-verified by the probe against its own persisted `verified_meta.json` stays VERIFIED even if a
        # later retry attempt (spawn failure, failed solver, revoked launch) replaced the active `jobs/<jid>.meta.json`.
        if vc.get("proof_meta_bound") and vc.get("run_id"):
            host_cert = {"host": hname, **vc}
            break
        if isinstance(m, dict) and m.get("state") == "VERIFIED" and m.get("run_id") == vc.get("run_id"):
            if exp_claim is None or m.get("claim") == exp_claim:
                host_cert = {"host": hname, **vc}
                break

    host_no_hit = False
    host_failed = False
    if isinstance(m, dict) and not host_live:
        st = m.get("state", "")
        claim_ok = (exp_claim is None) or (m.get("claim") == exp_claim)
        if st == "FINISHED_NO_HIT":
            sig_ok = (m.get("search_sig") == exp_sig) if (exp_sig is not None) else claim_ok
            exp_ev = (exp_sig or {}).get("engine_version") if isinstance(exp_sig, dict) else None
            rec_bv = m.get("solver_binary_version")
            ver_ok = (rec_bv is None) or (exp_ev is None) or (rec_bv == exp_ev)
            # If this host came from a real disk probe (`staged` present) with invalid/untested binaries,
            # only trust FINISHED_NO_HIT when the run explicitly recorded `build_manifest_verified=True`!
            manifest_ok = True
            if "staged" in h and not h.get("bins_ready"):
                manifest_ok = bool(m.get("build_manifest_verified")) and (rec_bv == exp_ev if exp_ev else True)
            if claim_ok and sig_ok and ver_ok and manifest_ok:
                host_no_hit = True
        elif st in (
            "REJECTED_CERT", "FAILED_SOLVER", "LAUNCH_TIMEOUT_REVOKED", "LAUNCH_SPAWN_FAILED", "LAUNCH_EXPIRED_REVOKED"
        ) or (st in ("RUNNING", "STARTING") and m.get("live") is False):
            # Includes confirmed-dead RUNNING/STARTING attempts (probe reported live=False) so they rotate behind
            # never-attempted jobs instead of winning the only slot again.
            m_sig = m.get("search_sig")
            sig_compat = (exp_sig is None) or (m_sig is None) or (m_sig == exp_sig)
            if claim_ok and sig_compat:
                host_failed = True

    return {
        "host": hname,
        "run_id": m.get("run_id") if isinstance(m, dict) else None,
        "live": host_live,
        "verified": host_cert is not None,
        "verified_cert": host_cert,
        "finished_no_hit": host_no_hit and host_cert is None,
        "failed_or_rejected": host_failed and (not host_live) and (host_cert is None) and (not host_no_hit),
    }


def evaluate_job_fleet_status(sp: dict, fleet_state: dict) -> dict:
    """Evaluate a manifest job spec across all hosts using per-host `(host, run_id, claim, search_sig)` bindings
    with order-independent precedence: VERIFIED > LIVE > FINISHED_NO_HIT (current sig) > FAILED_OR_REJECTED > QUEUED.
    """
    is_live = False
    matched_cert = None
    finished_no_hit = False
    failed_or_rejected = False

    for h in fleet_state.get("hosts", []):
        hj = evaluate_host_job_status(sp, h)
        if hj["live"]:
            is_live = True
        if hj["verified"] and (
            matched_cert is None or (hj["host"], str(hj["run_id"])) < (matched_cert["host"], str(matched_cert.get("run_id")))
        ):
            matched_cert = hj["verified_cert"]
        if hj["finished_no_hit"]:
            finished_no_hit = True
        if hj["failed_or_rejected"]:
            failed_or_rejected = True

    return {
        "live": is_live,
        "verified": matched_cert is not None,
        "verified_cert": matched_cert,
        "finished_no_hit": finished_no_hit and matched_cert is None,
        "failed_or_rejected": failed_or_rejected and (not is_live) and (matched_cert is None) and (not finished_no_hit),
    }


def check_locked_launch_eligibility(
    hinfo: dict, spec: dict, req_slot: dict, max_share: float = 0.5, rerun_finished: bool = False
) -> tuple:
    """Host-lock eligibility gate verifying:
      1. `spec['id']` is NOT already running on this host (even with `--rerun-finished`, preventing duplicate writers),
         and has not just completed for the current signature (unless `rerun_finished` is True).
      2. Unsplit remaining cumulative host/CI capacity covers `(req_c, req_m)` (no double-split rounding loss).
      3. Every requested core in `req_slot['core_range']` lies inside the freshly recomputed eligible `candidate_cores`
         (so if CI came online or another process pinned those cores before the lock, launch fails closed).
    """
    ev = evaluate_job_fleet_status(spec, {"hosts": [hinfo]})
    if ev["live"]:
        return False, f"job {spec.get('id')} is already running live on this host"
    if not rerun_finished and hinfo.get("proof_scan_complete") is False:
        return False, "proof scan incomplete"
    if (not rerun_finished) and (ev["verified"] or ev["finished_no_hit"]):
        return False, f"job {spec.get('id')} already completed for current signature"

    ok, reason, cap = compute_host_unsplit_capacity(hinfo, max_share=max_share, require_bins=True)
    if not ok:
        return False, reason

    nproc = cap["nproc"]
    req_c = int(req_slot.get("cores", 0))
    req_m = int(req_slot.get("mem_gb", 0))
    req_set = parse_core_list(str(req_slot.get("core_range", "")), nproc)
    elig_set = set(cap["candidate_cores"])

    if req_c < MIN_SLOT_CORES or req_m < MIN_SLOT_MEM_GB or len(req_set) != req_c:
        return False, f"invalid requested slot ({req_c}c, {req_m}G, range={req_slot.get('core_range')!r})"
    if req_c > cap["budget_cores"] or req_m > cap["mem_cap_gb"]:
        return (
            False,
            f"unsplit remaining capacity ({cap['budget_cores']}c/{cap['mem_cap_gb']}G) < requested ({req_c}c/{req_m}G)",
        )
    if not (req_set <= elig_set):
        return (
            False,
            f"requested cores {req_slot.get('core_range')!r} outside permitted unpinned range (eligible={sorted(elig_set)})",
        )
    return True, "ok"


def _missing_proof_scan(h: dict) -> bool:
    return h.get("reachable") is False or h.get("proof_scan_complete") is False


def select_jobs_for_launch(specs: list, fleet_state: dict, max_count: int, rerun_finished: bool = False,
                           held=(), only=None, pending=()) -> list:
    """Pick up to max_count queued jobs, refusing duplicate live jobs, giving unattempted jobs a turn before
    retrying REJECTED_CERT / FAILED_SOLVER runs (so repeated failures on early entries never starve later J_2 jobs),
    and ignoring obsolete runs whose claim/config changed.
    """
    if max_count <= 0:
        return []
    # Absence of a proof in an incomplete scan does not authorize an automatic rerun elsewhere.
    if not rerun_finished and any(_missing_proof_scan(h) for h in fleet_state.get("hosts", [])):
        return []
    unattempted = []
    retryable_failed = []
    evs = {sp["id"]: evaluate_job_fleet_status(sp, fleet_state) for sp in specs}
    # A claim with a verified proof needs no further rung, whichever job found it.
    proved = [sp.get("claim") for sp in specs if evs[sp["id"]]["verified"] and sp.get("claim") is not None]
    chosen = set()
    by_id = {sp["id"]: sp for sp in specs}
    root_of, chains = {}, {}
    for sp in specs:
        at, seen = sp, set()
        while "after" in at and at["after"] in by_id and at["id"] not in seen:
            seen.add(at["id"])
            at = by_id[at["after"]]
        root_of[sp["id"]] = at["id"]
        chains.setdefault(at["id"], []).append(sp["id"])
    # Live or unresolved runs of ids that are no longer in the campaign (a rung removed while
    # it ran) still exclude the other searches of their chain until they end.
    former_busy = {x for x in pending if x not in by_id}
    for h_st in fleet_state.get("hosts", []):
        for j_id, j_m in (h_st.get("job_metas") or {}).items():
            if (j_id not in by_id and isinstance(j_m, dict)
                    and (j_m.get("live") or j_m.get("writer_uncertain") or j_m.get("state") == "STARTING")):
                former_busy.add(j_id)
    for sp in specs:
        ev = evs[sp["id"]]
        if only is not None and sp["id"] not in only:
            continue
        if sp["id"] in held and (only is None or sp["id"] not in only):
            continue
        if sp["id"] in pending:
            continue  # a dispatch of this job is not resolved yet
        if any(c != sp["id"] and (evs[c]["live"] or c in pending or c in chosen) for c in chains[root_of[sp["id"]]]):
            continue  # one search of a chain at a time: base and rungs never run side by side
        if any(x != sp["id"] and x.startswith(root_of[sp["id"]] + "__") for x in former_busy):
            continue  # a rung that the campaign no longer lists is still live or unresolved
        if sp.get("no_launch") and sp["id"] not in (only or ()):
            continue  # tracked, never started by the queue; naming it with --jobs is a deliberate act
        if "after" in sp:
            # A rung waits for the search before it to end with no hit (never skipped by
            # --rerun-finished), and never runs beside it: not while a retry of that search is
            # live on any host, has an unresolved dispatch, or is launched in this same batch.
            before = evs.get(sp["after"])
            if before is None or not before["finished_no_hit"] or sp.get("claim") in proved:
                continue
        if ev["live"]:
            continue
        if not rerun_finished and (ev["verified"] or ev["finished_no_hit"]):
            continue
        chosen.add(sp["id"])
        if ev["failed_or_rejected"] and not rerun_finished:
            retryable_failed.append(sp)
        else:
            unattempted.append(sp)
    return (unattempted + retryable_failed)[: int(max_count)]


def read_linux_start_ticks(pid: int) -> int:
    stat_p = f"/proc/{pid}/stat"
    if not os.path.exists(stat_p):
        return 0
    try:
        raw = pathlib.Path(stat_p).read_text(encoding="utf-8")
        rparen = raw.rfind(")")
        fields = raw[rparen + 2 :].split()
        # Field 22 in 1-based /proc/pid/stat is index 19 after "(comm) "
        return int(fields[19])
    except Exception:
        return 0


def journal_args(base_dir: pathlib.Path, jid: str, search_sig, threads: int, binary_sha256: str) -> tuple:
    """Where a beam search keeps its layer journal, and whether this attempt resumes it.

    The directory name binds the search settings, the thread count and the executable, which
    is what the engine asks of a resume (`engine/checkpoint.hpp`): another build or another
    slot size starts a fresh journal. A directory without its `CURRENT` marker is an attempt
    that died before the first commit; it holds nothing and is removed.
    Returns (directory, argv to append, resumed).
    """
    key = hashlib.sha256(
        json.dumps([search_sig, int(threads), binary_sha256], sort_keys=True).encode()).hexdigest()[:16]
    jdir = pathlib.Path(base_dir) / "journals" / f"{jid}.{key}"
    jdir.parent.mkdir(mode=0o700, exist_ok=True)
    if (jdir / "CURRENT").is_file():
        return jdir, ["--resume", str(jdir)], True
    if jdir.exists():
        shutil.rmtree(jdir)
    return jdir, ["--checkpoint", str(jdir)], False


def query_binary_version(bin_path: pathlib.Path, cwd: pathlib.Path = None) -> str:
    """Query `<binary> --version` and return stripped version token, or '' on any failure."""
    if not bin_path.is_file():
        return ""
    try:
        r = subprocess.run(
            [str(bin_path), "--version"],
            cwd=str(cwd or bin_path.parent),
            capture_output=True,
            text=True,
            timeout=5,
        )
        return r.stdout.strip() if r.returncode == 0 else ""
    except Exception:
        return ""


def write_build_manifest(base_dir: pathlib.Path) -> dict:
    """Verify compiled `bin/bbeam` and `bin/c5bfs` version banners and write `bin/build_manifest.json` atomically."""
    base_dir = pathlib.Path(base_dir).resolve()
    bbeam_p = base_dir / "bin" / "bbeam"
    c5bfs_p = base_dir / "bin" / "c5bfs"
    bv = query_binary_version(bbeam_p, cwd=base_dir)
    cv = query_binary_version(c5bfs_p, cwd=base_dir)
    if bv != ENGINE_SEARCH_VERSION:
        raise RuntimeError(f"bbeam version mismatch: expected {ENGINE_SEARCH_VERSION!r}, got {bv!r}")
    if cv != C5BFS_ENGINE_VERSION:
        raise RuntimeError(f"c5bfs version mismatch: expected {C5BFS_ENGINE_VERSION!r}, got {cv!r}")
    payload = {
        "schema": BUILD_MANIFEST_SCHEMA,
        "bbeam_version": bv,
        "c5bfs_version": cv,
        "bbeam_sha256": hashlib.sha256(bbeam_p.read_bytes()).hexdigest(),
        "c5bfs_sha256": hashlib.sha256(c5bfs_p.read_bytes()).hexdigest(),
        "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    bm_path = base_dir / "bin" / "build_manifest.json"
    tmp_bm = base_dir / "bin" / f".build_manifest.{os.getpid()}.tmp"
    tmp_bm.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    os.replace(tmp_bm, bm_path)
    return payload


def verify_staged_build_manifest(base_dir: pathlib.Path) -> bool:
    """Return True iff `bin/build_manifest.json` exists and matches both current engine versions and binary SHA-256s."""
    try:
        base_dir = pathlib.Path(base_dir).resolve()
        bbeam_p = base_dir / "bin" / "bbeam"
        c5bfs_p = base_dir / "bin" / "c5bfs"
        bm_p = base_dir / "bin" / "build_manifest.json"
        if not (bbeam_p.is_file() and c5bfs_p.is_file() and bm_p.is_file()):
            return False
        bm = json.loads(bm_p.read_text(encoding="utf-8"))
        if not isinstance(bm, dict) or bm.get("schema") != BUILD_MANIFEST_SCHEMA:
            return False
        if bm.get("bbeam_version") != ENGINE_SEARCH_VERSION or bm.get("c5bfs_version") != C5BFS_ENGINE_VERSION:
            return False
        if hashlib.sha256(bbeam_p.read_bytes()).hexdigest() != bm.get("bbeam_sha256"):
            return False
        if hashlib.sha256(c5bfs_p.read_bytes()).hexdigest() != bm.get("c5bfs_sha256"):
            return False
        return True
    except Exception:
        return False


def _activate_staged_release_locked(base_dir: pathlib.Path, stage_dir: pathlib.Path) -> None:
    """Internal helper publishing a verified `stage_dir` into `base_dir` while caller already holds `jobs/.host_launch.lock`."""
    active_bm = base_dir / "bin" / "build_manifest.json"
    if active_bm.exists():
        active_bm.unlink()

    if (stage_dir / "README.md").is_file():
        tmp_rm = base_dir / ".README.md.tmp"
        shutil.copy2(stage_dir / "README.md", tmp_rm)
        os.replace(tmp_rm, base_dir / "README.md")

    for sub in ("engine", "verifier", "finiteness", "fleet", "dashboard"):
        src_sub = stage_dir / sub
        dst_sub = base_dir / sub
        if src_sub.is_dir():
            for root_s, dirs_s, files_s in os.walk(src_sub):
                rel_r = pathlib.Path(root_s).relative_to(src_sub)
                (dst_sub / rel_r).mkdir(parents=True, exist_ok=True)
                for d_n in list(dirs_s):
                    if d_n == "__pycache__":
                        dirs_s.remove(d_n)
                for fn in files_s:
                    if fn.endswith(".pyc"):
                        continue
                    sp_f = pathlib.Path(root_s) / fn
                    dp_f = dst_sub / rel_r / fn
                    tmp_f = dst_sub / rel_r / f".{fn}.stg.tmp"
                    shutil.copy2(sp_f, tmp_f)
                    os.replace(tmp_f, dp_f)

    stg_tm = stage_dir / "jobs" / "targets_manifest.json"
    if stg_tm.is_file():
        tmp_tm = base_dir / "jobs" / ".targets_manifest.json.tmp"
        shutil.copy2(stg_tm, tmp_tm)
        os.replace(tmp_tm, base_dir / "jobs" / "targets_manifest.json")

    for t_fn in ("sos_pincer.jsonl", "hww_dag.jsonl"):
        stg_tf = stage_dir / "telemetry" / t_fn
        if stg_tf.is_file():
            tmp_tf = base_dir / "telemetry" / f".{t_fn}.tmp"
            shutil.copy2(stg_tf, tmp_tf)
            os.replace(tmp_tf, base_dir / "telemetry" / t_fn)

    for b_fn in ("bbeam", "c5bfs"):
        tmp_bf = base_dir / "bin" / f".{b_fn}.act.tmp"
        shutil.copy2(stage_dir / "bin" / b_fn, tmp_bf)
        os.chmod(tmp_bf, 0o755)
        os.replace(tmp_bf, base_dir / "bin" / b_fn)

    tmp_bm = base_dir / "bin" / ".build_manifest.json.act.tmp"
    shutil.copy2(stage_dir / "bin" / "build_manifest.json", tmp_bm)
    os.replace(tmp_bm, active_bm)


def activate_staged_release_under_lock(base_dir: pathlib.Path, stage_dir: pathlib.Path) -> None:
    """Publish a fully compiled and self-tested staging release under `jobs/.host_launch.lock`.
    Invalidates active `bin/build_manifest.json` before replacing files and publishes the verified manifest last,
    so interrupted staging never leaves `bins_ready=True` with mixed or stale binaries.
    """
    base_dir = pathlib.Path(base_dir).resolve()
    stage_dir = pathlib.Path(stage_dir).resolve()
    if not verify_staged_build_manifest(stage_dir):
        raise RuntimeError(f"Refusing to activate unverified staging release at {stage_dir}")

    for sub in ("engine", "verifier", "finiteness", "fleet", "dashboard", "bin", "telemetry", "certs", "jobs"):
        (base_dir / sub).mkdir(parents=True, exist_ok=True)

    lock_p = base_dir / "jobs" / ".host_launch.lock"
    with open(lock_p, "w", encoding="utf-8") as lf:
        fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
        _activate_staged_release_locked(base_dir, stage_dir)

    shutil.rmtree(stage_dir, ignore_errors=True)


def run_locked_stage_session(
    base_dir: pathlib.Path,
    stage_dir: pathlib.Path,
    unit_name: str,
    inner_stage_sh: str,
    max_share: float = 0.5,
    probe_fn=None,
    runner_fn=None,
) -> int:
    """Hold `jobs/.host_launch.lock` continuously AND record `jobs/.stage_active.meta.json` across staging guard,
    compilation, self-tests, build-manifest creation, and atomic release activation, cleaning up on every exit.
    Serializes concurrent stage/launch operations and debits stage cores/RAM against cumulative §5a/CI ceilings.
    """
    base_dir = pathlib.Path(base_dir).resolve()
    stage_dir = pathlib.Path(stage_dir).resolve()
    for sub in ("engine", "verifier", "finiteness", "fleet", "dashboard", "bin", "telemetry", "certs", "jobs"):
        (base_dir / sub).mkdir(parents=True, exist_ok=True)

    lock_p = base_dir / "jobs" / ".host_launch.lock"
    stage_meta_p = base_dir / "jobs" / ".stage_active.meta.json"
    stage_finished = False
    with open(lock_p, "w", encoding="utf-8") as lf:
        fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
        try:
            hinfo = probe_fn("local") if probe_fn else probe_host("local", resources_only=True)
            ok, reason, caps = check_stage_host_guard(hinfo, max_share=max_share)
            if not ok:
                sys.stderr.write(f"stage host-lock guard refused: {reason}\n")
                return 3

            now_ts = time.time()
            stg_res = {
                "job": "__stage__",
                "run_id": unit_name,
                "unit": unit_name,
                "core_range": str(caps["core_range"]),
                "mem_gb": int(caps["mem_gb"]),
                "state": "STARTING",
                "created_ts": now_ts,
                "updated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now_ts)),
            }
            tmp_sm = base_dir / "jobs" / f".tmp.stage.{os.getpid()}.json"
            tmp_sm.write_text(json.dumps(stg_res, indent=2), encoding="utf-8")
            os.replace(tmp_sm, stage_meta_p)

            if runner_fn is not None:
                rc = int(runner_fn(caps))
            else:
                cmd = [
                    "systemd-run", "--user", "--scope", "--quiet", f"--unit={unit_name}",
                    "-p", f"MemoryMax={int(caps['mem_gb'])}G", "--",
                    "taskset", "-c", str(caps["core_range"]),
                    "bash", "-c", inner_stage_sh,
                ]
                rc = subprocess.run(cmd, cwd=str(stage_dir)).returncode
            # Keep the reservation on interruption. A surviving scope may still own its CPUs and RAM.
            stage_finished = rc == 0 or not _scope_may_be_active(unit_name)
            if rc != 0:
                return rc

            write_build_manifest(stage_dir)
            if not verify_staged_build_manifest(stage_dir):
                raise RuntimeError(f"Staging release verification failed in {stage_dir}")
            _activate_staged_release_locked(base_dir, stage_dir)
            return 0
        finally:
            if stage_finished and stage_meta_p.exists():
                try:
                    stage_meta_p.unlink()
                except OSError:
                    pass
            shutil.rmtree(stage_dir, ignore_errors=True)


def _pin_immutable_file(src_p: pathlib.Path, dst_p: pathlib.Path) -> None:
    """Pin an immutable per-run copy of `src_p` at `dst_p` via hardlink (or copy fallback across filesystems)."""
    if dst_p.exists():
        dst_p.unlink()
    try:
        os.link(src_p, dst_p)
    except OSError:
        shutil.copy2(src_p, dst_p)


def run_verified_job_lifecycle(
    base_dir: pathlib.Path,
    spec: dict,
    run_id: str,
    threads: int,
    unit_name: str = "",
    core_range: str = "",
    mem_gb: int = 0,
    require_reservation: bool = False,
    pre_exec_hook=None,
) -> int:
    """Execute solver -> independent verifier atomically, deriving verifier_argv strictly from spec['claim'].
    When `require_reservation=True` (used by detached fleet workers), atomically claims an unexpired `STARTING`
    reservation for `run_id` under `jobs/.host_launch.lock` before clearing old artifacts or running the solver,
    and pins immutable per-run copies of both the verified solver binary and `verify_cert.py` under the same lock
    so a concurrent release switch never misattributes a search version or verifier digest.
    """
    base_dir = base_dir.resolve()
    jobs_dir = base_dir / "jobs"
    certs_dir = base_dir / "certs"
    tel_dir = base_dir / "telemetry"
    for d in (jobs_dir, certs_dir, tel_dir):
        d.mkdir(parents=True, exist_ok=True)

    jid = spec["id"]
    meta_path = jobs_dir / f"{jid}.meta.json"
    lock_path = jobs_dir / ".host_launch.lock"
    acc_json_path = certs_dir / f"{jid}.accepted.json"
    acc_legacy_txt = certs_dir / f"{jid}.accepted.txt"
    tel_path = tel_dir / f"{jid}.jsonl"
    err_path = jobs_dir / f"{jid}.err"
    pin_dir = jobs_dir / f".pin.{jid}.{run_id}.{os.getpid()}"

    pid = os.getpid()
    pgid = os.getpgid(0)
    start_ticks = read_linux_start_ticks(pid)

    def _build_meta_payload(state_str: str, extra: dict = None) -> dict:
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
        return payload

    def _write_meta_unlocked(state_str: str, extra: dict = None):
        payload = _build_meta_payload(state_str, extra)
        tmp_m = jobs_dir / f".tmp.{jid}.{run_id}.meta.json"
        tmp_m.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        os.replace(tmp_m, meta_path)

    def write_meta_if_owned(
        state_str: str,
        extra: dict = None,
        cert_record: dict = None,
    ) -> bool:
        """Under the host lock, publish metadata for this run only if it still owns `jobs/<jid>.meta.json`.

        When `cert_record` is given, first publish the immutable per-run proof record
        `certs/<jid>.<run_id>.proof.json` (proof bytes digest + its own VERIFIED metadata) atomically, then the
        active metadata, then the convenience pointer `certs/<jid>.accepted.json`. No previous proof file is ever
        deleted here, so an interrupted publication, a different claim under the same job id, or a stale pointer
        can never remove or hide an earlier verified proof.
        """
        with open(lock_path, "w", encoding="utf-8") as lf:
            fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
            try:
                cur_m = json.loads(meta_path.read_text(encoding="utf-8"))
            except Exception:
                cur_m = {}
            # Refuse to overwrite if `stop` transitioned this run out of RUNNING (e.g. STOPPED) or another run claimed jid!
            if cur_m.get("run_id") != run_id or cur_m.get("state") != "RUNNING":
                return False
            payload = _build_meta_payload(state_str, extra)
            if cert_record is not None:
                proof_rec = dict(cert_record, meta=payload)
                tmp_pr = certs_dir / f".tmp.{jid}.{run_id}.proof.json"
                tmp_pr.write_text(json.dumps(proof_rec, indent=2), encoding="utf-8")
                _publish_once(tmp_pr, certs_dir / f"{jid}.{run_id}.proof.json")
            tmp_m = jobs_dir / f".tmp.{jid}.{run_id}.meta.json"
            tmp_m.write_text(json.dumps(payload, indent=2), encoding="utf-8")
            os.replace(tmp_m, meta_path)
            if cert_record is not None:
                tmp_acc = certs_dir / f".tmp.{jid}.{run_id}.accepted.json"
                tmp_acc.write_text(json.dumps(cert_record, indent=2), encoding="utf-8")
                os.replace(tmp_acc, acc_json_path)
            return True

    shutil.rmtree(pin_dir, ignore_errors=True)
    try:
        # Phase 1: Under `.host_launch.lock`, claim unexpired `STARTING` reservation & pin immutable solver + verifier!
        with open(lock_path, "w", encoding="utf-8") as lf:
            fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
            # Migrate any legacy (cert-v2 / verified_meta) proof of this job into an immutable proof record BEFORE
            # any active metadata can be replaced by this attempt.
            migrate_legacy_proof_records(base_dir, jid)
            if _has_run_artifact(base_dir, jid, run_id):
                return 3
            if require_reservation:
                try:
                    cur_m = json.loads(meta_path.read_text(encoding="utf-8"))
                except Exception:
                    cur_m = {}
                if cur_m.get("run_id") != run_id or not is_starting_reservation_active(cur_m):
                    if cur_m.get("run_id") == run_id and cur_m.get("state") == "STARTING":
                        exp_m = dict(
                            cur_m,
                            state="LAUNCH_EXPIRED_REVOKED",
                            updated_at=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                        )
                        tmp_em = jobs_dir / f".tmp.{jid}.{run_id}.expired.json"
                        tmp_em.write_text(json.dumps(exp_m, indent=2), encoding="utf-8")
                        os.replace(tmp_em, meta_path)
                    return 3

            # Purge legacy unversioned accepted.txt and stale telemetry ONLY after claiming an unexpired reservation.
            # Verified proofs live in immutable `certs/<jid>.<run_id>.proof.json` records and are never purged here.
            for stale in (acc_legacy_txt, tel_path):
                if stale.exists():
                    stale.unlink()

            try:
                claim = spec["claim"]
                derived_ver_argv = verifier_argv_from_claim(claim)
            except Exception as exc:
                _write_meta_unlocked("FAILED_SOLVER", {"error": f"invalid claim in spec: {exc}"})
                return 2

            if "verifier_argv" in spec and list(spec["verifier_argv"]) != derived_ver_argv:
                _write_meta_unlocked(
                    "FAILED_SOLVER",
                    {"error": f"claim/verifier_argv mismatch: derived {derived_ver_argv!r} != spec {spec['verifier_argv']!r}"},
                )
                return 2

            ver_src = base_dir / "verifier" / "verify_cert.py"
            if not ver_src.is_file():
                _write_meta_unlocked("FAILED_SOLVER", {"error": f"missing verifier at {ver_src}"})
                return 2
            pin_dir.mkdir(parents=True, exist_ok=True)
            pinned_ver = pin_dir / "verify_cert.py"
            _pin_immutable_file(ver_src, pinned_ver)
            pinned_ver_sha256 = hashlib.sha256(pinned_ver.read_bytes()).hexdigest()

            solver_base = list(spec["solver_argv_base"])
            prog_raw = solver_base[0] if solver_base else ""
            prog_p = (pathlib.Path(prog_raw) if os.path.isabs(prog_raw) else (base_dir / prog_raw)).resolve()
            req_eng_ver = (spec.get("search_sig") or {}).get("engine_version")
            py_names = {"python", "python3", pathlib.Path(sys.executable).name}
            verified_bin_meta = {}
            journal_dir = None
            exec_solver_argv = list(solver_base) + ["--threads", str(max(1, int(threads)))]

            if prog_p.name in ("bbeam", "c5bfs") or (req_eng_ver and prog_p.name not in py_names):
                exp_ver = req_eng_ver or (ENGINE_SEARCH_VERSION if prog_p.name == "bbeam" else C5BFS_ENGINE_VERSION)
                in_base_bin = (prog_p.parent == (base_dir / "bin").resolve())
                if in_base_bin and not verify_staged_build_manifest(base_dir):
                    _write_meta_unlocked(
                        "FAILED_SOLVER",
                        {"error": f"unverified or interrupted staging release in {base_dir / 'bin'} (missing/mismatched build_manifest.json)"},
                    )
                    return 2
                if not prog_p.is_file():
                    _write_meta_unlocked("FAILED_SOLVER", {"error": f"missing solver executable {prog_p}"})
                    return 2
                pinned_prog = pin_dir / prog_p.name
                _pin_immutable_file(prog_p, pinned_prog)
                os.chmod(pinned_prog, 0o755)
                act_ver = query_binary_version(pinned_prog, cwd=base_dir)
                if act_ver != exp_ver:
                    _write_meta_unlocked(
                        "FAILED_SOLVER",
                        {"error": f"stale or mismatched solver binary {prog_p.name}: expected {exp_ver!r}, got {act_ver!r}"},
                    )
                    return 2
                exec_solver_argv[0] = str(pinned_prog)
                verified_bin_meta = {
                    "solver_binary_version": act_ver,
                    "solver_binary_sha256": hashlib.sha256(pinned_prog.read_bytes()).hexdigest(),
                    "build_manifest_verified": bool(in_base_bin),
                }
                if prog_p.name == "bbeam" and spec.get("journal"):
                    journal_dir, j_argv, j_resumed = journal_args(
                        base_dir, jid, spec.get("search_sig"), max(1, int(threads)),
                        verified_bin_meta["solver_binary_sha256"])
                    exec_solver_argv += j_argv
                    verified_bin_meta.update(journal=journal_dir.name, resumed=j_resumed)

            _write_meta_unlocked("RUNNING", verified_bin_meta)

        if pre_exec_hook is not None:
            pre_exec_hook()

        tmp_raw = certs_dir / f".tmp.{jid}.{run_id}.raw"
        try:
            with open(tmp_raw, "w", encoding="utf-8") as out_f, open(err_path, "w", encoding="utf-8") as err_f:
                s_proc = subprocess.run(exec_solver_argv, cwd=str(base_dir), stdout=out_f, stderr=err_f)
        except Exception as exc:
            if tmp_raw.exists():
                tmp_raw.unlink()
            write_meta_if_owned("FAILED_SOLVER", {"error": str(exc)})
            return 2

        # A journal outlives an attempt that was killed (negative status): that attempt is
        # resumed. A search that finished with no hit and an engine error (a damaged journal
        # among them) retire it, so that the next attempt cannot fail on it again. After a hit
        # it stays until the proof record is published (or the certificate is rejected): an
        # interruption between the hit and the record must not cost the search.
        def retire_journal():
            if journal_dir is not None:
                shutil.rmtree(journal_dir, ignore_errors=True)

        if s_proc.returncode > 0:
            retire_journal()

        if s_proc.returncode != 0:
            if tmp_raw.exists():
                tmp_raw.unlink()
            write_meta_if_owned(
                "FINISHED_NO_HIT" if s_proc.returncode == 1 else "FAILED_SOLVER",
                {"solver_rc": s_proc.returncode, **verified_bin_meta},
            )
            return s_proc.returncode

        # Solver exited 0: run the PINNED verify_cert.py under python3 -O using ONLY claim-derived flags!
        ver_cmd = [sys.executable, "-O", str(pinned_ver)] + derived_ver_argv + [str(tmp_raw)]
        v_proc = subprocess.run(ver_cmd, cwd=str(base_dir), capture_output=True, text=True)
        acc_line = (v_proc.stdout or "").strip()

        v_accepted = v_proc.returncode == 0 and acc_line.startswith("ACCEPTED [")
        # A rejection is the verifier's own diagnostic (`reject` in verify_cert.py) with exit 1.
        # An uncaught exception also exits 1, with a traceback: that is a crash, not a verdict.
        v_err_lines = [ln for ln in (v_proc.stderr or "").splitlines() if ln.strip()]
        v_rejected = (v_proc.returncode == 1 and len(v_err_lines) == 1
                      and v_err_lines[0].startswith("REJECTED: "))
        if not v_accepted and not v_rejected:
            # The verifier was interrupted or crashed: this is no verdict on the certificate.
            # The journal stays, so the next attempt resumes and finds the hit again.
            if tmp_raw.exists():
                tmp_raw.unlink()
            write_meta_if_owned("FAILED_SOLVER", {
                "error": f"verifier gave no verdict (exit {v_proc.returncode})",
                "verifier_stderr": (v_proc.stderr or "").strip()[:400],
                **verified_bin_meta,  # keeps `journal`: the retry must find this host again
            })
            return 2
        if v_rejected:
            if tmp_raw.exists():
                tmp_raw.unlink()
            write_meta_if_owned("REJECTED_CERT", {
                "verifier_rc": v_proc.returncode,
                "verifier_stderr": (v_proc.stderr or "").strip()[:400],
            })
            retire_journal()  # a resume would only find the same rejected hit again
            return 1

        final_raw = certs_dir / f"{jid}.{run_id}.cert"
        try:
            _publish_once(tmp_raw, final_raw)
        except FileExistsError:
            write_meta_if_owned("FAILED_SOLVER", {"error": "run ID already has a certificate"})
            return 3
        cert_sha256 = hashlib.sha256(final_raw.read_bytes()).hexdigest()

        cert_record = {
            "cert_schema": CERT_SCHEMA_VERSION,
            "job": jid,
            "run_id": run_id,
            "claim": claim,
            "verifier_argv": derived_ver_argv,
            "cert_sha256": cert_sha256,
            "verifier_sha256": pinned_ver_sha256,
            "accepted_line": acc_line,
            "cert_file": final_raw.name,
            "verified_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        }
        if not write_meta_if_owned(
            "VERIFIED",
            {
                "cert_schema": CERT_SCHEMA_VERSION,
                "accepted_line": acc_line,
                "cert_sha256": cert_sha256,
                "verifier_sha256": pinned_ver_sha256,
            },
            cert_record=cert_record,
        ):
            # This run lost ownership (stopped / superseded): its own fresh .cert was never referenced by any record.
            if final_raw.exists():
                final_raw.unlink()
            return 3
        retire_journal()
        return 0
    finally:
        shutil.rmtree(pin_dir, ignore_errors=True)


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


def _scan_proof_history(base: pathlib.Path, manifest_claims: dict, timeout_s: float) -> dict:
    """Self-contained history pass, also sent to older installations by _probe_proofs.

    Cache only within this pass. Every record must independently match its metadata, claim,
    filename, bytes and verifier output. Identical proof bytes need only one verifier invocation
    per current verifier and exact claim. A partial scan still returns the proofs it did check.
    """
    deadline = time.monotonic() + timeout_s
    certs = base / "certs"
    verifier = base / "verifier" / "verify_cert.py"
    verifier_digest = None
    replayed = {}
    verified = {}
    error = ""

    def remaining():
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError
        return left

    def read_record(path):
        try:
            record = json.loads(path.read_text(encoding="utf-8"))
            return record if isinstance(record, dict) else {}
        except (FileNotFoundError, ValueError):
            return {}

    def candidates():
        # Prefer current runs and convenience pointers even in a very large archive.
        first = set()
        requested = manifest_claims if manifest_claims is not None else sorted(
            path.name[:-len(".meta.json")] for path in (base / "jobs").glob("*.meta.json")
        )
        for jid in requested:
            remaining()
            meta = read_record(base / "jobs" / f"{jid}.meta.json")
            rid = meta.get("run_id")
            if isinstance(rid, str) and rid and "/" not in rid:
                first.add(f"{jid}.{rid}.proof.json")
                yield f"{jid}.{rid}.proof.json"
            first.add(f"{jid}.accepted.json")
            yield f"{jid}.accepted.json"
        prefixes = tuple(jid + "." for jid in manifest_claims) if manifest_claims is not None else None
        try:
            entries = os.scandir(certs)
        except FileNotFoundError:
            return
        with entries:
            for entry in entries:
                remaining()
                name = entry.name
                if name.startswith(".") or name in first or not name.endswith((".proof.json", ".recovery.json", ".accepted.json")):
                    continue
                if prefixes is None or name.startswith(prefixes):
                    yield name

    def replay(c):
        nonlocal verifier_digest
        raw = (certs / c["cert_file"]).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != c["cert_sha256"]:
            return False
        if verifier_digest is None:
            verifier_digest = hashlib.sha256(verifier.read_bytes()).hexdigest()
        key = (verifier_digest, digest, json.dumps(c["claim"], sort_keys=True))
        if key not in replayed:
            # Feed the exact bytes that were hashed. No filename is reopened by the verifier.
            result = subprocess.run(
                [sys.executable, "-O", str(verifier)] + c["verifier_argv"],
                cwd=base, input=raw, capture_output=True, timeout=remaining(),
            )
            if result.returncode and not (result.returncode == 1 and result.stderr.startswith(b"REJECTED:")):
                raise RuntimeError(f"verifier failed (exit {result.returncode})")
            replayed[key] = result.stdout.decode("utf-8").strip() if result.returncode == 0 else None
        return replayed[key] == c["accepted_line"]

    try:
        for name in candidates():
            remaining()
            c = read_record(certs / name)
            jid, rid = c.get("job"), c.get("run_id")
            if not all(isinstance(s, str) and s and "/" not in s for s in (jid, rid)):
                continue
            if (jid, rid) in verified or c.get("cert_file") != f"{jid}.{rid}.cert":
                continue
            if manifest_claims is not None and (jid not in manifest_claims or c.get("claim") != manifest_claims[jid]):
                continue
            if name in (f"{jid}.{rid}.proof.json", f"{jid}.{rid}.recovery.json"):
                metas = [(c.get("meta"), True)]
            elif name == f"{jid}.accepted.json":
                # Fall back to cert-v2 pointers published before immutable proof records.
                metas = [
                    (read_record(certs / f"{jid}.verified_meta.json"), True),
                    (read_record(base / "jobs" / f"{jid}.meta.json"), False),
                ]
            else:
                continue
            for meta, bound in metas:
                if not validate_accepted_cert_record(c, meta, jid):
                    continue
                if not (certs / c["cert_file"]).is_file() or not replay(c):
                    break
                verified[jid, rid] = {
                    "cert_schema": c["cert_schema"], "job": jid, "run_id": rid, "claim": c["claim"],
                    "cert_sha256": c["cert_sha256"], "cert_file": c["cert_file"], "file": name,
                    "summary": c["accepted_line"][:400], "proof_meta_bound": bound,
                }
                break
    except (TimeoutError, subprocess.TimeoutExpired):
        error = "proof replay budget exhausted"
    except (OSError, RuntimeError, ValueError) as exc:
        error = f"proof scan failed: {exc}"[:200]
    # The active release may have changed during an unlocked read. Never mix verifier versions.
    if verifier_digest is not None:
        try:
            unchanged = hashlib.sha256(verifier.read_bytes()).hexdigest() == verifier_digest
        except OSError:
            unchanged = False
        if not unchanged:
            verified.clear()
            error = "verifier changed during replay"
    return {"verified_certs": list(verified.values()), "proof_scan_complete": not error, "proof_scan_error": error}


def _probe_proofs(host: str, manifest_claims: dict, deadline: float) -> dict:
    """Use a separate command so a slow verifier or broken connection cannot erase host telemetry."""
    # Ship the same validation functions as the caller, independent of the installed fleet module.
    try:
        helpers = (verifier_argv_from_claim, validate_accepted_cert_record, _scan_proof_history)
        source = "\n".join(inspect.getsource(fn) for fn in helpers)
        claims = json.dumps(manifest_claims or None, separators=(",", ":"))
        # Leave time for SSH setup and returning the partial results on the wire.
        budget_s = 0.75 * (deadline - time.monotonic())
        script = (
            "python3 - <<'PY'\n"
            "import hashlib, json, os, pathlib, subprocess, sys, time\n"
            f"CERT_SCHEMA_VERSION = {CERT_SCHEMA_VERSION!r}\n{source}\n"
            f"base = pathlib.Path.home() / {REMOTE_DIR!r}\n"
            f"print(json.dumps(_scan_proof_history(base, json.loads({claims!r}), {budget_s!r})))\nPY\n"
        )
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError("no time left for proof replay")
        rc, out, err = run_ssh(host, script, timeout=left)
        if rc != 0:
            raise RuntimeError(err.strip() or f"proof command exited {rc}")
        result = json.loads(out.strip().splitlines()[-1])
        if not (isinstance(result.get("verified_certs"), list) and isinstance(result.get("proof_scan_complete"), bool)):
            raise ValueError("invalid proof scan response")
        return {
            "verified_certs": result["verified_certs"],
            "proof_scan_complete": result["proof_scan_complete"],
            "proof_scan_error": result.get("proof_scan_error", ""),
        }
    except Exception as exc:
        return {"verified_certs": [], "proof_scan_complete": False, "proof_scan_error": str(exc)[:200]}


def _scope_may_be_active(unit: str) -> bool:
    """A disconnected coordinator can leave its compiler or solver alive in a systemd scope."""
    if not isinstance(unit, str) or not unit.startswith(("gemini-a631-stage-", "gemini-a631-stest-", "gemini-a631-bc-")):
        return True
    try:
        result = subprocess.run(
            ["systemctl", "--user", "show", "--property=ActiveState", "--value", unit + ".scope"],
            capture_output=True, text=True, timeout=1.5,
        )
    except (OSError, subprocess.TimeoutExpired):
        return True
    return result.returncode != 0 or result.stdout.strip() not in ("inactive", "failed")


def probe_host(host: str, *, manifest_claims: dict = None, timeout_s: float = 15.0, resources_only: bool = False) -> dict:
    """Probe liveness first. A proof timeout is an incomplete scan, never a lost host.

    A nonempty manifest restricts replay to those jobs and exact claims. Pass no manifest
    to inspect the full archive, or resources_only=True to skip all verifier work.
    """
    if timeout_s <= 0:
        return {"host": host, "reachable": False, "error": "probe deadline expired"}
    deadline = time.monotonic() + timeout_s
    probe_script = r"""
python3 - << 'PY'
import glob, hashlib, json, os, subprocess, sys, time

# STAGE_SCOPE_HELPER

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

# Inspect ALL userland CPU affinities & total host CPU% without collecting foreign command lines!
all_pinned_cores = set()
if os.path.isdir("/proc"):
    for e_name in os.listdir("/proc"):
        if not e_name.isdigit():
            continue
        try:
            st_txt = open(f"/proc/{e_name}/status", encoding="utf-8", errors="replace").read()
            if "VmSize:" not in st_txt:
                continue  # skip kernel per-CPU threads
            for sln in st_txt.splitlines():
                if sln.startswith("Cpus_allowed_list:"):
                    aset = set()
                    for part in sln.split(":", 1)[1].strip().split(","):
                        part = part.strip()
                        if "-" in part:
                            a_s, b_s = part.split("-", 1)
                            if a_s.isdigit() and b_s.isdigit():
                                for cx in range(max(0, int(a_s)), min(nproc - 1, int(b_s)) + 1):
                                    aset.add(cx)
                        elif part.isdigit() and 0 <= int(part) < nproc:
                            aset.add(int(part))
                    if aset and len(aset) < nproc:
                        all_pinned_cores |= aset
                    break
        except Exception:
            pass

# Everything on the host except this probe itself: `ps` gives a process born a moment ago
# about 100% (CPU time over a fraction of a second), so the probe's own python, sh and ps
# would read as up to three foreign cores and cost the host a slot. They share this
# process's session; every other process, whoever owns it, is counted in full.
total_cpu_pct = 0.0
try:
    own_sid = str(os.getsid(0))
except Exception:
    own_sid = ""
for pcpu_ln in sh("ps -eo sid=,pcpu= 2>/dev/null").splitlines():
    try:
        sid_s, pcpu_s = pcpu_ln.split()
        if sid_s != own_sid:
            total_cpu_pct += float(pcpu_s)
    except Exception:
        pass

telemetry = []
job_metas = {}
unreadable_reservations = []
staged = os.path.isdir(base)

# Self-contained probe (zero `import fleet` dependency on the remote installation so upgrades from any prior
# revision never fail with AttributeError/ImportError)!
EXP_BM_SCHEMA = """ + json.dumps(BUILD_MANIFEST_SCHEMA) + r"""
EXP_BBEAM_VER = """ + json.dumps(ENGINE_SEARCH_VERSION) + r"""
EXP_C5BFS_VER = """ + json.dumps(C5BFS_ENGINE_VERSION) + r"""
STARTING_TTL_S = """ + repr(float(STARTING_RESERVATION_TTL_SEC)) + r"""

def _sha256_file(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()

def _check_bins_ready():
    try:
        bb_p = os.path.join(base, "bin", "bbeam")
        c5_p = os.path.join(base, "bin", "c5bfs")
        bm_p = os.path.join(base, "bin", "build_manifest.json")
        if not (os.path.isfile(bb_p) and os.path.isfile(c5_p) and os.path.isfile(bm_p)):
            return False
        bm = json.loads(open(bm_p, encoding="utf-8").read())
        if not isinstance(bm, dict) or bm.get("schema") != EXP_BM_SCHEMA:
            return False
        if bm.get("bbeam_version") != EXP_BBEAM_VER or bm.get("c5bfs_version") != EXP_C5BFS_VER:
            return False
        return (_sha256_file(bb_p) == bm.get("bbeam_sha256")
                and _sha256_file(c5_p) == bm.get("c5bfs_sha256"))
    except Exception:
        return False

bins_ready = _check_bins_ready()
now_probe = time.time()
meta_files = sorted(
    glob.glob(os.path.join(base, "jobs", "*.meta.json"))
    + glob.glob(os.path.join(base, "jobs", ".stage_active.meta.json"))
)

for mf in meta_files:
    try:
        m = json.loads(open(mf, encoding="utf-8").read())
        jid = m.get("job", "")
        expected = ".stage_active.meta.json" if jid == "__stage__" else f"{jid}.meta.json"
        if isinstance(jid, str) and jid and os.path.basename(mf) == expected:
            mpid = int(m.get("pid", 0) or 0)
            mticks = int(m.get("start_ticks", 0) or 0)
            is_live = False
            st_m = m.get("state")
            if st_m == "RUNNING" and mpid > 1 and mticks > 0 and os.path.exists(f"/proc/{mpid}/stat"):
                try:
                    sraw = open(f"/proc/{mpid}/stat", encoding="utf-8").read()
                    pticks = int(sraw[sraw.rfind(")") + 2 :].split()[19])
                    pcmd = open(f"/proc/{mpid}/cmdline", "rb").read().replace(b"\x00", b" ").decode("utf-8", "replace").strip()
                    is_live = (pticks == mticks and proc_is_ours(mpid, pcmd))
                except Exception:
                    is_live = False
            elif st_m == "STARTING":
                cts = float(m.get("created_ts", 0.0) or 0.0)
                is_live = (cts > 0.0 and -5.0 <= (now_probe - cts) < STARTING_TTL_S)
                if jid == "__stage__" and not is_live:
                    is_live = _scope_may_be_active(m.get("unit"))
            m["live"] = is_live
            job_metas[jid] = m
        else:
            unreadable_reservations.append(os.path.basename(mf))
    except Exception:
        # A visible orphan may still grow to the missing MemoryMax. Preserve status
        # and proof replay, but decline further allocations until the record is readable.
        unreadable_reservations.append(os.path.basename(mf))

# Check writers after recording wrapper liveness. A dead wrapper cannot start a child
# after this snapshot. If it was alive when checked, its reservation already protects it.
procs = []
try:
    ps = subprocess.run(["ps", "-ww", "-eo", "pid,pcpu,pmem,etime,args"], capture_output=True,
                        text=True, errors="replace")
    process_lines = ps.stdout.splitlines()
    ps_ok = ps.returncode == 0 and any(line.lstrip()[:1].isdigit() for line in process_lines)
except OSError:
    process_lines, ps_ok = [], False
for ln in process_lines:
    parts = ln.strip().split(None, 4)
    if len(parts) != 5 or not parts[0].isdigit():
        continue
    pid, pcpu, pmem, etime, args = parts
    if not any(x in args for x in ("bbeam", "c5bfs", "./fox", "./jsearch", "li_sub.py", "sos_pincer", "target_net")):
        continue
    if args.startswith(("bash -c ", "setsid ")) or "_run-job" in args or "grep " in args:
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
for m in job_metas.values():
    if m.get("state") in ("RUNNING", "STOPPED") and not m.get("live"):
        unit = m.get("unit")
        m["writer_uncertain"] = not ps_ok or bool(unit and _scope_may_be_active(unit))

for tf in sorted(glob.glob(os.path.join(base, "telemetry", "*.jsonl"))):
    try:
        # Keep the resource probe independent of the number of steps already logged.
        with open(tf, "rb") as stream:
            stream.seek(max(0, os.fstat(stream.fileno()).st_size - 65536))
            row = json.loads(stream.read(65536).rstrip().splitlines()[-1])
        jid = row.get("job")
        if jid and os.path.basename(tf) != f"{jid}.jsonl":
            continue
        if jid:
            # A rerun may have replaced this file between the metadata and telemetry reads.
            before = job_metas.get(jid, {}).get("run_id")
            path = os.path.join(base, "jobs", f"{jid}.meta.json")
            after = json.loads(open(path, encoding="utf-8").read()).get("run_id") if os.path.isfile(path) else None
            if before != after or row.get("run_id", before) != before:
                continue
            if before:
                row["run_id"] = before
        telemetry.append(row)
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
    "all_pinned_cores": sorted(all_pinned_cores),
    "total_cpu_pct": total_cpu_pct,
    "processes": procs,
    "telemetry": telemetry,
    "job_metas": job_metas,
    "unreadable_reservations": unreadable_reservations,
    "verified_certs": [],
}))
PY
"""
    probe_script = probe_script.replace("# STAGE_SCOPE_HELPER", inspect.getsource(_scope_may_be_active))
    rc, out, err = run_ssh(host, probe_script, timeout=max(0.0, deadline - time.monotonic()))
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
        data = json.loads(out.strip().splitlines()[-1], parse_constant=lambda _: None)
        data["unreadable_reservations"] = _reservation_limits(data)[2]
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
        busy_cores_est = max(
            sum(p["cpu_pct"] for p in data.get("processes", [])) / 100.0,
            float(data.get("total_cpu_pct", 0.0)) / 100.0,
        )
        free_cores_est = max(0, int(data["nproc"] - max(data["load1"], busy_cores_est)))
        data["free_cores_est"] = free_cores_est
        if resources_only:
            data.update(proof_scan_complete=False, proof_scan_error="resource-only probe")
        elif data.get("staged"):
            data.update(_probe_proofs(host, manifest_claims, deadline))
        else:
            data.update(proof_scan_complete=True, proof_scan_error="")
        return data
    except Exception as e:
        return {"host": host, "reachable": False, "error": f"parse error: {e}", **pmeta}


def get_cached_manifest_claims() -> dict:
    global _CACHED_MANIFEST_CLAIMS
    if _CACHED_MANIFEST_CLAIMS is None:
        _CACHED_MANIFEST_CLAIMS = {sp["id"]: sp["claim"] for sp in build_scheduled_job_specs()}
    return _CACHED_MANIFEST_CLAIMS


def probe_fleet(hosts: list, manifest_claims: dict = None) -> dict:
    hosts = dedupe_hosts(hosts)
    if manifest_claims is None:
        manifest_claims = get_cached_manifest_claims()
    with cf.ThreadPoolExecutor(max_workers=max(1, len(hosts))) as ex:
        results = list(ex.map(lambda h: probe_host(h, manifest_claims=manifest_claims), hosts))
    # Verify the response against the caller's exact claims even if the remote is an older install.
    for h in results:
        if manifest_claims and h.get("reachable"):
            h["verified_certs"] = [
                c for c in h.get("verified_certs", [])
                if c.get("job") in manifest_claims and c.get("claim") == manifest_claims[c["job"]]
            ]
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


def stage_hosts(hosts: list, max_share: float = 0.5) -> None:
    """Stage burnside-compute into an isolated `.staging.<pid>` directory, enforce §5a disk + 25% CPU/RAM guards,
    compile & self-test inside `.staging.<pid>`, write `bin/build_manifest.json`, and atomically swap the verified
    release into place under `jobs/.host_launch.lock`.
    """
    hosts = dedupe_hosts(hosts)
    pre = probe_fleet(hosts)
    remote_hosts = [h for h in hosts if h != "local"]
    for hinfo in pre["hosts"]:
        if hinfo["host"] == "local":
            continue
        ok, reason, _ = check_stage_host_guard(hinfo, max_share=max_share)
        if not ok:
            raise RuntimeError(f"Refusing to stage on {hinfo['host']}: {reason}")

    manifest_local = f"/tmp/gemini-a631-targets_manifest.{os.getpid()}.json"
    subprocess.run(
        [sys.executable, str(ROOT_DIR / "finiteness" / "target_net.py"), "--out", manifest_local],
        check=True,
    )

    stage_rel = f".staging.{os.getpid()}.{int(time.time())}"
    q_stage_rel = shlex.quote(stage_rel)

    for h in remote_hosts:
        print(f"[stage] Uploading isolated staging tree ~/{REMOTE_DIR}/{stage_rel}/ on {h} ...")
        rc, _, err = run_ssh(
            h,
            f"mkdir -p ~/{REMOTE_DIR}/jobs ~/{REMOTE_DIR}/{q_stage_rel}/{{engine,verifier,finiteness,fleet,dashboard,bin,telemetry,jobs}}",
        )
        if rc != 0:
            raise RuntimeError(f"Failed mkdir on {h}: {err}")
        tar_cmd = (
            f"COPYFILE_DISABLE=1 tar --no-xattrs --exclude='__pycache__' --exclude='*.pyc' -C {shlex.quote(str(ROOT_DIR))} "
            f"-cf - README.md engine verifier finiteness fleet dashboard | "
            f"ssh -o BatchMode=yes {shlex.quote(h)} 'tar --warning=no-unknown-keyword -C ~/{REMOTE_DIR}/{q_stage_rel} -xf -'"
        )
        subprocess.run(["bash", "-lc", tar_cmd], check=True)
        subprocess.run(
            ["scp", "-q", manifest_local, f"{h}:~/{REMOTE_DIR}/{stage_rel}/jobs/targets_manifest.json"],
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

    def _locked_stage_build_and_activate(unit_s: str, inner_stage_sh: str) -> str:
        py_guard = (
            "import os, pathlib, sys\n"
            f'base = os.path.expanduser("~/{REMOTE_DIR}")\n'
            f"stg = os.path.join(base, {json.dumps(stage_rel)})\n"
            'sys.path.insert(0, os.path.join(stg, "fleet"))\n'
            "import fleet\n"
            f"sys.exit(fleet.run_locked_stage_session(pathlib.Path(base), pathlib.Path(stg), {json.dumps(unit_s)}, {json.dumps(inner_stage_sh)}, max_share={float(max_share)!r}))\n"
        )
        return f"cd ~/{REMOTE_DIR}/{q_stage_rel} && python3 -c {shlex.quote(py_guard)}"

    if build_host:
        bunit = f"gemini-a631-stage-{int(time.time())}-{os.getpid()}"
        print(f"[stage] Compiling & testing isolated release on {build_host} (-Wall -Wextra -Werror) ...")
        compile_cmd = _locked_stage_build_and_activate(
            bunit,
            "g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -static-libstdc++ -static-libgcc "
            "engine/bbeam.cpp -o bin/bbeam && "
            "g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -static-libstdc++ -static-libgcc "
            "engine/c5bfs.cpp -o bin/c5bfs && "
            "./bin/bbeam --word aA --threads 1 | python3 -O verifier/verify_cert.py --target aA && "
            "python3 finiteness/sos_pincer.py --telemetry telemetry/sos_pincer.jsonl && "
            "python3 finiteness/hww_dag.py --telemetry telemetry/hww_dag.jsonl",
        )
        rc, out, err = run_ssh(build_host, compile_cmd, timeout=120)
        if rc != 0:
            raise RuntimeError(f"Compile/stage failed on {build_host}: {err}\n{out}")
        print(f"[stage] {build_host} isolated build, self-test & atomic activation: {out.strip()}")

        other_remotes = [h for h in remote_hosts if h != build_host]
        if other_remotes:
            tmp_bin_dir = pathlib.Path(f"/tmp/gemini-a631-x86bins.{os.getpid()}")
            tmp_bin_dir.mkdir(parents=True, exist_ok=True)
            subprocess.run(["scp", "-q", f"{build_host}:~/{REMOTE_DIR}/bin/bbeam",
                            f"{build_host}:~/{REMOTE_DIR}/bin/c5bfs", str(tmp_bin_dir)], check=True)
            for oh in other_remotes:
                ounit = f"gemini-a631-stest-{int(time.time())}-{os.getpid()}"
                print(f"[stage] Syncing compiled x86_64 binaries to {oh}:{stage_rel}, testing, and activating under lock ...")
                subprocess.run(["scp", "-q", str(tmp_bin_dir / "bbeam"), f"{oh}:~/{REMOTE_DIR}/{stage_rel}/bin/bbeam"], check=True)
                subprocess.run(["scp", "-q", str(tmp_bin_dir / "c5bfs"), f"{oh}:~/{REMOTE_DIR}/{stage_rel}/bin/c5bfs"], check=True)
                rc, out, err = run_ssh(
                    oh,
                    f"chmod +x ~/{REMOTE_DIR}/{q_stage_rel}/bin/bbeam ~/{REMOTE_DIR}/{q_stage_rel}/bin/c5bfs && "
                    + _locked_stage_build_and_activate(
                        ounit,
                        "./bin/bbeam --word aA --threads 1 | python3 -O verifier/verify_cert.py --target aA && "
                        "python3 finiteness/sos_pincer.py --telemetry telemetry/sos_pincer.jsonl && "
                        "python3 finiteness/hww_dag.py --telemetry telemetry/hww_dag.jsonl",
                    ),
                    timeout=90,
                )
                if rc != 0:
                    raise RuntimeError(f"Remote self-test/activation failed on {oh}: {err}\n{out}")
                print(f"[stage] {oh} self-test & atomic activation passed:\n  " + "\n  ".join(out.strip().splitlines()))
            for f in tmp_bin_dir.glob("*"):
                f.unlink()
            tmp_bin_dir.rmdir()


def locked_reserve_and_spawn(
    base_dir: pathlib.Path,
    spec: dict,
    run_id: str,
    unit_name: str,
    req_slot: dict,
    spawn_fn,
    max_share: float = 0.5,
    rerun_finished: bool = False,
    probe_fn=None,
    stop_unit_fn=None,
    ack_timeout_s: float = 4.0,
    poll_interval_s: float = 0.05,
    lock_timeout_s: float = 8.0,
    clock_fn=None,
    sleep_fn=None,
    launch_timeout_s: float = 20.0,
) -> tuple:
    """Two-phase locked launch reservation eliminating detached-worker ack-timeout races:
      1. Under `jobs/.host_launch.lock`, checks `check_locked_launch_eligibility`, writes immutable per-run
         `jobs/<jid>.<run_id>.spec.json`, writes `jobs/<jid>.meta.json` in state `STARTING` (reserving ID, cores, RAM),
         and invokes `spawn_fn(spec_rel)`.
      2. Releases `jobs/.host_launch.lock` so `_run-job --require-reservation` can atomically transition
         `STARTING (run_id)` -> `RUNNING (run_id)` under the same lock, while polling up to `ack_timeout_s`.
      3. On timeout, re-acquires `jobs/.host_launch.lock`: if `meta.json` is still `STARTING (run_id)`, revokes it
         (`LAUNCH_TIMEOUT_REVOKED`) under lock before returning `(1, ...)` so a late detached worker exits `3`
         without clobbering any retry.
    """
    base_dir = pathlib.Path(base_dir).resolve()
    jobs_dir = base_dir / "jobs"
    jobs_dir.mkdir(parents=True, exist_ok=True)
    lock_p = jobs_dir / ".host_launch.lock"
    jid = spec["id"]
    spec_rel = f"jobs/{jid}.{run_id}.spec.json"
    spec_p = base_dir / spec_rel
    clock = clock_fn or time.monotonic
    sleep = sleep_fn or time.sleep
    end = clock() + launch_timeout_s

    def remaining():
        return max(0.0, end - clock())

    meta_p = jobs_dir / f"{jid}.meta.json"

    with open(lock_p, "w", encoding="utf-8") as lf:
        if not acquire_lock_with_deadline(lf, min(lock_timeout_s, remaining()), clock=clock, sleep=sleep):
            # No reservation was created and no worker was spawned, so this outcome is definite.
            return 4, f"host launch lock busy for > {lock_timeout_s:.1f}s (staging or another launch); nothing reserved"
        # Preserve any legacy proof of this job in an immutable record BEFORE writing STARTING metadata.
        migrate_legacy_proof_records(base_dir, jid)
        if spec_p.exists() or _has_run_artifact(base_dir, jid, run_id):
            return 3, "refusing to reuse a run ID"
        if not remaining():
            return 4, "launch deadline elapsed before probe"
        hinfo = probe_fn("local") if probe_fn else probe_host(
            "local", manifest_claims={jid: spec["claim"]}, timeout_s=min(remaining(), 10.0)
        )
        if not remaining():
            return 4, "launch deadline elapsed during probe"
        ok, reason = check_locked_launch_eligibility(
            hinfo, spec, req_slot, max_share=max_share, rerun_finished=rerun_finished
        )
        if not ok:
            return 3, f"host-lock guard refused launch: {reason}"

        tmp_sp = jobs_dir / f".tmp.{jid}.{run_id}.spec.json"
        tmp_sp.write_text(json.dumps(spec), encoding="utf-8")
        if not remaining():
            tmp_sp.unlink(missing_ok=True)
            return 4, "launch deadline elapsed before reservation"
        _publish_once(tmp_sp, spec_p)

        # Once eligibility confirmed jid is not already live, purge stale telemetry under lock so STARTING never displays old progress
        stale_tel = base_dir / "telemetry" / f"{jid}.jsonl"
        if stale_tel.exists():
            try:
                stale_tel.unlink()
            except OSError:
                pass

        now_ts = time.time()
        start_meta = {
            "job": jid,
            "run_id": run_id,
            "unit": unit_name,
            "core_range": str(req_slot["core_range"]),
            "mem_gb": int(req_slot["mem_gb"]),
            "pid": 0,
            "pgid": 0,
            "start_ticks": 0,
            "base_dir": str(base_dir),
            "claim": spec.get("claim"),
            "search_sig": spec.get("search_sig"),
            "state": "STARTING",
            "created_ts": now_ts,
            "updated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now_ts)),
        }
        tmp_m = jobs_dir / f".tmp.{jid}.{run_id}.meta.json"
        tmp_m.write_text(json.dumps(start_meta, indent=2), encoding="utf-8")
        os.replace(tmp_m, meta_p)

        if not remaining():
            start_meta["state"] = "LAUNCH_TIMEOUT_REVOKED"
            tmp_m.write_text(json.dumps(start_meta, indent=2), encoding="utf-8")
            os.replace(tmp_m, meta_p)
            return 1, "launch deadline elapsed before spawn, reservation revoked"
        spawn_rc = spawn_fn(spec_rel)
        if spawn_rc != 0:
            fail_meta = dict(start_meta, state="LAUNCH_SPAWN_FAILED")
            tmp_m.write_text(json.dumps(fail_meta, indent=2), encoding="utf-8")
            os.replace(tmp_m, meta_p)
            return int(spawn_rc), f"setsid spawn failed with rc={spawn_rc}"

    deadline = min(end, clock() + max(0.01, float(ack_timeout_s)))
    while clock() < deadline:
        if meta_p.exists():
            try:
                m = json.loads(meta_p.read_text(encoding="utf-8"))
                if m.get("run_id") == run_id and m.get("state") != "STARTING":
                    if m.get("state") in ("RUNNING", "VERIFIED", "FINISHED_NO_HIT"):
                        return 0, "acknowledged"
                    # The worker ran and failed at once: an attempt, unlike a refusal (1); known,
                    # unlike the indeterminate outcomes (5), which keep their dispatch for reconciliation.
                    return 6, f"worker startup ended in {m.get('state')!r}"
            except Exception:
                pass
        sleep(min(poll_interval_s, max(0.0, deadline - clock())))

    # Timeout: re-acquire `.host_launch.lock` (bounded) and atomically revoke `STARTING` if still unclaimed!
    with open(lock_p, "w", encoding="utf-8") as lf:
        if not acquire_lock_with_deadline(lf, min(lock_timeout_s, remaining()), clock=clock, sleep=sleep):
            return 5, (
                f"UNKNOWN outcome for run_id={run_id}: could not re-acquire launch lock to revoke; "
                "the unclaimed STARTING reservation expires after its TTL — reconcile by run_id before retrying"
            )
        try:
            m = json.loads(meta_p.read_text(encoding="utf-8")) if meta_p.exists() else {}
        except Exception:
            m = {}
        if m.get("run_id") == run_id:
            if m.get("state") in ("RUNNING", "VERIFIED", "FINISHED_NO_HIT"):
                return 0, "acknowledged under lock"
            if m.get("state") == "STARTING":
                rev_meta = dict(
                    m,
                    state="LAUNCH_TIMEOUT_REVOKED",
                    updated_at=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                )
                tmp_m = jobs_dir / f".tmp.{jid}.{run_id}.revoke.json"
                tmp_m.write_text(json.dumps(rev_meta, indent=2), encoding="utf-8")
                os.replace(tmp_m, meta_p)
                if stop_unit_fn is not None:
                    stop_unit_fn(unit_name)
                elif unit_name:
                    subprocess.run(
                        ["systemctl", "--user", "stop", f"{unit_name}.scope"],
                        stdin=subprocess.DEVNULL,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                    )
                return 1, "worker did not acknowledge startup within timeout; reservation revoked"
    return 5, "UNKNOWN outcome: reservation changed before revocation"


def build_remote_launch_command(
    jname: str,
    run_id: str,
    unit_name: str,
    sl: dict,
    spec: dict,
    max_share: float = 0.5,
    rerun_finished: bool = False,
) -> str:
    """Build atomic remote launch command delegating to `fleet.locked_reserve_and_spawn`."""
    spec_payload = json.dumps(spec)
    spec_rel = f"jobs/{jname}.{run_id}.spec.json"
    q_spec = shlex.quote(spec_rel)
    q_unit = shlex.quote(unit_name)
    q_run = shlex.quote(run_id)
    q_cores = shlex.quote(str(sl["core_range"]))

    inner_worker = (
        f"exec </dev/null >/dev/null 2>&1; cd ~/{REMOTE_DIR} && "
        f"exec systemd-run --user --scope --quiet --unit={q_unit} "
        f"-p MemoryMax={int(sl['mem_gb'])}G -- "
        f"taskset -c {q_cores} "
        f"python3 fleet/fleet.py _run-job --require-reservation --base-dir ~/{REMOTE_DIR} "
        f"--spec-file {q_spec} "
        f"--run-id {q_run} --threads {int(sl['cores'])} --unit {q_unit} "
        f"--core-range {q_cores} --mem-gb {int(sl['mem_gb'])}"
    )

    req_sl_dict = {"cores": int(sl["cores"]), "core_range": str(sl["core_range"]), "mem_gb": int(sl["mem_gb"])}
    locked_launch_py = (
        "import json, os, pathlib, subprocess, sys, time\n"
        f"expires = {time.time() + 20.0!r}\n"
        f'base = os.path.expanduser("~/{REMOTE_DIR}")\n'
        'sys.path.insert(0, os.path.join(base, "fleet"))\n'
        "import fleet\n"
        f"sp = json.loads({json.dumps(spec_payload)})\n"
        f"req_sl = {json.dumps(req_sl_dict)}\n"
        "def _spawn(_spec_rel):\n"
        f"    return subprocess.run(['setsid', '-f', 'bash', '-c', {json.dumps(inner_worker)}], "
        "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode\n"
        f"rc, msg = fleet.locked_reserve_and_spawn(pathlib.Path(base), sp, {json.dumps(run_id)}, "
        f"{json.dumps(unit_name)}, req_sl, _spawn, max_share={float(max_share)}, rerun_finished={bool(rerun_finished)}, "
        "launch_timeout_s=min(20.0, expires - time.time()))\n"
        "if rc != 0:\n"
        "    sys.stderr.write(msg + '\\n')\n"
        "sys.exit(40 + rc if rc in (1, 3, 4, 6) else rc)\n"
    )

    return (
        f"cd ~/{REMOTE_DIR} && "
        f"(command -v loginctl >/dev/null 2>&1 && loginctl enable-linger \"$USER\" >/dev/null 2>&1 || true) && "
        f"systemd-run --user --scope --quiet --unit={q_unit}-probe -p MemoryMax={int(sl['mem_gb'])}G -- true && "
        f"python3 -c {shlex.quote(locked_launch_py)}"
    )


def _save_dispatches(path: pathlib.Path, records: dict) -> None:
    """Write ahead of SSH. Restarting the controller must preserve unacknowledged launches."""
    tmp = path.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8") as out:
        json.dump(records, out, sort_keys=True)
        out.flush()
        os.fsync(out.fileno())
    os.replace(tmp, path)


def _exclude_late_dispatch(jobs: pathlib.Path, jid: str, rid: str) -> None:
    """With the host lock held, prevent delayed commands from reserving this specific ID."""
    try:
        with (jobs / f"{jid}.{rid}.spec.json").open("x", encoding="utf-8") as out:
            json.dump({"cancelled": True, "run_id": rid}, out)
    except FileExistsError:
        pass  # The host refuses to reserve an ID twice, including previously cancelled IDs.


def _fence_missing_run(base: pathlib.Path, jid: str, rid: str) -> bool:
    """Resolve disconnect-before-reservation without racing a delayed SSH command.

    The same lock gates reservation, and launch refuses to reuse a spec filename. Never touch
    a matching attempt or overwrite any real spec. A superseded worker cannot claim another ID.
    """
    jobs = base / "jobs"
    with (jobs / ".host_launch.lock").open("a") as lf:
        if not acquire_lock_with_deadline(lf, 3.0):
            return False
        meta = jobs / f"{jid}.meta.json"
        m = json.loads(meta.read_text(encoding="utf-8")) if meta.exists() else {}
        if m.get("run_id") == rid:
            # The worker may have acquired the lock just before expiry and then been
            # delayed while pinning its binaries. Do not retry on a stale snapshot.
            if m.get("state") != "STARTING" or is_starting_reservation_active(m):
                return False
            m["state"] = "LAUNCH_EXPIRED_REVOKED"
            tmp = jobs / f".tmp.{jid}.{rid}.revoke.json"
            tmp.write_text(json.dumps(m), encoding="utf-8")
            os.replace(tmp, meta)
            return True
        _exclude_late_dispatch(jobs, jid, rid)
        return True


def _confirm_missing_run(host: str, jid: str, rid: str) -> bool:
    script = f"""python3 - <<'PY'
import fcntl, json, os, pathlib, time
STARTING_RESERVATION_TTL_SEC = {STARTING_RESERVATION_TTL_SEC!r}
{inspect.getsource(is_starting_reservation_active)}
{inspect.getsource(acquire_lock_with_deadline)}
{inspect.getsource(_exclude_late_dispatch)}
{inspect.getsource(_fence_missing_run)}
if _fence_missing_run(pathlib.Path.home() / {REMOTE_DIR!r}, {jid!r}, {rid!r}):
    print("CANCELLED", {rid!r})
PY
"""
    rc, out, _ = run_ssh(host, script, timeout=10)
    return rc == 0 and out.strip() == f"CANCELLED {rid}"


def _pending_jobs(records: dict, state: dict) -> bool:
    """Retain unresolved and still-active jobs even when the next call requests a different host list."""
    hosts = {h["host"]: h for h in state["hosts"]}
    unresolved = False
    for jid, record in list(records.items()):
        host = record["host"]
        outcome = reconcile_launch_outcome(
            host, jid, record["run_id"], lambda h: hosts.get(h, {}),
            claim=record["claim"], search_sig=record.get("search_sig"),
        )
        h = hosts.get(host, {})
        meta = (h.get("job_metas") or {}).get(jid) or {}
        expired = outcome == "FAILED" and meta.get("state") == "STARTING"
        missing = outcome == "UNKNOWN" and meta.get("run_id") != record["run_id"]
        if expired or missing:
            fenced = h.get("reachable") and h.get("bins_ready") and _confirm_missing_run(host, jid, record["run_id"])
            outcome = "FAILED" if fenced else "UNKNOWN"
        if outcome in ("FAILED", "VERIFIED", "FINISHED_NO_HIT"):
            del records[jid]
        elif outcome != "RUNNING":
            print(f"[launch] {outcome} {jid} on {host} (run_id={record['run_id']}). "
                  f"Deferring this job until resolved. Include {host} in --hosts.")
            unresolved = True
    return unresolved


def _controller_paths() -> tuple:
    state_dir = pathlib.Path.home() / ".local" / "state" / REMOTE_DIR
    state_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
    return state_dir / "launch.lock", state_dir / "launches.json"


def _held_path() -> pathlib.Path:
    return _controller_paths()[1].with_name("held.json")


def read_held() -> list:
    """Jobs the operator stopped by name. `launch` leaves them alone until `--jobs` names them.
    Read and written under the controller's launch lock."""
    p = _held_path()
    held = json.loads(p.read_text(encoding="utf-8")) if p.exists() else []
    if not isinstance(held, list) or not all(isinstance(j, str) for j in held):
        raise RuntimeError(f"unreadable hold list {p}")
    return held


def _write_held(held: list) -> None:
    p = _held_path()
    tmp = p.with_name(f".held.{os.getpid()}.tmp")
    tmp.write_text(json.dumps(sorted(set(held))), encoding="utf-8")
    os.replace(tmp, p)


def parse_slot_cores(text):
    """`7`, or `big=8,mega=6` with an optional `*=7` for the other hosts (0: the default slots)."""
    text = str(text).strip()
    if re.fullmatch(r"[0-9]+", text):
        return int(text)
    out = {}
    for part in text.split(","):
        m = re.fullmatch(r"([A-Za-z0-9_.*-]+)=([0-9]+)", part.strip())
        if not m or m[1] in out:
            raise argparse.ArgumentTypeError(f"--slot-cores: expected N or host=N,host=N (got {text!r})")
        out[m[1]] = int(m[2])
    return out


def launch_safe_shards(hosts: list, max_share: float = 0.5, rerun_finished: bool = False,
                       slot_cores=0, only=None) -> bool:
    """Launch preflighted finiteness & J_2 shards strictly within cumulative AGENTS.md §5a budgets.
    Returns False (causing CLI exit 1) if any planned launch fails closed under the remote host lock.
    """
    if not (0.0 < max_share <= MAX_OWNER_SHARE):
        raise SystemExit(f"ERROR: --max-share must be in (0.0, {MAX_OWNER_SHARE}] (got {max_share})")

    hosts = dedupe_hosts(hosts)
    lock_path, journal = _controller_paths()
    with open(lock_path, "w", encoding="utf-8") as lock_f:
        fcntl.flock(lock_f.fileno(), fcntl.LOCK_EX)
        specs = build_scheduled_job_specs()
        claims_map = {sp["id"]: sp["claim"] for sp in specs}
        state = probe_fleet(hosts, manifest_claims=claims_map)

        records = json.loads(journal.read_text(encoding="utf-8")) if journal.exists() else {}
        any_failed = _pending_jobs(records, state)
        _save_dispatches(journal, records)
        if only is not None:
            unknown = sorted(set(only) - {sp["id"] for sp in specs})
            if unknown:
                raise SystemExit(f"ERROR: --jobs names no such job: {', '.join(unknown)}")
        held = read_held()
        tries_p = _held_path().with_name("tries.json")
        tries = json.loads(tries_p.read_text(encoding="utf-8")) if tries_p.exists() else {}

        def save_tries():
            tmp_t = tries_p.with_name(f".tries.{os.getpid()}.tmp")
            tmp_t.write_text(json.dumps(tries), encoding="utf-8")
            os.replace(tmp_t, tries_p)

        if only is not None:
            # Naming a job releases its hold and gives it a fresh retry budget, at once: the
            # job may have to wait for a slot before it is launched.
            if set(held) & set(only):
                held = [j for j in held if j not in only]
                _write_held(held)
            if set(tries) & set(only):
                for j in only:
                    tries.pop(j, None)
                save_tries()
        # Every spec stays visible to the selection (a rung reads the state of the job before it);
        # a pending dispatch is only never launched twice.
        pending = set(records)
        if not rerun_finished and any(_missing_proof_scan(h) for h in state["hosts"]):
            print("[launch] Proof replay incomplete. Deferring automatic launches until a complete scan.")
            return False

        # Compute available cumulative §5a slots across deduplicated hosts
        host_slots = []
        total_slots = 0
        for hinfo in state["hosts"]:
            host = hinfo["host"]
            if host == "local":
                continue
            width = slot_cores.get(host, slot_cores.get("*", 0)) if isinstance(slot_cores, dict) else slot_cores
            ok, reason, slots = compute_host_slot_budget(hinfo, max_share=max_share, slot_cores=width)
            if not ok:
                print(f"[launch] GUARD ({host}): refusing launch — {reason}")
                continue
            host_slots.append((host, slots))
            total_slots += len(slots)

        if total_slots == 0:
            return not any_failed

        queued_jobs = select_jobs_for_launch(
            specs, state, max_count=len(specs), rerun_finished=rerun_finished, held=held, only=only,
            pending=pending)
        if not queued_jobs:
            print("[launch] No eligible jobs on the current hosts.")
            return not any_failed

        # A search that keeps failing (an out-of-memory kill, a damaged input) must not take a
        # slot for ever: after MAX_FAILED_TRIES relaunches of a failed attempt it is held.
        evs = {sp["id"]: evaluate_job_fleet_status(sp, state) for sp in queued_jobs}
        kept = []
        for sp in queued_jobs:
            if not evs[sp["id"]]["failed_or_rejected"]:
                kept.append(sp)
            elif tries.get(sp["id"], 0) >= MAX_FAILED_TRIES:
                held.append(sp["id"])
                _write_held(held)
                print(f"[launch] HELD {sp['id']}: {MAX_FAILED_TRIES} relaunches of a failed attempt. "
                      f"Look at its jobs/{sp['id']}.err, then `launch --jobs {sp['id']}`.")
            else:
                kept.append(sp)
        prefer = {}
        for h_st in state.get("hosts", []):
            for j_id, j_m in (h_st.get("job_metas") or {}).items():
                if isinstance(j_m, dict) and j_m.get("state") == "FAILED_SOLVER" and j_m.get("journal"):
                    prefer[j_id] = h_st.get("host")
        assignments, unplaced = assign_slots(kept, host_slots, prefer=prefer)
        largest = max([int(float(h_st.get("mem_total_gb") or int(h_st.get("mem_total_kib", 0)) / 1048576.0)
                           * min(max_share, 1.0)) for h_st in state.get("hosts", []) if h_st.get("reachable")] or [0])
        no_slot = not any(sl_list for _, sl_list in host_slots)
        for sp in unplaced[:8]:
            need = int(sp.get("mem_gb_need") or 0)
            if need > largest:
                print(f"[launch] TOO LARGE {sp['id']}: needs {need}G, the largest host allows {largest}G; "
                      f"it will not run with these limits")
            elif no_slot:
                print(f"[launch] waiting {sp['id']}: no free core slot now")
            else:
                print(f"[launch] waiting {sp['id']}: needs {need}G, no free slot with that much now")

        if True:
            for host, s_i, sl, sp in assignments:
                jname = sp["id"]
                run_id = f"{jname}-{int(time.time())}-{s_i}-{secrets.token_hex(12)}"
                unit_name = f"gemini-a631-bc-{run_id}"

                remote_cmd = build_remote_launch_command(
                    jname, run_id, unit_name, sl, sp, max_share=max_share, rerun_finished=rerun_finished
                )
                records[jname] = dict(host=host, run_id=run_id, claim=sp["claim"], search_sig=sp.get("search_sig"))
                _save_dispatches(journal, records)
                rc, _, err = run_ssh(host, remote_cmd, timeout=25)
                if rc not in (41, 43, 44) and evs[jname]["failed_or_rejected"]:
                    # A relaunch of a failed attempt that started, or may have: it counts.
                    # A refusal before any reservation or spawn (41, 43, 44) does not.
                    tries[jname] = tries.get(jname, 0) + 1
                    save_tries()
                if rc == 0:
                    print(
                        f"[launch] Started & acknowledged {jname} (run_id={run_id}) on {host} "
                        f"(cores {sl['core_range']}, systemd MemoryMax={sl['mem_gb']}G)"
                    )
                elif rc in (41, 43, 44, 46):  # 46: spawned, and its own record says it failed
                    del records[jname]
                    _save_dispatches(journal, records)
                    # Only explicit wrapper exits are definite. A Python exception (rc 1) can follow detach.
                    any_failed = True
                    print(f"[launch] FAILED closed on {host} for {jname}: {err.strip() or 'worker did not acknowledge startup'}")
                else:
                    # Indeterminate (ssh timeout / disconnect / unknown revoke outcome): reconcile by run_id before
                    # any retry so a late-starting worker is never duplicated or reported as failed.
                    st_r = reconcile_launch_outcome(
                        host, jname, run_id, claim=sp["claim"], search_sig=sp.get("search_sig")
                    )
                    if st_r == "FAILED":
                        # Retain this dispatch until the next fresh scan. Expired reservations must
                        # also be revoked under the host lock before the job can change hosts.
                        any_failed = True
                        print(f"[launch] FAILED {jname} (run_id={run_id}) on {host}")
                    elif st_r in ("RUNNING", "VERIFIED", "FINISHED_NO_HIT"):
                        print(f"[launch] Reconciled {jname} (run_id={run_id}) on {host}: remote state {st_r}")
                    else:
                        any_failed = True
                        print(
                            f"[launch] UNKNOWN outcome on {host} for {jname} (rc={rc}, remote state {st_r!r}): "
                            f"{err.strip() or 'no response'}"
                        )
        return not any_failed


def reconcile_launch_outcome(host: str, jname: str, run_id: str, probe_fn=None, *, claim=None, search_sig=None) -> str:
    """Distinguish positive evidence, confirmed failure and an unresolved transport outcome."""
    try:
        h = (probe_fn or probe_host)(host)
    except Exception:
        return "UNKNOWN"
    if not h.get("reachable"):
        return "UNREACHABLE"
    m = (h.get("job_metas") or {}).get(jname)
    if _has_job_writer(h, jname) and not (
        isinstance(m, dict) and m.get("run_id") == run_id and m.get("state") == "RUNNING" and m.get("live") is True
    ):
        # Never clear the dispatch while a matching writer is still visible. A later
        # invocation might omit this host, even if this invocation skips the live job.
        return "PENDING"
    if not isinstance(m, dict) or m.get("run_id") != run_id or m.get("job", jname) != jname:
        return "UNKNOWN"
    if claim is not None and m.get("claim") != claim:
        return "UNKNOWN"
    state = m.get("state")
    if state == "VERIFIED":
        if any(c.get("job") == jname and c.get("run_id") == run_id and c.get("claim") == m.get("claim")
               for c in h.get("verified_certs", [])):
            return "VERIFIED"
        return "UNKNOWN" if h.get("proof_scan_complete") is False else "FAILED"
    if search_sig is not None and m.get("search_sig") != search_sig:
        return "UNKNOWN"
    if state in ("STARTING", "RUNNING"):
        if m.get("live") is False:
            return "FAILED"
        if state == "RUNNING" and m.get("live") is True:
            return "RUNNING"
        return "PENDING"
    if state == "FINISHED_NO_HIT":
        sp = {"id": jname, "claim": claim, "search_sig": search_sig}
        # A retained proof for a different run takes precedence in the dashboard, but cannot
        # change this exact attempt's outcome.
        ev = evaluate_host_job_status(sp, dict(h, verified_certs=[]))
        return state if ev["finished_no_hit"] else "UNKNOWN"
    if state in ("STOPPED", "LAUNCH_TIMEOUT_REVOKED", "LAUNCH_EXPIRED_REVOKED", "LAUNCH_SPAWN_FAILED",
                 "REJECTED_CERT", "FAILED_SOLVER"):
        return "FAILED"
    return "UNKNOWN"


def _valid_run_id(value) -> bool:
    """Same safe alphabet as dispatch and manifest names. Missing IDs never match."""
    return isinstance(value, str) and re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*", value) is not None


def stop_host_jobs_local(
    base_dir: pathlib.Path,
    proc_table: dict = None,
    killpg_fn=None,
    stop_unit_fn=None,
    lock_timeout_s: float = 15.0,
    dispatches: dict = None,
    observed: dict = None,
    only=None,
) -> list:
    """Stop live `RUNNING` PGIDs (verified via `/proc`) AND revoke pending `STARTING` reservations
    atomically under `jobs/.host_launch.lock` so queued workers abort on startup instead of running post-stop.
    Lines starting with `INDETERMINATE` or containing `REFUSED` mean the stop did not complete (see `stop_failed`).
    """
    import glob as _glob
    import signal as _signal

    if killpg_fn is None:
        killpg_fn = os.killpg
    base_p = pathlib.Path(base_dir).resolve()
    jobs_dir = base_p / "jobs"
    if dispatches is not None and observed is None:
        observed = {}
    if not jobs_dir.is_dir():
        if dispatches or observed:
            return ["INDETERMINATE: missing job directory for outstanding runs"]
        return ["no job metadata files"]

    lock_p = jobs_dir / ".host_launch.lock"
    messages = []
    with open(lock_p, "w", encoding="utf-8") as lf:
        if not acquire_lock_with_deadline(lf, lock_timeout_s):
            return [f"INDETERMINATE: host launch lock busy for > {lock_timeout_s:.1f}s (staging/launch); nothing stopped"]
        # A timed-out SSH request may still be in transit. Fence its immutable spec path
        # under the reservation lock even if there are no metadata files yet.
        for jid, rid in (dispatches or {}).items():
            if only is not None and jid not in only:
                continue
            if not _valid_run_id(jid) or not _valid_run_id(rid):
                messages.append("INDETERMINATE: invalid dispatch identity, cannot fence run")
                continue
            try:
                _exclude_late_dispatch(jobs_dir, jid, rid)
                messages.append(f"{jid}: fenced dispatch {rid}")
            except OSError as exc:
                messages.append(f"INDETERMINATE: cannot fence {jid} run {rid}: {exc}")
        metas = sorted(_glob.glob(str(jobs_dir / "*.meta.json")))
        if not metas:
            return messages or ["no job metadata files"]
        for mf in metas:
            if only is not None and os.path.basename(mf)[:-len(".meta.json")] not in only:
                continue  # a stop by name reads no other job's record
            try:
                m = json.loads(pathlib.Path(mf).read_text(encoding="utf-8"))
            except Exception as exc:
                messages.append(f"REFUSED malformed {os.path.basename(mf)}: {exc}")
                continue
            if (not isinstance(m, dict) or not isinstance(m.get("job"), str)
                    or f"{m['job']}.meta.json" != os.path.basename(mf)):
                messages.append(f"REFUSED inconsistent job metadata {os.path.basename(mf)}")
                continue
            jid = m["job"]
            st_m = m.get("state")
            if only is not None and jid not in only:
                continue  # a stop by name leaves every other job alone
            # SSH can deliver an old stop even after its retry succeeded. Only the
            # IDs observed by the controller or already dispatched then are in scope.
            if st_m in ("STARTING", "RUNNING") or (st_m == "STOPPED" and m.get("pgid")):
                rid = m.get("run_id")
                if not _valid_run_id(rid):
                    messages.append(f"INDETERMINATE: {jid} has no valid run ID, left untouched")
                    continue
                if observed is not None and rid not in (observed.get(jid), (dispatches or {}).get(jid)):
                    messages.append(f"INDETERMINATE: {jid} changed runs since stop began, left untouched")
                    continue
            if st_m == "STOPPED" and m.get("pgid"):
                # SIGTERM delivery does not prove that the entire group exited.
                # A retry checks for survivors but must never signal a stale PGID.
                if (verify_meta_ownership is None or
                        verify_meta_ownership(m, str(base_p), proc_table=proc_table)[0] != "ALREADY_EXITED"):
                    messages.append(f"INDETERMINATE: {jid} stop requested, process group exit unconfirmed")
                    continue
            if st_m == "STARTING":
                m["state"] = "STOPPED"
                m["updated_at"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
                tmp_m = jobs_dir / f".tmp.stop.{jid}.{os.getpid()}.json"
                tmp_m.write_text(json.dumps(m, indent=2), encoding="utf-8")
                os.replace(tmp_m, mf)
                unit_n = str(m.get("unit", "") or "")
                if stop_unit_fn is not None:
                    stop_unit_fn(unit_n)
                elif unit_n.startswith(f"gemini-a631-bc-{jid}-"):
                    subprocess.run(
                        ["systemctl", "--user", "stop", f"{unit_n}.scope"],
                        stdin=subprocess.DEVNULL,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                    )
                messages.append(f"{jid}: revoked pending STARTING reservation")
                continue
            if st_m != "RUNNING":
                messages.append(f"{jid}: skipped terminal state {st_m!r}")
                continue
            if verify_meta_ownership is None:
                messages.append(f"INDETERMINATE: {jid} RUNNING, ownership checker unavailable")
                continue
            status, pgid = verify_meta_ownership(m, str(base_p), proc_table=proc_table)
            if status == "ALREADY_EXITED":
                messages.append(f"{jid}: already exited")
            elif status == "REFUSED_OWNERSHIP_MISMATCH":
                messages.append(f"{jid}: REFUSED_OWNERSHIP_MISMATCH (will NOT signal unverified PID/PGID)")
            elif status == "VERIFIED_OURS" and pgid > 1:
                killpg_fn(pgid, _signal.SIGTERM)
                m["state"] = "STOPPED"
                m["updated_at"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
                tmp_m = jobs_dir / f".tmp.stop.{jid}.{os.getpid()}.json"
                tmp_m.write_text(json.dumps(m, indent=2), encoding="utf-8")
                os.replace(tmp_m, mf)
                messages.append(f"{jid}: sent SIGTERM to verified PGID {pgid}, check status for exit")
            else:
                messages.append(f"INDETERMINATE: {jid} could not confirm process group ownership")
    if only is not None and not messages:
        messages.append("none of the named jobs is on this host")
    return messages


def stop_failed(messages: list) -> bool:
    """True iff any stop message reports an indeterminate outcome or a refused live group."""
    return any(str(m).startswith("INDETERMINATE") or "REFUSED" in str(m) for m in messages)


def stop_our_jobs(hosts: list, lock_timeout_s: float = 15.0, only=None) -> bool:
    """Stop ONLY live RUNNING process groups verified via /proc AND revoke pending STARTING reservations.
    Acknowledges signal delivery, not process exit. Returns False (CLI exit 1) on any
    unreachable host, indeterminate stop, or refused live group.
    """
    lock_path, journal = _controller_paths()
    with lock_path.open("a", encoding="utf-8") as lf:
        if not acquire_lock_with_deadline(lf, lock_timeout_s):
            print("[stop] INDETERMINATE: controller is busy dispatching jobs")
            return False
        records = json.loads(journal.read_text(encoding="utf-8")) if journal.exists() else {}
        all_ok = True
        if only is not None:
            # Hold first: even an indeterminate stop must not be followed by an automatic relaunch.
            _write_held(read_held() + list(only))
        for h in dedupe_hosts(hosts):
            if h == "local":
                continue
            dispatches = {jid: r.get("run_id") for jid, r in records.items()
                          if r["host"] == h and (only is None or jid in only)}
            # A separate read-only round trip captures pre-existing jobs (including
            # legacy installations without a journal). The local lock excludes new
            # dispatches throughout. A delayed *read* cannot cancel anything.
            rc, snapshot, err = run_ssh(h, _stop_snapshot_script())
            try:
                observed = json.loads(snapshot) if rc == 0 else None
            except ValueError:
                observed = None
            if not isinstance(observed, dict):
                print(f"[stop:{h}] INDETERMINATE: cannot read job IDs before stop ({err.strip()})")
                all_ok = False
                continue
            rc, out, err = run_ssh(h, _build_stop_script(dispatches, observed, only))
            msg = out.strip() or err.strip() or "missing stop acknowledgement"
            print(f"[stop:{h}] (rc={rc}) {msg}")
            if rc != 0 or not out.strip() or stop_failed(out.splitlines()):
                all_ok = False
        # Keep the journal until a fresh scan confirms that every writer has exited.
        return all_ok


def _stop_snapshot_script() -> str:
    return f"""python3 - <<'PY'
import glob, json, pathlib, re
{inspect.getsource(_valid_run_id)}
jobs = pathlib.Path.home() / {REMOTE_DIR!r} / "jobs"
seen = {{}}
for path in glob.glob(str(jobs / "*.meta.json")):
    try:
        m = json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
        if (isinstance(m, dict) and isinstance(m.get("job"), str)
                and pathlib.Path(path).name == m["job"] + ".meta.json" and _valid_run_id(m.get("run_id"))):
            seen[m["job"]] = m["run_id"]
    except (OSError, ValueError):
        pass  # The locked stop will refuse unreadable or unobserved attempts.
print(json.dumps(seen))
PY
"""


def _build_stop_script(dispatches: dict, observed: dict = None, only=None) -> str:
    # Send the bounded lock, atomic revocation and exit rules with this client, including to a
    # partially staged host. Without an installed ownership verifier, never signal a RUNNING group.
    helpers = "\n".join(inspect.getsource(fn) for fn in
                        (acquire_lock_with_deadline, _exclude_late_dispatch, _valid_run_id, stop_host_jobs_local, stop_failed))
    return f"""python3 - << 'PY'
import fcntl, json, os, pathlib, re, subprocess, sys, time
base = pathlib.Path.home() / {REMOTE_DIR!r}
sys.path.insert(0, str(base / "fleet"))
try:
    from fleet import verify_meta_ownership
except Exception:
    verify_meta_ownership = None

{helpers}
messages = stop_host_jobs_local(base, dispatches={dispatches!r}, observed={observed!r},
                                only={(sorted(only) if only is not None else None)!r})
for message in messages:
    print(message)
sys.exit(int(stop_failed(messages)))
PY
"""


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
        if h.get("unreadable_reservations"):
            print("    WARNING: unknown reservation limits in " + ", ".join(h["unreadable_reservations"]))
        if h.get("proof_scan_complete") is False:
            print(f"    WARNING: proof scan incomplete ({h.get('proof_scan_error')})")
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
        ap.add_argument("--require-reservation", action="store_true")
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
            require_reservation=args.require_reservation,
        )
        sys.exit(rc)

    ap = argparse.ArgumentParser(description="AGENTS.md §5a multi-droplet burnside-compute fleet manager")
    ap.add_argument("action", choices=["status", "stage", "launch", "stop"])
    ap.add_argument("--hosts", default="big", help="Comma-separated hosts (default: big per AGENTS.md §5a)")
    ap.add_argument("--max-share", type=float, default=0.5,
                    help="Max fraction of free cores/RAM to claim (0 < share <= 0.5; up to 0.9 with --owner-approved-share)")
    ap.add_argument("--owner-approved-share", action="store_true",
                    help="The user who pays for these hosts allowed a share above one half for this campaign")
    ap.add_argument("--slot-cores", type=parse_slot_cores, default=0,
                    help="Cut the budget into slots of this many cores (default: at most two slots per host); "
                         "one width for all hosts (7) or one per host (big=8,mega=6; other hosts: *=7)")
    ap.add_argument("--jobs", default=None,
                    help="Comma-separated job ids: launch only these (and release their hold), or stop only these")
    ap.add_argument("--rerun-finished", action="store_true", help="Allow re-launching jobs that already finished earlier")
    ap.add_argument("--json", action="store_true", help="Emit raw JSON status")
    args = ap.parse_args()

    hosts = dedupe_hosts(args.hosts.split(","))
    only = None
    if args.jobs is not None:
        # An omitted selector means every job; an empty one is a mistake, never "every job".
        only = set(args.jobs.split(","))
        if not all(re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*", j) for j in only):
            raise SystemExit(f"ERROR: --jobs needs job ids separated by commas, got {args.jobs!r}")
    cap = MAX_OWNER_SHARE if args.owner_approved_share else MAX_SHARED_SHARE
    if args.action in ("stage", "launch") and not (0.0 < args.max_share <= cap):
        raise SystemExit(
            f"ERROR: --max-share must be in (0.0, {cap}] (got {args.max_share}); AGENTS.md §5a allows one half, "
            f"more only with --owner-approved-share")
    if args.action == "status":
        st = probe_fleet(hosts)
        if args.json:
            print(json.dumps(st, indent=2))
        else:
            print_status_report(st)
    elif args.action == "stage":
        stage_hosts(hosts, max_share=args.max_share)
        print_status_report(probe_fleet(hosts))
    elif args.action == "launch":
        ok_launch = launch_safe_shards(hosts, max_share=args.max_share, rerun_finished=args.rerun_finished,
                                       slot_cores=args.slot_cores, only=only)
        time.sleep(1)
        print_status_report(probe_fleet(hosts))
        if not ok_launch:
            sys.exit(1)
    elif args.action == "stop":
        if not stop_our_jobs(hosts, only=only):
            sys.exit(1)


if __name__ == "__main__":
    main()
