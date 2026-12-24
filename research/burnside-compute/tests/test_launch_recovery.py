"""[codex-8e3d] Local failures at fleet boundaries. Never contacts a host or signals a process."""
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fleet"))
import fleet

SPEC = dict(id="light", mode="collapse", claim=dict(mode="collapse", target="aaaaa", max_root_len=0))
SLOT = dict(cores=2, core_range="6-7", mem_gb=3)


def host(name):
    return dict(host=name, reachable=True, nproc=8, free_cores_est=8, bins_ready=True,
                mem_total_kib=16 << 20, mem_avail_kib=16 << 20, disk_avail_kib=50 << 20,
                processes=[], job_metas={}, verified_certs=[])


class LaunchRecovery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        home = patch.dict(os.environ, HOME=tmp.name)
        home.start()
        self.addCleanup(home.stop)
        self.base = Path(tmp.name) / fleet.REMOTE_DIR
        self.jobs = self.base / "jobs"
        self.jobs.mkdir(parents=True)
        self.meta = self.jobs / "light.meta.json"

    def test_deadlines(self):
        now = [0.]
        spawned = []
        with (self.jobs / ".host_launch.lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)

            def delayed(dt):
                self.assertLessEqual(dt, .05)
                now[0] += 26
                fcntl.flock(lock, fcntl.LOCK_UN)

            def reserve(probe):
                return fleet.locked_reserve_and_spawn(
                    self.base, SPEC, "r1", "u", SLOT, lambda _: spawned.append(now[0]) or 2,
                    clock_fn=lambda: now[0], sleep_fn=delayed, probe_fn=probe,
                )[0]

            self.assertEqual(reserve(host), 4)
            self.assertEqual(reserve(lambda h: delayed(.05) or host(h)), 4)
            self.assertFalse(self.meta.exists())
            self.assertEqual(spawned, [])

            # A pause *after* reservation must revoke the record before the detached worker can claim it.
            replace = os.replace

            def pause(src, dst):
                replace(src, dst)
                if dst == self.meta.resolve():
                    now[0] += 26

            with patch.object(fleet.os, "replace", pause):
                self.assertEqual(reserve(host), 1)
            self.assertEqual(json.loads(self.meta.read_text())["state"], "LAUNCH_TIMEOUT_REVOKED")
            self.assertEqual(spawned, [])

    def test_outcome_needs_evidence(self):
        h = host("h1")
        m = dict(job="light", run_id="r", claim=SPEC["claim"])
        h["job_metas"]["light"] = m

        def outcome():
            return fleet.reconcile_launch_outcome("h1", "light", "r", lambda _: h, claim=SPEC["claim"])

        for st in ("STARTING", "RUNNING"):
            m.update(state=st, live=False)
            self.assertEqual(outcome(), "FAILED")
            m["live"] = True
            self.assertEqual(outcome(), "PENDING" if st == "STARTING" else "RUNNING")
        m.update(state="VERIFIED", live=False)
        h["verified_certs"] = [dict(m, run_id="other"), dict(m, claim={})]
        self.assertEqual(outcome(), "FAILED")
        h["proof_scan_complete"] = False
        self.assertEqual(outcome(), "UNKNOWN")
        h["verified_certs"].append(dict(m))
        self.assertEqual(outcome(), "VERIFIED")

    def test_disconnect_and_retry_even_if_original_host_omitted(self):
        h1, h2 = host("h1"), host("h2")
        calls = []

        def send(name, rid, timeout):
            calls.append((name, rid))
            if name == "h1":
                h1["reachable"] = False
                return 255, "", "disconnect"
            return 0, "", ""

        def snapshot(hosts, **kw):
            return {"hosts": [h for h in (h1, h2) if h["host"] in hosts]}

        with patch.object(fleet, "probe_host", lambda h: h1), \
                patch.object(fleet, "probe_fleet", snapshot), \
                patch.object(fleet, "build_scheduled_job_specs", lambda: [SPEC]), \
                patch.object(fleet, "build_remote_launch_command", lambda jid, rid, *a, **k: rid), \
                patch.object(fleet, "run_ssh", send), patch.object(fleet.time, "time", lambda: 10.0):
            launch = fleet.launch_safe_shards
            self.assertFalse(launch(["h1", "h2"]))
            self.assertFalse(launch(["h2"], rerun_finished=True))
            self.assertFalse(launch(["h1", "h2"]))
            h1["reachable"] = True
            m = dict(run_id=calls[0][1], claim=SPEC["claim"], live=True, state="STARTING")
            h1["job_metas"]["light"] = m
            self.assertFalse(launch(["h1", "h2"]))
            m["state"] = "RUNNING"
            self.assertTrue(launch(["h1", "h2"]))
            self.assertEqual(len(calls), 1)
            m.update(state="STOPPED", live=False)
            h1["bins_ready"] = False
            h2["proof_scan_complete"] = False
            self.assertFalse(launch(["h1", "h2"]))
            self.assertEqual(len(calls), 1)
            h2["proof_scan_complete"] = True
            self.assertTrue(launch(["h1", "h2"]))
            self.assertEqual([x[0] for x in calls], ["h1", "h2"])
            self.assertNotEqual(calls[0][1], calls[1][1])

    def test_orphan_solver_prevents_reassignment_across_retries(self):
        h = host("h1")
        h["job_metas"]["light"] = dict(job="light", run_id="r", claim=SPEC["claim"], live=False, state="RUNNING")
        h["processes"] = [dict(ours=True, cmd="jobs/.pin.light.r.1/bbeam --mode collapse --name light --beam 100")]
        journal = Path.home() / ".local" / "state" / fleet.REMOTE_DIR / "launches.json"
        journal.parent.mkdir(parents=True)
        journal.write_text(json.dumps({"light": dict(host="h1", run_id="r", claim=SPEC["claim"])}))
        h["bins_ready"] = False  # only h2 can accept a new job
        hosts = ["h1", "h2"]

        def snapshot(names, **kw):
            return {"hosts": [h if h["reachable"] else dict(host="h1", reachable=False), host("h2")]}

        with patch.object(fleet, "probe_fleet", snapshot), \
                patch.object(fleet, "build_scheduled_job_specs", lambda: [SPEC]), \
                patch.object(fleet, "run_ssh", return_value=(0, "", "")) as send:
            for state in ("RUNNING", "STOPPED"):
                h["job_metas"]["light"]["state"] = state
                self.assertTrue(fleet.evaluate_host_job_status(SPEC, h)["live"])
                self.assertFalse(fleet.launch_safe_shards(hosts))
                h["reachable"] = False
                self.assertFalse(fleet.launch_safe_shards(hosts))
                self.assertEqual(json.loads(journal.read_text())["light"]["run_id"], "r")
                send.assert_not_called()
                h["reachable"] = True
            h["processes"].clear()
            self.assertTrue(fleet.launch_safe_shards(hosts))
            self.assertEqual(send.call_count, 1)
            self.assertEqual(json.loads(journal.read_text())["light"]["host"], "h2")

    def test_stop_excludes_delayed_ssh_before_any_metadata(self):
        lock, journal = fleet._controller_paths()
        record = dict(host="h1", run_id="r", claim=SPEC["claim"])
        fleet._save_dispatches(journal, {"light": record})

        def local(h, cmd):
            self.assertEqual(h, "h1")
            p = subprocess.run(["bash", "-c", cmd], cwd=self.base, capture_output=True, text=True, timeout=5)
            return p.returncode, p.stdout, p.stderr

        with patch.object(fleet, "run_ssh", side_effect=local) as send:
            with lock.open("a") as lf:
                fcntl.flock(lf, fcntl.LOCK_EX)
                self.assertFalse(fleet.stop_our_jobs(["h1"], lock_timeout_s=.02))
                send.assert_not_called()
            self.assertTrue(fleet.stop_our_jobs(["h1"]))
            self.assertTrue(fleet.stop_our_jobs(["h1"]))  # repeatable
        self.assertEqual(json.loads(journal.read_text()), {"light": record})
        rc, _ = fleet.locked_reserve_and_spawn(self.base, SPEC, "r", "unit", SLOT, self.fail, probe_fn=host)
        self.assertEqual(rc, 3)
        self.assertFalse(self.meta.exists())

    def test_surviving_solver_retains_full_reservation(self):
        h = host("h1")
        proc = dict(ours=True, affinity="6-7", cpu_pct=200., mem_pct=1.6,
                    cmd="jobs/.pin.light.r.1/bbeam --mode collapse --name light --beam 100")
        h.update(free_cores_est=6, processes=[proc], all_pinned_cores=[6, 7], mem_avail_kib=int(13.75 * (1 << 20)))
        m = dict(job="light", run_id="r", state="RUNNING", claim=SPEC["claim"], **SLOT)
        h["job_metas"]["light"] = m
        for live in (True, False):
            m["live"] = live
            self.assertEqual(fleet.compute_host_slot_budget(h)[2], [dict(cores=2, core_range="4-5", mem_gb=4)])
            allowed, reason = fleet.check_locked_launch_eligibility(
                h, dict(SPEC, id="other"), dict(cores=2, core_range="4-5", mem_gb=6))
            self.assertFalse(allowed)
            self.assertIn("4G", reason)

    def test_wrapper_exits_during_probe_and_leaves_solver(self):
        _, journal = fleet._controller_paths()
        fleet._save_dispatches(journal, {"light": dict(host="h1", run_id="r", claim=SPEC["claim"])})
        m = dict(job="light", state="STARTING", claim=SPEC["claim"], run_id="r", created_ts=time.time())
        self.meta.write_text(json.dumps(m))
        (self.base / "next").write_text(json.dumps(dict(m, state="RUNNING", pid=9999999, start_ticks=1)))
        ps = self.base / "ps"
        ps.write_text("""#!/bin/sh
case "$*" in *etime,args*)
    if test -f next; then
        mv next jobs/light.meta.json
        echo "765 50 0 00:01 $PWD/jobs/.pin.light.r.9999999/bbeam --mode collapse --name light --beam 100" > current
    else
        cat current
    fi
esac
""")
        ps.chmod(0o700)

        def local(h, cmd, timeout):
            p = subprocess.run(["bash", "-c", cmd], cwd=self.base, capture_output=True, text=True,
                               timeout=timeout, env={**os.environ, "PATH": str(self.base) + ":" + os.environ["PATH"]})
            return p.returncode, p.stdout, p.stderr

        with patch.object(fleet, "run_ssh", local):
            first = fleet.probe_host("h1", resources_only=True)
            after = fleet.probe_host("h1", resources_only=True)
            ps.write_text("#!/bin/sh\nexit 1\n")
            failed = fleet.probe_host("h1", resources_only=True)
        self.assertTrue(first["job_metas"]["light"]["live"])
        self.assertFalse(after["job_metas"]["light"]["live"])
        self.assertTrue(fleet._has_job_writer(after, "light"))
        self.assertTrue(failed["job_metas"]["light"]["writer_uncertain"])
        for h in (first, after, failed):
            state = {"hosts": [host("h2"), dict(h, proof_scan_complete=True)]}
            with patch.object(fleet, "probe_fleet", return_value=state), \
                    patch.object(fleet, "build_scheduled_job_specs", return_value=[SPEC]), \
                    patch.object(fleet, "run_ssh") as send:
                self.assertFalse(fleet.launch_safe_shards(["h2", "h1"]))
                send.assert_not_called()
                self.assertEqual(json.loads(journal.read_text())["light"]["run_id"], "r")

    def test_unavailable_host_means_incomplete_proof_scan(self):
        state = {"hosts": [host("h2"), dict(host="h1", reachable=False)]}
        self.assertEqual(fleet.select_jobs_for_launch([SPEC], state, 1), [])
        self.assertEqual(fleet.select_jobs_for_launch([SPEC], state, 1, rerun_finished=True), [SPEC])

    def test_delayed_stop_cannot_cancel_replacement_after_successful_retry(self):
        _, journal = fleet._controller_paths()
        fleet._save_dispatches(journal, {"light": dict(host="h1", run_id="old", claim=SPEC["claim"])})
        self.meta.write_text(json.dumps(dict(job="light", state="STARTING", run_id="old")))
        delayed = []

        def deliver(h, cmd):
            p = subprocess.run(["bash", "-c", cmd], cwd=self.base, capture_output=True, text=True, timeout=5)
            return p.returncode, p.stdout, p.stderr

        def disconnect(h, cmd):
            if cmd == fleet._stop_snapshot_script():
                return deliver(h, cmd)
            delayed.append(cmd)
            return 255, "", "disconnect"

        with patch.object(fleet, "run_ssh", disconnect):
            self.assertFalse(fleet.stop_our_jobs(["h1"]))
        with patch.object(fleet, "run_ssh", deliver):
            self.assertTrue(fleet.stop_our_jobs(["h1"]))
        self.assertEqual(json.loads(self.meta.read_text())["state"], "STOPPED")
        for state in ("STARTING", "RUNNING"):
            new = dict(job="light", state=state, run_id="fresh")
            self.meta.write_text(json.dumps(new))
            rc, out, err = deliver("h1", delayed[0])
            self.assertNotEqual(rc, 0)
            self.assertIn("changed runs", out, err)
            self.assertEqual(json.loads(self.meta.read_text()), new)

    def test_repeat_stop_after_wrapper_exits_does_not_signal_survivors(self):
        base = self.base.resolve()
        self.meta.write_text(json.dumps(dict(job="light", run_id="r", state="RUNNING",
                                             pid=100, pgid=100, start_ticks=77, base_dir=str(base))))
        exe = str(base / "bin/bbeam")
        procs = {pid: dict(pgid=100, start_ticks=77, cwd=str(base), cmd=exe + " --name light", exe=exe)
                 for pid in (100, 101)}
        sent = []

        def stop():
            return fleet.stop_host_jobs_local(base, proc_table=procs, killpg_fn=lambda group, _: sent.append(group))

        self.assertIn("sent SIGTERM", stop()[0])
        del procs[100]
        self.assertTrue(fleet.stop_failed(stop()))
        del procs[101]
        self.assertFalse(fleet.stop_failed(stop()))
        self.assertEqual(sent, [100])

    def test_damaged_reservation_refuses_new_work(self):
        self.meta.write_text("{truncated")

        def local(h, cmd, timeout):
            p = subprocess.run(["bash", "-c", cmd], cwd=self.base, capture_output=True, text=True, timeout=timeout)
            return p.returncode, p.stdout, p.stderr

        with patch.object(fleet, "run_ssh", local):
            h = fleet.probe_host("h1", resources_only=True)
        self.assertEqual(h["unreadable_reservations"], ["light.meta.json"])
        h.update(host("h1"), proof_scan_complete=True)
        h["processes"] = [dict(ours=True, affinity="6-7", mem_pct=1.6, cpu_pct=200.,
                               cmd="jobs/.pin.light.r.1/bbeam --mode collapse --name light --beam 100")]
        self.assertFalse(fleet.compute_host_slot_budget(h)[0])
        self.assertFalse(fleet.check_stage_host_guard(h)[0])
        self.assertFalse(fleet.check_locked_launch_eligibility(
            h, dict(SPEC, id="other"), dict(core_range="4-5", cores=2, mem_gb=6))[0])

    def test_failed_stage_with_surviving_scope_keeps_reservation(self):
        marker = self.jobs / ".stage_active.meta.json"
        with patch.object(fleet, "_scope_may_be_active", return_value=True):
            self.assertEqual(fleet.run_locked_stage_session(
                self.base, self.base / "new", "gemini-a631-stage-1", "", probe_fn=host, runner_fn=lambda _: 137), 137)
        self.assertEqual(json.loads(marker.read_text())["unit"], "gemini-a631-stage-1")

    def test_absent_or_invalid_run_ids_never_select_a_replacement(self):
        base = self.base.resolve()
        exe = str(base / "bin/bbeam")
        procs = {102: dict(pgid=102, start_ticks=45, cwd=str(base), cmd=exe + " --name light", exe=exe)}
        signals = []
        for rid in (None, "", " ", 0, False, [], "../bad"):
            old = dict(job="light", state="RUNNING", pid=101, pgid=101, start_ticks=44, base_dir=str(base))
            if rid is not None:
                old["run_id"] = rid
            self.meta.write_text(json.dumps(old))
            seen = json.loads(subprocess.check_output(["bash", "-c", fleet._stop_snapshot_script()], timeout=5))
            self.assertNotIn("light", seen)
            for phase in ("STARTING", "RUNNING"):
                new = dict(old, state=phase, pid=102, pgid=102, start_ticks=45)
                self.meta.write_text(json.dumps(new))
                # Even a stale client that sent the malformed ID cannot make it a match.
                for observed, journal in ((seen, {}), ({"light": rid}, {"light": rid})):
                    msgs = fleet.stop_host_jobs_local(
                        base, observed=observed, dispatches=journal, proc_table=procs,
                        killpg_fn=lambda group, _: signals.append(group), stop_unit_fn=self.fail)
                    self.assertTrue(fleet.stop_failed(msgs))
                    self.assertEqual(json.loads(self.meta.read_text()), new)
        self.assertEqual(signals, [])
        self.assertFalse(list(self.jobs.glob("*.spec.json")))

    def test_active_reservations_require_full_limits(self):
        h = host("h1")
        slot = dict(core_range="4-5", cores=2, mem_gb=6)
        for jid, extra in (("light", dict(state="RUNNING", live=True)),
                           ("light", dict(state="STOPPED", live=False, writer_uncertain=True)),
                           ("__stage__", dict(state="STARTING", live=True))):
            m = dict(job=jid, run_id="r", **extra, **SLOT)
            h["job_metas"] = {jid: m}
            self.assertEqual(fleet.compute_host_unsplit_capacity(h)[2]["mem_cap_gb"], 5)
            for field, invalid in (
                ("mem_gb", (None, 0, 1, -3, "3", "bad", True, 3.5, float("nan"), float("inf"), 10**80)),
                ("core_range", (None, "", 7, "6", "6-8", "6-7,8", "6-7,6", "7-6", "6-7,", "6-7,no")),
            ):
                for value in invalid:
                    with self.subTest(jid=jid, state=m["state"], field=field, value=value):
                        if value is None:
                            m.pop(field, None)
                        else:
                            m[field] = value
                        ok, reason, _ = fleet.compute_host_slot_budget(h)
                        self.assertFalse(ok)
                        self.assertIn(".stage_active.meta.json" if jid == "__stage__" else "light.meta.json", reason)
                        self.assertFalse(fleet.check_stage_host_guard(h)[0])
                        self.assertFalse(fleet.check_locked_launch_eligibility(h, dict(SPEC, id="other"), slot)[0])
                m[field] = SLOT[field]

    def test_missing_limit_in_valid_json_keeps_status_but_refuses_allocation(self):
        h = host("h1")
        h["processes"] = [dict(ours=True, affinity="6-7", mem_pct=1.6, cpu_pct=200.,
                               cmd="jobs/.pin.light.r.1/bbeam --mode collapse --name light --beam 100")]
        m = dict(job="light", state="RUNNING", run_id="r", core_range="6-7", live=False)
        h["job_metas"] = {"light": m}
        for records in ({}, {"light": m}, {"light": dict(m, mem_gb=float("nan"))}):
            output = json.dumps(dict(h, job_metas=records, staged=True, load1=0))
            with patch.object(fleet, "run_ssh", return_value=(0, output, "")), \
                    patch.object(fleet, "_probe_proofs", return_value=dict(verified_certs=[{"job": "other"}],
                                                                         proof_scan_complete=True)):
                snapshot = fleet.probe_host("h1")
            self.assertTrue(snapshot["reachable"])
            self.assertEqual(snapshot["verified_certs"], [{"job": "other"}])
            self.assertEqual(snapshot["unreadable_reservations"], ["light.meta.json"])
            json.dumps(snapshot, allow_nan=False)
            self.assertFalse(fleet.compute_host_slot_budget(snapshot)[0])
            self.assertFalse(fleet.check_stage_host_guard(snapshot)[0])
            self.assertFalse(fleet.check_locked_launch_eligibility(
                snapshot, dict(SPEC, id="other"), dict(core_range="4-5", cores=2, mem_gb=6))[0])
        m["mem_gb"] = 3
        self.assertEqual(fleet.compute_host_unsplit_capacity(h)[2]["mem_cap_gb"], 5)

    def test_partial_install_stop(self):
        self.meta.write_text(json.dumps(dict(job="light", state="RUNNING", run_id="live")))
        pending = self.jobs / "queued.meta.json"
        pending.write_text(json.dumps(dict(job="queued", state="STARTING", run_id="queued1")))

        def local(h, cmd):
            r = subprocess.run(["bash", "-c", cmd], cwd=self.base, capture_output=True, text=True, timeout=5)
            if cmd != fleet._stop_snapshot_script():
                self.assertIn("INDETERMINATE", r.stdout, r.stderr)
            return r.returncode, r.stdout, r.stderr

        with patch.object(fleet, "run_ssh", local):
            self.assertFalse(fleet.stop_our_jobs(["mock"]))
        self.assertEqual(json.loads(self.meta.read_text())["state"], "RUNNING")
        self.assertEqual(json.loads(pending.read_text())["state"], "STOPPED")

    def test_no_overwrite_on_id_reuse(self):
        shutil.copytree(ROOT / "verifier", self.base / "verifier")
        proof = "MODE: COLLAPSE\nStart (len 5): aaaaa\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\n"
        sp = dict(SPEC, solver_argv_base=[sys.executable, "-c", f"print({proof!r})"])
        run = fleet.run_verified_job_lifecycle
        self.assertEqual(run(self.base, sp, "r", 1), 0)
        files = [self.meta, *sorted((self.base / "certs").iterdir())]
        before = [f.read_bytes() for f in files]
        self.assertEqual(run(self.base, dict(sp, claim=dict(sp["claim"], target="bbbbb")), "r", 1), 3)
        rc, _ = fleet.locked_reserve_and_spawn(self.base, sp, "r", "u", SLOT, self.fail,
                                              rerun_finished=True, probe_fn=host)
        self.assertEqual(rc, 3)
        self.assertEqual([f.read_bytes() for f in files], before)

    def test_trie_bounds(self):
        for p in (0, 2, 7, 3.5, True):
            raw = dict(id="p", mode="bidir-eq", lhs="aab" * 5, rhs="", light_only=True,
                       max_root_len=2, max_trie_p=p)
            with self.assertRaisesRegex(ValueError, "max_trie_p"):
                fleet.build_scheduled_job_specs(dict(split_finiteness_jobs=[raw], j2_jobs=[]), hww=object())

    def test_lost_stage_coordinator(self):
        unit = "gemini-a631-stage-123"
        for state, busy in (("active", True), ("activating", True), ("inactive", False)):
            with patch.object(fleet.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, state)):
                self.assertEqual(fleet._scope_may_be_active(unit), busy)
        with patch.object(fleet.subprocess, "run", side_effect=OSError):
            self.assertTrue(fleet._scope_may_be_active(unit))
        h = host("h1")
        h.update(ci_runner_active=True, nproc=48, free_cores_est=42, all_pinned_cores=[46, 47])
        h["job_metas"]["__stage__"] = dict(unit=unit, state="STARTING", live=True,
                                           core_range="46-47", mem_gb=4)
        self.assertEqual(fleet.compute_host_unsplit_capacity(h)[2]["budget_cores"], 6)
        self.assertFalse(fleet.check_stage_host_guard(h)[0])
        marker = self.jobs / ".stage_active.meta.json"
        marker.write_text("untouched")
        self.assertEqual(fleet.run_locked_stage_session(
            self.base, self.base / "new", "u", "", probe_fn=lambda _: h, runner_fn=self.fail), 3)
        self.assertEqual(marker.read_text(), "untouched")


    def test_disconnect_before_remote_reservation(self):
        def local(h, cmd, timeout):
            result = subprocess.run(["bash", "-c", cmd], cwd=self.base, capture_output=True,
                                    text=True, timeout=timeout)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.returncode, result.stdout, result.stderr

        # The snapshot missed a new reservation. The lock holder sees it and refuses to fence it.
        self.meta.write_text(json.dumps(dict(job="light", state="STARTING", created_ts=time.time(), run_id="new")))
        with patch.object(fleet, "run_ssh", local):
            self.assertFalse(fleet._confirm_missing_run("h1", "light", "new"))
            self.assertTrue(fleet._confirm_missing_run("h1", "light", "missing"))
            self.assertTrue(fleet._confirm_missing_run("h1", "light", "missing"))
        rc, _ = fleet.locked_reserve_and_spawn(self.base, SPEC, "missing", "u", SLOT, self.fail, probe_fn=host)
        self.assertEqual(rc, 3)
        self.assertEqual(json.loads(self.meta.read_text())["run_id"], "new")
        # A stale snapshot of STARTING must never win over a worker that claimed the lock first.
        h = host("h1")
        h["job_metas"]["light"] = dict(run_id="new", state="STARTING", live=False, claim=SPEC["claim"])
        records = {"light": dict(host="h1", run_id="new", claim=SPEC["claim"])}
        with patch.object(fleet, "run_ssh", local):
            self.meta.write_text(json.dumps(dict(run_id="new", state="RUNNING")))
            self.assertTrue(fleet._pending_jobs(records, {"hosts": [h]}))
            self.assertIn("light", records)
            self.meta.write_text(json.dumps(dict(run_id="new", state="STARTING", created_ts=1.0)))
            self.assertFalse(fleet._pending_jobs(records, {"hosts": [h]}))
            self.assertFalse(records)
        self.assertEqual(json.loads(self.meta.read_text())["state"], "LAUNCH_EXPIRED_REVOKED")

    def test_interrupted_dispatch_is_durable(self):
        def snapshot(hosts, **kw):
            return {"hosts": [host(name) for name in hosts]}

        with patch.object(fleet, "probe_fleet", snapshot), \
                patch.object(fleet, "build_scheduled_job_specs", lambda: [SPEC]), \
                patch.object(fleet, "run_ssh", side_effect=KeyboardInterrupt) as send:
            with self.assertRaises(KeyboardInterrupt):
                fleet.launch_safe_shards(["h1"])
            self.assertFalse(fleet.launch_safe_shards(["h2"]))
            self.assertEqual(send.call_count, 1)

    def test_remote_wrapper_distinguishes_refusal_from_interruption(self):
        # Exercise the actual quoted shell command, with the system tools and worker replaced locally.
        stage = self.base / "fleet"
        stage.mkdir()
        for name in ("systemd-run", "loginctl", "setsid"):
            tool = self.base / name
            tool.write_text("#!/bin/sh\nexit 0\n")
            tool.chmod(0o700)
        env = dict(os.environ, PATH=str(self.base) + os.pathsep + os.environ["PATH"])
        cmd = fleet.build_remote_launch_command("light", "r", "u", SLOT, SPEC)
        for action, expected in (("return 3, 'refused'", 43), ("raise OSError('lost')", 1)):
            (stage / "fleet.py").write_text(
                "def locked_reserve_and_spawn(*args, **kwargs):\n"
                "    assert 0 < kwargs['launch_timeout_s'] <= 20\n"
                f"    {action}\n"
            )
            p = subprocess.run(["bash", "-c", cmd], env=env, text=True, capture_output=True, timeout=5)
            self.assertEqual(p.returncode, expected, p.stderr)


if __name__ == "__main__":
    unittest.main()
