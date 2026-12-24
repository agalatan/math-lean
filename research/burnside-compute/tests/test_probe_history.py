"""[codex-8e3d] Resource discovery and bounded independent proof replay for task #810."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fleet"))
import fleet  # noqa: E402


class ProbeHistoryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        home = patch.dict(os.environ, HOME=tmp.name)
        home.start()
        self.addCleanup(home.stop)
        self.base = Path(tmp.name) / fleet.REMOTE_DIR
        self.verifier = self.base / "verifier" / "verify_cert.py"
        self.verifier.parent.mkdir(parents=True)
        shutil.copyfile(ROOT / "verifier" / "verify_cert.py", self.verifier)

    def publish(self, job, rid, letter="a"):
        word = letter * 5
        raw = f"MODE: COLLAPSE\nStart (len 5): {word}\n  Turn 1: rot=0, mult by ({letter})^-5 -> len 0\n"
        spec = dict(
            id=job,
            claim=dict(mode="collapse", target=word, max_root_len=5),
            solver_argv_base=[sys.executable, "-c", f"print({raw!r})"],
        )
        self.assertEqual(fleet.run_verified_job_lifecycle(self.base, spec, rid, 1), 0)
        return spec

    def test_duplicates_are_replayed_once_per_probe_with_independent_bindings(self):
        spec = self.publish("light", "r1")
        self.publish("light", "r2")
        self.publish("light", "r3")
        self.publish("other", "r4", "b")
        claims = {"light": spec["claim"]}
        # An upgrade still needs to replay both intact records with the current verifier.
        self.verifier.rename(self.base / "checker.py")
        self.verifier.write_text(
            "import runpy\n"
            "with open('calls.txt', 'a') as f: f.write('x')\n"
            "runpy.run_path('checker.py', run_name='__main__')\n"
        )
        (self.base / "certs/light.r2.cert").write_bytes(b"")
        host = fleet.probe_fleet(["local"], manifest_claims=claims)["hosts"][0]
        self.assertTrue(host["proof_scan_complete"], host.get("proof_scan_error"))
        self.assertEqual({c["run_id"] for c in host["verified_certs"]}, {"r1", "r3"})
        self.assertEqual((self.base / "calls.txt").read_text(), "x")
        # A cache hit for one claim cannot stand in for the same bytes under another claim.
        path = self.base / "certs/light.r1.proof.json"
        record = json.loads(path.read_text())
        record["claim"]["target"] = record["meta"]["claim"]["target"] = "bbbbb"
        record["verifier_argv"] = fleet.verifier_argv_from_claim(record["claim"])
        path.write_text(json.dumps(record))
        host = fleet.probe_host("local")
        self.assertEqual({c["run_id"] for c in host["verified_certs"]}, {"r3", "r4"})
        self.assertEqual((self.base / "calls.txt").read_text(), "xxxx")

    def test_recover_valid_pointer_without_overwriting_damaged_proof(self):
        spec = self.publish("light", "r1")
        bad = self.base / "certs/light.r1.proof.json"
        bad.write_text("{}")
        failed = dict(spec, solver_argv_base=[sys.executable, "-c", "raise SystemExit(2)"])
        self.assertEqual(fleet.run_verified_job_lifecycle(self.base, failed, "r2", 1), 2)
        self.assertEqual(bad.read_text(), "{}")
        # Even a new proof of a different claim can now replace the active pointer safely.
        self.publish("light", "r3", "b")
        snapshot = fleet.probe_fleet(["local"], manifest_claims={"light": spec["claim"]})
        proofs = snapshot["hosts"][0]["verified_certs"]
        self.assertEqual([(v["run_id"], v["file"]) for v in proofs], [("r1", "light.r1.recovery.json")])
        self.assertEqual(fleet.select_jobs_for_launch([spec], snapshot, 1), [])
        (self.base / "certs/light.r1.cert").write_bytes(b"")
        self.assertFalse(fleet.probe_host("local", manifest_claims={"light": spec["claim"]})["verified_certs"])

    def test_partial_replay_keeps_resource_snapshot_and_previous_result(self):
        a = self.publish("a", "r1")
        b = self.publish("b", "r2", "b")
        tel = self.base / "telemetry/a.jsonl"
        tel.write_text(json.dumps(dict(job="a", status="SOLVED", step=3)))
        claims = {"a": a["claim"], "b": b["claim"]}
        # Both records are genuine. Delay the second replay beyond the whole probe budget.
        self.verifier.rename(self.base / "checker.py")
        self.verifier.write_text(
            "import runpy, sys, time\n"
            "if 'bbbbb' in sys.argv: time.sleep(10)\n"
            "runpy.run_path('checker.py', run_name='__main__')\n"
        )
        host = fleet.probe_host("local", manifest_claims=claims, timeout_s=2.0)
        self.assertTrue(host["reachable"])
        self.assertIn("free_cores_est", host)
        self.assertEqual(host["telemetry"][0]["run_id"], "r1")
        self.assertFalse(host["proof_scan_complete"])
        self.assertIn("budget", host["proof_scan_error"])
        self.assertEqual([c["run_id"] for c in host["verified_certs"]], ["r1"])
        state = {"hosts": [host, {"host": "other", "reachable": True}]}
        self.assertEqual(fleet.select_jobs_for_launch([a, b], state, 2), [])
        self.assertEqual(fleet.select_jobs_for_launch([b], state, 1, rerun_finished=True), [b])
        ok, reason = fleet.check_locked_launch_eligibility(host, b, {})
        self.assertFalse(ok)
        self.assertIn("proof scan incomplete", reason)

    def test_history_transport_error_is_separate_from_resource_discovery(self):
        self.publish("light", "r1")
        tel = self.base / "telemetry/light.jsonl"
        tel.write_text(json.dumps(dict(job="light", status="SOLVED", run_id="obsolete")))
        run_local = fleet.run_ssh

        def failed_history(host, cmd, timeout):
            if "_scan_proof_history" in cmd:
                raise subprocess.TimeoutExpired("probe", timeout)
            return run_local(host, cmd, timeout=timeout)

        with patch.object(fleet, "run_ssh", side_effect=failed_history) as invoke:
            host = fleet.probe_host("local")
            self.assertTrue(host["reachable"])
            self.assertEqual(host["job_metas"]["light"]["run_id"], "r1")
            self.assertEqual(host["telemetry"], [])
            self.assertFalse(host["proof_scan_complete"])
            self.assertEqual(host["verified_certs"], [])
            self.assertEqual(invoke.call_count, 2)
            invoke.reset_mock()
            self.assertTrue(fleet.probe_host("local", resources_only=True)["reachable"])
            self.assertEqual(invoke.call_count, 1)


if __name__ == "__main__":
    unittest.main()
