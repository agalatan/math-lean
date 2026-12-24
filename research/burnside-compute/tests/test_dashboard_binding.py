"""[codex-8e3d] Local run, proof and search bindings in both dashboard views (#810)."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import threading
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dashboard"))
import dashboard  # noqa: E402

JOB = "fin_Eplus_split21"
CLAIM = {"mode": "bidir-eq", "lhs": "aaaaa", "rhs": ""}
SIG = {"beam": 4, "claim": CLAIM, "engine_version": "test-version"}


def host(name="big", phase="VERIFIED", **meta):
    m = {"job": JOB, "run_id": "r2", "state": phase, "claim": CLAIM, "search_sig": SIG,
         "live": phase in ("STARTING", "RUNNING"), **meta}
    t = {"job": JOB, "mode": "bidir-eq", "run_id": "r2", "step": 29, "max_steps": 60,
         "status": "RUNNING" if m["live"] else "SOLVED", "min_len": 7, "cur_len": 7}
    return {"host": name, "reachable": True, "bins_ready": True, "nproc": 8, "free_cores_est": 8,
            "load1": 0.1, "mem_total_gb": 16, "mem_avail_gb": 10, "processes": [],
            "job_metas": {JOB: m}, "telemetry": [t], "verified_certs": []}


def proof(run_id):
    return {"job": JOB, "run_id": run_id, "claim": CLAIM, "file": f"{run_id}.proof.json",
            "summary": "ACCEPTED [BIDIR_EQ]", "proof_meta_bound": True}


def snapshot(*hosts):
    # Exercise the actual API response without probing machines or rebuilding the mathematical catalog.
    cache = dashboard.DashboardStateCache.__new__(dashboard.DashboardStateCache)
    cache._lock = threading.Lock()
    cache._last_poll = time.time()
    cache._cached_fleet = {"timestamp": "now", "hosts": hosts, "total_hourly_usd": 0,
                           "total_monthly_usd": 0, "total_cost_so_far_usd": 0}
    cache.manifest_claims = {JOB: CLAIM}
    cache.manifest_jobs = [{"id": JOB, "mode": CLAIM["mode"]}]
    cache.scheduled_specs = [{"id": JOB, "claim": CLAIM, "search_sig": SIG}]
    cache.math_summary = {
        "sos": {"current_certified_rho": 16 / 3, "baseline_lambda_exact": "16/3",
                "target_threshold_twelve": 5.061238, "remaining_gap": 0.272095},
        "tnet": {"s1_count": 1, "split_count": 8, "j2_count": 3},
        "dag": {"num_pc_actor_memberships": 33, "shortest_8_pc_actor_rows": [{}]},
    }
    return cache.get_state(max_age=float("inf"))


class DashboardBindingTest(unittest.TestCase):
    def test_retained_proof_does_not_verify_damaged_retry(self):
        h = host()
        h["verified_certs"] = [proof("r1")]
        st = snapshot(h)
        self.assertTrue(st["job_eval"][JOB]["verified"])
        self.assertEqual(st["search_view"]["by_job"][JOB]["status"], "UNVERIFIED")
        text = dashboard.render_terminal_snapshot(st)
        self.assertIn("VERIFIED CERTIFICATE: r1.proof.json", text)
        self.assertIn("UNVERIFIED step 29/60", text)
        self.assertIn("prior verified proof kept", text)
        self.assertEqual(dashboard.classify_job_display_state(h["telemetry"][0], None, proof("r1"), CLAIM),
                         "UNVERIFIED_HIT")

    def test_active_proof_selected_in_either_order_and_with_legacy_telemetry(self):
        h = host()
        del h["telemetry"][0]["run_id"]
        for ids in (("r1", "r2"), ("r2", "r1")):
            h["verified_certs"] = [proof(r) for r in ids]
            st = snapshot(h)
            self.assertEqual(st["search_view"]["proofs"][JOB]["run_id"], "r2")
            self.assertEqual(st["search_view"]["by_job"][JOB]["status"], "VERIFIED")
            self.assertIn("step 29/60", dashboard.render_terminal_snapshot(st))

    def test_reverted_claim_or_stale_signature_withholds_retry_metrics(self):
        for changed in ({"claim": {"mode": "collapse", "target": "bbbbb"}},
                        {"search_sig": dict(SIG, beam=8)}, {"search_sig": None},
                        {"solver_binary_version": "old-version"}):
            h = host(**changed)
            h["verified_certs"] = [proof("r1")]
            st = snapshot(h)
            self.assertEqual(st["search_view"]["proofs"][JOB]["run_id"], "r1")
            self.assertNotIn(JOB, st["search_view"]["by_job"])
            self.assertNotIn("step 29", dashboard.render_terminal_snapshot(st))

    def test_initializing_and_mismatched_progress(self):
        for phase, mismatch in (("STARTING", {}), ("RUNNING", {"run_id": "r1"}),
                                ("RUNNING", {"mode": "collapse"}), ("RUNNING", {"metric": "word_len"}),
                                ("RUNNING", {"step": "invalid"})):
            h = host(phase=phase)
            h["telemetry"][0].update(mismatch)
            row = snapshot(h)["search_view"]["by_job"][JOB]
            self.assertEqual(row["status"], phase)
            self.assertIsNone(row["progress"])

    def test_live_stale_writer_does_not_supply_current_host_metrics(self):
        old = host("big", "RUNNING", search_sig=dict(SIG, beam=128))
        current = host("mega", "FINISHED_NO_HIT")
        current["telemetry"] = []
        for order in ((old, current), (current, old)):
            st = snapshot(*order)
            view = st["search_view"]
            self.assertTrue(st["job_eval"][JOB]["live"])  # Still occupies the writer slot.
            self.assertTrue(view["by_host"]["big"][0]["busy"])
            self.assertEqual(view["by_job"][JOB]["host"], "mega")
            self.assertEqual(view["by_job"][JOB]["status"], "NO_HIT")
            self.assertIsNone(view["by_job"][JOB]["progress"])
            self.assertNotIn("step 29", dashboard.render_terminal_snapshot(st))

    def test_incomplete_probe_keeps_current_evidence(self):
        h = host(phase="RUNNING")
        h.update(proof_scan_complete=False, proof_scan_error="deadline")
        text = dashboard.render_terminal_snapshot(snapshot(h))
        self.assertIn("INCOMPLETE PROOF SCAN (deadline)", text)
        self.assertIn("step 29/60", text)
        self.assertIn("min_sampled_gap=7", text)

    @unittest.skipUnless(shutil.which("node"), "optional browser-script smoke test needs Node")
    def test_projected_distance_needs_the_current_guide(self):
        from unittest.mock import patch
        claim = {"mode": "bidir-conj", "target": "bbbbb", "target_b": ""}
        sig = dict(SIG, claim=claim, light_meet="0123401234")
        with patch.dict(globals(), JOB="test_guide", CLAIM=claim, SIG=sig):
            h = host(phase="RUNNING")
            t = h["telemetry"][0]
            t.update(mode="bidir-conj", light_meet="0123401234", meet_front_a=0, meet_front_b=2)
            st = snapshot(h)
            self.assertIn("projected=0123401234 left/right=0/2", dashboard.render_terminal_snapshot(st))
            nodes = self.refresh_nodes(st)
            for section in ("running-tbody", "all-searches-tbody"):
                self.assertIn("projected distance to 0123401234 (left/right) 0/2",
                              nodes[section]["innerHTML"])
            with patch.dict(t, meet_front_b=16):
                self.assertIsNotNone(snapshot(h)["search_view"]["by_job"][JOB]["progress"])
            for k, bad in (("fold_conj", True), ("fold_conj", 0), ("meet_front_b", 17),
                           ("light_meet", "0123401233"), ("meet_front_a", True),
                           ("meet_front_b", -1)):
                with patch.dict(t, {k: bad}):
                    self.assertIsNone(snapshot(h)["search_view"]["by_job"][JOB]["progress"])
            t["fold_conj"] = sig["fold_conj"] = True
            folded = snapshot(h)
            self.assertIn("0123401234 or its θ image", dashboard.render_terminal_snapshot(folded))
            self.assertIn("0123401234 or its θ image",
                          self.refresh_nodes(folded)["running-tbody"]["innerHTML"])
            sig["light_meet"] = "10221411301002322011102"
            self.assertIsNone(snapshot(h)["search_view"]["by_job"][JOB]["progress"])
            t.update(light_meet=sig["light_meet"], meet_front_a=1284)
            full = snapshot(h)
            self.assertIn("penalty for 10221411301002322011102", dashboard.render_terminal_snapshot(full))
            self.assertIn("guide penalty for 10221411301002322011102",
                          self.refresh_nodes(full)["running-tbody"]["innerHTML"])
            t.update(meet_front_a=1285)
            self.assertIsNone(snapshot(h)["search_view"]["by_job"][JOB]["progress"])

    @unittest.skipUnless(shutil.which("node"), "optional browser-script smoke test needs Node")
    def test_excursion_progress(self):
        from unittest.mock import patch
        claim = {"mode": "collapse", "target": "aaaaa"}
        sig = dict(SIG, claim=claim, excursion=True, zeta=0)
        with patch.dict(globals(), JOB="j2_excursion_210", CLAIM=claim, SIG=sig):
            h = host(phase="RUNNING")
            h["telemetry"][0].update(mode="collapse", beam_peak=210, goal_len=105)
            st = snapshot(h)
            self.assertIn("beam_peak=210 goal=105", dashboard.render_terminal_snapshot(st))
            nodes = self.refresh_nodes(st)
            for section in ("running-tbody", "all-searches-tbody"):
                self.assertIn("longest retained 210, target now 105", nodes[section]["innerHTML"])

    @unittest.skipUnless(shutil.which("node"), "optional browser-script smoke test needs Node")
    def test_finished_search_retains_measured_peak_only(self):
        from unittest.mock import patch
        claim = {"mode": "collapse", "target": "aaaaa"}
        sig = dict(SIG, claim=claim, excursion=True, zeta=0, max_len=210)
        with patch.dict(globals(), JOB="j2_excursion_210", CLAIM=claim, SIG=sig):
            h = host(phase="FINISHED_NO_HIT")
            t = h["telemetry"][0]
            t.update(mode="collapse", status="FINISHED_NO_HIT", step=90, max_steps=90,
                     max_len=210, beam_peak=206, goal_len=0, min_len=42, cur_len=46)
            queue = self.refresh_nodes(snapshot(h))["all-searches-tbody"]["innerHTML"]
            self.assertIn("finished, no proof", queue)
            self.assertIn("longest retained 206", queue)
            self.assertNotIn("target now", queue)
            del t["beam_peak"]
            queue = self.refresh_nodes(snapshot(h))["all-searches-tbody"]["innerHTML"]
            self.assertNotIn("longest retained", queue)
            self.assertNotIn("target now", queue)

        h = host(phase="FINISHED_NO_HIT")
        h["telemetry"][0].update(status="FINISHED_NO_HIT", beam_peak=206, goal_len=0)
        queue = self.refresh_nodes(snapshot(h))["all-searches-tbody"]["innerHTML"]
        self.assertIn("smallest sampled leader gap 7", queue)
        self.assertNotIn("longest retained", queue)
        self.assertNotIn("target now", queue)

    @unittest.skipUnless(shutil.which("node"), "optional browser-script smoke test needs Node")
    def test_real_refresh_function_uses_bound_status_and_counts(self):
        old = host("big", "RUNNING", claim={"mode": "collapse", "target": "bbbbb"})
        old.update(proof_scan_complete=False, proof_scan_error="budget expired")
        current = host("mega")
        current["verified_certs"] = [proof("r1")]
        st = snapshot(old, current)
        nodes = self.refresh_nodes(st)
        self.assertIn("0 current search workers", nodes["answers-box"]["innerHTML"])
        self.assertIn("budget expired", nodes["machines-cards"]["innerHTML"])
        self.assertNotIn("step 29", nodes["running-tbody"]["innerHTML"])
        queue = nodes["all-searches-tbody"]["innerHTML"]
        self.assertIn("retained proof", queue)
        self.assertIn("run r1", queue)
        self.assertIn("run r2: UNVERIFIED", queue)
        self.assertNotIn("smallest sampled leader gap", queue)

    def refresh_nodes(self, st):
        js = dashboard.HTML_PAGE.split("<script>", 1)[1].split("\nrefresh();", 1)[0]
        harness = """
const st = JSON.parse(require("fs").readFileSync(0, "utf8"));
const nodes = {};
const document = { getElementById(id) { return nodes[id] || (nodes[id] = {style:{}}); } };
const fetch = async () => ({json: async () => st});
console.error = e => { throw e; };
refresh().then(() => console.log(JSON.stringify(nodes)));
"""
        result = subprocess.run(["node", "-e", js + harness], text=True, input=json.dumps(st),
                                capture_output=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    @unittest.skipUnless(shutil.which("node"), "optional browser-script smoke test needs Node")
    def test_running_filter_keeps_live_retry_of_proved_claim(self):
        # [claude-7c94, #843] Run r2 is live while r1 already proves the claim: the row
        # must count as running and match the Running filter, and still show the r1 proof.
        h = host(phase="RUNNING")
        h["verified_certs"] = [proof("r1")]
        nodes = self.refresh_nodes(snapshot(h))
        queue = nodes["all-searches-tbody"]["innerHTML"]
        self.assertIn('data-state="proof" data-live="1"', queue)
        self.assertIn("retained proof", queue)
        self.assertIn("run r1", queue)
        self.assertIn('data-running="1"', queue)
        self.assertNotIn("nm-running", queue)
        self.assertIn("nm-queued", queue)
        self.assertIn('<div class="n">1</div><div class="l">running</div>', nodes["answers-box"]["innerHTML"])
        self.assertIn('<div class="n">1</div><div class="l">with a proof</div>', nodes["answers-box"]["innerHTML"])
        self.assertIn("1 current search workers", nodes["answers-box"]["innerHTML"])

    @unittest.skipUnless(shutil.which("node"), "optional browser-script smoke test needs Node")
    def test_proof_row_shows_live_retry_on_another_host(self):
        # [claude-7c94, #843] r1 is verified on mega while r2 runs on big. The proof row keeps the
        # certificate bound to mega/r1 and also names the live attempt, in either host order.
        for order in (0, 1):
            live = host("big", phase="RUNNING")
            done = host("mega", phase="VERIFIED", run_id="r1")
            done["telemetry"][0]["run_id"] = "r1"
            done["verified_certs"] = [proof("r1")]
            hosts = (live, done) if order == 0 else (done, live)
            nodes = self.refresh_nodes(snapshot(*hosts))
            queue = nodes["all-searches-tbody"]["innerHTML"]
            self.assertIn("verified (mega, run r1)", queue)
            self.assertIn("new attempt running (big)", queue)
            self.assertIn("Live attempt on big, run r2: step 29 of 60", queue)
            self.assertIn('data-state="proof" data-live="1"', queue)

    @unittest.skipUnless(shutil.which("node"), "optional browser-script smoke test needs Node")
    def test_empty_manifest_says_so(self):
        st = snapshot(host())
        st["manifest_jobs"] = []
        queue = self.refresh_nodes(st)["all-searches-tbody"]["innerHTML"]
        self.assertIn("The manifest lists no search.", queue)
        self.assertNotIn("nomatch", queue)


if __name__ == "__main__":
    unittest.main()
