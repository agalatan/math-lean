"""Exercise the actual workflow decision and the two /land guard inputs."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
import unittest

import pr_gate

ROOT = Path(__file__).resolve().parents[1]
CHECK = (ROOT / ".github/workflows/check.yml").read_text()
LAND = (ROOT / ".github/workflows/land.yml").read_text()
READY = (ROOT / "scripts/land_ready.sh").read_text()


class ResultsTest(unittest.TestCase):
    def setUp(self):
        self.results = {name: {"result": "success"} for name in ("route", "repo", "unit", "lean", "tex")}
        self.results["route"]["outputs"] = {"lean": '["group-betti"]', "tex": '["template"]'}

    def gate(self, ok, topic_push=False):
        gate = CHECK.split("\n  gate:\n", 1)[1].split("\n  finish:\n", 1)[0]
        self.assertIn("needs: [route, repo, unit, lean, tex]", gate)
        self.assertIn("always()", gate)
        body = gate.split("python3 - <<'PY'\n", 1)[1].split("\n          PY", 1)[0]
        proc = subprocess.run([sys.executable, "-c", textwrap.dedent(body)], capture_output=True, text=True,
                              env=dict(os.environ, RESULTS=json.dumps(self.results), TOPIC_PUSH=str(topic_push).lower()))
        self.assertEqual(proc.returncode == 0, ok, (self.results, proc.stdout, proc.stderr))

    def test_scoped_skip(self):
        self.gate(True)
        for job in ("lean", "tex"):
            self.results["route"]["outputs"][job] = "[]"
            self.results[job]["result"] = "skipped"
            self.gate(True)
        self.results["unit"]["result"] = "skipped"
        self.gate(False)
        self.gate(True, topic_push=True)

    def test_failed_cancelled_skipped_or_missing_job(self):
        for name in self.results.copy():
            original = self.results.pop(name)
            with self.subTest(missing=name):
                self.gate(False)
            for result in ("failure", "cancelled", "skipped"):
                self.results[name] = dict(original, result=result)
                with self.subTest(job=name, result=result):
                    self.gate(False)
            self.results[name] = original

    def test_missing_or_malformed_routing(self):
        for scope in ("", "false", "{}", "bad"):
            self.results["route"]["outputs"]["lean"] = scope
            self.results["lean"]["result"] = "skipped"
            self.gate(False)

    def test_wiring(self):
        self.assertIn("pull_request:\n    branches: [master]", CHECK)
        self.assertIn("push:\n    branches: ['**']", CHECK)
        unit = CHECK.split("\n  unit:\n", 1)[1].split("\n  gate:\n", 1)[0]
        self.assertIn("github.event_name != 'push' || github.ref_name == 'master'", unit)
        self.assertIn("bash research/burnside-compute/selftest.sh", unit)
        self.assertIn("node --version", unit)
        self.assertIn("scripts/ci_merge.sh", unit)
        self.assertNotIn("continue-on-error", unit)
        self.assertIn("needs.gate.result == 'success'", CHECK.split("\n  finish:\n", 1)[1])
        self.assertIn("git merge-base --is-ancestor", CHECK)
        self.assertEqual(CHECK.count("ref: ${{ needs.route.outputs.revision }}"), 4)
        self.assertLess(LAND.index("scripts/pr_gate.py"), LAND.index("gh workflow run check.yml"))
        push = READY.index("git push origin merge-candidate:master")
        for marker in ('scripts/pr_gate.py "$PR"', "scripts/pr_gate.py --candidate", 'context="PR gate"'):
            self.assertLess(READY.index(marker), push)
        self.assertIn('gh workflow run check.yml --ref master -f before="$base" -f after="$merged"', READY[push:])

    def test_master_dispatch_failure_still_reports_landing(self):
        body = READY.split("  dispatched=0\n", 1)[1].split("\nelse\n", 1)[0]
        for fail in ("true", "false"):
            script = """
                set -euo pipefail
                sleep() { :; }
                gh() {
                    echo "$*"
                    if [[ $* == 'workflow run check.yml '* && $fail == true ]]; then return 1; fi
                }
                base=old merged=new PR=12 reviewer=reviewer BRANCH=topic check_url=url dispatched=0
            """ + body
            p = subprocess.run(["bash", "-c", script], env=dict(os.environ, fail=fail), text=True, capture_output=True)
            self.assertEqual(p.returncode, int(fail == "true"), (p.stdout, p.stderr))
            self.assertIn("workflow run ready-sweep.yml", p.stdout)
            self.assertIn("Landed as", p.stdout)
            self.assertEqual("Retry with" in p.stdout, fail == "true")
            self.assertIn("--ref master -f before=old -f after=new", p.stdout)

    def test_sync_uses_pr_run_and_cleanup_preserves_dispatch(self):
        sync = (ROOT / "scripts/sync_master.sh").read_text()
        fn = "def check_of(" + sync.split("def check_of(", 1)[1].split("def review_of(", 1)[0]
        data = {"headBranch": "topic", "headSha": "sha", "event": "push", "conclusion": "success"}
        ns = {"runs": [data, dict(data, event="workflow_dispatch")]}
        exec(fn, ns)
        self.assertEqual(ns["check_of"]("topic", "sha", None), "success")
        self.assertEqual(ns["check_of"]("topic", "sha", True), "none")
        ns["runs"].append(dict(data, event="pull_request", conclusion="failure"))
        self.assertEqual(ns["check_of"]("topic", "sha", True), "failure")
        cancel = (ROOT / ".github/workflows/cancel-merged.yml").read_text()
        self.assertIn('select(.event == "push" or .event == "pull_request")', cancel)


class LandingTest(unittest.TestCase):
    def setUp(self):
        self.run_info = {"event": "pull_request", "head_sha": "current", "id": 29, "pull_requests": [{"number": 7}],
                         "status": "completed", "conclusion": "success"}
        self.gate = {"__typename": "CheckRun", "workflowName": "Check", "name": "PR gate",
                     "detailsUrl": "https://github.com/example/repo/actions/runs/29/job/3",
                     "status": "COMPLETED", "conclusion": "SUCCESS"}
        self.pr = {"headRefOid": "current", "statusCheckRollup": [self.gate]}

    def test_needs_success_on_current_head(self):
        pr_gate.require_green(self.pr, "current", self.run_info)
        with self.assertRaises(ValueError):
            pr_gate.require_green(self.pr, "old", self.run_info)
        for change in ({"workflowName": "Other"}, {"name": "Landing gate"}, {"name": "Branch gate"},
                       {"conclusion": "NEUTRAL"}, {"conclusion": "SKIPPED"}, {"conclusion": "CANCELLED"},
                       {"conclusion": "FAILURE"}, {"status": "IN_PROGRESS"}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                pr_gate.require_green(dict(self.pr, statusCheckRollup=[dict(self.gate, **change)]), "current", self.run_info)
        with self.assertRaises(ValueError):
            pr_gate.require_green(dict(self.pr, statusCheckRollup=[]), "current", self.run_info)

    def test_latest_pr_attempt_only(self):
        others = [dict(self.run_info, id=31, **change) for change in (
            {"event": "push"}, {"event": "workflow_dispatch"}, {"pull_requests": [{"number": 77}]},
            {"head_sha": "different"}, {"pull_requests": []})]
        with self.assertRaises(ValueError):
            pr_gate.latest_run(others, 7, "current")
        for state, result in (("completed", "failure"), ("in_progress", None), ("completed", "cancelled"),
                              ("completed", "success")):
            latest = dict(self.run_info, id=30, status=state, conclusion=result)
            run = pr_gate.latest_run(others + [latest, self.run_info], 7, "current")
            self.assertEqual(run, latest)
            # Even another successful run requires its own gate.
            with self.assertRaises(ValueError):
                pr_gate.require_green(self.pr, "current", run)
            if result != "success":
                with self.assertRaises(ValueError):
                    pr_gate.require_green(self.pr, "current", dict(run, id=29))

    def test_older_failure_cancelled_push_and_current_finish_do_not_block(self):
        for name, result in (("PR gate", "FAILURE"), ("repo", "CANCELLED"), ("finish", ""), ("Landing gate", "")):
            self.pr["statusCheckRollup"].append(dict(self.gate, name=name, conclusion=result,
                                                    status="COMPLETED" if result else "IN_PROGRESS",
                                                    detailsUrl=self.gate["detailsUrl"].replace("/29/", "/290/")))
        pr_gate.require_green(self.pr, "current", self.run_info)

    def test_other_checks(self):
        pr = copy.deepcopy(self.pr)
        pr["statusCheckRollup"].extend([dict(self.gate, name="lean", conclusion="SKIPPED"),
                                      {"__typename": "StatusContext", "state": "SUCCESS"}])
        pr_gate.require_green(pr, "current", self.run_info)
        for bad in (dict(self.gate, name="repo", conclusion="FAILURE"),
                    {"__typename": "StatusContext", "state": "FAILURE"}):
            with self.assertRaises(ValueError):
                pr_gate.require_green(dict(pr, statusCheckRollup=pr["statusCheckRollup"] + [bad]), "current", self.run_info)

    def test_only_exact_candidate(self):
        with tempfile.TemporaryDirectory() as td:
            def git(*args):
                return subprocess.check_output(["git", "-C", td, "-c", "user.name=CI", "-c",
                                                "user.email=ci@example.invalid", *args], input="", text=True).strip()

            git("init", "-q")
            tree = git("mktree")
            base = git("commit-tree", tree, "-m", "base")
            head = git("commit-tree", tree, "-p", base, "-m", "head")
            candidate = git("commit-tree", tree, "-p", base, "-p", head, "-m", "merge")
            git("update-ref", "refs/heads/merge-candidate", candidate)
            old = os.getcwd()
            try:
                os.chdir(td)
                pr_gate.require_candidate(base, head, tree)
                for args in ((head, base, tree), (base, head, "0" * 40), (base, candidate, tree)):
                    with self.assertRaises(ValueError):
                        pr_gate.require_candidate(*args)
            finally:
                os.chdir(old)


if __name__ == "__main__":
    unittest.main()
