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
        self.assertIn('gh workflow run check.yml --ref master -f before="$base" -f after="$merged"\n', READY[push:])


class LandingTest(unittest.TestCase):
    def setUp(self):
        self.gate = {"__typename": "CheckRun", "workflowName": "Check", "name": "PR gate",
                     "status": "COMPLETED", "conclusion": "SUCCESS"}
        self.pr = {"headRefOid": "current", "statusCheckRollup": [self.gate]}

    def test_needs_success_on_current_head(self):
        pr_gate.require_green(self.pr, "current")
        with self.assertRaises(ValueError):
            pr_gate.require_green(self.pr, "old")
        for change in ({"workflowName": "Other"}, {"name": "Landing gate"}, {"name": "Branch gate"},
                       {"conclusion": "NEUTRAL"}, {"conclusion": "SKIPPED"}, {"conclusion": "CANCELLED"},
                       {"conclusion": "FAILURE"}, {"status": "IN_PROGRESS"}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                pr_gate.require_green(dict(self.pr, statusCheckRollup=[dict(self.gate, **change)]), "current")
        with self.assertRaises(ValueError):
            pr_gate.require_green(dict(self.pr, statusCheckRollup=[]), "current")

    def test_other_checks(self):
        pr = copy.deepcopy(self.pr)
        pr["statusCheckRollup"].extend([dict(self.gate, name="lean", conclusion="SKIPPED"),
                                      {"__typename": "StatusContext", "state": "SUCCESS"}])
        pr_gate.require_green(pr, "current")
        for bad in (dict(self.gate, name="repo", conclusion="FAILURE"),
                    {"__typename": "StatusContext", "state": "FAILURE"}):
            with self.assertRaises(ValueError):
                pr_gate.require_green(dict(pr, statusCheckRollup=pr["statusCheckRollup"] + [bad]), "current")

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
