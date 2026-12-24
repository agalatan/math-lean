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
        # the recreated merge is compared with the checked one before it is published, and published before its status
        own = READY.split("own_candidate() {\n", 1)[1].split("\n}\n", 1)[0]
        self.assertLess(own.index("scripts/pr_gate.py --candidate"), own.index('git push -q -f origin "${c}:${landing_ref}"'))
        self.assertLess(READY.index("elif own_candidate"), READY.index('context="PR gate"'))
        self.assertNotIn("git checkout", READY)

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


class CandidateTest(unittest.TestCase):
    """Step 3 of land_ready.sh, run as written against a local origin that plays GitHub."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        self.origin, self.work = root / "origin.git", root / "work"
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.invalid", GIT_COMMITTER_NAME="t",
                   GIT_COMMITTER_EMAIL="t@example.invalid", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
        self.env = env

        def git(*args, cwd=self.work):
            return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True, env=env).stdout.strip()

        self.git = git
        git("init", "-q", "--bare", "-b", "master", str(self.origin), cwd=root)
        git("init", "-q", "-b", "master", str(self.work), cwd=root)
        git("remote", "add", "origin", str(self.origin))

        def commit(name, text):
            (self.work / name).write_text(text)
            git("add", name); git("commit", "-qm", name)
            return git("rev-parse", "HEAD")

        self.old = commit("a.txt", "a\n")
        git("checkout", "-q", "-b", "agent/topic")
        self.source = commit("b.txt", "b\n")
        git("checkout", "-q", "master")
        self.base = commit("c.txt", "c\n")
        git("push", "-q", "origin", "master", "agent/topic")
        # the landing run's own merge (scripts/ci_merge.sh): its tree is the checked one
        git("checkout", "-q", "-b", "checked", self.base)
        git("merge", "-q", "--no-ff", "--no-edit", self.source)
        self.tree = git("rev-parse", "HEAD^{tree}")
        self.fresh = git("rev-parse", "HEAD")
        # GitHub's stale test merge: the PR joined to the master before the last move
        git("checkout", "-q", "-b", "stale", self.old)
        git("merge", "-q", "--no-ff", "--no-edit", self.source)
        self.stale = git("rev-parse", "HEAD")
        # the finish job starts on the PR's branch, with a work tree that the step must not change
        git("checkout", "-q", "agent/topic")
        git("branch", "-q", "-D", "checked", "stale")
        (self.work / "scripts").mkdir()
        (self.work / "scripts/pr_gate.py").write_text((ROOT / "scripts/pr_gate.py").read_text())

    def tearDown(self):
        self.tmp.cleanup()

    def github_merge(self, commit):
        self.git("push", "-q", "-f", "origin", f"{commit}:refs/pull/7/merge")

    def step(self, tree=None, source=None):
        body = "redispatch_if_moved() {" + READY.split("redispatch_if_moved() {", 1)[1].split(
            "\nmerged=$(git rev-parse merge-candidate)", 1)[0]
        script = ("set -euo pipefail\nsleep() { :; }\ngh() { echo \"gh $*\"; }\n" + body
                  + "\necho \"merged $(git show -s --format='%P %T' merge-candidate)\"\n"
                  + "git ls-remote origin 'refs/landing/*' | sed 's/^/published /'\n")
        env = dict(self.env, base=self.base, source=source or self.source, tree=tree or self.tree, PR="7",
                   BRANCH="agent/topic", GITHUB_REPOSITORY="example/repo", MERGE_REF_WAIT="0")
        p = subprocess.run(["bash", "-c", script], cwd=self.work, env=env, capture_output=True, text=True)
        left = self.git("ls-remote", "origin", "refs/landing/*")
        self.assertEqual(left, "", "the temporary ref outlived the script")
        self.assertEqual(self.git("status", "--porcelain", "--untracked-files=no"), "")
        self.assertEqual(self.git("rev-parse", "HEAD"), self.source)
        return p

    def test_stale_or_missing_github_merge_is_recreated(self):
        for stale in (True, False):
            if stale:
                self.github_merge(self.stale)
            p = self.step()
            self.assertEqual(p.returncode, 0, (p.stdout, p.stderr))
            self.assertIn(f"merged {self.base} {self.source} {self.tree}", p.stdout)
            merged = self.git("rev-parse", "merge-candidate")
            self.assertNotIn(merged, (self.stale, self.fresh))
            self.assertIn(f"published {merged}\trefs/landing/pr-7", p.stdout)
            self.assertNotIn("gh api", p.stdout)   # no waiting for GitHub
            self.git("push", "-q", "origin", "--delete", "refs/pull/7/merge") if stale else None

    def test_matching_github_merge_is_used_as_is(self):
        self.github_merge(self.fresh)
        p = self.step()
        self.assertEqual(p.returncode, 0, (p.stdout, p.stderr))
        self.assertEqual(self.git("rev-parse", "merge-candidate"), self.fresh)
        self.assertNotIn("published", p.stdout)

    def test_another_tree_or_a_moved_master_never_yields_a_candidate(self):
        self.github_merge(self.stale)
        other = self.git("rev-parse", f"{self.source}^{{tree}}")
        p = self.step(tree=other)
        self.assertEqual(p.returncode, 1, (p.stdout, p.stderr))
        self.assertIn("differs from the checked tree", p.stdout)
        self.assertNotIn("merged", p.stdout)
        self.assertNotIn("published", p.stdout)
        # master moved: nothing is built, the landing is dispatched again
        self.git("push", "-q", "-f", "origin", f"{self.fresh}:refs/heads/master")
        p = self.step()
        self.assertEqual(p.returncode, 0, (p.stdout, p.stderr))
        self.assertIn("gh workflow run check.yml --ref agent/topic -f land=true -f pr=7", p.stdout)
        self.assertNotIn("merged", p.stdout)

    def test_refused_temporary_ref_falls_back_to_github(self):
        hook = self.origin / "hooks/pre-receive"
        hook.write_text("#!/bin/sh\nwhile read o n r; do case $r in refs/landing/*) exit 1;; esac; done\n")
        hook.chmod(0o755)
        self.github_merge(self.stale)
        p = self.step()
        self.assertEqual(p.returncode, 1, (p.stdout, p.stderr))
        self.assertIn("could not publish", p.stdout)
        self.assertIn("no merge object with the checked parents and tree", p.stdout)
        self.assertNotIn("merged", p.stdout)

    def test_conflict_yields_no_candidate(self):
        self.git("checkout", "-q", "-b", "clash", self.old)
        (self.work / "c.txt").write_text("other\n")
        self.git("add", "c.txt"); self.git("commit", "-qm", "clash")
        clash = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "agent/topic")
        self.git("push", "-q", "-f", "origin", f"{clash}:refs/heads/agent/topic")
        self.git("reset", "-q", "--hard", clash)
        self.source = clash
        p = self.step()
        self.assertEqual(p.returncode, 1, (p.stdout, p.stderr))
        self.assertNotIn("merged", p.stdout)


if __name__ == "__main__":
    unittest.main()
