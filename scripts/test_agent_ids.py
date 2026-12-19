"""Exercise the common identity rules and the review command without GitHub."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock


SCRIPTS = Path(__file__).resolve().parent
FAMILIES = ("claude", "codex", "gemini")
REVIEWED = "a" * 40
MOVED = "b" * 40


def identity_call(*args):
    return subprocess.run(
        ["bash", "-c", 'source "$1"; shift; "$@"', "bash", str(SCRIPTS / "agent_ids.sh"), *args],
        capture_output=True,
        text=True,
        timeout=5,
    )


def review_call(branch, reviewer, tip=REVIEWED, verdict="approve", env=None):
    mocks = r"""
        git() {
            if [[ "$1" == ls-remote && "$2" == origin && "$3" == refs/heads/* ]]; then
                printf '%s\t%s\n' "$MOCK_REVIEW_TIP" "$3"
            else
                return 97
            fi
        }
        gh() {
            case "$1 $2" in
                'repo view') echo 'owner/repo' ;;
                'api -X') printf 'Mock API %s\n' "$*" >&2 ;;
                'pr list') echo "${MOCK_PR:-}" ;;
                'label create'|'pr edit') printf 'Mock %s\n' "$*" >&2 ;;
                'pr comment') printf 'Mock %s\n' "$*" >&2; [[ "${MOCK_COMMENT_FAIL:-0}" != 1 ]] ;;
                'pr view') if [[ "$*" == *labels* ]]; then
                               if [[ "$*" == *"${MOCK_HELD_BY:-none}"* ]]; then echo true; else echo false; fi
                           else
                               n=$(( $(cat "$MOCK_COUNTER" 2>/dev/null || echo 0) + 1 )); echo $n > "$MOCK_COUNTER"
                               s=$(echo "${MOCK_STATES:-OPEN OPEN}" | cut -d' ' -f$n)
                               [[ "$s" == FAIL ]] && return 1; echo "${s:-OPEN}"
                           fi ;;
                *) return 98 ;;
            esac
        }
        source "$@"
    """
    return subprocess.run(
        ["bash", "-c", mocks, "bash", str(SCRIPTS / "review.sh"), branch, REVIEWED, verdict,
         reviewer, "checked"],
        env={**os.environ, "MOCK_REVIEW_TIP": tip, "HOLD_SETTLE_SECONDS": "0",
             "MOCK_COUNTER": os.path.join(tempfile.mkdtemp(), "n"), **(env or {})},
        capture_output=True,
        text=True,
        timeout=5,
    )


class AgentIdentityTests(unittest.TestCase):
    def test_agent_ids_have_exact_families_and_lowercase_hex(self):
        for family in FAMILIES:
            with self.subTest(family=family):
                self.assertEqual(identity_call("is_agent_id", f"{family}-3e2a").returncode, 0)
        for invalid in ("gemini", "gemini-3E2a", "gemini-a12", "gemini-a1234", "gemini-zzzz",
                        "gemini-3e2a/topic", "geminix-3e2a", "other-3e2a"):
            with self.subTest(invalid=invalid):
                self.assertNotEqual(identity_call("is_agent_id", invalid).returncode, 0)

    def test_default_rule_accepts_another_agent_of_the_same_family_but_never_the_author(self):
        os.environ.pop("MATH_LEAN_REVIEW_RULE", None)
        ok = identity_call("approved_reviewer", "claude-a12b", "success\t[claude-3e2a] approve: checked")
        self.assertEqual(ok.returncode, 0, ok.stderr)
        self.assertEqual(ok.stdout.strip(), "claude-3e2a")
        own = identity_call("approved_reviewer", "claude-a12b", "success\t[claude-a12b] approve: checked")
        self.assertNotEqual(own.returncode, 0)
        self.assertEqual(review_call("claude-a12b/topic", "claude-a12b").returncode, 2)
        self.assertEqual(review_call("claude-a12b/topic", "claude-3e2a").returncode, 0)

    @mock.patch.dict(os.environ, {"MATH_LEAN_REVIEW_RULE": "family"})
    def test_landing_accepts_only_a_successful_review_from_another_family(self):
        for author in FAMILIES:
            for family in FAMILIES:
                reviewer = f"{family}-3e2a"
                with self.subTest(author=author, reviewer=reviewer):
                    result = identity_call(
                        "approved_reviewer", f"{author}-a12b", f"success\t[{reviewer}] approve: checked"
                    )
                    if author == family:
                        self.assertNotEqual(result.returncode, 0)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(result.stdout.strip(), reviewer)
        for review in ("", "failure\t[codex-3e2a] block: changed", "pending\t[codex-3e2a]",
                       "success\t[other-3e2a]", "success\tcodex-3e2a"):
            with self.subTest(review=review):
                self.assertNotEqual(
                    identity_call("approved_reviewer", "gemini-a12b", review).returncode, 0
                )

    def test_review_writes_pinned_status_for_gemini_in_both_roles(self):
        for branch, reviewer in (("gemini-a12b/topic", "codex-3e2a"),
                                 ("claude-a12b/topic", "gemini-3e2a")):
            for verdict, state in (("approve", "success"), ("block", "failure")):
                with self.subTest(branch=branch, reviewer=reviewer, verdict=verdict):
                    result = review_call(branch, reviewer, verdict=verdict)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn(f"statuses/{REVIEWED}", result.stderr)
                    self.assertIn(f"state={state}", result.stderr)
                    self.assertIn(f"[{reviewer}] {verdict}: checked", result.stderr)

    @mock.patch.dict(os.environ, {"MATH_LEAN_REVIEW_RULE": "family"})
    def test_review_refuses_same_family_and_moved_branch(self):
        same_family = review_call("gemini-a12b/topic", "gemini-3e2a")
        self.assertEqual(same_family.returncode, 2, same_family.stderr)
        self.assertIn("independent agent", same_family.stderr)
        self.assertNotIn("Mock API", same_family.stderr)

        stale = review_call("gemini-a12b/topic", "codex-3e2a", tip=MOVED)
        self.assertEqual(stale.returncode, 3, stale.stderr)
        self.assertIn("gemini-a12b/topic has moved", stale.stderr)
        self.assertNotIn("Mock API", stale.stderr)


class HoldTests(unittest.TestCase):
    def call(self, reviewer="claude-3e2a", verdict="hold", **env):
        return review_call("codex-a12b/topic", reviewer, verdict=verdict, env={"MOCK_PR": "42", **env})

    def test_hold_adds_a_per_reviewer_label_and_no_status(self):
        result = self.call()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("pr edit 42 --add-label HOLD:claude-3e2a", result.stderr)
        self.assertNotIn("statuses/", result.stderr)

    def test_hold_needs_an_open_pull_request(self):
        self.assertEqual(self.call(MOCK_PR="").returncode, 2)

    def test_a_hold_placed_after_the_landing_reports_it(self):
        result = self.call(MOCK_STATES="MERGED")
        self.assertEqual(result.returncode, 4, result.stderr)
        self.assertIn("too late", result.stderr)

    def test_a_landing_already_past_its_check_wins_and_the_holder_is_told(self):
        # the state still reads OPEN when the label is added; the cleared landing then pushes
        result = self.call(MOCK_STATES="OPEN MERGED")
        self.assertEqual(result.returncode, 4, result.stderr)
        self.assertIn("won the race", result.stderr)

    def test_a_pr_closed_during_the_hold_is_not_called_landed(self):
        result = self.call(MOCK_STATES="OPEN CLOSED")
        self.assertEqual(result.returncode, 4, result.stderr)
        self.assertIn("was CLOSED", result.stderr)
        self.assertNotIn("won the race", result.stderr)

    def test_a_hold_in_force_says_so(self):
        result = self.call(MOCK_STATES="OPEN OPEN")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("in force", result.stdout)

    def test_an_unreadable_state_is_reported_separately(self):
        result = self.call(MOCK_STATES="FAIL")
        self.assertEqual(result.returncode, 5, result.stderr)
        self.assertIn("could not be read", result.stderr)
        self.assertNotIn("too late", result.stderr)

    def test_a_failed_comment_keeps_the_hold_and_a_retry_is_harmless(self):
        first = self.call(MOCK_COMMENT_FAIL="1")
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertIn("--add-label HOLD:claude-3e2a", first.stderr)
        self.assertIn("comment failed", first.stderr)
        again = self.call()
        self.assertEqual(again.returncode, 0, again.stderr)
        self.assertIn("--add-label HOLD:claude-3e2a", again.stderr)

    def test_two_reviewers_each_verdict_lifts_only_its_own_hold(self):
        # gemini holds too; claude's verdict removes HOLD:claude-3e2a only
        own = self.call(verdict="approve", MOCK_HELD_BY="HOLD:claude-3e2a")
        self.assertEqual(own.returncode, 0, own.stderr)
        self.assertIn("--remove-label HOLD:claude-3e2a", own.stderr)
        self.assertNotIn("HOLD:gemini", own.stderr)
        other = self.call(reviewer="gemini-1111", verdict="approve", MOCK_HELD_BY="HOLD:gemini-1111")
        self.assertIn("--remove-label HOLD:gemini-1111", other.stderr)

    def test_a_reviewer_without_a_current_hold_lifts_nothing(self):
        result = self.call(verdict="approve", MOCK_HELD_BY="HOLD:gemini-1111")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("--remove-label", result.stderr)


def notice_call(labels, comment_fails=False):
    mocks = r"""
        gh() {
            case "$1 $2" in
                'pr view') [[ "$MOCK_LABELS" == FAIL ]] && return 1; echo "$MOCK_LABELS" ;;
                'pr comment') printf 'Mock %s\n' "$*" >&2; [[ "$MOCK_COMMENT_FAIL" != 1 ]] ;;
                *) return 98 ;;
            esac
        }
        source "$@"
    """
    return subprocess.run(
        ["bash", "-c", mocks, "bash", str(SCRIPTS / "hold_notice.sh"), "42", "c" * 40],
        env={**os.environ, "MOCK_LABELS": labels, "MOCK_COMMENT_FAIL": "1" if comment_fails else "0"},
        capture_output=True, text=True, timeout=5,
    )


class LostHoldNoticeTests(unittest.TestCase):
    def test_each_hold_present_after_the_push_is_reported_to_its_holder(self):
        result = notice_call("HOLD:claude-3e2a HOLD:gemini-1111")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("claude-3e2a: please review after the fact", result.stderr)
        self.assertIn("gemini-1111: please review after the fact", result.stderr)

    def test_no_hold_no_notice(self):
        result = notice_call("")
        self.assertEqual(result.returncode, 0)
        self.assertNotIn("Mock", result.stderr)

    def test_failures_never_fail_the_landing(self):
        self.assertEqual(notice_call("FAIL").returncode, 0)
        failed = notice_call("HOLD:claude-3e2a", comment_fails=True)
        self.assertEqual(failed.returncode, 0)
        self.assertIn("could not post", failed.stdout)
        self.assertNotIn("lost hold reported", failed.stdout)


if __name__ == "__main__":
    unittest.main()
