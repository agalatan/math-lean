# Checks before and after a merge

[Check](../.github/workflows/check.yml) tests the proposed merge on every
pull request into master. The required result is **PR gate**. It always
runs after its dependencies, including on failure. Only successful jobs
count. The only permitted skips on a PR are a Lean or article job for
which the routing step returned an empty list.

| Event | Tree | Burnside suite | Aggregate |
|---|---|---|---|
| Topic branch push | Pushed commit | Deferred to the PR | Branch gate |
| PR into master | GitHub test merge | Required | PR gate |
| `/land` | Requested head merged with pinned master | Required | Landing gate |
| Master push or post-landing dispatch | Exact master revision | Required | Master gate |

The script tests and repository checks run on every row. The [compute
suite](../research/burnside-compute/selftest.sh) builds the C++ tests and
production binaries, runs the Python suites, exercises the dashboard with
Node and replays certificates. No remote compute machines are needed.

## Landing

The [request workflow](../.github/workflows/land.yml) checks the source
SHA, the independent review and the current [PR results](../scripts/pr_gate.py).
Branches with an old Check workflow must first incorporate master. The landing
run repeats the tests on the candidate. Only the latest Check run for that PR
and head commit can supply the required gate. An older cancelled check, a topic
push or a landing dispatch cannot supply or override it. If the latest PR run
was cancelled, rerun it in Actions. A rerun on the same commit keeps its review.

Before pushing, [the landing script](../scripts/land_ready.sh) rechecks
the source, approval and checks. It fetches GitHub's test merge and compares
both parents in order and the full tree ID with the landing run. Only this
tested merge object receives a successful `PR gate` commit status. A moved
master requires another landing run. A stale, missing or different merge
object cannot advance master. If GitHub has yet to refresh the test merge,
wait for it to update and request `/land` again. The merge commit has GitHub's
subject. The PR comment and verification status link it to the landing run.

The workflow explicitly dispatches the master check because a push made by
the workflow token usually does not trigger a push workflow. The dispatch
pins the old and new master commits. A later landing cannot change the tree
under test. A failed master test is reported after the merge and does not
undo it. If dispatch fails after three attempts, the workflow reports the
landing, runs the conflict sweep and posts the command to retry that revision.
Only branch and PR checks are cancelled on branch deletion or merge.

## Rollout

1. Merge the reviewed workflow change by hand under the repository's workflow policy.
2. Check the first master run, including `unit` and `Master gate`. Confirm a
   PR targeting master has a successful `PR gate` from GitHub Actions.
3. Require `PR gate` for `refs/heads/master` in GitHub, with up-to-date
   branches for manual merges. Keep the existing independent review and
   checked landing procedure. Never substitute `Branch gate` or `Landing gate`.
4. Update older PR branches from master to run the new workflow. Verify the
   first protected landing and its post-landing master run.
