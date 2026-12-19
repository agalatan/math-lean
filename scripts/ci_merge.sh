#!/usr/bin/env bash
# Recreate, inside a CI job, the merge that a landing check verifies (AGENTS.md, "Landing"): the requested commit
# merged into a pinned master commit. Every job of a landing run calls this, so all of them check the same tree.
#
# Environment: SHA (the commit the author asked to land), PR, BRANCH; BASE (the pinned master commit; empty in the
# route job, which pins the current master); EXPECT_TREE (the tree the route job got; empty in the route job).
# Writes base=<commit> and tree=<tree> to $GITHUB_OUTPUT. A conflict is reported on the PR and on the issues that
# the branch's commits reference (scripts/ready_conflict_notice.sh), and the job fails.
set -euo pipefail
: "${SHA:?}" "${PR:?}" "${BRANCH:?}"
[[ "$SHA" =~ ^[0-9a-f]{40}$ ]] && [[ "$PR" =~ ^[0-9]+$ ]] || { echo "::error::malformed landing request"; exit 1; }
git config user.name "math-lean-ci"; git config user.email "math-lean-ci@users.noreply.github.com"
git config merge.ours.driver true   # main.pdf is merge=ours (.gitattributes): CI rebuilds it
git fetch -q origin master "+refs/heads/${BRANCH}:refs/remotes/origin/${BRANCH}"
tip=$(git rev-parse "origin/${BRANCH}")
if [ "$tip" != "$SHA" ]; then
  echo "::error::this landing run is for PR #${PR} at ${SHA}, but ${BRANCH} is at ${tip}; comment /land again"; exit 1
fi
base=${BASE:-$(git rev-parse origin/master)}
git checkout -q -B merge-candidate "$base"
if ! git merge -q --no-ff --no-edit "$SHA" -m "Merge ${BRANCH} (PR #${PR}, landed by CI)"; then
  files=$(git diff --name-only --diff-filter=U); git merge --abort
  # shellcheck disable=SC2086
  scripts/ready_conflict_notice.sh "${BRANCH}" $files
  exit 1
fi
tree=$(git rev-parse 'HEAD^{tree}')
if [ -n "${EXPECT_TREE:-}" ] && [ "$tree" != "$EXPECT_TREE" ]; then
  echo "::error::the recreated merge (${tree}) differs from the tree the route job pinned (${EXPECT_TREE})"; exit 1
fi
{ echo "base=${base}"; echo "tree=${tree}"; } >> "${GITHUB_OUTPUT:-/dev/stdout}"
echo "checking ${SHA:0:12} merged into master ${base:0:12} (tree ${tree:0:12})"
