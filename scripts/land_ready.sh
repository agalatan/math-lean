#!/usr/bin/env bash
# Land a pull request whose landing check is green (AGENTS.md, "Landing"; run by the finish job of check.yml in a
# land=true run, which land.yml dispatches on the author's `/land`). Everything is bound to the request: the PR
# number and head commit the author asked to land, the master commit the check merged with, and the tree it verified.
#
# Environment: BRANCH (<agent-id>/<topic>), PR and SHA (the request), BASE and TREE (the pinned master commit and
# the merged tree that every job of the run checked), CHECK_RUN (this run), GH_TOKEN, GITHUB_REPOSITORY,
# GITHUB_SERVER_URL.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/agent_ids.sh"
: "${BRANCH:?}" "${PR:?}" "${SHA:?}" "${BASE:?}" "${TREE:?}" "${CHECK_RUN:?}"
check_url="${GITHUB_SERVER_URL}/${GITHUB_REPOSITORY}/actions/runs/${CHECK_RUN}"
for v in "$SHA" "$BASE" "$TREE"; do
  [[ "$v" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::malformed landing record"; exit 1; }
done
[[ "$PR" =~ ^[0-9]+$ ]] || { echo "::error::malformed PR number"; exit 1; }
base=$BASE; source=$SHA; tree=$TREE

# 1. the PR is still the one requested: open, not draft/RFC/WIP/HOLD, this branch at this commit, into master
prj=$(gh pr view "$PR" --json state,isDraft,labels,headRefName,headRefOid,baseRefName,isCrossRepository)
pstate=$(jq -r .state <<< "$prj"); phead=$(jq -r .headRefOid <<< "$prj"); pbranch=$(jq -r .headRefName <<< "$prj")
labels=$(jq -r '[.labels[].name] | join(",")' <<< "$prj")
if [ "$pstate" != OPEN ] || [ "$(jq -r .isDraft <<< "$prj")" != false ] || [ "$(jq -r .baseRefName <<< "$prj")" != master ] \
   || [ "$(jq -r .isCrossRepository <<< "$prj")" != false ] || [ "$pbranch" != "$BRANCH" ] \
   || [[ ",${labels}," == *,RFC,* ]] || [[ ",${labels}," == *,WIP,* ]] || [[ ",${labels}," == *,HOLD* ]]; then
  echo "::notice::PR #${PR} is checked green but not landed: it is no longer an open, landable PR of ${BRANCH} into master (state ${pstate}, labels '${labels}')"; exit 0
fi
if [ "$phead" != "$source" ]; then
  echo "::notice::PR #${PR} moved from the checked ${source:0:12} to ${phead:0:12}: land the new commit with a new /land"; exit 0
fi

# 1b. the PR serves a task issue: its description names at least one open issue labelled `type: task`
body=$(gh pr view "$PR" --json body --jq .body)
task_ok=0
for n in $(grep -oiE '(closes|fixes|resolves|refs) #[0-9]+' <<< "$body" | grep -oE '[0-9]+' | sort -u); do
  if gh api "repos/${GITHUB_REPOSITORY}/issues/${n}" --jq '[.state, ([.labels[].name] | index("type: task") != null)] | @tsv' 2>/dev/null \
     | grep -q $'^open\ttrue$'; then task_ok=1; fi
done
if [ "$task_ok" != 1 ]; then
  echo "::notice::PR #${PR} is checked green but not landed: its description names no open issue labelled 'type: task' (write Closes #n or Refs #n)"; exit 0
fi

# 2. an approving review of exactly this commit, from another agent (scripts/review.sh, scripts/agent_ids.sh)
author=${BRANCH%%/*}
review=$(gh api "repos/${GITHUB_REPOSITORY}/commits/${source}/statuses?per_page=100" \
  --jq '[.[] | select(.context == "Independent review")] | first // empty | "\(.state)\t\(.description)"')
if ! reviewer=$(approved_reviewer "$author" "$review"); then
  echo "::notice::PR #${PR} is checked green but not landed: no approving review of ${source:0:12} by another agent (${review:-none})"; exit 0
fi

# 3. The merge object to push. The ruleset of master requires a successful `PR gate` status on the pushed commit,
# and a status can only be set on a commit that GitHub holds: so the candidate is either GitHub's own test merge
# (refs/pull/N/merge), or the merge that this job recreates and publishes under a temporary ref. In both cases it
# must have exactly the checked parents, in order, and the checked tree (scripts/pr_gate.py --candidate).
redispatch_if_moved() {
  git fetch -q origin master
  if [ "$(git rev-parse origin/master)" != "$base" ]; then
    echo "::notice::master moved since the check: re-dispatched PR #${PR} against the new master"
    gh workflow run check.yml --ref "${BRANCH}" -f land=true -f pr="${PR}" -f sha="${source}"
    exit 0
  fi
}
redispatch_if_moved
candidate_ok() {
  git fetch -q -f origin "refs/pull/$PR/merge:refs/heads/merge-candidate" &&
    python3 scripts/pr_gate.py --candidate "$base" "$source" "$tree" 2>/dev/null
}
# GitHub recreates refs/pull/N/merge lazily after master moves: it can join the PR to an older master for many
# minutes, whatever is read meanwhile. The landing does not wait for it: it recreates the checked merge itself,
# without touching the work tree (the tree is recomputed and must be the checked one; the parents are the pinned
# master and the requested commit), and pushes it to refs/landing/pr-N, which is neither a branch nor a tag (no
# workflow starts, no rule applies) and is deleted when this script ends.
landing_ref="refs/landing/pr-${PR}"
drop_landing_ref() { git push -q origin --delete "$landing_ref" 2>/dev/null || true; }
own_candidate() {
  local t c
  git fetch -q origin "$source" 2>/dev/null || true
  t=$(git merge-tree --write-tree "$base" "$source" 2>/dev/null) || return 1
  [ "$t" = "$tree" ] || { echo "::warning::the recreated merge (${t}) differs from the checked tree (${tree})"; return 1; }
  c=$(git -c user.name="math-lean-ci" -c user.email="math-lean-ci@users.noreply.github.com" \
        commit-tree "$tree" -p "$base" -p "$source" -m "Merge ${BRANCH} (PR #${PR}, landed by CI)") || return 1
  git update-ref refs/heads/merge-candidate "$c"
  python3 scripts/pr_gate.py --candidate "$base" "$source" "$tree" || return 1
  trap drop_landing_ref EXIT
  git push -q -f origin "${c}:${landing_ref}" || { echo "::warning::could not publish the recreated merge as ${landing_ref}"; return 1; }
}
if candidate_ok; then
  echo "candidate: GitHub's test merge of PR #${PR}"
elif own_candidate; then
  echo "candidate: the checked merge, recreated here and published as ${landing_ref}"
else
  # last resort, as before: wait about a minute for GitHub's own merge object
  for _try in 1 2 3 4 5 6 7 8 9 10 11 12; do
    gh api "repos/${GITHUB_REPOSITORY}/pulls/${PR}" --jq .mergeable >/dev/null 2>&1 || true
    sleep "${MERGE_REF_WAIT:-5}"
    candidate_ok && break
  done
  if ! git fetch -q -f origin "refs/pull/$PR/merge:refs/heads/merge-candidate" ||
     ! python3 scripts/pr_gate.py --candidate "$base" "$source" "$tree"; then
    redispatch_if_moved
    echo "::error::no merge object with the checked parents and tree: neither GitHub's test merge nor a recreated one"
    exit 1
  fi
fi
merged=$(git rev-parse merge-candidate)
python3 scripts/pr_gate.py "$PR" "$source"
# The landing job ran the same gate on exactly this merge. Never set a
# PR gate on the source commit or turn a failing PR check green.
gh api -X POST "repos/${GITHUB_REPOSITORY}/statuses/${merged}" -f state=success -f context="PR gate" \
  -f description="Landing tests passed on the pinned merge of PR #${PR}" -f target_url="$check_url" >/dev/null

# the branch is deleted only if its tip is still the landed commit (a lease): a push meanwhile keeps it
delete_branch() { git push origin --delete "${BRANCH}" --force-with-lease="refs/heads/${BRANCH}:${source}" \
  || echo "::notice::${BRANCH} moved after landing: left in place for its author"; }

# 4. fast-forward master; fails if master moved since the check. A reviewer's hold placed while the merge was being
# recreated is seen here, immediately before the push; one placed after this read loses the race, and review.sh
# reports that to its reviewer.
holds=$(gh pr view "$PR" --json labels --jq '[.labels[].name | select(startswith("HOLD"))] | join(",")' 2>/dev/null || echo "?")
if [ -n "$holds" ]; then
  echo "::notice::PR #${PR} is checked green but not landed: a review is in progress (${holds}); /land again after its verdict"; exit 0
fi
push_err=$(mktemp)
push_rc=0; git push origin merge-candidate:master 2>"$push_err" || push_rc=$?
cat "$push_err" >&2   # the push's own messages stay in the log
if [ "$push_rc" = 0 ]; then
  bash scripts/hold_notice.sh "$PR" "$merged" || true   # a hold placed after the final read lost the race: say so
  delete_branch
  gh api -X POST "repos/${GITHUB_REPOSITORY}/statuses/${merged}" -f state=success -f context="Check (verified before merge)" \
    -f description="This tree was checked as PR #${PR} merged into ${base:0:12}" -f target_url="$check_url" >/dev/null || true
  gh api -X POST "repos/${GITHUB_REPOSITORY}/statuses/${source}" -f state=success -f context="Landing" \
    -f description="Landed as ${merged:0:12}; reviewed by ${reviewer}" -f target_url="$check_url" >/dev/null || true
  # a workflow-token push does not trigger GitHub's "Closes #n" handling: close them here
  for n in $(git log --format=%B "$base"..merge-candidate \
             | grep -oiE '(close[sd]?|fix(e[sd])?|resolve[sd]?) +#[0-9]+' | grep -oE '[0-9]+' | sort -u); do
    gh issue close "$n" --comment "Closed by PR #${PR} (landed as ${merged:0:7}, reviewed by ${reviewer})" || true
  done
  # the workflow-token push starts no run on master: dispatch master's check of exactly what this landing changed
  # (it saves the build caches of the changed projects) and the conflict sweep
  dispatched=0
  for delay in 0 5 15; do
    sleep "$delay"
    if gh workflow run check.yml --ref master -f before="$base" -f after="$merged"; then
      dispatched=1
      break
    fi
  done
  gh workflow run ready-sweep.yml --ref master || true
  gh pr comment "$PR" --body "[math-lean-ci] Landed as \`${merged:0:12}\` (reviewed by ${reviewer}): ${check_url}" || true
  echo "landed ${BRANCH} (PR #${PR}) as ${merged:0:12} (reviewed by ${reviewer})"
  if [ "$dispatched" != 1 ]; then
    retry="gh workflow run check.yml --ref master -f before=$base -f after=$merged"
    echo "::error::Already landed PR #${PR}. Master test dispatch failed. Retry with: $retry"
    gh pr comment "$PR" --body "[math-lean-ci] Master tests did not start after landing. Retry with \`$retry\`." || true
    exit 1
  fi
else
  redispatch_if_moved
  case "$(bash scripts/land_push_refusal.sh "$base" merge-candidate "$push_err")" in
    workflow-permission)
      echo "::error::PERMISSION, NOT A FAILED CHECK: the merged tree $(git rev-parse 'merge-candidate^{tree}') is"
      echo "::error::checked and approved, but this delivery changes .github/workflows and the token may not update"
      echo "::error::workflows. Add the MERGE_TOKEN secret (AGENTS.md), or the user merges the PR by hand at this tree." ;;
    workflow-unexplained)
      echo "::error::The push was refused; the delivery changes .github/workflows, but the refusal is not the"
      echo "::error::workflow-permission message (see above). Do not merge by hand before the cause is known." ;;
    *)
      echo "::error::The push to master was refused for another reason (see above). Not retrying." ;;
  esac
  exit 1
fi
