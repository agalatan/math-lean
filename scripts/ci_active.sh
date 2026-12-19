#!/usr/bin/env bash
# Your checks that are queued or running (AGENTS.md, "CI": at most 2 per agent at a time).
#   scripts/ci_active.sh <agent-id>
# Counts the runs of check.yml on every branch signed by the agent (pushes and landing checks). Prints them and the
# total; exits 1 if starting CI_NEED more (default 1) would exceed the limit of 2. A re-push of a branch replaces
# its running check and does not add one.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/agent_ids.sh"
[ $# -eq 1 ] && is_agent_id "$1" || { echo "usage: ci_active.sh <agent-id>" >&2; exit 2; }
agent=$1; total=0
for status in requested queued waiting pending in_progress; do
  while IFS=$'\t' read -r id branch created title; do
    [ -n "$id" ] || continue
    total=$((total + 1))
    printf '  %s  %s  %-11s  %s  %s\n' "$id" "${created:5:11}" "$status" "$branch" "${title:0:60}"
  done < <(gh run list --workflow check.yml --status "$status" --limit 200 \
             --json databaseId,headBranch,createdAt,displayTitle \
             --jq ".[] | select(.headBranch | startswith(\"${agent}/\")) | [.databaseId, .headBranch, .createdAt, .displayTitle] | @tsv")
done
echo "${total} check(s) of ${agent} queued or running (limit 2)"
[ $((total + ${CI_NEED:-1})) -le 2 ]
