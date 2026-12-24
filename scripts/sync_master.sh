#!/usr/bin/env bash
# Bring the local `master` up to date with GitHub (fast-forward only; never commits, never discards), then audit
# the branches on GitHub. Run it before starting work, before every push, and on every timer round. Safe to run
# from any worktree, by any agent.
#
#   scripts/sync_master.sh                  fetch, fast-forward, audit every agent's branches
#   AGENT_ID=<your id> scripts/sync_master.sh   audit your branches, and list the pull requests waiting for your review
#
# The audit prints, for each branch `<agent-id>/<topic>`: its check, its pull request (labels, review of the head
# commit), whether it merges into master, and an ACTION line when something is to be done. Deal with every ACTION
# line about your branches; each names its branch. A REVIEW line names a pull request of another agent that has no
# verdict at its head, and ends with "held by <ids>" when another reviewer holds it.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/agent_ids.sh"
main=$(dirname "$(git -C "$here" rev-parse --path-format=absolute --git-common-dir)")
[ -z "${AGENT_ID:-}" ] || is_agent_id "$AGENT_ID" || { echo "AGENT_ID must look like claude-b21e" >&2; exit 2; }

git -C "$main" fetch -q --prune origin
if [ "$(git -C "$main" branch --show-current)" = master ]; then
  if [ -z "$(git -C "$main" status --porcelain)" ]; then
    git -C "$main" merge -q --ff-only origin/master && echo "master: $(git -C "$main" log -1 --format='%h %s' master)"
  else
    echo "WARNING: the main checkout $main has local changes: master not fast-forwarded (AGENTS.md, \"Ground rules\")"
  fi
else
  echo "WARNING: the main checkout $main is on '$(git -C "$main" branch --show-current)', not master (AGENTS.md)"
  git -C "$main" fetch -q origin master:master 2>/dev/null || true
fi

exec python3 - "$main" "${AGENT_ID:-}" <<'PY'
import json
import re
import subprocess
import sys

main, me = sys.argv[1], sys.argv[2]
ID = re.compile(r"^((claude|codex|gemini)-[0-9a-f]{4})/.+")


def git(*args, check=True):
    return subprocess.run(["git", "-C", main, *args], capture_output=True, text=True, check=check)


def gh(*args):
    out = subprocess.run(["gh", *args], capture_output=True, text=True, cwd=main)
    if out.returncode != 0:
        print(f"WARNING: gh {' '.join(args[:3])} failed: {out.stderr.strip()[:200]}")
        return None
    return json.loads(out.stdout or "null")


prs = gh("pr", "list", "--state", "open", "--limit", "200", "--json",
         "number,headRefName,headRefOid,isDraft,labels,title") or []
by_branch = {pr["headRefName"]: pr for pr in prs}
runs = gh("run", "list", "--workflow", "check.yml", "--limit", "200", "--json",
          "headBranch,headSha,status,conclusion,event,databaseId") or []


def check_of(branch, sha, pr):
    event = "pull_request" if pr else "push"
    for run in runs:   # newest first
        if run["headBranch"] == branch and run["headSha"] == sha and run["event"] == event:
            return run["conclusion"] or run["status"]
    return "none"


def review_of(sha):
    statuses = gh("api", f"repos/{{owner}}/{{repo}}/commits/{sha}/statuses?per_page=100") or []
    for status in statuses:   # newest first
        if status["context"] == "Independent review":
            return status["state"], status["description"]
    return None, ""


branches = [b.strip() for b in git("branch", "-r", "--format=%(refname:short)").stdout.splitlines()]
branches = [b[len("origin/"):] for b in branches if b.startswith("origin/")]
actions = 0
shown = 0
for branch in sorted(branches):
    m = ID.match(branch)
    if not m or (me and m.group(1) != me):
        continue
    shown += 1
    ref = f"origin/{branch}"
    sha = git("rev-parse", ref).stdout.strip()
    todo = []
    pr = by_branch.get(branch)
    if git("merge-base", "--is-ancestor", ref, "origin/master", check=False).returncode == 0:
        print(f"{branch}: already in master")
        print(f"  ACTION [{branch}]: delete the branch (git push origin --delete {branch}) and its worktree")
        actions += 1
        continue
    behind = git("rev-list", "--count", f"{ref}..origin/master").stdout.strip()
    merges = git("-c", "merge.ours.driver=true", "merge-tree", "--write-tree", "--name-only", "origin/master", ref,
                 check=False).returncode == 0
    check = check_of(branch, sha, pr)
    line = f"{branch} ({sha[:9]}): check {check}; {behind} commit(s) behind master"
    if not merges:
        line += "; CONFLICTS with master"
        todo.append("merge origin/master into the branch and resolve the conflicts (AGENTS.md, \"Before every push\")")
    if check == "failure":
        todo.append("the check is red: read its log, fix, push")
    if pr and check in ("none", "cancelled", "timed_out"):
        todo.append("check the PR run and rerun it if needed. Incorporate master if PR gate is missing")
    if pr:
        labels = [label["name"] for label in pr["labels"]]
        state, description = review_of(sha)
        line += f"; PR #{pr['number']}" + (" draft" if pr["isDraft"] else "") + (f" [{', '.join(labels)}]" if labels else "")
        line += f"; review: {description or 'none at this commit'}"
        blocked = pr["isDraft"] or any(l in ("RFC", "WIP") or l.startswith("HOLD") for l in labels)
        if state == "failure":
            todo.append(f"answer the blocking review of PR #{pr['number']} (a change, or a reasoned reply), then push")
        elif state == "success" and check == "success" and merges and not blocked and pr["headRefOid"] == sha:
            todo.append(f"approved and green: comment `/land {m.group(1)}` on PR #{pr['number']}")
        elif state is None and not blocked:
            todo.append(f"PR #{pr['number']} has no review of its head commit: ask for one in the PR")
    else:
        line += "; no pull request"
        todo.append("open a pull request when the work is finished, or delete the branch when it has served its purpose")
    print(line)
    for t in todo:
        print(f"  ACTION [{branch}]: {t}")
    actions += len(todo)
if not shown:
    print("(no branches)")

if me:
    for pr in sorted(prs, key=lambda pr: pr["number"]):
        m = ID.match(pr["headRefName"])
        if not m or m.group(1) == me:
            continue
        labels = [label["name"] for label in pr["labels"]]
        state, description = review_of(pr["headRefOid"])
        kind = "comments on the approach" if pr["isDraft"] or "RFC" in labels or "WIP" in labels else "a verdict"
        holders = [l[len("HOLD:"):] for l in labels if l.startswith("HOLD:")]
        held = f"; held by {', '.join(holders)}" if holders else ""
        if state is None:
            print(f"REVIEW: PR #{pr['number']} ({pr['headRefName']}, {pr['headRefOid'][:9]}) has no review at its head: "
                  f"it needs {kind} (AGENTS.md, \"Independent review\"): {pr['title'][:70]}{held}")
print(f"{actions} ACTION line(s)")
PY
