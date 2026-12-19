#!/usr/bin/env bash
# Create or update the labels and repository settings that the workflows and AGENTS.md rely on. Idempotent; run it
# once after creating the repository, and again after adding a project (it creates the `project: <name>` labels).
#   scripts/setup_github.sh
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
label() { gh label create "$1" --color "$2" --description "$3" --force >/dev/null && echo "label: $1"; }
label "type: epic"            5319E7 "A goal made of several tasks"
label "type: task"            1D76DB "One piece of work; every pull request names one"
label "area: lean"            0E8A16 "Lean proofs"
label "area: research"        FBCA04 "Mathematics outside Lean: notes, computations, ledgers"
label "area: docs"            C5DEF5 "Articles and documents"
label "area: infra"           D4C5F9 "Workflows, scripts, rules"
label "owner: claude"         F9D0C4 "A Claude session works on it"
label "owner: codex"          F9D0C4 "A Codex session works on it"
label "owner: gemini"         F9D0C4 "A Gemini session works on it"
label "status: in progress"   BFDADC "Someone is working on it"
label "status: blocked"       B60205 "Cannot continue: the issue says why"
label "status: needs decision" D93F0B "Waits for the user's decision"
label "RFC"                   EDEDED "Pull request: feedback on the approach wanted; does not land"
label "WIP"                   EDEDED "Pull request: unfinished; does not land"
for p in $(python3 scripts/projects.py list); do
  label "project: $p" 006B75 "The project in the folder $p/"
done
gh api -X PATCH "repos/{owner}/{repo}" -F delete_branch_on_merge=true -F allow_auto_merge=false \
  -F has_issues=true -F has_wiki=false >/dev/null && echo "settings: merged branches are deleted"
