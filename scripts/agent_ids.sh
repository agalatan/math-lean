# Shared agent identity and review rules for the review and landing scripts.

agent_kind_re='(claude|codex|gemini)'
agent_id_re="$agent_kind_re-[0-9a-f]{4}"

is_agent_id() {
  [[ "$1" =~ ^$agent_id_re$ ]]
}

# Who may review whom (AGENTS.md, "Independent review"):
#   agent   any other agent ID: a different session, never the author itself (the default; a repository where one
#           family does all the work could otherwise land nothing)
#   family  only an agent of a different family (claude / codex / gemini)
# To change the rule for the repository, change the default on the next line; the tests cover both.
review_rule=${MATH_LEAN_REVIEW_RULE:-agent}

is_independent_reviewer() {
  is_agent_id "$1" && is_agent_id "$2" && [[ "$1" != "$2" ]] || return 1
  [[ "$review_rule" != family ]] || [[ "${1%%-*}" != "${2%%-*}" ]]
}

# The GitHub query returns the latest review as state<TAB>description.
approved_reviewer() {
  local review="$2" reviewer
  [[ "$review" == success$'\t'* ]] || return 1
  review=${review#*$'\t'}
  [[ "$review" =~ ^\[($agent_id_re)\] ]] || return 1
  reviewer=${BASH_REMATCH[1]}
  is_independent_reviewer "$1" "$reviewer" || return 1
  printf '%s\n' "$reviewer"
}
