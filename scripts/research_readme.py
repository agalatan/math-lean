"""The README of a sub-folder of research/: one writer for scripts/new_research.py and scripts/new_project.py."""
MONTHS = ("January", "February", "March", "April", "May", "June", "July", "August", "September", "October",
          "November", "December")


def readme(title, what, agent, date, state, record_of=None):
    when = f"{date.day} {MONTHS[date.month - 1]} {date.year}"
    head = f"# {title}\n\n- **What:** {what}\n- **Deposited by:** {agent}, {when}\n- **State:** {state}\n\n"
    if record_of:
        return head + (f"The record of the project [`{record_of}/`](../../{record_of}/README.md): its ledger\n"
                       "[`STATUS.md`](STATUS.md), and the notes, scripts and source material behind it\n"
                       "([`docs/RESEARCH.md`](../../docs/RESEARCH.md)).\n")
    return head + ("## What is here\n\nThe files and what each part is for.\n\n"
                   "## What is established\n\nStatements with their labels (**Lean**, **P**, **C**, **N**, **R**, **open**,\n"
                   "**false**; [`docs/RESEARCH.md`](../../docs/RESEARCH.md)). Nothing here is a claim of the repository.\n\n"
                   "## How to build or replay\n\nCommands, or \"nothing to build\". For Lean that left a project: the commit\n"
                   "at which it last built.\n")
