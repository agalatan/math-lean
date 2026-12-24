# Research records

How this repository stores what is known about a problem. The Lean theorems are the proved results; everything
else (ideas, partial proofs, computations, dead ends) is recorded so that the next worker, human or AI, starts from
an organised record and not from a pile of session files.

All of it lives in the top-level [`research/`](../research/README.md), one sub-folder per body of work, under few
rules; nothing there is a claim. A project folder is a finished product and has no `research/` folder of its own:
the record of a project's problem is `research/<project>/`, the sub-folder with the project's name. Work that
belongs to no project yet (explorations, side developments, drafts) has a sub-folder of its own.

The record of a problem, in `research/<name>/`:

| path | what |
|---|---|
| `STATUS.md` | **the ledger**: the problem stated exactly, every statement with its label, the open problems, the refuted ideas. The living description of the current state. |
| `MONOGRAPH.md` (optional) | the living book: the mathematics in reading order, once the ledger is too terse to learn from |
| `notes/<topic>.md` | a note per topic: statements with labels, proofs, what is open, and the command that replays each script |
| `code/<topic>/` | the scripts behind the notes, with their small result files |
| `sources/` | verbatim copies of working files and of drafts received from elsewhere, unedited except for one comment line at the top giving the origin and date |
| `INVENTORY.md` (when needed) | large files kept outside the repository: where, size, SHA-256 |

Changes under `research/` alone start no project build. Projects may not import this work.
[CI](CI.md) runs the Burnside compute tests on every PR, landing candidate and master revision.

## Status labels

Every statement in a ledger carries one label, and names its author and its checker:

| label | meaning |
|---|---|
| **Lean** | a theorem of the project's Lean development (name it: `Lib.theorem_name`); it is in `Axioms.lean` |
| **P** | proved on paper, and the proof re-derived by someone other than its author; "**P**, author only" when only the author's own session re-derived it |
| **C** | certified by an exact or interval checker that someone other than its author replayed, with the implication from the check to the statement inspected; "**C**, author only" likewise |
| **N** | numerical only (floating point), with its stated accuracy; a search gives candidates and one-sided bounds, never the other side |
| **R** | read from the record (a paper, a claim, a certificate, an assistant's draft) without full independent verification; cite it |
| **open** | not proved; no claim |
| **false** | shown false: the entry gives the counterexample and says by what (a proof, a replayed certificate, numerics) |

A status is never upgraded beyond what its source supports. Where two sources disagree, the later independent
check stands, and the ledger says what stands.

## Rules

- **Living documents.** `STATUS.md` and `MONOGRAPH.md` are edited in place by every pull request that changes the
  state of knowledge: no errata sections, no dated update paragraphs. Ledger rows keep their IDs; a strengthened
  statement replaces the weaker text in its row. Superseded versions may be kept under `sources/`, verbatim.
- **Every number is computed, never asserted.** Each value that a proof uses comes from a script committed with
  the work, in exact rational or interval arithmetic (for example sympy, python-flint, or GAP/Sage with exact
  types), that a reviewer can replay. The note gives the command. Floating-point results are evidence, label **N**.
- **Test before proving.** Check a statement on small and hard cases (by computer where possible) before trying to
  prove it, and record how much room it has.
- **Drafts are inputs, not results.** Derivations from other models, in particular from models without a code
  environment, and claims in outside texts are checked step by step, then repaired or discarded. What survives is
  credited to its source and labelled like any other result.
- **Refuted ideas stay in the ledger**, each with its counterexample or the reason it cannot work, so that nobody
  spends a day rediscovering it.
- **Provenance.** Before writing that something is "not in the literature" or "new", search by the mathematical
  form of the statement, not only by its name, and say what was searched. Cite the source of every statement that
  is not ours, and state a conjecture as its author stated it.
- **Say exactly what is proved.** "Proves the case n ≤ 5", "under hypothesis H", "numerically to 10 digits". Never
  "resolves" or "settles" for a partial result, and never "the only open step" without enumerating the ledger's
  open problems first.
- **Text only.** Markdown, LaTeX, scripts and small result files. Zips, logs, binaries, PDFs other than the
  article, and data above 300 KB stay outside the repository (in the git-ignored `handoff/`), listed in
  `INVENTORY.md` with size and SHA-256. Third-party books and papers stay in the git-ignored `resources/`.

## Working on a research task

A research task is an issue labelled `area: research` and `project: <name>`. Whoever takes it follows `AGENTS.md`
for branches, pull requests and review, and delivers, in `research/<project>/`: the note, the scripts
with their replay commands, and the new state written in place into `STATUS.md`. The pull request says what is
proved (**Lean**, **P**), certified (**C**), numerical (**N**) and still open.

## From research to Lean

A statement moves to **Lean** when its theorem lands: the ledger row then names the Lean theorem, the README states
the result, and the article (if it states it) points to it. A Lean theorem with a hypothesis that stands in for an
unproved fact is recorded as what it is: the row says "Lean, assuming H", and H has its own row.
