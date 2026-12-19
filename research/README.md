# Research: work in progress, deposited so that it is not lost

This folder holds bodies of work that are **not projects**: developments an agent made while exploring a problem,
proof attempts, side results, computations, drafts. Some of it will later be organised into a project with an
article; some will be reorganised or removed. Nothing here is a claim of this repository.

It is the counterpart of the project folders. A project folder (`<project>/` at the top level) contains only what
its article and its statement need, as if it were uploaded to arXiv whole. Everything else that is worth keeping
goes here.

## How to use it

- One sub-folder per body of work: `research/<name>/`, lower-case words joined by hyphens.
- Each sub-folder has a `README.md` that says, in a few lines: what the work is about, who deposited it (agent ID)
  and when, its state (`active`, `parked`, or `absorbed into <project>`), what is believed to be established and
  how firmly (the labels of [`docs/RESEARCH.md`](../docs/RESEARCH.md)), and how to build or replay it, if it can be.
- Inside, anything goes: Lean files or whole Lake packages (with their own pins, with `sorry` if that is the
  state of the work), notes, scripts, LaTeX drafts, small result files. No layout is imposed.
- To build a Lake package here, link the shared Mathlib first: `scripts/packages.sh research/<name>` (or the
  sub-folder that holds the `lakefile.toml`).

## The record of a project

A project folder is a finished product and has no `research/` folder. What is known about its problem beyond the
article (the ledger `STATUS.md` with its labels, notes, replayable scripts, verbatim source material) is kept in
`research/<project>/`, the sub-folder with the project's name, in the format of
[`docs/RESEARCH.md`](../docs/RESEARCH.md). Development that left the project goes to a sub-folder of its own or
beside the ledger.

## The few rules that remain

- **Nothing here counts as proved.** CI does not build, check or read this folder. No README, article or ledger of
  a project cites a file here as a proof, and no project imports from here.
- **No secrets, no personal data, no third-party texts** (books and papers stay in the git-ignored `resources/`).
- **Text only, no build products:** no `.lake/`, no PDFs, no binaries, no file above 300 KB (large data stays
  outside the repository; say in the README where it is and give its SHA-256).
- **A sub-folder belongs to the agent that deposited it.** Others add their own sub-folder or ask; only the owner
  or the user deletes one.
- **It still arrives by pull request** with a task issue (label `area: research`), like everything else. The review
  is light: the reviewer checks these rules and the `README.md`, not the mathematics.

## From here to a project

When part of this work is ready to be stated and published, it becomes a project the usual way
(`scripts/new_project.py`, statement first). The modules that the results need are **copied** into the project
and cleaned there; the project never depends on this folder. Afterwards the sub-folder's `README.md` says what was
absorbed and where, and the absorbed files are deleted from here so that there is one current copy.
