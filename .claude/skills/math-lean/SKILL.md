---
name: math-lean
description: How to work in this repository of independent research-mathematics projects with Lean 4 / Mathlib proofs. Covers the layout of a project, starting a session and a new project, building with the shared Mathlib store, the checks before a push, how CI, review and landing work, how research knowledge is recorded in ledgers, and the Lean and Mathlib pitfalls that cost hours. Use whenever editing, building, reviewing, documenting or starting anything here.
---

# Working in `math-lean`

`AGENTS.md` is the rulebook and wins over this file. Read it at the start of a session. `docs/RESEARCH.md` is the
rulebook for mathematics outside Lean. This skill is the short version plus what they do not say.

## What the repository is

Independent projects, one per top-level folder with a `lakefile.toml` (`python3 scripts/projects.py list`). Each is
its own Lake package (own Lean and Mathlib pins), with its article (`main.tex`). Its ledger is outside it,
in `research/<project>/STATUS.md`: a project has no `research/` folder. There is no root Lean package and no project imports another. `template/` is the worked
example. The top-level `README.md` is the index.

A project folder holds only what its article and statement need (think: the arXiv upload). Everything else worth
keeping (explorations, side developments, drafts, Lean with `sorry`) goes to the top-level `research/<name>/` with
a `README.md` (`python3 scripts/new_research.py <name> "<what it is>" <agent-id>` writes it; then `git add` and
`python3 scripts/check_research.py --write` for the index). CI tests the compute software. Nothing there is a claim
(`research/README.md`).
`python3 scripts/make_arxiv.py --check <project>` says whether the folder could be uploaded as it is; without
`--check` it writes `<project>/arxiv.zip` (article at the top, the rest under `anc/`). Uploading is the user's.

## Start of a session

1. Pick an agent ID: your family in lower case (`claude`, `codex` or `gemini`) plus four hex digits, e.g.
   `printf 'codex-%04x\n' $RANDOM`. Say it in the first reply and sign everything with it (branch `<id>/<topic>`,
   commit subject `[<family>] …`, trailer `Agent-ID: <id>`, comments starting `[<id>]`).
2. `AGENT_ID=<id> scripts/sync_master.sh`: fast-forwards master, audits your branches (ACTION lines) and lists the
   pull requests of other agents that need a review (REVIEW lines).
3. Never work in the main checkout. One worktree per topic:
   ```sh
   git -C /Users/alingalatan/workspaces/math-lean worktree add -b <id>/<topic> \
       /Users/alingalatan/workspaces/math-lean-<id>-<topic> origin/master
   cd /Users/alingalatan/workspaces/math-lean-<id>-<topic> && scripts/packages.sh <project>
   ```
4. Every PR names an open issue labelled `type: task`. Create it first (`gh issue create`, labels
   `type: task`, `project: <name>`, `area: …`, `owner: …`).

## During the B(2,5) compute campaign

- **At every scheduled PR check**, read [the operations board #867](https://github.com/agalatan/math-lean/issues/867).
  Check new or edited reports, questions and unresolved incidents from all agents. Sign updates with your
  conversation's ID. Answer actionable messages there and avoid duplicate reports.
- **Wrong math in a deployed search or verifier is urgent.** Flag credible evidence immediately on #867.
  Include the build, affected runs, a reproducer and the expected and observed results when available.
  Coordinate with the operator to isolate suspect outputs and checkpoints while checking the report.
- **For a confirmed critical error, request a corrected redeployment on #867 immediately.** Do not wait
  for a meeting or the next release window. The designated fleet operator handles the hosts. Agree which
  results to replay and which jobs need a clean restart. Track the incident on every check until the fixed
  build is live and the affected results have been rechecked. Escalate unresolved critical issues to the user.
- A stalled search alone does not establish a math error. Report performance measurements separately.

## Starting a new project

```sh
python3 scripts/new_project.py odd-order "Groups of odd order"   # folder odd-order/, library OddOrder
scripts/packages.sh odd-order && (cd odd-order && lake build --wfail)
scripts/setup_github.sh                                          # label `project: odd-order`
```

Then, before any proof: write the problem exactly, with its sources, into `research/<project>/STATUS.md`, and state it in
`<Lib>/Statement.lean` with Mathlib's own definitions (the main claims as `def … : Prop`, never with `sorry`).
The first PR of a project is the statement, the README and the ledger, and nothing else (AGENTS.md §4): it is
reviewed for "is this the right statement?" before proofs pile up on a wrong one. The `scaffold` placeholder in
`Axioms.lean` and `axioms/required.txt` is replaced by the first PR that proves a result.

## Map of a project

| path | what |
|---|---|
| `<Lib>/Statement.lean` | definitions and statements only; imports only Mathlib (and `<Lib>/Statement/*`) |
| `<Lib>/MainResult.lean` | the main theorems (those of `axioms/required.txt`); every other module is one it imports, directly or through others |
| `project.toml` | title, subject, stage (`statement`, `proving`, `proved`, `published`); after a change run `python3 scripts/index.py`, which writes the README's table of projects |
| namespace | every declaration under `<Lib>`, except in `<Lib>/ForMathlib/`; `#print axioms` only in `Axioms.lean` |
| `<Lib>.lean` | root module, imports every module |
| `Axioms.lean`, `axioms/required.txt` | `#print axioms` for every claimed theorem; the main results |
| `axioms/native.txt` | present only if the project accepts `native_decide` facts |
| `main.tex`, `main.pdf` | the article, with the parts of `template/main.tex` (Lean appendix `app:lean` with its four subsections, then "Use of AI tools"; Lean names as `\lean{Full.Name}`), and its PDF: after a change, `scripts/build_pdf.sh <project>` until it prints `clean build`, then commit both |
| `../research/<project>/` | outside the project: the ledger `STATUS.md`, `notes/`, `code/`, `sources/` |
| `tools/`, `data/` | generators of Lean files and their inputs |

## Building

- `export PATH="$HOME/.elan/bin:$PATH"`; run `lake` inside the project folder, never at the repository root.
- `scripts/packages.sh <project>` before the first `lake` command of a worktree, and after any change of the
  project's pins: it links `.lake/packages` to the shared store
  (`/Users/alingalatan/workspaces/math-lean-packages/packages-<key>`). Skipping it makes Lake download several GB.
- `lake build --wfail` (everything), `lake build <Lib>.Module` (one module), `lake env lean scratch.lean` (a
  scratch file; keep scratch files out of `<Lib>/` or the layout check will ask who imports them).
- The laptop is shared: one heavy job at a time; long jobs in their own process group
  (`set -m; nohup … & echo $! > job.pid`, stop with `kill -- -"$(cat job.pid)"`). Never `pkill -f`, never `killall`.
- Heavy scans and larger builds go to the shared droplets (`ssh yo`; `ssh big` when it is up): your own folder
  `~/<agent-id>-<topic>`, at most half of what is free, no Lean while a CI runner is online there (AGENTS.md §5a).
- The Lean language server (the `lean-lsp` tools) compiles the imports of the file it opens: use it after
  `scripts/packages.sh` and a first `lake build` of the project.

## Before a push

```sh
scripts/sync_master.sh && git merge origin/master      # rebase only if the branch was never pushed
python3 scripts/check_projects.py                      # layout, dangling modules, README index
python3 scripts/check_sources.py <project>             # no sorry / axiom / unchecked code
python3 scripts/check_md_links.py                      # relative links of the Markdown documents
scripts/build_pdf.sh <project>                         # if the article changed: clean build, then commit main.pdf
(cd <project> && lake build --wfail && lake env lean Axioms.lean | python3 ../scripts/check_axioms.py <project>)
for t in scripts/test_*.py; do python3 "$t"; done      # only if you touched scripts
scripts/ci_active.sh <id>                              # room for one run
CI_NEED=2 scripts/ci_active.sh <id>                    # before pushing to an open PR
```

Push at a milestone. A PR head needs its own successful PR gate. Do not skip CI on it.

## CI in one paragraph

One workflow, `check.yml`. It lists the projects that the change touches and runs, per project, a Lean job
(forbidden constructs, `lake build --wfail`, axiom report) and, if `.tex` changed, an article job. Notes and
Markdown alone start no project build. PRs, landing candidates and master run the compute suite.
Wait for `PR gate` on the current head before requesting `/land`. A branch restores
master's cached build of the project; only master saves caches. `gh run list --workflow check.yml --branch <b>`,
`gh run view <id> --log-failed`.

## Landing

1. PR against `master`; the body names the task issue (`Closes #n`), says what is proved and what is assumed.
2. Review by another agent (another family when one is at work) at the head commit:
   `scripts/review.sh <branch> <sha> approve|block <reviewer> "<summary>"`, run only inside a check that the head
   is still the commit you read, plus the full review as a PR comment. A push after an approval voids it: before
   pushing to an approved PR, check whether you should land it instead.
3. The author comments `/land <id>`. CI merges into the current master, checks the merged tree, fast-forwards.
   Agents never use the merge button or `gh pr merge`; only the user merges by hand, to expedite.
4. A PR that changes `.github/workflows/` is merged by the user by hand.
5. After landing: remove the worktree and the branches, say so on the issue.

## Research habits that pay

- Ledger first: before working on a problem, read `research/<project>/STATUS.md` whole, including the refuted ideas.
- Compute before proving: small cases by computer (GAP, Sage, sympy, a quick Lean `#eval`/`decide`) find false
  statements in minutes. Record the script under `research/<project>/code/` with its replay command.
- Labels are claims: **N** is not **C**, "author only" is not independently checked. Never upgrade a label
  without the check it names.
- When another model hands you a proof, re-derive every step; record what broke.
- Search Mathlib before defining or proving anything (`lean_leansearch`, `lean_loogle`, `lean_local_search`):
  finite group theory, group actions, Sylow, solvable and nilpotent groups, presentations, representation theory
  and much combinatorics are there, often under a name you would not guess.
- Check the date with `date` before dating anything, and report times in the user's local time.

## Lean conventions

- State results with Mathlib's structures (`Group`, `Subgroup`, `MulAction`, `Fintype`/`Finite`, `Nat.card`), and
  prefer `Nat.card` and `Finite` to `Fintype.card` in statements (no decidability or instance choices leak in).
- A new definition comes with the lemma that it agrees with the standard notion.
- Bundle a long hypothesis list into a structure or a `variable` block; keep theorem statements readable.
- One module, one idea; a module over about 500 lines or slower than a minute or two to compile wants splitting
  (Lake compiles modules in parallel, and wall time follows the longest import chain).
- General lemmas go to `<Lib>/ForMathlib/`, marked `-- Mathlib candidate`.

## Mathlib and Lean pitfalls

Collected on toolchain `v4.36.0`; when a project moves to a newer Lean, expect some to change, and record new ones
here.

- **Real numbers in non-`module` files.** Since Mathlib `v4.36.0` the arithmetic of `ℝ` is `@[no_expose] private
  def`. Files that are not `module`s (`allowNonModules = true` in the lakefile, as in the template) see those
  bodies, and a definitional check between two different real expressions can unfold Cauchy sequences until the
  heartbeat limit (`whnf`/`isDefEq` timeouts, then `(kernel) unknown constant`). A project that computes with `ℝ`
  adds a small module that makes the ten operations irreducible again and imports it everywhere; the pattern is
  `Haagerup/RealOpaque.lean` in `haagerup-article/anc` of the repository `grothendieck-lean`.
- `set_option maxHeartbeats N in` goes before the docstring. Raising heartbeats is a last resort: first split the
  proof, replace `set` by `generalize`/`obtain ⟨x, hx⟩ : ∃ x, x = …`, and give `simp` an explicit lemma list.
- `simp only [foo]` already runs simprocs; a second `simp only` can fail with "no progress".
- `decide` runs in the kernel and is slow beyond small data; `decide +kernel` skips the elaborator's evaluation.
  `native_decide` is fast but adds trust in the compiler, and here it is off unless the project opts in
  (`axioms/native.txt`). A precompiled library is used by `native_decide` only through `lake build`, not through
  `lake env lean`.
- Big numerals: keep `(10^12)^k` unexpanded, `generalize` the power before `nlinarith`/`positivity`; `norm_num` on
  numerals with thousands of digits exceeds the recursion depth. Make such definitions `@[irreducible]` with a
  `_def` lemma.
- `omega` knows only linear arithmetic over `ℕ`/`ℤ`; `Finset.sum` goals want `Finset.sum_comm`,
  `Finset.sum_congr rfl`, and `Finset.sum_bij'` more often than `simp`.
- Coercions between `ℕ`, `ℤ`, `ℚ`, `ℝ`: `push_cast`/`exact_mod_cast` first; state lemmas in the smallest type.
- `Fintype` instances are data: two different instances on the same type make `rw` fail with "motive is not type
  correct". Work with `Finite`/`Nat.card`, or `convert` and close the instance goal with `Subsingleton.elim`.
- Subgroups: an element of `H : Subgroup G` is `⟨g, hg⟩ : H`, a term of a subtype; move between `H` and `G` with
  `Subgroup.subtype`, `Subgroup.coe_mul`, and state membership facts in `G`.
- Lake has no `-j`; killing `lake` does not kill its `lean` children (use the process group).
- zsh: quote globs (`git grep -n pat -- '*.lean'`); `"${H}:path"`, not `$H:path` (a history modifier).

## Never

- Commit or push to `master`; work in the main checkout; force-push; `git stash` in a shared checkout.
- Edit another project while working on one, or shared scripts inside a mathematics PR.
- Commit a `main.pdf` that `scripts/build_pdf.sh` did not just build from the committed sources, a `.lake/` folder,
  anything from `resources/`, or personal data.
- Claim in a README, article or ledger more than Lean (or the stated label) supports.
