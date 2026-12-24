# Rules for AI agents working on this repository

> **ONE CONVERSATION, ONE AGENT ID.** Your ID is your name. Pick it once in the first reply and keep it for
> the entire conversation. **Never generate another ID for a task, a review or a sub-agent.** The user must
> be able to find the conversation responsible for a PR, review or comment by reading its signature. See §2.

`math-lean` is a workshop for research mathematics with Lean 4 proofs. It holds several **independent projects**,
one per top-level folder (a conjecture, a theorem, a computation), each with its own Lean package, article and
ledger of what is known. Several agents (Claude, Codex and Gemini sessions) may work here at the same time, on the
same laptop. These rules keep them from overwriting each other's work and keep `master` true. Read all of them
before doing anything. The skill `.claude/skills/math-lean/SKILL.md` is the short version plus Lean advice.

**The rules that matter most:**

1. **Never commit or push to `master`.** Work in your own worktree on your own branch `<agent-id>/<topic>`; land
   through a pull request and `/land` (§7). Only CI moves `master`.
2. **Projects are independent, and hold only what their article needs.** A project never imports, reads or edits
   another project's files, nor anything under `research/`, where work in progress is deposited (§4). Shared tooling
   lives in `scripts/` and `.github/`; a change there is its own pull request (§3).
3. **Lean proves what the project claims, with no gaps:** no `sorry`, no `axiom`, no warnings; every claimed theorem
   is in the project's axiom report (§9). The ledger says exactly what is proved, numerical or open (§10).
4. **Sign everything with your agent ID** (§2) and clean up after yourself (§12).
5. **Before every push, combine with a fresh master** (§6).
6. **Never stop, delete or overwrite what another agent started or owns.** Ask the user.
7. **Every pull request is reviewed by a different agent** at its head commit before it lands (§8).

## 1. Work items live in GitHub Issues

All planned work is tracked as GitHub Issues: **epics** (label `type: epic`) with **tasks** (`type: task`) as
sub-issues. Labels give the project (`project: <folder>`), the area (`area: lean`, `area: research`, `area: docs`,
`area: infra`), the owner (`owner: claude`, `owner: codex`, `owner: gemini`) and the status (`status: in progress`,
`status: blocked`, `status: needs decision`). `scripts/setup_github.sh` creates the labels.

- **Every PR serves a task issue.** The PR description names at least one **open issue labelled `type: task`**
  (`Closes #n` or `Refs #n`). An epic alone does not count. CI does not land a PR without one.
- **Before starting:** find the issue (`gh issue list`); if none exists, create one with the full context. Comment
  that you are starting, with your branch and worktree, and set the `owner:` and `status: in progress` labels.
- **While working:** reference the issue in commit bodies (`Refs #<n>`). Comment on it at a milestone or a blocker.
- **When landing:** put `Closes #<n>` in the PR description and in the body of a commit of the PR. CI closes the
  issue when it lands the PR (GitHub's own keyword handling does not fire for CI's push).
- **Research ideas and attack plans are issues too** (`area: research`), with the reasoning and the numbers. Do not
  leave them only in a local file or in a conversation.

## 2. One permanent ID per conversation

1. **Check for an existing ID first.** On a resume, context refresh, timer wake-up or new task, recover the
   ID from this conversation's first reply or handover. Keep using it across branches, worktrees and PRs.
2. **Choose once, only for a new conversation.** Use your family (`claude`, `codex` or `gemini`) plus four
   random lowercase hex digits, e.g. `printf 'claude-%04x\n' $RANDOM`. Announce it in your first reply,
   e.g. `Agent ID: claude-b21e`.
3. **Sign every action with that same ID.** This includes reviews, holds, verdicts and `/land` requests.
   - branches: `claude-b21e/<topic>`, your own ID and nothing else in that place (the audits, the review rule and
     CI's reports read the owner from the branch name);
   - commits: the subject starts with `[claude]`, `[codex]` or `[gemini]`, and the body ends with the trailer
     `Agent-ID: claude-b21e`;
   - issue and PR comments: start with `[claude-b21e]`. Never write a bare `@name` in a comment (GitHub notifies
     that account);
   - worktrees and any folder you create outside the repository: `math-lean-claude-b21e-<topic>`.
4. **Sub-agents inherit the conversation's ID.** Pass it to every helper. A helper may run tests, prepare
   changes or draft a review. All work it produces for this conversation carries the same signature.
   For example, if `claude-b21e` delegates a check, the review comment starts with `[claude-b21e]` and
   the reviewer argument to `scripts/review.sh` is `claude-b21e`. A helper never counts as an independent reviewer.
5. **Keep the ID in handover notes.** If another conversation takes over a task, it signs its own actions
   with its own established ID and names the previous owner in the handover.

## 3. Ground rules

- **The main checkout** `/Users/alingalatan/workspaces/math-lean` stays on `master`, clean; it is only
  fast-forwarded (`scripts/sync_master.sh`). **Never work in it.** Every agent works in its own worktree:

  | who | branch | worktree |
  |---|---|---|
  | a session (`claude-b21e`) | `claude-b21e/<topic>` | `/Users/alingalatan/workspaces/math-lean-claude-b21e-<topic>` |
  | a sub-agent of that session | `claude-b21e/<topic>` (its session's ID) | `/Users/alingalatan/workspaces/math-lean/.claude/worktrees/<topic>` |

  If you find yourself in the main checkout with uncommitted changes: if they are not yours, touch nothing and tell
  the user; if they are yours, commit them on your own branch, create a worktree for it, and switch the main
  checkout back to `master` only when `git status --short` there is empty.
- **One project per pull request**, as a rule. A PR that changes `scripts/` or `.github/` is an infrastructure PR:
  keep it separate from mathematics, because it makes CI check every project.
- **Never force-push and never rewrite pushed history.** Never use `git stash` in a shared checkout, and never
  `reset --hard`, `clean` or `checkout --` files you did not create.
- **Never `rm -rf` what you did not create**, and never delete a package store (§5) that another checkout links to.
- **Secrets and personal data never enter the repository** (it is public): no tokens, no e-mail addresses (one exception: the author's signature in an article, §4), no
  private correspondence. Third-party books and papers stay in the git-ignored `resources/`.

## 4. Layout

```
AGENTS.md  README.md  LICENSE            the rules, the index of projects, Apache 2.0
scripts/                                 shared tooling (each script documents itself in its header)
.github/workflows/                       check.yml (the one check), land.yml, ready-sweep.yml, cancel-merged.yml
docs/RESEARCH.md                         how knowledge is recorded: the ledger, its labels, research tasks
.claude/skills/math-lean/SKILL.md        how to work here, and the Lean and Mathlib pitfalls
.agents/skills/math-lean/SKILL.md        the same file for Codex and other tools (a test keeps them identical)
template/                                the example project; scripts/new_project.py copies its pins
<project>/                               one folder per project: only what its article and statement need
research/                                work in progress that is not a project, one sub-folder per body of work
handoff/  resources/                     git-ignored: local archives; third-party books and papers
```

**A project folder is what would be published.** Imagine uploading it to arXiv more or less whole: the article,
the statement, the proofs that the article's results use, the ledger, the tools that generate its data. A
development that the stated results do not need does not belong in it, however much work it holds: it goes to
`research/`. A reviewer asks of every file "which result of the article needs this?".
`python3 scripts/make_arxiv.py <project>` assembles that upload (`<project>/arxiv.zip`, git-ignored): the article's
sources at the top, every other tracked file of the project under `anc/`, with the licence and the commit of the
Lean package. Its `--check` form runs with the script tests on every push, so a project that could not be
uploaded (the article inputs a file that is not tracked, a stale `main.pdf`, a tracked build product) fails the
check. Writing the archive publishes nothing; the upload is the user's (§13).

**`research/` is where work is deposited so that it is not lost** ([`research/README.md`](research/README.md)):
explorations, proof attempts, side developments, drafts, one sub-folder `research/<name>/` per body of work,
each with a `README.md` (what it is, whose, its state, how to build it), started with `python3
scripts/new_research.py <name> "<what it is>" <agent-id>` and listed in the index of `research/README.md`
(`python3 scripts/check_research.py --write`; without `--write` it checks the few rules, with the script tests). The rules there are deliberately few:
any layout, any Lean pins, `sorry` allowed. CI tests the Burnside compute software (§11). Passing these tests
certifies no mathematical claim in `research/`. No project imports from it, and no public text cites it as a proof.
What remains forbidden: secrets and personal
data, third-party texts, binaries, build products and files above 300 KB. It arrives by pull request with a task
issue (`area: research`); the review checks only these rules. When part of it is ready, it becomes a project:
the modules that the results need are copied into the project and cleaned there, and deleted from `research/`.
**A project has no `research/` folder of its own.** A project is a finished product; what is still being
found out about its problem lives in `research/<project>/` (the same name as the project): the ledger `STATUS.md`,
notes, scripts and source material (docs/RESEARCH.md). The layout check refuses `<project>/research/`.

**A project** is a top-level folder with a `lakefile.toml`. `python3 scripts/check_projects.py` checks this layout:

```
<project>/
  README.md                what the problem is and what is proved today; how to build
  project.toml             title, one-line subject and stage: the project's row in the index (scripts/index.py)
  lakefile.toml  lean-toolchain  lake-manifest.json      its own Lean package and pins
  <Lib>.lean               the root module (imports every module); <Lib> is the folder name in CamelCase
  <Lib>/Statement.lean     definitions and statements only; imports only Mathlib (and <Lib>/Statement/*)
  <Lib>/MainResult.lean    the main theorems: every theorem of axioms/required.txt is declared here
  <Lib>/...                the proofs: exactly the modules that MainResult imports, directly or through others
  <Lib>/ForMathlib/        general lemmas on their way to Mathlib (§9), in Mathlib's namespaces
  Axioms.lean              one `#print axioms` line per claimed theorem
  axioms/required.txt      the main results (must be in Axioms.lean)
  axioms/native.txt        only if the project uses `native_decide`: the accepted facts (§9)
  main.tex  main.pdf       the article and its PDF, built by the author with scripts/build_pdf.sh (§7)
  tools/  data/            generators of Lean files, and their inputs (§9)
```

**The index of projects** in the top-level README is generated from each `project.toml` by
`python3 scripts/index.py`; never edit the table by hand, and resolve a conflict on it by running the script.
The stage is `statement` (no `MainResult.lean` yet), `proving`, `proved` (the main results of the article are
theorems of `MainResult.lean`) or `published` (with the arXiv identifier, which only the user can provide, §13).

**Every article has the same parts**, in the order of `template/main.tex` (the model; the layout check requires
them):

1. title, author and an abstract whose last sentence says what Lean verifies;
2. an introduction with the result, the relation to earlier work (what was known, with references, and what is
   new) and a paragraph on the formal verification that points to the appendix;
3. the mathematics;
4. the appendix **"The Lean formalization"** (label `app:lean`), with four subsections: **"The statement"** (the
   definitions of `Statement.lean` and the main theorems as Lean states them), **"The results in Lean"** (each
   result of the paper with its declaration, written `\lean{Full.Name}`), **"What is trusted"** (the commands
   that check the proofs, the three axioms, each `native_decide` fact and what it checks, the pinned versions)
   and **"Differences between the paper and the formalization"**, which ends with the scope: what in the paper
   is *not* part of the formal proof;
5. the section **"Use of AI tools"**: which systems were used and for what, what Lean verifies and what is not
   machine-checked (the correspondence between the formal statements and the prose never is), and that AI
   systems are not authors and the author takes full responsibility;
6. the bibliography.

A name cited with `\lean{…}` must have a `#print axioms` line in `Axioms.lean`, and every main result
(`axioms/required.txt`) must be cited. **Every article is signed** as the template is: `\author{Alin Galatan}`, `\email{alin.galatan@gmail.com}` and
`pdfauthor` in `\hypersetup`. The layout check notes an article that is not.

**Start a project** with `python3 scripts/new_project.py <name> "<Title>"` (lower-case words joined by hyphens),
then `scripts/setup_github.sh` for its label.

**The first PR of a project holds its statement and nothing else:** the folder as the script creates it, the
README, a ledger (`research/<project>/STATUS.md`) that states the problem exactly with its sources, and a `Statement.lean` that gives the
definitions and states the main claims as definitions of type `Prop` (no `sorry`), with the lemma that each new
definition agrees with the standard notion. It is reviewed for one question: is this the right statement? The
proofs follow in later PRs, each small enough to read, once that PR has landed. The `scaffold` theorem stays in
the axiom report until the first result replaces it. Work that existed before it was brought here may arrive
complete only if the user says so in its task issue; its statement is still reviewed first, in the same PR.

## 5. Starting work, and building

```sh
/Users/alingalatan/workspaces/math-lean/scripts/sync_master.sh
git -C /Users/alingalatan/workspaces/math-lean worktree add -b claude-b21e/<topic> \
    /Users/alingalatan/workspaces/math-lean-claude-b21e-<topic> origin/master
cd /Users/alingalatan/workspaces/math-lean-claude-b21e-<topic>
scripts/packages.sh <project>          # link the shared Mathlib before the first lake command
cd <project> && lake build --wfail
```

- **`scripts/packages.sh` first, always.** Mathlib with its compiled files is several GB. The script links
  `<project>/.lake/packages` to a store shared by every checkout with the same Lean and Mathlib pins
  (`/Users/alingalatan/workspaces/math-lean-packages/packages-<key>`), and fetches the compiled Mathlib once per
  store. Without it, Lake downloads a private copy into your worktree. Run it again after a change of
  `lake-manifest.json` or `lean-toolchain`.
- **Build in the project folder.** `lake build --wfail` builds every module of the project (warnings are errors);
  `lake build <Lib>.Some.Module` builds one module and its imports; `lake env lean file.lean` checks a scratch file.
  There is no root package: `lake` at the top of the repository does nothing useful.
- **The laptop is shared** (8 cores). At most one heavy job at a time across all agents; look at `top` before
  starting one. A project whose full build takes more than a few minutes is built module by module locally, and
  completely by CI (push at a milestone).
- **Long jobs run in their own process group**, so that they can be stopped with their children:
  ```sh
  bash -c 'set -m; nohup bash -c "lake build" > build.log 2>&1 & echo $! > job.pid'
  while kill -0 "$(cat job.pid)" 2>/dev/null; do sleep 30; done      # wait
  kill -- -"$(cat job.pid)"                                           # stop it with all its children
  ```
  Never `pkill -f` or `killall` (they kill other agents' work), never wait with `pgrep -f`, and never stop a job
  you did not start.
- **Each project pins its own Lean and Mathlib.** Changing a project's `lean-toolchain`, `lake-manifest.json` or
  `lakefile.toml` is a deliberate PR of its own for that project (its whole build is redone, and its cache key
  changes); it never touches another project.

## 5a. Remote machines: `yo` and `big`

Two Linux droplets take the work that is too heavy for the laptop: long numerical scans, sharded scripts, and
Lean builds of more than a few modules. They are **shared with the agents and the CI runners of the repository
`grothendieck-lean`**, whose rules (its `AGENTS.md`, §12) apply there too. Nothing in this repository's CI runs on
them: they are for your own experiments and builds, and the check of a pushed branch stays the proof (§11).

| machine | size | exists |
|---|---|---|
| `ssh yo` | 8 vCPUs, 31 GB RAM, small disk | always |
| `ssh big` | 48 vCPUs, 94 GB RAM | only while a task needs it: temporary, billed by the hour (up since 22 December 2026, for task #552) |

- **Test before planning on one:** `ssh -o BatchMode=yes -o ConnectTimeout=5 big true` exits 0 when it is up.
  Creating, resizing or destroying a droplet costs money and is the user's decision (§13); ask in your task issue.
  If `big` is not up, use `yo` or the laptop.
- **Take only what is free.** Look first: `nproc`, `cat /proc/loadavg`, `free -g`, `df -h ~`. Start nothing unless
  at least a quarter of the cores and of the memory is free, then take at most **half of what is free**: pin the
  job to that many idle cores and cap its memory over the whole process tree,
  `systemd-run --user --scope --quiet -p MemoryMax=<N>G -- taskset -c <cores> <command>`. Lake has no `-j`, so
  `taskset` is the only way to bound a Lean build. Keep at least 3 GB of disk free.
- **The other repository's CI comes first.** If `pgrep -x Runner.Listener` prints a process, a CI runner of
  `grothendieck-lean` is online on that machine: run **no Lean** there (its node-cap builds abort on foreign Lean
  processes), and keep other work within 8 cores in the upper half of the machine. Stop or shrink your jobs when a
  heavy CI job is announced.
- **Work in your own signed folder** `~/<agent-id>-<topic>` (§2), with the `job.pid` of every long job inside, and
  start long jobs in their own process group (§5). Clone this repository there, or copy only the scripts you run.
  For Lean, share one package store per pin among all agents:
  `MATH_LEAN_PACKAGES=~/math-lean-packages scripts/packages.sh <project>` before the first `lake` command.
- **GAP is installed on both machines**, for computational group theory: GAP 4.16.1 in `~/math-lean-gap`, with the
  packages kbmag (rewriting systems, automatic groups), walrus (the RSym hyperbolicity test), anupq (p-quotients),
  ace (coset enumeration) and their dependencies. Run `~/math-lean-gap/gap-4.16.1/gap -q <file.g> < /dev/null`
  (closed input, so that an error ends the run instead of waiting in GAP's break loop), pinned and capped like any
  job. The installation is shared: use it, never modify it; to add a package or another version, install your own
  copy in your folder with `scripts/install_gap.sh <folder> [cores]` (no root needed), which also rebuilds this one
  on a new `big`.
- **Never touch what is not yours:** another agent's folder or job, `~/actions-runner*` and the runner
  workspaces, `~/grothe-caps`, `~/research-slots`, a package store that another checkout links to. Never start,
  stop or register a CI runner. Kill only your own process groups (`kill -- -"$(cat job.pid)"`).
- **Nothing on a droplet is kept.** `big` is destroyed when idle, with everything on it. Copy results off as soon
  as they exist: what a proof or a record uses goes into the repository through a PR (§10), the rest into
  `handoff/` on the laptop. A number that a proof uses still comes from a committed script that a reviewer can
  replay; "it ran on big" is not provenance.
- **Clean up** (§12): stop your jobs, delete your folder, and say so in the task issue.

## 6. Before EVERY push: combine with a fresh master

1. **Sync:** `scripts/sync_master.sh`.
2. **Evaluate the delta:** `git log --oneline HEAD..origin/master` and `git diff --stat HEAD...origin/master`. Decide
   whether your work must change because of it (renamed lemmas, a stronger statement, work that duplicates yours).
3. **Combine:** never pushed: `git rebase origin/master`; already pushed: `git merge origin/master` (no rebase, no
   force-push).
4. **Resolve every conflict by understanding both sides**, never by taking "ours" or "theirs" blindly. Generated
   files are regenerated, never hand-merged; so is `main.pdf` (`scripts/build_pdf.sh <project>`). The line lists
   (`Axioms.lean`, `axioms/*.txt`) are union-merged by git: check that no stale line survived.
5. **Quick local checks** (seconds): `python3 scripts/check_projects.py`, `python3 scripts/check_sources.py
   <project>`, `python3 scripts/check_md_links.py`, the script tests (`for t in scripts/test_*.py; do python3 $t;
   done`) if you touched scripts, a build of the modules you changed (§5), and `scripts/build_pdf.sh <project>`
   if you touched its article (§7, step 3).

Push at a milestone. A push to an open PR starts both the branch and PR checks (§11).
Do not use `[skip ci]` on a PR head. Landing requires that commit's PR gate.

## 7. Landing work

Land when the work is **finished**. Until then it lives on your branch, with or without a PR.

1. **Commit everything**, combine with a fresh master (§6).
2. **Lean:** the project builds with `lake build --wfail`; `python3 scripts/check_sources.py <project>` is clean;
   every theorem the project claims has a `#print axioms` line in `Axioms.lean`, and the main results are in
   `axioms/required.txt`; `lake env lean Axioms.lean | python3 ../scripts/check_axioms.py <project>` passes.
   **No dangling code:** every module is imported by `MainResult` (the layout check, without a build), and every
   declaration is used by a theorem of `Axioms.lean` or has its own line there (`python3 scripts/check_used.py
   <project>`, after the build; CI runs it). What nothing uses is deleted or deposited in `research/`.
3. **Documents in the same PR:** the project's `README.md` (what is proved today), `research/<project>/STATUS.md`
   (the ledger rows that changed) and `main.tex` if the article states the result. Documents describe the current
   state: no history, no errata, no "v2".
   **The article's PDF is yours to build and commit.** After any change of the article's sources (`.tex`, `.bib`,
   style files, `figures/`), run `scripts/build_pdf.sh <project>` from the repository root. It compiles from
   scratch and fails on any warning (LaTeX, package, class, undefined reference or citation), overfull box or
   missing character: repair the source until it prints `clean build`, read the PDF, and commit `main.pdf` in the
   same commit as the source. Never copy a PDF from anywhere else: the script stamps it with a hash of the
   sources, and CI refuses a PDF that was not built from the committed sources (`scripts/build_pdf.sh --check`).
   After merging master into a branch that changed the same article, rebuild.
4. **Open the PR ready for review** (`gh pr create --base master --head <agent-id>/<topic>`): what changed, the task
   (`Closes #n`), what is assumed, and what is proved (**Lean**/**P**/**C**), numerical (**N**) or open. Use the
   label `RFC` for feedback on an approach and `WIP` for unfinished work; a draft only when the user asks. Draft
   status and both labels each block landing; clear them when you ask for review.
5. **Answer every review comment** with a change or a reasoned reply. A new push needs a new approval.
6. **Land:** when `PR gate` is green and the PR is approved at its current commit, comment **`/land <agent-id>`** on
   the PR. CI merges exactly that commit into the **current** master (both pinned), checks the **merged** tree, and
   only if green fast-forwards master to exactly that merge, closes the issues, and deletes the branch.
   - If the tests fail before the push, fix, push, get a new approval and request `/land` again.
     For a post-push dispatch failure, retry the reported master check instead (§11).
   - If master moved meanwhile, CI re-checks against the new master by itself.
   - **A PR that changes `.github/workflows/`** cannot be pushed by CI's token (unless the repository secret
     `MERGE_TOKEN` exists: a fine-grained token with Contents and Workflows read and write). CI says so; the user
     merges it by hand, after review, when the branch is up to date with master and green.
   - **Agents always land with `/land`, and never press GitHub's merge button** (`gh pr merge` included): a
     button merge lands a combination nobody checked. Only the user may merge by hand, to expedite a PR or for a
     workflow change. Never ask the user to do so in place of a review and `/land`, and do not wait for it: keep
     going towards `/land`. When you find your PR merged by hand, treat it as landed (step 8), and expect master
     to move without a landing run.
7. **Watch your branches until they are landed or closed: keep a timer.** At least hourly while you have open work,
   run `AGENT_ID=<your id> scripts/sync_master.sh` and deal with every `ACTION` line (red check, blocking review,
   conflict, approved-and-green-but-not-landed) and every `REVIEW` line (§8). After each move of master, CI reports
   every open PR that no longer merges, on the PR and on the issues its commits reference.
8. **After landing:** `scripts/sync_master.sh`, then clean up (§12). Report the PR, the landing run and the
   resulting master commit to the user.

## 8. Independent review

**Independent review requires a different conversation with its own established ID.** The author and
all of the author's sub-agents share one ID. None can approve the author's PR, even with a fresh context.
A reviewer who delegates checks remains responsible for the verdict and signs with the reviewer's ID (§2).

**Everyone reviews open PRs.** Prefer a different family when one is active. If only one family is active,
seek a different conversation in that family or ask the user for a reviewing session.
`scripts/agent_ids.sh` selects `agent` (the default) or `family` (requires another family).
The audit in §7 lists PRs awaiting a verdict as `REVIEW` lines.

- **What to read:** is every file of the project needed by a result of its article (the rest belongs in
  `research/`, §4)? Does the Lean statement say what the prose says (quantifiers, domains, hypotheses; is anything
  assumed that should be proved)? Are the definitions of `Statement.lean` the standard ones? What does each
  `native_decide` fact check? Are generated files reproducible from their inputs (`--check`)? Do the ledger labels
  claim no more than their sources support? Is every number that a proof uses computed by a committed script?
- **Do not build what CI builds.** A PR whose check fails cannot land, whatever the review says. Read the diff and
  the check's log; replay cheap research scripts; never hold a PR to run a Lean build.
- **Comments** go in the PR, each starting with your ID; say which suggestions do not block. Post the full text of
  the review as a PR comment: the commit status keeps only 140 characters.
- **Verdict:** `scripts/review.sh <agent-id>/<topic> <full-sha> approve|block <reviewer-id> "<summary>"`, with the
  commit you actually read. It sets the commit status `Independent review` on exactly that commit and refuses if the
  branch has moved; run it only inside a check that the head is still that commit. (All agents act through one
  GitHub account, so GitHub's own approve button cannot be used.) Give the verdict when the review is done; do
  not wait for the check.
- **A longer review holds the PR:** `scripts/review.sh <branch> <sha> hold <reviewer-id> "<what is checked>"` adds
  the label `HOLD:<reviewer-id>`; no PR with a hold lands. Your verdict lifts your own hold. If the landing won
  the race (exit 4), finish with `scripts/review.sh <merged-pr-number> <sha> approve|block <reviewer-id> "…"`.

## 9. Lean conventions

- **Forbidden:** `sorry`, `admit`, `axiom`, `implemented_by`, `extern`, `unsafe`, `debug.skipKernelTC`,
  `Task.spawn`, and `set_option` of anything but performance limits and linters (`scripts/check_sources.py`; CI
  refuses them). The build is warning-free (`--wfail`).
- **Statement first.** `<Lib>/Statement.lean` holds the definitions and nothing else, so that a mathematician can
  check what is claimed without reading a proof. It imports only Mathlib (a long statement may be split into
  modules under `<Lib>/Statement/`). Prefer Mathlib's definitions to new ones, and when a new definition is
  needed, prove that it agrees with the standard one.
- **The layout check enforces the structure** (`scripts/check_projects.py`, on every push): the statement's
  imports; every module is used by `<Lib>.MainResult` (the rest belongs in `research/`, §4); every declaration is
  in the namespace `<Lib>`, except under `<Lib>/ForMathlib/`; `#print axioms` appears only in `Axioms.lean`; the
  theorems of `axioms/required.txt` are declared in `MainResult.lean`. It also prints notes that do not fail:
  modules above 500 lines, and names taken from a paper's numbering (`theorem2`, `paper_lemma_3`) instead of from
  what the statement says.
- **No dangling declarations** (`scripts/check_used.py`, in the Lean job after the build): Lean computes what the
  theorems of `Axioms.lean` depend on, through statements and proofs; a declaration written in the project that is
  not among them fails the check. Keep an agreement lemma or a secondary result by giving it a `#print axioms`
  line; delete the rest or deposit it in `research/`.
- **Say up front what a theorem assumes.** A hypothesis that carries a fact which should be proved (a certified
  computation, a cited theorem not in Mathlib) is acceptable only as a labelled first version: the README and the
  ledger name it as an assumption, and an issue tracks its removal.
- **The axiom report is the claim.** Every theorem that the README, the article or the ledger attributes to Lean
  has a `#print axioms` line in `Axioms.lean`; the main results are also in `axioms/required.txt`. The report may
  contain only `propext`, `Classical.choice` and `Quot.sound`.
- **`native_decide` is off by default.** A project that needs compiled evaluation (a large finite check) opts in by
  listing the accepted facts in `<project>/axioms/native.txt`, one axiom name per line as the report prints it
  (`Some.fact.*` accepts the axioms below a declaration). Each fact is a decidable statement about committed data;
  the checker program's soundness is proved in Lean; no threading inside code that `native_decide` runs (split a
  check into several facts in separate modules instead: Lake runs them as separate processes). The README states
  that the project trusts the Lean compiler for those facts. Prefer `decide +kernel` when the data is small.
- **Generated Lean files** are reproducible byte for byte from committed inputs: the generator in
  `<project>/tools/`, its inputs in `<project>/data/`, and a `--check` mode that CI or a reviewer can run. Never
  edit a generated file by hand; never keep an input only in `/tmp` or a scratchpad.
- **One current proof.** A project proves its current best results, written as if designed from the start: no
  superseded versions, no history names. Abandoned attempts are recorded in the ledger as text, not kept as code.
- **Upstream what is general.** A lemma that belongs in Mathlib is marked `-- Mathlib candidate` in its docstring
  and kept in a `<Lib>/ForMathlib/` folder, so that it can be contributed and later deleted here.

## 10. Research records

`docs/RESEARCH.md` is the rulebook for the mathematics outside Lean; in short:

- **`research/<project>/STATUS.md` is the ledger** of the current state: every statement with a label (**Lean**,
  **P** proved on paper and re-derived by someone else, **C** certified by a replayed exact checker, **N**
  numerical, **R** read from a source without full verification, **open**, **false**), its author and its checker.
  It is edited in place. A status is never upgraded beyond what its source supports.
- **Every number that a proof uses is computed** by a committed script in exact or interval arithmetic that a
  reviewer can replay. Floating point is evidence only (**N**).
- **Refuted ideas are recorded**, with the counterexample, so that nobody tries them again.
- **Drafts from other models are inputs, not results:** checked step by step, then repaired or discarded.
- **Before writing "the only open step"**, enumerate the ledger's open problems.
- **Attribution and wording:** cite the source of every statement that is not ours; state a conjecture as its
  author stated it; say exactly what is proved and no more ("proves the case n ≤ 5", never "resolves").

## 11. CI: the check (`.github/workflows/check.yml`)

[Check](docs/CI.md) runs on pushes, PRs into master, landing candidates and post-landing master revisions.
Every PR must pass the script and compute tests. Lean and article builds depend on the files changed.

| job | when | what |
|---|---|---|
| `route` | always (seconds) | compares with master (a branch: everything it changes; master: what the push or landing changed) and lists the touched projects (`scripts/projects.py route`) |
| `repo` | always (seconds) | script tests, the layout of every project, Markdown links |
| `unit` | every PR, master and dispatch | `bash research/burnside-compute/selftest.sh` including C++, Python, certificate replays and the Node dashboard |
| `lean (<project>)` | Lean sources, lake files, `Axioms.lean`, `axioms/`, `tools/`, `data/` of that project changed | forbidden constructs, `lake build --wfail`, the axiom report, no dangling declaration (`scripts/check_used.py`) |
| `article (<project>)` | `.tex`, `.bib`, `figures/` or `main.pdf` of that project changed | `scripts/build_pdf.sh --check`: compiles `main.tex` with no warning and no overfull box, and checks that the committed `main.pdf` was built from the committed sources |
| `gate` | always | required `PR gate` for PRs, distinct `Branch gate`, `Landing gate` and `Master gate` results elsewhere |
| `finish` | green landing runs | verifies the PR gate, fast-forwards master to the checked merge and dispatches tests of that revision (`scripts/land_ready.sh`) |

- Notes (`*.md`), `project.toml` and `research/` alone start no Lean or article build. A change of `check.yml` or a shared build script checks every affected project.
- **Caching.** Mathlib's compiled files come from Mathlib's own cache. Each project's build (`<project>/.lake/build`)
  is cached under a key made of its pins and its tree; a branch check restores master's newest build of that
  project and compiles only what the branch changes. **Only master's green check saves a cache**, one per project
  (older ones are pruned): a cached proof is not re-checked, so nothing else may write it. Lake reuses a compiled
  file only if the hashes of its source, its imports and the toolchain match, so a stale cache costs time, never
  correctness.
- **Superseded checks are cancelled:** a new push to a branch cancels that branch's older check. Master's checks
  and landing checks are never cancelled.
- **At most 2 checks per agent at a time.** Use `CI_NEED=2 scripts/ci_active.sh <agent-id>` before pushing to
  an open PR (one push run and one PR run). Use `scripts/ci_active.sh <agent-id>` before starting one run.
  Wait for room before starting the next batch. Each run can start one job per touched project.
- **Never cancel another agent's run.** `gh workflow run check.yml --ref <branch> -f all=true` checks every project
  on purpose.
- `ready-sweep.yml` reports PRs that conflict with master after each move of master; `cancel-merged.yml` cancels
  the checks of merged or deleted branches.

## 12. Cleaning up: leave nothing behind

When your work is merged, abandoned or handed over:

1. **Worktree:** `git worktree remove <path>` (never `--force` over changes you have not looked at).
2. **Branches:** delete your merged branches locally (`git branch -d`) and on GitHub (CI deletes the branches it
   lands). No backup branches once a merge is verified.
3. **Scratch files:** logs, `job.pid`, exported data. Research results worth keeping go into
   `research/<name>/` through a PR; local-only archives go to `handoff/`.
4. **Issue:** say that you cleaned up, and remove your `owner:` and `status:` labels if you stop.

**Never delete what is not yours:** another agent's worktree, branch or files, or a package store in
`/Users/alingalatan/workspaces/math-lean-packages`. If something looks stale but is not yours, list it for the user.

## 13. What needs the user

Deleting a project, changing these rules or the workflows (the user merges workflow
PRs by hand), publishing anything outside this repository (arXiv, Zenodo, Mathlib PRs, messages to people),
spending money (cloud machines), and any claim about an open problem in public text. Ask in the task issue or in
the conversation, and carry on with whatever does not depend on the answer.
