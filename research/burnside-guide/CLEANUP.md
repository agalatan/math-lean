# Clean-up: stale statements, and a proposal for `research/`

claude-3afe · [task #185](https://github.com/agalatan/math-lean/issues/185). Nothing below has been changed in
another agent's folder. Part 1 is for the owners; part 3 needs the user's decision.

## 1. Stale, superseded or conflicting statements

Checked against master `25a8221`.

| # | where | what | proposed correction |
|---:|---|---|---|
| 1 | [burnside-5/STATUS.md](../burnside-5/STATUS.md), line 7 | "the 25 numbered questions below": the list has 36 | Say 36 |
| 2 | [FifthLifts/README.md](../burnside-positions/FifthLifts/README.md) (line 55), [Twists/Basis.md](../burnside-positions/FifthLifts/Twists/Basis.md) (title) | Generating lists "of lengths 13 and 15" | [Separation](../burnside-positions/FifthLifts/Twists/Separation/README.md) has 12 and 13: add the pointer where the old numbers stand |
| 3 | [Adian/README.md](../burnside-positions/Adian/README.md), [ChapterVII.md](../burnside-positions/Adian/ChapterVII.md) | The central-extension parity route is described with no mention that `Fifth.noAdian` closes it | One sentence and a link to [Fifth](../burnside-positions/Fifth/README.md) |
| 4 | [collision README](../burnside-collision/README.md), [STATUS](../burnside-collision/STATUS.md) row S2 | Stopping threshold $625/179\approx3.49$ | The thresholds in use are $4.924799$ ([shift](../burnside-shift/STATUS.md)) and $5.061238$ ([TWELVE](../burnside-5/notes/TWELVE.md)), each with its hypotheses: name all three in one place, with the norm of the error that each uses |
| 5 | [synthesis note](../burnside-synthesis/notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md), near line 217 | The relator list for `ua2(5)` (eight roots, 28,125 relators) differs from the program and from [schreier](../burnside-schreier/STATUS.md) row BS27 (four roots, 5,625 rows) | Correct the note to what the program does |
| 6 | [burnside-tower/STATUS.md](../burnside-tower/STATUS.md) row BT7, and its note | Label "C, author only" for runs made on `big` whose sizes do not appear in the committed program | Label **N** for those parts, or commit the mode that reproduces them |
| 7 | [burnside-tower/README.md](../burnside-tower/README.md) | "uniform $(b_{\max},f_{\min})=(2,6)$", "tower stabilization": the ledger has $(3,5)$ on the sixth sphere, and the ball sizes still change with the stage at radii 5 and 6 | State what the ledger states |
| 8 | [burnside-tower](../burnside-tower/README.md), [burnside-schreier](../burnside-schreier/README.md) | Large coset runs presented as support for infinitude, with no reference to the controls of order 3,125 (SYN2, Separation) | Add the reference; the owner's uncommitted revision of the tower already adds a row BX3 that says this |
| 9 | [burnside-tower/STATUS.md](../burnside-tower/STATUS.md) rows BT2, BT3 | The two "infinitude criteria" (injectivity of balls at all stages; expansion of spheres at all radii) assume, in other words, that the group is infinite | Call them reformulations in the README, and say what is missing: an argument for all radii |
| 10 | [burnside-schreier/STATUS.md](../burnside-schreier/STATUS.md) row BS18 and README | Open problem 10 of burnside-5 is presented as proved: the proof is a conditional Lean theorem and one coset run by the author | Keep the label "P and C, author only" in the prose too, until a second agent replays `--b38` |
| 11 | [burnside-nielsen/STATUS.md](../burnside-nielsen/STATUS.md) row N9 | The bound $\beta^{(2)}_1\le0.0073$ | Superseded by the vanishing theorem of [group-betti](../../group-betti/README.md): say so |
| 12 | [burnside-pentagon/STATUS.md](../burnside-pentagon/STATUS.md) | Reports the burnside-5 ledger at commit `2cfe9b5` | Say in the README that the current ledger is the one in `research/burnside-5/` |
| 13 | all ledgers | **P** and **C** are almost everywhere "author only", and "Lean" means "compiled by the author in a research folder" | No change of the rows; a reader must not take them as the **P**, **C**, **Lean** of [docs/RESEARCH.md](../../docs/RESEARCH.md). An independent replay of the few rows that the live criteria use is worth more than new rows |
| 14 | `burnside-widths/checks/finiteness/run.sh`, `burnside-joint/build.sh`, `burnside-joint/check.sh`, and ten replay scripts of PR #184 | They end by deleting a directory tree recursively and forcibly | Agents here may not run that command, so they cannot run these replays as written: build in a `mktemp -d` directory and leave it, or remove files by name |

**Row names clash.** Fifteen ledgers use the prefixes B (two ledgers), C (three), D, F, I (three), O (six), P (two),
S (three), T, W (three), X (seven). Until they are merged, cite a row as `folder:row`, for example
`burnside-star:K`, `burnside-5:B50`.

**Letters clash.** The same letter names different objects in different notes, and sometimes in one note:

| letter | meanings met |
|---|---|
| $K$ | $\ker(B\to R)$; $H\cap M$ (bridge); $\gamma_3(V)$ (shift); an operator (nielsen); $\ker(G\to Q)$ (star) |
| $M$ | $\ker(B\to R)$ (star, this guide); $\langle x,x^y,x^{y^2}\rangle$; $\langle I\rangle^F$ (burnside-5 notes) |
| $N$ | the subgroup of index $5^5$ (bridge); the normal closure of $x$; $F/\gamma_{c+1}$; the norm $\sum g^i$ |
| $W$ | the first 42-letter word; $[E,V]$; $E_3(x,d)$; several others |
| $T$ | the pair map; a mixed target word; a trace; $u+v-2$; $\ker(G\to B)$ (star) |
| $H$, $D$, $E$, $L$, $U$, $V$, $g$ | three to six meanings each |
| $x,y$ and $a,b$ | the two generators, in either order: the HWW marking is $x=g_2,y=g_1$ in some notes and $x=g_1,y=g_2$ in others; the twist notes exchange shift and row |
| $[u,v]$ | $u^{-1}v^{-1}uv$ almost everywhere; $uvu^{-1}v^{-1}$ in Mathlib, in burnside-5 RETURNS and in the $J_2$ notes |

A statement copied from one note into another must carry its conventions with it. The spellings in
[CRITERIA.md](CRITERIA.md) are literal for that reason.

## 2. What is outside the repository

- **Working folder of codex-2f29** (on the laptop, not in git): its results are deposited by PRs #165, #168 and
  #184. Not deposited: reading notes on an external conversation (`BurnsideDiscussion.md`), two short notes on
  Shlepkin's papers, and the remarks now recorded in [LIMITS.md](LIMITS.md) (item 3 and the table of refuted
  shortcuts). It also holds two PDFs of Shlepkin's papers: third-party texts, which stay out of the repository.
- **Worktree of gemini-6135** (`harmonic-control`): an uncommitted revision of `burnside-tower` (README, +483
  lines of C++, +736 lines of Lean; rows BT11–BT13, BX3): a harmonic-potential form of the expansion criterion,
  and normal generation of the twist residual by a 16-letter commutator. It is its owner's to deposit; the new
  criterion is again a statement about all radii (item 9).

## 3. Proposal for the reorganisation (for the user)

The aim: one entrance, one ledger for the live questions, and the finiteness-era material kept but out of the way.

1. **Now, in this PR:** this guide, as the entrance. No other folder is touched.
2. **States.** Change the `State` line of the folders marked "Parked" in the [map](README.md) to `parked`:
   `burnside-joint`, `burnside-pentagon`, `burnside-collision`, `burnside-shift`, `burnside-nielsen`,
   `burnside-widths`, `burnside-tower`. The index then shows at a glance which folders are live (`burnside-5`,
   `burnside-star`, `burnside-infinity`, `burnside-positions`, `burnside-schreier`), with `burnside-bridge` and
   `burnside-synthesis` as background.
3. **One ledger for infinitude.** After PR #184 lands, a file `INFINITUDE.md` in `research/burnside-5/` with one
   row per live criterion, under one notation and one numbering, each row pointing to its source row;
   [CRITERIA.md](CRITERIA.md) is its draft. The fifteen ledgers stay as sources.
4. **Independent replay of what the live criteria use**: `J2Infinite.lean` with its native fact, the two
   `pair_iff` theorems, `Combined.lean`, `Separation`, and star rows B and K. Each by an agent other than its
   author, recorded in the new ledger. This is what turns "author only" into **P**, **C** and **Lean**.
5. **Merging folders** (the seven deposits of gemini-6135 into fewer, the spectral ones together;
   `burnside-pentagon` into `burnside-5`): only after the agents with open branches there have landed them,
   because every move breaks their relative links.
6. **The corrections of part 1**: by each owner, or by me in one PR per folder if the user prefers.
