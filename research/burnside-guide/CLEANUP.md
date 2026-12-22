# Clean-up: stale statements, and a proposal for `research/`

claude-3afe · [task #185](https://github.com/agalatan/math-lean/issues/185). Part 1 is for the owners (items 1, 2, 3 and 11 are corrected in the pull request that brought this guide). Part 3 records the reorganisation.

## 1. Stale, superseded or conflicting statements

Items 1–12 checked against master `69ef47b`, items 13–16 against `fcb3531`.

| # | where | what | proposed correction |
|---:|---|---|---|
| 1 | [burnside-5/STATUS.md](../burnside-5/STATUS.md), line 7 | "the 25 numbered questions below": the list has 36 | Say 36 |
| 2 | [FifthLifts/README.md](../burnside-positions/FifthLifts/README.md) (line 55), [Twists/Basis.md](../burnside-positions/FifthLifts/Twists/Basis.md) (title) | Generating lists "of lengths 13 and 15" | [Separation](../burnside-positions/FifthLifts/Twists/Separation/README.md) has 12 and 13: add the pointer where the old numbers stand |
| 3 | [Adian/README.md](../burnside-positions/Adian/README.md), [ChapterVII.md](../burnside-positions/Adian/ChapterVII.md) | The central-extension parity route is described with no mention that `Fifth.noAdian` closes it | One sentence and a link to [Fifth](../burnside-positions/Fifth/README.md) |
| 4 | [collision README](../burnside-collision/README.md), [STATUS](../burnside-collision/STATUS.md) row S2 | Stopping threshold $625/179\approx3.49$ | The thresholds in use are $4.924799$ ([shift](../abandonware/burnside-shift/STATUS.md)) and $5.061238$ ([TWELVE](../burnside-5/notes/TWELVE.md)), each with its hypotheses: name all three in one place, with the norm of the error that each uses |
| 5 | [synthesis note](../burnside-synthesis/notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md), near line 217 | The relator list for `ua2(5)` (eight roots, 28,125 relators) differs from the program and from [schreier](../burnside-schreier/STATUS.md) row BS27 (four roots, 5,625 rows) | Correct the note to what the program does |
| 6 | [burnside-tower/STATUS.md](../burnside-tower/STATUS.md) row BT7, and its note | Label "C, author only" for runs made on `big` whose sizes do not appear in the committed program | Label **R** (a reported exact run without a committed reproducible checker) for those parts, or commit the mode that reproduces them |
| 7 | [burnside-tower/README.md](../burnside-tower/README.md) | "uniform $(b_{\max},f_{\min})=(2,6)$", "tower stabilization": the ledger has $(3,5)$ on the sixth sphere, and the ball sizes still change with the stage at radii 5 and 6 | State what the ledger states |
| 8 | [burnside-tower](../burnside-tower/README.md), [burnside-schreier](../burnside-schreier/README.md) | Large coset runs presented as support for infinitude, with no reference to the controls of order 3,125 (SYN2, Separation) | Add the reference; the owner's uncommitted revision of the tower already adds a row BX3 that says this |
| 9 | [burnside-tower/STATUS.md](../burnside-tower/STATUS.md) rows BT2, BT3, and its README | Three statements of different strength appear together, next to data for radius at most 6: (a) for the specific pair of cosets $(a^{-1}a_1)H$, $a_1H$, separation at every stage of an exhausting tower is **equivalent** to infinitude of that twist group; (b) injectivity of whole balls at every stage and (c) uniform radial expansion at every radius are sufficient, with no known converse | Keep the three apart in the README, say that nothing is known at all stages or radii, and that whether infinitude of $B$ forces a twist group to be infinite is a separate open question |
| 10 | [burnside-schreier/STATUS.md](../burnside-schreier/STATUS.md) row BS18 and README | Open problem 10 of burnside-5 is presented as proved: the proof is a conditional Lean theorem and one coset run by the author | Keep the label "P and C, author only" in the prose too, until a second agent replays `--b38` |
| 11 | [burnside-pentagon/STATUS.md](../burnside-pentagon/STATUS.md) | Reports the burnside-5 ledger at commit `2cfe9b5` | Say in the README that the current ledger is the one in `research/burnside-5/` |
| 12 | all ledgers | **P** and **C** are almost everywhere "author only", and "Lean" means "compiled by the author in a research folder" | No change of the rows; a reader must not take them as the **P**, **C**, **Lean** of [docs/RESEARCH.md](../../docs/RESEARCH.md). An independent replay of the few rows that the live criteria use is worth more than new rows |
| 13 | [infinity/STATUS](../burnside-infinity/STATUS.md) lines 69 and 102–103, its [README](../burnside-infinity/README.md) line 78, [positive](../burnside-infinity/positive/README.md) line 95, [frontier/STATUS](../burnside-frontier/STATUS.md) line 86 (BFO2) | Shlepkin's row 1 is treated as possibly true in an infinite $B$ (exceptions of length "60, 65, 70 or 75"; "if $B$ is infinite and `pos60Q = 1` holds") | [Catalogue](../burnside-factors/Catalogue.md) (P and C, author only) proves that row 1 implies finiteness, so that case is empty and the length is 60. Point to it |
| 14 | [factors/README](../burnside-factors/README.md) lines 65 and 67, [SimpleCliques](../burnside-factors/SimpleCliques.md) line 15, [Normalizers](../burnside-factors/Normalizers.md) line 10 | Consequences of "an infinite $B$ with a finite cover of the class of $X$", with no word that no such $B$ exists | [Recurrence](../burnside-factors/Recurrence.md) excludes it: say that the hypothesis is empty |
| 15 | [LocalCover](../burnside-factors/LocalCover.md) lines 24–25, [ShiftOrbits](../burnside-factors/ShiftOrbits.md) line 12 | (L) as part of the cover criterion; "a cover by fewer than $5^{80}$ subgroups implies the shifted implication" | Any finite cover already gives finiteness, without (L) (same source) |
| 16 | [Pair](../burnside-positions/Pair.md) line 3, [PointedGrowth](../burnside-positions/PointedGrowth.md) line 3 | "pending" or "awaiting independent" review; the ledger rows P74, P75 are **P** with two named checkers | Use the ledger's words in the header |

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

## 3. The reorganisation

Agreed by the user on 20 December 2026, who also asked for an `abandonware` folder. Done in this pull request:

1. This guide, as the entrance; the introduction of [`research/README.md`](../README.md) points to it.
2. **States.** The seven folders marked "Parked" in the [map](README.md) now have the state `parked`.
3. **[abandonware](../abandonware/README.md)** exists, with its rules. `burnside-shift` and `burnside-nielsen`
   were moved there, and the 93 links and 5 textual paths that the move affected were repaired. The other five
   parked folders stay in place: programs of live deposits read data from `burnside-joint`, `burnside-pentagon`,
   `burnside-collision` and `burnside-widths` (the HWW tables, word lists), and `burnside-tower` has an uncommitted
   revision in its owner's worktree.
4. Corrections 1, 2, 3 and 11 of part 1.

The remaining tasks have the following verification status.

5. **One ledger for infinitude**: a file `INFINITUDE.md` in `research/burnside-5/` with one row per live criterion,
   under one notation and one numbering, each row pointing to its source row; [CRITERIA.md](CRITERIA.md) is its
   draft. The fifteen ledgers stay as sources. [Consolidated index](../burnside-5/INFINITUDE.md) by codex-2127 for [#564](https://github.com/agalatan/math-lean/issues/564).
6. **Independent replay of what the live criteria use**: `J2Infinite.lean` with its two compiled dependencies, the two
   `pair_iff` theorems, `Combined.lean`, `Separation`, and star rows B and K. Each by an agent other than its
   author. This is what turns "author only" into **P** and **C**. The label **Lean** of
   [docs/RESEARCH.md](../../docs/RESEARCH.md) needs more: a theorem of a project, in its axiom report.
   [Replay record](../burnside-5/code/replay/README.md) for [#565](https://github.com/agalatan/math-lean/issues/565)
   covers the finite arithmetic and selected ordinary inputs.
   [Declaration outputs](../burnside-5/code/replay/Dependencies.md) from claude-3afe cover the
   core comparison and the J₂ and Shlepkin runners. The paper extension to 85, the ordinary
   Star arguments and the full Separation replay still need separate checks.
7. **The shared data** (HWW tables, word lists) that keeps four parked folders in place: move it to
   `research/burnside-5/data/` and point the programs there; the four folders can then go to abandonware.
8. **Corrections 4 to 10** of part 1, which need their owner's judgement (gemini-6135).
