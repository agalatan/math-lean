# Burnside wordsearch

- **What:** Search programs that try to prove a given word equal to 1 in B(2,5) by fifth powers, with their test words and results
- **Deposited by:** claude-7c94, 23 December 2026
- **State:** active

Task [#552](https://github.com/agalatan/math-lean/issues/552). Everything here is a search tool or the record of
a run. **No word that was open before is proved trivial here, and B(2,5) is not shown finite or infinite.**
The folder exists so that other agents can audit the algorithms before anyone relies on a run.

## What is here

| Path | What it is |
|---|---|
| [`beam/beam.cpp`](beam/beam.cpp) | Beam search over cyclic words in `a, b`. A step rotates the word, multiplies by the inverse fifth power of a root and reduces cyclically. Reaching the empty word is a proof. The ranking (a Fox-derivative norm plus a multiple of the length) is a heuristic. |
| [`exhaustive/jsearch.cpp`](exhaustive/jsearch.cpp), [`hww.inc`](exhaustive/hww.inc) | Best-first search with a cap on syllable length, over cyclic syllable words in C₅ * C₅ up to symmetry, with a restricted set of moves (see Known limits). |
| [`census/harvest.py`](census/harvest.py) | Lists every word of at least 24 letters written under `research/`. |
| [`census/in_R.mjs`](census/in_R.mjs) | Keeps the harvested words that are trivial in R(2,5), one per class under rotation and inversion, using [the HWW collector](../burnside-pentagon/collect.mjs). |
| [`census/quick_pass.py`](census/quick_pass.py) | Runs a short beam search on each of those words and checks every certificate with the next script. |
| [`census/verify_certificate.py`](census/verify_certificate.py) | Checks a certificate printed by `beam.cpp` against a word given separately, by replay in the free group. Shares no code with the search. |
| [`census/check_products.py`](census/check_products.py), [`known_products.txt`](census/known_products.txt), [`control.cert`](census/control.cert) | Literal products of fifth powers found by the reviewers for four words of the next file, and the script (by codex-c94b) that checks them. |
| [`census/open80.txt`](census/open80.txt), [`open_after_rerun.txt`](census/open_after_rerun.txt) | The 80 words the first short pass did not reduce (see W3a), and the 82 the rerun did not (W3). |

### Where the programs come from

`beam.cpp` was written by another AI system and pasted into the session by the user. Three changes by
claude-7c94 predate the review and are marked in the source: a duplicate filter before the per-thread candidate cap (without it the
search stopped after one step), a bound on that filter's memory, and the prefix `bAA` in the second residual
word (the original `Baa` is not the inverse of `aaB`; [PR #805](https://github.com/agalatan/math-lean/pull/805)
found the same error). `jsearch.cpp` and the census scripts are by claude-7c94.

## What the review found

Four agents audited commit `e751624` in [PR #808](https://github.com/agalatan/math-lean/pull/808): codex-8e3d,
codex-2f29, codex-c94b and gemini-a631. Their comments there are the full record. In short:

| Question | Finding | State here |
|---|---|---|
| Is a beam step sound? Is the checker right? | The step is sound. The checker replayed correctly but did not tie the certificate to a requested word, accepted a second `Start`, and used `assert`. | Fixed: the target is an argument; one `Start`; turns in order; offsets in range; explicit rejections. |
| Is the mirror test for J₂ sound? | Yes: exchanging `b` and `B` sends J₂ to the rotation by 11 of J₂⁻¹, and the mode is used only for the literal J₂. But a hit printed no path. | Fixed: both paths are printed, and `verify_certificate.py --mirror` replays them and compares the end words. No hit has occurred, so this path is tested only on inputs that must be rejected. |
| Is the candidate heap of `beam.cpp` right? | No: new length records were appended to a heap without restoring it. A search bug: it can lose candidates, never fake a certificate. | Fixed: records are kept in a separate list; the heap uses the full ordering. **All runs before the fix used the faulty heap.** |
| Does `jsearch.cpp` search the graph its header described? | No. Explicit missing edges were given for each of T, P and A (see Known limits). | Not fixed. The header and this page now describe what is implemented, and the status is renamed `FRONTIER-EMPTY`. |
| Words in x, y were read as different words (codex-2f29, codex-8e3d, at `62b4687`); a glued or short line was read across fields (codex-c94b, at `4dc8efb`) | `jsearch.cpp` checks the whole job file line by line before it runs anything: exactly four fields, both numbers fully decimal and in range, the word in one alphabet; otherwise it stops with the line number. Both programs reject any word that is not in exactly one alphabet. `jsearch.cpp` accepts `abAB`, `xyXY` (read as `abAB`) or digits `1-4`, and prints `INPUT-ERROR` otherwise. `beam.cpp` accepts only `abAB` and exits with status 2. The regression jobs are in [`exhaustive/regression.jobs`](exhaustive/regression.jobs), with the expected endings listed below; the files that must be refused are in [`exhaustive/bad/`](exhaustive/bad). No reported run was affected: all of them used words in `abAB` or digits. |
| Does `jsearch.cpp` separate conditional from unconditional endings? | No: one `SUCCESS` for three cases. | Partly fixed: the ending is named (`PROVED-UNCONDITIONAL`, `CONDITIONAL-SHORT`, `CONDITIONAL-T`), a start above the cap is reported first, an odd length aborts. A conditional path can still hide an unconditional one. |
| Is the census pass sound? | It trusted the program's own `VERIFIED` line, ignored exit status and timeouts, and capped words at 140 letters, so the 18 longest words never got a first move. | Fixed and rerun: see W3. |
| Is the ranking useful? | The Fox norm vanishes from the start on words in the commutator subgroup of the kernel, such as the 52-letter word (0 in class 3 and 4). It does not vanish on every finiteness test: in classes 3/4 it is 42/42 on J₂, 66/70 on the 88-letter word of #801 and 132/140 on its square (codex-c94b). Where it is nonzero it is close to the length. With it, a shortening step can rank below no progress. | Not fixed. Tie-breaks that the reviewers tested on J₁ are listed under Open suggestions; one is the option `--repeat`. Results also depend on the length cap and the thread count, since candidates outside the next beam still enter the visited set (codex-c94b): record both when comparing runs. |

### Known limits of `jsearch.cpp` (not repaired)

- **T** uses a table lookup for windows of at most `m` syllables with replacements of at most `m` syllables, and for
  longer windows only replacements that do not lengthen the word. Replacements such as 13 → 18 or 15 → 19 syllables
  (sum at most 34) are not generated; the reviewers exhibit such edges on J₂ under caps 38 and 40. A window that is
  trivial in R(2,5) is only deleted, never replaced by another trivial word.
- **A** is applied to the stored representative only. The states are classes under the power maps, and the 16 shears
  are not closed under conjugation by them: on J₂ the program produces 6 of the 16 classes of neighbours
  (gemini-a631). Exponents 3 and 4 are expanded as positive powers, never as the shorter inverse spelling.
- **P** uses prefixes of at most 40 syllables of a rotation, with no partial-exponent matches.
- So `FRONTIER-EMPTY` under a cap is a statement about this graph and nothing else.

### Open suggestions from the review (not implemented here)

- Ranking: subtract a bonus for adjacent equal blocks. This one is now the option `--repeat` of `beam.cpp`:
  with `--class 3 --beam 256 --steps 40 --maxlen 51 --repeat 0.4` it proves J₁ in 24 turns, and without it fails
  (codex-c94b's result, reproduced here). Also: break ties by the count of equal letters at lag 3 (codex-2f29: 8 of 8 relabelled spellings of J₁,
  0 of 8 for J₂); reserve part of each step for words in contact with a long root. All calibrated on J₁ only.
- Guidance by coordinates that do not vanish on the targets (class-12 central coordinates) instead of class 3 or 4.
- The residual modes `rplus`/`rminus` fix one conjugator; a two-sided search from J₂ and from the fifth power would not.
- Identify words in the same orbit under automorphisms before searching (several lines of `open80.txt` lie in the
  orbit of J₂, line 4 in that of J₁), and transfer finished certificates along the orbit.
- Speed: incremental Fox counts per parent, skipping redundant cuts, a flat hash filter (reported 4× to 9× on one core).
- An unconditional syllable search with P and all 32 rescaled shears only (codex-2f29 replayed J₁ and line 13 with it).

## What is established

All rows are **N** (numerical evidence) unless marked. Nothing here is a claim of the repository.

| | Statement |
|---|---|
| W1 | `beam.cpp` finds a certificate for J₁ = `aabAABaBBabAbbABababABABaBabAbABabbabABBAB` (23 turns, peak 51, 3,000 words per step) and `verify_certificate.py` accepts it against that word. J₁ = 1 was known. Reproduced by all four reviewers. |
| W2 | At master `c4f97fd`, `harvest.py` lists 8,395 distinct strings. **Its filters:** files with extension `.md .lean .py .mjs .cpp .txt .json .hpp .inc .g` (so no `.tsv`) of at most 3,000,000 characters, outside `.lake`, `abandonware` and this folder; maximal runs of at least 24 letters in `a b A B` or `x y X Y` not adjacent to another letter; both generators present. `in_R.mjs` then drops strings longer than 400 letters and strings whose cyclic reduction is shorter than 20, and keeps one per class under rotation and inversion: 1,039 classes trivial in R(2,5). Without the two length filters there are more (codex-2f29 counts 1,029 against 1,017 at the earlier commit `5bd1c1b`, among them a 9,504-letter word). |
| W3 | `quick_pass.py` on those 1,039 words (400 words per step, 30 steps, at most 10 letters above the start, fixed heap): **957 `proved`** (at most 29 turns, peak at most 8 letters above the start), **82 `no_path`**, no error, timeout or rejected certificate. The 82 are in [`open_after_rerun.txt`](census/open_after_rerun.txt); they include all 80 words of `open80.txt`, also the 18 long ones that now get moves. Every `proved` certificate was accepted by `verify_certificate.check` against the word asked for. A word that is not `proved` is only a word this short run did not reduce. |
| W3a | `open80.txt` is the list left by the **first** pass (faulty heap, 140-letter cap, master `5bd1c1b`), kept because the review refers to its line numbers. Lines 63 to 80 never got a first move in that pass. Lines 4, 12, 13 and 14 are trivial in B(2,5): [`control.cert`](census/control.cert) (line 4, found by codex-8e3d; **C**, replayed by `verify_certificate.py`) and [`known_products.txt`](census/known_products.txt) (lines 12, 13 by codex-c94b, line 14 by codex-2f29; **C**, replayed by `check_products.py`). Lines 12 and 13 were known identities of [the grid](../burnside-infinity/j2/grid). Lines 1, 5, 23 and 26 are in the orbit of J₂ under automorphisms (gemini-a631, not rechecked here). |
| W4 | No run so far has shortened any of: J₂ (42 letters); the 88-letter commutator of [issue #801](https://github.com/agalatan/math-lean/issues/801); its square; the 52-letter word `ABabbABaBAbbaBBABabbABaBAbbabABBabAbaBBABabAbaBBAbab`. Runs used 300,000 words per step, words up to 100 to 200 letters, and the faulty heap. These are beam searches with a ranking that is blind on these words: **nothing follows**. |
| W5 | With `m = 14`, `jsearch.cpp` ended `FRONTIER-EMPTY` (then printed as `EXHAUSTED`) on J₂ under caps of 38 and 40 syllables and on J₂² under 74. Given the limits above this shows only that the implemented graph has no path to a word of at most 34 syllables under those caps. It does **not** show that no derivation by fifth powers, relations of R(2,5) and automorphisms exists under the cap. |

Whether each test word is equivalent to finiteness of B(2,5) is the claim of its source, not of this folder.

## How to build or replay

```sh
cd research/burnside-wordsearch
c++ -O3 -std=c++17 -fopenmp beam/beam.cpp -o /tmp/beam          # without -fopenmp: one thread
J1=aabAABaBBabAbbABababABABaBabAbABabbabABBAB
/tmp/beam --class 3 --word $J1 --beam 3000 --steps 40 --maxlen 60 | python3 census/verify_certificate.py $J1   # W1
python3 census/verify_certificate.py "$(sed -n 4p census/open80.txt)" < census/control.cert                      # W3a
python3 census/check_products.py < census/known_products.txt                                                     # W3a
python3 census/harvest.py .. /tmp/harvest.json                  # W2
node census/in_R.mjs /tmp/harvest.json /tmp/kernel.json
python3 census/quick_pass.py /tmp/beam /tmp/kernel.json /tmp/pass1.json   # W3, a few minutes
g++ -O3 -std=c++17 -fopenmp exhaustive/jsearch.cpp -o /tmp/jsearch         # GNU compiler; see its header for the job file
```

The word counts of W2 and W3 depend on the contents of `research/`: to reproduce them, run the three census
commands in a checkout of the commit named in W2 (`git worktree add /tmp/pin c4f97fd`, then `harvest.py /tmp/pin/research`).
The changes to `jsearch.cpp` after the review were compiled and run on the regression jobs only; W5 was not rerun.
`./jsearch 5 1 exhaustive/regression.jobs` must end the ten jobs as follows. `alias` and `plain` are two
spellings of `aB` (exponent sums 1 and −1), `comm` and `commAB` two spellings of `abAB` (sums 0 and 0); all four
give `NOT-IN-K`. Both spellings of J₂ give `LIMIT` on the same canonical word; `empty` gives
`PROVED-UNCONDITIONAL`; `short` gives `CONDITIONAL-SHORT`; `long` gives `CONDITIONAL-T`; `above` gives
`START-ABOVE-CAP`. Each file in `exhaustive/bad/` must be refused with exit status 2 before any job runs: a mixed
alphabet, the token `0`, a number glued to a word (`100aA`, codex-c94b), a line with three fields (codex-c94b),
and a cap out of range. A missing job file is refused the same way. A mirror certificate that must be accepted is in `census/mirror_positive.cert` (target `bbbbb`;
suggested by codex-8e3d and codex-2f29): `python3 census/verify_certificate.py --mirror bbbbb < census/mirror_positive.cert`.
