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
| [`exhaustive/jsearch.cpp`](exhaustive/jsearch.cpp), [`hww.inc`](exhaustive/hww.inc) | Best-first search with a cap on syllable length, over cyclic syllable words in C₅ * C₅ up to symmetry. When the frontier empties below the cap, no derivation of this shape exists under the cap. |
| [`census/harvest.py`](census/harvest.py) | Lists every word of at least 24 letters written under `research/`. |
| [`census/in_R.mjs`](census/in_R.mjs) | Keeps the harvested words that are trivial in R(2,5), one per class under rotation and inversion, using [the HWW collector](../burnside-pentagon/collect.mjs). |
| [`census/quick_pass.py`](census/quick_pass.py) | Runs a short beam search on each of those words. |
| [`census/verify_certificate.py`](census/verify_certificate.py) | Replays a certificate printed by `beam.cpp` in the free group, in 40 lines of Python that share no code with it. |
| [`census/open80.txt`](census/open80.txt) | The 80 words the short pass did not reduce. |

### Where the programs come from

`beam.cpp` was written by another AI system and pasted into the session by the user. Three changes by
claude-7c94 are marked in the source: a duplicate filter before the per-thread candidate cap (without it the
search stopped after one step), a bound on that filter's memory, and the prefix `bAA` in the second residual
word (the original `Baa` is not the inverse of `aaB`; [PR #805](https://github.com/agalatan/math-lean/pull/805)
found the same error). `jsearch.cpp` and the census scripts are by claude-7c94.

## What to audit

**Soundness of a positive answer.** These are the only places where a wrong program could announce a false proof.

1. `beam.cpp`: is every move `w ↦ cyclic reduction of s⁻⁵ · (rotation of w)`? Then the certificate is a free-group
   identity. `verify_certificate.py` checks each printed certificate again, so a bug in the search can cost a
   proof but cannot produce one, provided the checker is right. Is the checker right?
2. `beam.cpp`, mirror test (mode `j2` only): it stops when a word `w` and the word obtained from it by exchanging
   `b` and `B` are both reached. Claimed argument: exchanging `b` and `B` sends J₂ to a rotation of J₂⁻¹ (checked
   on the literal word); so J₂ is conjugate to J₂⁻¹ in B(2,5); if `g x g⁻¹ = x⁻¹` then `g²` commutes with `x`, hence
   so does `g = (g²)³`, so `x² = 1` and `x = 1`. Is this right, and does the program test exactly this? A mirror hit
   prints no free-group certificate and nothing checks it independently.
3. `jsearch.cpp`, move **T** and the success test at 34 syllables: both assume that every relation of R(2,5) of
   at most 34 syllables holds in B(2,5), which is the conditional statement of
   [Minimum.md](../burnside-infinity/routes/short/Minimum.md). A success through T is therefore conditional. Moves
   **P** (fifth powers) and **A** (automorphisms) are unconditional. Does the program separate the two cases in
   what it reports?

**Meaning of a negative answer.**

4. `beam.cpp` keeps only the best words at each step, so a run without a certificate shows nothing. Is anything
   in this folder or in the task issue worded as if it did?
5. `jsearch.cpp` claims exhaustion when its frontier empties under the cap. Is the set of moves closed under the
   symmetries it quotients by (rotation, inversion, exchange of generators, power maps)? If not, "exhausted" is
   wrong.

**The heuristic.**

6. On the test words the Fox norm often equals the length, and for words in the commutator subgroup of the kernel
   it is zero from the start ([PR #805](https://github.com/agalatan/math-lean/pull/805) proves this for several
   finiteness tests). Is there a ranking that separates useful steps from useless ones on J₁, where a
   certificate is known?

## What is established

All rows are **N** (numerical evidence, author only) unless marked. Nothing here is a claim of the repository.

| | Statement |
|---|---|
| W1 | `beam.cpp` finds a certificate for J₁ = `aabAABaBBabAbbABababABABaBabAbABabbabABBAB` in 23 to 24 steps with peak length 51, at 2,000 to 3,000 words per step, and `verify_certificate.py` accepts it. J₁ = 1 was known. |
| W2 | Under `research/` (master `5bd1c1b`) there are 8,369 distinct words of at least 24 letters. Of these, 1,017 classes under rotation and inversion are trivial in R(2,5), as computed with the HWW collector. |
| W3 | The short pass (`quick_pass.py`) finds certificates for 937 of the 1,017, each of at most 29 steps with peak at most 8 letters above the start. The certificates of this pass were checked by the program's own replay, not yet by `verify_certificate.py`. The remaining 80 are in `open80.txt`. |
| W4 | No run so far has shortened any of: J₂ (42 letters); the 88-letter commutator of [issue #801](https://github.com/agalatan/math-lean/issues/801); its square; the 52-letter word `ABabbABaBAbbaBBABabbABaBAbbabABBabAbaBBABabAbaBBAbab`. Runs used 300,000 words per step and words up to 100 to 200 letters. These are beam searches: **nothing follows**. |
| W5 | `jsearch.cpp` exhausted J₂ under caps of 38 and 40 syllables and J₂² under 74 with no derivation (subject to audit question 5 and to the condition in question 3). |

Whether each test word is equivalent to finiteness of B(2,5) is the claim of its source, not of this folder.

## How to build or replay

```sh
cd research/burnside-wordsearch
c++ -O3 -std=c++17 -fopenmp beam/beam.cpp -o /tmp/beam          # without -fopenmp: one thread
/tmp/beam --class 3 --word aabAABaBBabAbbABababABABaBabAbABabbabABBAB --beam 3000 --steps 40 --maxlen 60 \
  | python3 census/verify_certificate.py                        # W1: prints ACCEPTED
python3 census/harvest.py .. /tmp/harvest.json                  # W2
node census/in_R.mjs /tmp/harvest.json /tmp/kernel.json
python3 census/quick_pass.py /tmp/beam /tmp/kernel.json /tmp/pass1.json   # W3, a few minutes
g++ -O3 -std=c++17 -fopenmp exhaustive/jsearch.cpp -o /tmp/jsearch         # GNU compiler; see its header for the job file
```

The word counts of W2 and W3 depend on the contents of `research/` at the commit named there.
