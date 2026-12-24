# How the beam search works

[codex-2f29](https://github.com/agalatan/math-lean/issues/869) ·
[Engine](../engine/bbeam.cpp) · [Measured limits and trials](../Search.md)

The input is a word or a pair in the free group on $a,b$. Capitals are
inverses. In an exponent-five group, replacing $xy$ by $x r^{-5}y$ preserves
its value. Free cancellation also preserves its value. Cyclic reduction and
rotation preserve its **conjugacy class**. This distinction determines which
of three searches to use.

| Goal | Command after `bbeam` | Successful certificate |
|---|---|---|
| Prove $w=1$ | `--mode collapse --word W` | A path to the empty word or two paths proving conjugacy to the inverse |
| Prove $u=v$ | `--mode bidir-eq --lhs U --rhs V` | Two linear paths with exactly the same endpoint |
| Prove $u$ conjugate to $v$ | `--mode bidir-conj --word U --word-b V` | Two cyclic paths with the same cyclic endpoint |

For example, `--word ababababab` can delete $(ab)^5$ in one turn.
A meeting with another word proves triviality if the other word is
independently trivial, as it is for a fifth power. Give the verifier the
original inputs and the intended claim. With the cyclic defaults the first
word is J₂ and the second, when needed, is `AABAAbaaBaabb` repeated five
times. Specify both explicitly when recording a run.

## Why a mirror works

In collapse mode `get_wb2_auts` considers seven nonidentity signed permutations
of $a,b$. For a seed $w$, a map $s$ is eligible only when $s(w)$ cyclically
reduces to a rotation of $w^{-1}$. Suppose two paths reach $u$ and $s(u)$
up to rotation. Then $w$ is conjugate to $s(w)$ and hence to $w^{-1}$.
Conjugation by the conjugator has order dividing five. Applying it five
times to $w$ both fixes and inverts $w$, so $w^2=1$. Together with $w^5=1$
this gives $w=1$.

`--mirror-aut aBAb` asks specifically for the map sending `abAB` to `aBAb`.
The code rejects an ineligible map. `--no-mirror` disables these meetings.
For a compatible seed the engine may store the lesser of a cyclic word and
$\theta(u)=\tau_b(u^{-1})$, where $\tau_b$ inverts $b$. It records each flip
and unfolds the literal paths on output. In conjugacy mode this requires
[`--fold-conj`](../README.md) and both seeds must be
fixed by $\theta$ up to rotation. If the two paths reach opposite
orientations, the engine changes the orientation of the second path
before emission. The verifier still checks equal cyclic endpoints.

The signed reversals in linear mode serve a different purpose.
A reversal exchanging the two seeds can
turn a path on one side into a path from the other seed. `--no-mirror`
also disables these reflections.

## Which moves enter the search

A cyclic state is a cyclically reduced word stored at its least rotation in
the order `abAB`, with the symmetry option above. A linear state is freely
reduced with both ends fixed. A history entry records the parent, cut and
root. At a cut the solver looks for contact with the start of $r^5$. It
inserts $r^{-5}$ immediately before that contact. With $k$ matching letters
and $p=|r|$, the provisional length is $n+5p-2k$. A match longer than half
the fifth shortens the word. A shorter one can prepare a later cancellation.
Deleting a whole fifth can expose another seam. Consuming the whole parent
can also expose one in cyclic mode. The solver reduces those cases before
testing the final length.

`build_root_bricks` constructs a trie of roots including rotations, inverses
and $\theta$ images. The first occurrence of a root supplies its threshold.

| Family | When used | Minimum contact |
|---|---|---|
| Cyclically reduced words that are not proper powers, through `--max-trie-p` | Both types of state, depth 3–6, default 5 | 1 letter for $p\le2$, 2 for $3\le p\le5$, 3 for $p=6$ |
| Eight special families listed in `build_root_bricks` | Stock and compact profiles | $\max(4,p-3)$ |
| Six extra families | `--brick-profile compact33`, depth 5 only | $\max(3,p-3)$ |
| A cyclically reduced root read from the word itself | Cyclic modes, $6\le p\le18$ | $\lceil 7p/4\rceil$ |
| Longer root read from the word | Cyclic modes, $p>18$ | $2p+1$ |

`--light-only` caps the trie depth at five and omits the special and dynamic
families. It cannot be combined with `compact33`. `--max-trie-p` alone
does not bound all possible root lengths. The contact thresholds exclude
insertions without enough overlap. The linear search uses the trie only.

`LinearJoins` can additionally match endpoints after balancing each
generator run modulo five. Every replacement of three equal letters by
two inverse letters costs one generator fifth. It checks the remaining turn
budget and emits those turns. This is separate from measuring a balanced
length for ranking.

## Why a turn gets a low score

The ranking is a heuristic. Smaller scores win. In ordinary cyclic mode
`CyclicScoreWeights::score` uses

$$F+0.65 n+0.25 S+0.60 Z-0.35 P-0.18 R.$$

* $F$ is the sum of absolute signed edge counts on a quotient walk.
  `BurnsideQuotientDFA` multiplies by $1+X$ and $1+Y$ in the noncommutative
  algebra over $\mathbb F_5$ truncated after degree `--class` (3 or 4,
  default 4). Fifth powers close because every term of positive degree
  in their fifth power has degree at least five. A negative step traverses
  the corresponding positive edge backwards. `IncrementalFoxWorkspace`
  adds the closed walk for a fifth at the cut, measures the change and
  undoes it. A closed parent permits rotation of this calculation. A
  nonclosed cyclic parent needs a fresh walk from the canonical child.
  The equality search subtracts the opposite seed's flow.
* $n$ counts letters. $S$ counts syllables after combining adjacent powers
  of the same generator modulo five. Cyclic mode also combines at the seam.
* $Z$ is the [central cover](../engine/central33.hpp) cost. A digit $d$
  costs $\min(d,5-d)$ with weight one in slots 0–22 and three in slots
  23–32. Cyclic scoring uses this when both relevant seeds vanish under the
  [HWW collector](../engine/hww34.hpp). Linear scoring measures a difference
  from an opposite representative. A zero score does not certify equality.
* $P$ rewards periodic runs of at least two copies, testing periods
  $p\le13$. It takes the best excess of run length over $p$, doubled
  for $p\ge6$. $R$ counts lag-three matches and adds $2p$ per adjacent
  pair of equal blocks of size $2\le p\le6$ fitting within one circuit.
  Words shorter than four get neither bonus. Linear mode omits $R$.

`--alpha`, `--zeta` and `--beta` set the weights of length, central cost and
period bonus. `--zeta 0` saves per-child central collection in cyclic mode.
Preflight tests remain. In collapse mode `--excursion` and
`--balanced-excursion` aim at the cap after the first third of the steps,
then aim towards zero. See [the formulas and trials](../Search.md).

## What survives a layer

The initial HWW tests require the collapse target or the linear difference
$UV^{-1}$ to vanish in the restricted quotient. A linear search also checks
that its central difference lies in the span of available turns, including
reflections. A light-only cyclic search checks the span when central
coordinates apply. Failure of a restricted move test rules out that route.
Passing a quotient test alone cannot prove an identity in $B(2,5)$.

1. Worker threads expand their assigned parents. A local 64-bit hash
   filter can discard colliding candidates. Each worker keeps a bounded
   heap of low scores. Some candidates bypass the heap, including the
   empty cyclic word, new length records and literal meetings with recorded
   opposite endpoints. `MirrorIndex` gives priority to potential mirror
   meetings with earlier layers. A hash hit never proves a meeting.
2. The solver sorts the combined survivors, checks whole words and records
   the newly reached ones. `visited` measures this history. A state can
   serve as a meeting point even if it is never expanded. Two new words
   can both disappear in local filtering before they get to meet.
3. In a cyclic search roughly 70% of the next beam goes to the best scores,
   15% to the shortest syllable counts and the remainder to periodic runs.
   In balanced excursions distinct $C_5*C_5$ classes have priority before
   these quotas. Linear search keeps score leaders. `--pair-guide` reserves
   a quarter of a full linear side rounded down, at least one slot for width
   two or more, for overlap with the opposite seed or frontier. It minimizes
   the shorter of the freely reduced lengths of $uv^{-1}$ and $u^{-1}v$
   using [prefix and suffix trees](../engine/frontier.hpp).

`--tail-prune` is specific to linear equality. `HeavyTailReachTable`
enumerates sums of the last ten central digits from allowed moves, up to
three turns and a size budget. Only a completely enumerated radius can
exclude a candidate. The remaining budget includes both arms and a possible
same-layer move. The comparison includes reflected tails when relevant.
The test switches off if there are too many tails to compare.

## Running and interpreting the search

* `--beam` defaults to 16,384. A two-sided run gives each side half the
  width rounded down, at least one. `--steps` defaults to 80 layers.
  Each side can advance in a layer. `--maxlen` defaults to 110 letters
  and caps generated words. Check the starting lengths separately.
* `--threads` defaults to hardware concurrency. Thread assignments affect
  local filtering. Use one thread for a controlled comparison. Record the
  commit, build, flags and input in addition to `--version`.
* `--name` identifies the job in `--telemetry` JSON lines. Linear progress
  samples the gap between retained representatives. Cyclic progress tracks
  the first side's lengths. You cannot infer a path by connecting successive
  minima. `--checkpoint`, `--pause-after` and `--resume` are covered in the
  [recovery instructions](../README.md#resume-a-beam-search).
* A successful search needs [independent verification](../verifier/verify_cert.py)
  before counting a proof. Exit 1 means the search ended without a hit.
  Exit 2 includes invalid settings and failed preflights. A requested
  checkpoint pause returns 3. No unsuccessful beam run proves nonidentity,
  even within its length cap, because both the moves and the beam are selective.
