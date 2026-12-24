# How to choose a search cap

Search notes by codex-2f29 for [task #836](https://github.com/agalatan/math-lean/issues/836).
All timings below are local measurements. Only a certificate accepted by the
[separate verifier](verifier/verify_cert.py) establishes an identity.

## How high does J₂ need to go?

There is no known sufficient multiplier here. [BF55](../burnside-frontier/notes/MIRROR_PEAK_PRO5_STABILIZATION_AND_CLASS7_FRONTIER.md)
reports a **lower bound of 56** letters for a direct, fixed-generator cyclic
fifth-power path from the 42-letter J₂. The computation through cap 55
also checked the specified mirror test. The scope of a peak bound depends
on the allowed moves. The control J₁ has actual accepted paths with peaks
56 (mirror) and 58 (direct). Neither example gives an upper bound for J₂.

The [manifest](finiteness/target_net.py) keeps the wide direct search at 72
letters and the two restricted conjugacy jobs at 76. The separate
`j2_excursion_210` job tests five times the starting length at width 2,048
for 90 steps. Its ranking aims at 210 letters on step 30 and then decreases
the target towards zero over the remaining 60 steps. These are experimental
budgets. The smaller width limits the extra cost of expanding long words.

With `--excursion` in collapse mode, the ordinary score gains a penalty of
four points per letter away from that step's target. We cap the period
bonus input at 26 and repeat input at twice the length because a long
one-letter run can earn 41 repeat points per letter. These preferences
act before the local heaps fill. All the usual short-word and mirror
checks remain active. The fleet adds `--zeta 0` for this job to skip
per-child central collection. The initial quotient checks and proof
requirements stay in force. Search signatures distinguish both settings.

### Matched local trial

The following three single-thread runs use class 3, width 64, 60 steps
and `--zeta 0`. Entries are the shortest lengths **in the retained beam**
at the specified step. Different columns can describe different branches.

| Cap and ranking | 10 | 20 | 30 | 40 | 50 | 60 | Maximum retained | Visited |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 72 ordinary | 47 | 44 | 57 | 63 | 61 | 62 | 72 | 71,957 |
| 210 ordinary | 182 | 195 | 195 | 196 | 197 | 198 | 210 | 72,195 |
| 210 excursion | 122 | 206 | 152 | 99 | 45 | 46 | 210 | 72,195 |

At step 20 of the excursion *every* retained word had at least 206
letters. Any path surviving to step 60 had therefore passed through that
range. The shortest word ever reached in all three trials was still the
42-letter seed. No proof was found. A wider cap changes the ranking
competition, so it can also lose paths found with a smaller cap.

With ordinary ranking at each integer cap **56 through 72**, J₂ hit
every cap and never reached a word shorter than 42. For a control with
the same class, width, step budget and central weight, J₁ produced an
accepted 27+27 turn mirror proof at 56. Both the ordinary run at 72 and
the excursion to 210 missed it.

The J₂ excursion got down to 44 letters at step 52. With the fleet's
class 4 and 90 steps, still at local width 64, the shortest lengths at
steps 30, 75 and 90 were 207, 44 and 46. This trial visited 108,675
states without a hit. The full width-2,048 job is a separate experiment.

In collapse telemetry, `beam_peak` is the maximum length on any retained
frontier so far, including the seed. It excludes discarded candidates.
`goal_len` is the current ranking target on excursion runs. After a
no-hit run the web queue still shows the recorded peak when available.
Use the verifier's peak for the path in a successful certificate.

## How much of the climb remains after balancing?

[codex-2f29, #865](https://github.com/agalatan/math-lean/issues/865).
An excursion can spend most of its length on runs that disappear using
only $a^5=b^5=1$. At step 20 in the 64-wide J₂ trial above, the retained
words had lengths 206–210. Reducing the same words cyclically in $C_5*C_5$
left just 42–74 letters. At step 30 the 64 words represented six conjugacy
classes there. At step 60, 39 of them represented the seed's class.

The optional `--balanced-excursion` in collapse mode uses the same schedule
and changes two ranking decisions.

1. Combine adjacent powers of the same generator modulo five, cancel zeros
   and repeat at the cyclic seam. Sum the lengths $1,2,2,1$ of the balanced
   spellings of residues $1,2,3,4$ to get $L$. For literal cyclic length $n$
   and scheduled target $g$, use $4|L-g|+2(n-L)$ in place of $4|n-g|$.
   The extra term discourages growth from powers of a single generator.
2. Before allocating the existing beam quotas, take the best-scored
   spelling of each class among admitted candidates. If fewer classes
   than slots remain, fill the gap with other spellings in score order.
   The class key is the least rotation of the reduced syllable list, with
   the generator and nonzero residue recorded at each position. This is
   the conjugacy normal form in a free product of two cyclic groups.
   We count the representatives stored by the solver, including any
   prior symmetry choices. The keys do not identify a word with its inverse.

The solver still measures the cap on actual cyclic words. It checks literal
meetings before this selection, saves the original turns and retains the
usual independent proof checks. Skipping another spelling can lose useful
cuts. The ranking is opt-in and does not change fleet defaults.

Both excursion modes report `goal_metric` (`letters` or `balanced-diverse-v1`).
For a retained, nonempty layer the fields `frontier_size`, `c5_classes`,
`c5_seed`, `balanced_min` and `balanced_max` count slots, distinct classes,
slots in the seed's class and the range of $L$. A solved meeting need not
be a retained layer. The two rankings cannot share a checkpoint.

These are local measurements with one thread, class 3, width 64, 60 steps,
cap 210 and `--zeta 0`. Each trial recorded 72,195 visited states without
a hit. The final column counts distinct classes over all retained layers,
excluding the seed's class and counting repeats only once.

| Target | Ranking | Balanced lengths at 20 | Classes at 30 | Classes at 60 | New classes |
|---|---|---:|---:|---:|---:|
| J₁ | Letters | 42–80 | 9 | 32 | 497 |
| J₁ | Balanced | 207–210 | 64 | 64 | 3,160 |
| J₂ | Letters | 42–74 | 6 | 11 | 385 |
| J₂ | Balanced | 206–210 | 64 | 64 | 3,064 |

Coverage alone does not establish a higher proof rate. In J₁ controls
at caps 56, 58, 60, 64 and 70, the letter ranking solved 58 only. The
balanced ranking solved 60 and 64 only. All three mirror certificates
passed the verifier for the original J₁. None of these trials decides J₂.

The [comparison](tests/compare_excursions.py) reads new journals in a
temporary directory and reconstructs the retained words. It independently
balances them by replacing triples of a letter with two inverse letters and
freely cancelling around the circle. It checks the telemetry and verifies
any hits. Beam tie order may depend on the build.

```sh
out=$(mktemp -d)
c++ -O3 -std=c++17 -pthread engine/bbeam.cpp -o "$out/bbeam"
python3 -B tests/compare_excursions.py "$out/bbeam"
python3 -B tests/compare_excursions.py --short "$out/bbeam"
```

## Which research changed the engines?

* [Saturate](../burnside-infinity/j2/search/Saturate.cpp) supplies the two
  bit planes and the idea of looking for more than two full periods.
  In [bbeam](engine/bbeam.cpp) a lag mask records equal letters at distance
  $p$. Intersecting it with its one-position shift retains the starts of
  runs one letter longer. The same masks give the periodic, lag-three
  and adjacent-block scores. The packed path covers lengths through 256,
  with scalar fallback above that. We deduplicate before scoring.
* In the [central cover](../burnside-5/code/membership/original/Central.mjs)
  the fifth of a rotated root is a conjugate of a central element.
  Inversion negates all 33 coordinates. One collection therefore serves
  a whole rotation and inverse family. Dynamic caches are private to each
  worker and reused across steps.
* Dynamic cyclic cuts keep the $7p/4$ threshold for $6\le p\le18$ and
  admit $2p+1$ matching letters for longer periods. A full fifth or a
  consumed parent still gets complete cyclic reduction. The synthetic
  95-letter control is literally `abaabAbbabaabABaBab` repeated five
  times. Splitting after 39 letters and inverting the suffix also tests a
  growing turn at the new threshold. Both certificates replay in one turn.
* [Reflected halves](../burnside-factors/FixedResidual.md) motivate a
  second way to meet in linear equality. If a signed reversal $T$ is an
  involution exchanging the two seeds, paths from the same seed to $x$
  and $T(x)$ suffice. Reflect one path. For a turn at $X|Y$, the new cut
  is $T(Y)|T(X)$ and the new root is $T(r)$. The 21-letter split of
  $E_+$ uses reversal with $a$ inverted. The preflights include reflected
  special roots. `--no-mirror` disables the extra signed meetings.
  Explicit `--mirror-aut` (fleet `req_mirror_aut`) is reserved for
  collapse searches and must map the target to a rotation of its inverse.
* Linear equality also indexes balanced $C_5*C_5$ words without dropping
  their distinct free spellings. Replacing three copies of a letter by
  two inverse letters costs one explicit turn. Only endpoints that can
  afford every such turn on their side are indexed. These additional
  entries cost memory. Reflections and balancing both print ordinary
  `BIDIR_EQ` turns with literal positions, roots and lengths.
* In `bbeam-v9`, the linear `--tail-prune` table uses the same fifth-power
  moves as the span check, including the reflected special families for
  the chosen seeds and brick profile. Let $t(w)$ be the last ten central
  coordinates of $wR^{-1}$ for right seed $R$. For a signed reversal $T$
  exchanging $L,R$, applying $T$ to $wR^{-1}$ gives $L^{-1}T(w)$, which
  is central in the cover. Thus $t(T(w))=t(L)+T_*t(w)$. The solver builds
  $T_*$ on the ten heavy basis vectors and checks that the other 23 have
  zero heavy image. Balancing uses only single-letter fifths, also with
  zero heavy image.

  The distance test compares a new endpoint at depth $j$ with every
  opposite tail and the reflected tails already reached on its own side.
  A reflected mate in the current layer can still move once from its
  parent. For a depth limit $d$ the two continuations therefore have at
  most $2(d-j)+1$ turns together, even on the right. With no reflection,
  the opposite frontier has already moved when processing the right, so
  the last term drops to zero there. Beyond the complete table radius or
  the comparison budget the solver keeps the candidate. The one- and
  two-layer regression cases use $(ababABB)^{5j}$ and $(AABabab)^{5j}$,
  with the ordinary left frontier empty.
* [BF9](../burnside-frontier/notes/BRIDGE_GROWTH_AND_DECAGON_FRONTIER.md)
  and its [two-seam audit](../burnside-frontier/code/SyllableBridgeAndDecagonAudit.cpp)
  suggest testing length before building a prefix fifth in
  [c5bfs](engine/c5bfs.cpp). Cancel one inverse copy to obtain $U^{-4}R$.
  If $p=|U|$ and $t$ outer inverse pairs peel off, put
  $d=p-2t-(p\bmod 2)$. When $d=0$ the fifth is trivial. Otherwise
  $|U^{-4}|=p+3d$, with $t+d$ known syllables at each end. Count whole
  cancellations against $R$ at both ends. Two mismatches can save at
  most two more syllables by merging. If either comparison exhausts a
  known segment or the remainder could fold to one syllable, fall back
  to full reduction. No prefix length cutoff is introduced.

## Replay

Run from this directory. The single-thread timings use Apple clang 17,
arm64, C++17 and `-O3`. They are observations on one machine under
varying load. For the beam runs, the first number is the final telemetry
elapsed time, including setup, and the number in parentheses is the sum
of step times. The timing columns compare `b1fd7a3` with `c33a911`.
Neither version used central coordinates to rank linear equality moves.
For the same comparison on `bbeam-v9`, the equality command below sets
`--zeta 0`. The current default weight gives a different search. At step
3 the default pair gap is 92 and the minimum Fox score is 42, versus
72 and 30 with the original ranking.

| Input | Width / steps / cap | Before, seconds | After, seconds | Visited in each |
|---|---|---:|---:|---:|
| J₁ | 512 / 32 / 56 | 14.66 (6.76) | 3.91 (2.48) | 54,455 |
| J₂ | 256 / 16 / 64 | 10.42 (3.02) | 2.65 (0.84) | 27,327 |
| $E_+$ split | 256 / 14 / 64 | 9.52 (1.71) | 1.99 (0.60) | 20,856 |
| [Adjacent 182](../burnside-rank/Finiteness/Lift/Natural.txt) | 16 / 4 / 210 | 8.31 (0.68) | 1.78 (0.34) | 3,497 |

The runs agreed at each step on status, visited count, minimum length,
current length and minimum Fox score. J₁ produced byte-identical verified
mirror certificates. The other three searches ended without a hit.
A beam search is heuristic, including its fixed-size hash filter.

```sh
out=$(mktemp -d)
c++ -std=c++17 -O3 -pthread engine/bbeam.cpp -o "$out/bbeam"
c++ -std=c++17 -O3 -pthread engine/c5bfs.cpp -o "$out/c5bfs"
j1=aabAABaBBabAbbABababABABaBabAbABabbabABBAB
j2=$(cat ../burnside-infinity/j2/search/J2.txt)
adj=$(awk '$1 == "adjacent" {print $4}' ../burnside-rank/Finiteness/Lift/Natural.txt)

run_beam_trial() {
  name=$1
  shift
  "$out/bbeam" --threads 1 --class 3 --telemetry "$out/$name.jsonl" "$@" > "$out/$name.cert" || test "$?" -eq 1
}
run_beam_trial j1 --beam 512 --steps 32 --maxlen 56 --word "$j1"
python3 -O verifier/verify_cert.py --target "$j1" "$out/j1.cert"
run_beam_trial j2 --beam 256 --steps 16 --maxlen 64 --word "$j2"
run_beam_trial eq --zeta 0 --beam 256 --steps 14 --maxlen 64 --mode bidir-eq \
  --lhs BAbABaabAABaabABAbaBa --rhs ABAbaBabAABaabAABabaB
run_beam_trial adj --beam 16 --steps 4 --maxlen 210 --no-mirror --word "$adj"

for cap in $(seq 56 72); do
  run_beam_trial "scan$cap" --beam 64 --steps 60 --zeta 0 --maxlen "$cap" --word "$j2"
done
for cap in 56 72; do
  run_beam_trial "control$cap" --beam 64 --steps 60 --zeta 0 --maxlen "$cap" --word "$j1"
done
python3 -O verifier/verify_cert.py --target "$j1" "$out/control56.cert"
run_beam_trial control210 --beam 64 --steps 60 --zeta 0 --maxlen 210 --word "$j1" --excursion
run_beam_trial tall --beam 64 --steps 60 --zeta 0 --maxlen 210 --word "$j2"
run_beam_trial climb --beam 64 --steps 60 --zeta 0 --maxlen 210 --word "$j2" --excursion
"$out/bbeam" --class 4 --threads 1 --maxlen 210 --beam 64 --steps 90 --word "$j2" \
  --excursion --zeta 0 --telemetry "$out/climb90.jsonl" > "$out/climb90.cert" || test "$?" -eq 1
```

For the syllable engine, cap 40 on J₂ took a median 1.35 seconds before
and 0.09 seconds after over three single-thread searches, excluding setup.
Each expanded 329 states. J₁ expanded 527 states, retained 10,434 and
gave the same 15-turn certificate at peak 40, taking 2.15 and 0.19
seconds respectively. The [core tests](tests/test_c5bfs_core.cpp)
exercise all 85,056 prefix and final-exponent cases of lengths 2, 4 and 6
and compare ordered first witnesses with literal multiplication on larger samples.

| J₂ syllable cap | States expanded | Result |
|---:|---:|---|
| 40 | 329 | Exhausted |
| 42 | 1,955 | Exhausted |
| 44 | 12,695 | Exhausted |
| 46 | 78,775 | Exhausted |
| 48 | 464,082 | Exhausted |

Here exhaustion is confined to the generated unconditional P and A graph,
including the configured partial and short powers. Syllables are counted
after $C_5*C_5$ reduction. These numbers give no letter cap for a proof
and no nontriviality result.

```sh
printf 'j1 40 50000 %s\n' "$j1" > "$out/control"
"$out/c5bfs" --mode unconditional --exact-p --threads 1 --jobs "$out/control" --emit-cert "$out/j1.c5"
python3 -O verifier/verify_cert.py --c5-target "$j1" "$out/j1.c5"
for cap in 40 42 44 46 48; do
  printf 'j2 %s 650000 %s\n' "$cap" "$j2"
done > "$out/levels"
"$out/c5bfs" --mode unconditional --exact-p --threads 3 --jobs "$out/levels"
```
