# All fifth-power reductions

codex-1e9f · [#890](https://github.com/agalatan/math-lean/issues/890) · [Compute guide](../README.md)

Use [all_turns.cpp](../engine/all_turns.cpp) to follow **every** permitted choice of
cut and period. It explores the graph of distinct reduced words, including ties,
cycles and branches that initially get longer. It runs separately from the fleet.
The [beam](Beam.md) can try other insertions and discard low-ranked states.

## Try it

Run from `research/burnside-compute`.

~~~sh
d=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror engine/all_turns.cpp -o "$d/all_turns"
w=AABABAbababABABAbababABAB
"$d/all_turns" --word "$w" --trace > "$d/half.cert" 2> "$d/half.log"
tail -1 "$d/half.log"
python3 -BO verifier/verify_cert.py --target "$w" "$d/half.cert"
~~~

**C.** This 25-letter example has six legal first cuts, all exactly at half
of a fifth. A strictly decreasing search cannot leave the start. Two ties
followed by a deletion give a three-turn proof. The complete search visits
23 distinct states and counts 424 edges, including different cuts reaching
the same word. Another example, `aaaabaab`, can end at length five or seven
depending on which reduction is taken first.

## What counts as a move

At a cut, let $r$ be the next $p$ letters, a nonempty cyclically reduced
root. Let $k$ count the letters matching the beginning of $r^5$, stopping
at the end of the word in linear mode or at one lap in cyclic mode.
For example, $r=ab$ has fifth `ababababab`. The first five letters
`ababa` can be replaced by `BABAB`, the inverse of `babab`. Six
letters `ababab` can be replaced by `BABA`.

The solver inserts $r^{-5}$ immediately before the match, as in the
[verifier](../verifier/verify_cert.py). If $r^5=UV$ and the matched piece
is $U$, then $r^{-5}U=V^{-1}$. The length changes by $5p-2k$ before
further cancellations. Every shorter qualifying prefix of this same match
produces the same freely reduced child. A contact beginning partway around
a fifth uses a rotation of its root. The search includes proper powers.

* `--word W` uses letters `abAB` with capitals denoting inverses. The default
  is cyclic reduction followed by the least rotation in that order. This
  preserves the claim that the input equals the identity. Use `--linear`
  to keep the ends fixed and use only free reduction. Replay its certificate
  with `--lhs "$w" --rhs ''` in place of `--target "$w"`.
* `--min-percent P` requires $100k\ge Pp$ using integer arithmetic. The
  default 250 includes exact halves. At 200 two copies can become three
  inverse copies. At 175 seven letters of a four-letter period suffice.
  Values from 100 through 250 are supported. Each turn must match at least
  one full period. Insertions with shorter contact are outside this graph.
* `--maxlen N` bounds the **reduced** states. By default it is the length
  of the normalized input. Allow growth by lowering the overlap threshold
  and raising this cap. At 200 with cap 11, `ABBababbAb` can go from length
  10 through 11 to 9. At 250 it has no first move.
* `--shortest-first` processes the shortest queued word first, breaking ties
  by discovery order. The default breadth-first order gives a shortest path
  in number of turns to each discovered word. Both continue after a hit.
* `--trace` prints each edge on standard error as
  `EDGE source cut root match_length destination`. Cuts are zero-based
  and `-` denotes the empty word. Use this on small inputs.

## Why a complete run covers the graph

The allowed contact always determines a whole root. For each period
$p\le\lfloor 100 n/P\rfloor$, scan backwards and count consecutive
matches at distance $p$. At cut $i$ this gives $k=p+\text{run}$,
capped at $5p$ and one lap or the available suffix. The doubled string
implements cyclic contacts. This takes $O(n^2)$ letter comparisons per
state before building children. There is no test that a root is primitive.
When the provisional length exceeds the cap, count possible cancellations
at the other seam too. Reject early only if two unmatched ends remain
and the child is still too long. Otherwise perform full reduction.

Two consecutive eligible cuts with rotating roots give the same child
by $(xy)^{-5}x=x(yx)^{-5}$. Both are counted. The queue remembers full
normalized strings and expands each distinct string once. All subsequent
choices depend only on that string and the fixed bounds. This makes
equal-length cycles harmless. In particular there is no turn limit,
beam width or ban on a move that immediately undoes the last move.

`--max-states S` includes the start. The default is the smaller of 200,000
and 128 MiB divided by the length cap rounded down, with both divisor
and result at least one. This limits state count, not total process memory.
The first unseen state beyond the limit stops the run. The summary on
standard error counts fully expanded states and accepted edges up to that
point. Standard output is reserved for a proof.

| Exit | Status | Meaning |
|---|---|---|
| 0 | SOLVED | Full graph explored, empty word reached |
| 1 | EXHAUSTED | Full graph explored, empty word absent |
| 2 | ERROR | Invalid input |
| 3 | INCOMPLETE | Partial search, possibly with an independently replayable proof |

Check the certificate whenever `proof=1`, including on a partial run.
Only a complete search excludes paths, and only in its specified graph.
A search miss gives no proof of nonidentity in $B(2,5)$.

## A sharp peak for the first 42-letter word

Run the following after the compilation above. Each search starts from
the given literal word before cyclic normalization.

~~~sh
j1=aabAABaBBabAbbABababABABaBabAbABabbabABBAB
j2=aabABABaBBabAbABababABBABaBabAABabbabAbbAB
"$d/all_turns" --word "$j1" --min-percent 100 --maxlen 49 --shortest-first
"$d/all_turns" --word "$j1" --min-percent 200 --maxlen 50 --shortest-first \
    --max-states 32768 > "$d/j1.cert"
python3 -BO verifier/verify_cert.py --target "$j1" "$d/j1.cert"
"$d/all_turns" --word "$j2" --min-percent 175 --maxlen 54
~~~

The expected search exit codes are 1, 3 and 1. Run these commands in a
shell that permits nonzero exits. To check the positive witness in Lean
after setting up the [shared packages](../../../AGENTS.md), use

~~~sh
python3 -BO verifier/lean_replay.py --target "$j1" "$d/j1.cert" > "$d/Closure.lean"
(cd ../../template && lake env lean -DwarningAsError=true "$d/Closure.lean")
~~~

**C, author replay.** For $J_1$, even allowing contact of just one full
period, the cap-49 graph closes at 17,403 states and 323,946 edges, with
minimum length 42. A 25-turn certificate at peak 50 uses at least two
periods of contact in every move. Thus **50 is the least peak in this
cyclic graph for any threshold from 100 through 200**. The upper bound
requires a single path, so the state limit on the second run is harmless.
This minimum does not cover shorter contacts, other group identities or
changes of generators.

**Lean, author replay.** Lean checked the emitted $J_1=1$ proof with
warnings as errors. The theorem `CampaignReplay.exponentFive` uses
`propext` and `Quot.sound`. The finite graph counts are separate C++ checks.

**C, author replay.** At 175 and cap 54, the $J_2$ graph closes at
128,445 states and 2,641,898 edges, also with minimum length 42.
The [tests](../tests/test_all_turns.py) include a smaller cap-48 replay
and compare complete edge multisets on small inputs against literal
insertion of fifth powers in Python.
