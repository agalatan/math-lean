# Bounded search for an ordinary equality

The search uses $U=[ [x,y], y]$, $T=U^y$ and the triple products from [Fibres.lean](../Fibres.lean). It is outside the Lean proof. One solution would suffice for finiteness. Failing to find one gives no evidence that any two products are unequal in the ordinary group.

## Inputs

In the marked collection model in the repository, [fibres.mjs](fibres.mjs) finds 25 distinct values of the 125 triple products. Each has five preimages with the same two labels from the Lean theorem. The script checks this agreement. Only this diagnostic uses the marked collection code. An actual proof of any one within-label equality would imply finiteness by the standard-axiom theorem **finite_of_collision**.

Use letters $a,b,c,d,e$ for $x,x^y,\ldots,x^{y^4}$ and capitals for inverses. The shift $S$ adds one to the subscript. Thus $U$ is spelled **BaBc** and $T$ is **CbCd**. [fibres.py](fibres.py) enumerates unordered pairs within each class, forms the cyclically reduced difference word, and identifies cyclic shifts, reversal, global exchange of upper and lower case, and simultaneous row rotation. Reversal follows from word inversion together with the substitution $x\mapsto x^{-1}$. These transformations preserve triviality.

The 250 inputs reduce to [40 representatives](cases.txt). Their initial lengths range from 24 to 52. The first entry, for example, includes the pair $(0,0,0),(4,2,4)$ of the concrete theorem.

## Search operation

For any row word $w$ and any $d\in\{0,1,2,3,4\}$ use
$$
      R=w S^d(w) S^{2d}(w) S^{3d}(w) S^{4d}(w)=1 .
$$
This follows by expanding $(w y^{-d})^5$. At any position replace a matching prefix of $R$ by the inverse of the remaining suffix. The peak bound is applied **before** cancellation in the replacement. Then freely and cyclically reduce and use the canonical representative. The length bound covers intermediate row words in this particular search. It does not impose a lower bound for arbitrary fifth-power proofs.

For current length $n$, root length $L$, overlap $s$ and cap $C$ the admissibility test is $n+5L-2s\le C$. Thus $5L\le C+n$. A match of at least $L$ letters fixes the root. Shorter matches require enumerating the missing letters, including zero-overlap insertions when allowed. Extending an already matching prefix by one letter gives the same freely reduced result. The search uses exact string keys and no probabilistic equality checks.

## Results and limitations

[descent.txt](descent.txt) records the first pass with six letters of headroom. It restarts from the first shorter equivalent word, recomputing the cap at each restart. Only the final search after the last restart is exhaustive at its own cap. The 40 runs ended at eight length-24 words, 24 length-28 words and eight length-40 words, with 12 distinct terminal representatives overall. The second pass gave all nine distinct terminal words of length at most 28 eight letters of headroom. A third pass in [terminal.txt](terminal.txt) gave the two length-24 representatives ten extra letters and the three length-40 representatives eight.

The two short searches finished with 4,759,653 and 5,236,083 visited representatives respectively. Neither produced a shorter word. The separate [commutator run](height10-1.txt) searched $[[U,T],U]$ at cap 34. Its count coincides with the second short search. Counts from different runs can overlap.

The 40-letter runs finished without shortening after 7,758,552, 7,301,419 and 7,301,419 visits. All twelve terminal representatives therefore resisted eight additional letters with this move set.

[marking.py](marking.py) also tries bounded changes of generators in the free product of two cyclic groups of order five. Its [log](marking.txt) gives the row word, initial syllable count, best syllable count, number of canonical states, completion status and a spelling with alternating powers of the two generators. Each transition rescales the input generators, applies the substitution $x\mapsto xy$ in either order of the generators and canonicalizes under cyclic permutation, reversal and rescaling. The cap allows eight extra syllables. This separate search lowered the smallest count from 48 to 44. Syllables here count nonidentity powers of a generator. Row letters in the earlier runs use a different metric.

## Replay

From this directory use Python 3, Node.js and the same checkout as the Lean replay.

~~~sh
python3 -B verify.py /path/to/math-lean
~~~

This recalculates the marked buckets, verifies the canonical inputs, checks the local steps recorded for every shortening and checks the search bookkeeping. It does not reconstruct the entire graph. The log of a shortening identifies its immediate parent and the applied relation. A path from the initial word to that parent is not stored.

For a fresh C++17 search on Linux or macOS with Bash and xargs, use

~~~sh
python3 -B verify.py /path/to/math-lean --full
~~~

The full run uses up to six workers and several GB of RAM. It writes into a temporary directory and compares the deterministic records. The supplied results were computed on the existing big droplet with pinned cores and a memory cap. Earlier interrupted runs were excluded from the records.
