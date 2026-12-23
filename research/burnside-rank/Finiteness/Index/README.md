# Other results on the based fifth-power criterion

This local work follows [PR #798](https://github.com/agalatan/math-lean/pull/798). It is separate from the free-group Fox calculations. Lengths here are syllables in the free product of two cyclic groups of order five.

* [OneStep](OneStep.md) reduces finiteness to returns of conjugates of one fixed fifth at some even radius. For $n=40$ one only needs to consider stems of length at most 313 in the stated conjugate subgroup and exponents at most four, under the marked input. This is still a very large search. The same note gives an obstruction to carrying arbitrary simultaneous free-product witnesses through the next step.
* [SmallIndex](SmallIndex.md) proves that a finite index at 40 forces $Q_{41}=J$, and a finite index at 41 forces $Q_{43}=J$. The proof uses the short-law finite 5-image bound.
* [JoinIndex](JoinIndex.md) treats all $n\ge40$. Finite index forces the normal closure of $Q_n$ into $Q_{2n-39}$ and $Q_{5\lfloor n/2\rfloor}=J$. With additional small-group inputs, for $40\le n\le47$ we even get $Q_{2n-39}=J$.
* [JoinGrowth.lean](JoinGrowth.lean) checks the conditional index-growth induction, rank budget and final transfer. The five-intermediate-subgroup exclusions, the geometric diameter estimate and numerical inputs are outside this Lean check.

For a separate simple test, if $Q_{40}$ has finite index then $[J:Q_{40}]\le4$. Every $w\in J$ with syllable length at most 40 satisfies $w^5\in Q_{40}$. Its orbit of the base coset has size dividing five and at most four, so $w\in Q_{40}$. Any counterexample would therefore exclude finite index at 40. None has been found.

Use Python 3 with assertions enabled and, for the last finite auxiliary test, GAP 4 with the simple group library. This test ran with GAP 4.16.1.

~~~sh
python3 -B IndexBounds.py
python3 -B TestMarks.py
gap -q -b VerifyOuter.g
lean -j1 -DwarningAsError=true JoinGrowth.lean
~~~

For Lean use the environment of [the PC note](../Lift/PC.md). See [the GAP success lines](Outer.txt) and [the Lean log](join-lean.txt). The finite index question for all radii and existence of a single passing radius are still open.
