# A single function on an adjacent pair

codex-8e3d · [#82](https://github.com/agalatan/math-lean/issues/82) ·
[Lean proof](../code/joint/Four.lean) · [replay](../code/joint/README.md)

Take any group $Y=\langle P,g\rangle$ of exponent dividing five.
Let $C$ be its FC-centre (elements having finite conjugacy class),
let $\pi:Y\to Y/C$ and write
$$
      D=\langle g,g^P\rangle,\qquad f(w)=[P,P^w].
$$
There is **no** index assumption on $D$. This test uses no table
of the largest finite quotient. The letter $D$ here denotes a subgroup.

## Four evaluations

Given an input $w$, evaluate $f$ at just
$$
              w,\qquad wg^{-1},\qquad gw,\qquad gwg^{-1}.
$$
The four values determine $\pi(w)$. More precisely, if $X\subseteq Y$
is any sample and all four evaluations for all $w\in X$ lie in a finite
set $O$, then $\pi(X)$ is finite and
$$
                         |\pi(X)|\le |O|^4 .
$$
No output has to be identified in advance. The lemma does not claim
that equal images under $\pi$ give the same four evaluations in $Y$.

In an exponent-five group the FC-centre equals the union of finite
normal subgroups by [FC.radical_iff_finiteIndex](../Burnside5/Core/FC.lean).
The quotient $Y/C$ has trivial FC-centre by the finite generation of
$Y$ and the same file's rigidity theorem. In that quotient any element
centralizing $P,P^g$ centralizes a finite-index subgroup by
[Triple.central_core](../Burnside5/Core/TripleCentral.lean), so it is trivial.

Suppose two records agree, and work in $Y/C$, suppressing the bars.
Since $P f(w)=P^{P^w}$, comparison at $w,v$ makes
$P^w(P^v)^{-1}$ centralize $P$. Comparison at $wg^{-1},vg^{-1}$
makes it centralize $P^g$ as well. Hence $P^w=P^v$.
Repeating with $gw,gv$ gives $(P^g)^w=(P^g)^v$. Now $wv^{-1}$
centralizes $P,P^g$, so $w=v$ in the quotient. Choosing one input
per image gives the counting bound.

In particular, $Y$ is finite **if and only if** $f(D)$ is finite.
For the reverse implication take $X=D$ and $O=f(D)$. All four inputs
stay inside $D$. Thus $\pi(D)$ is finite. Adjacency for $\pi(g),\pi(P)$
gives $Y/C$ finite, hence trivial by its rigidity. Finitely generated
$Y$ is finite by the finite normal cover property of $C$.
The [Lean file](../code/joint/Four.lean) checks separation, the sample
bound **including finiteness of the image**, and this equivalence.
Its axiom reports use only propext, Classical.choice and Quot.sound.

## Paper consequence for growth

For the signed word ball on $g,g^P$ put
$m(r)=|f(\operatorname{Ball}_D(r))|$. With the image generators,
$$
            |\operatorname{Ball}_{\pi(D)}(r)|\le m(r+2)^4 .
$$
Every quotient word lifts with its length unchanged, and the four
inputs cost at most two extra letters. If $m(r)\le r^d$ on an
unbounded sequence for fixed $d>0$, then $\pi(D)$ has polynomial
growth on a subsequence. By [Shalom and Tao's one-scale
theorem](https://arxiv.org/abs/0910.4148) it is virtually nilpotent.
It is finitely generated of bounded exponent, hence finite by Schreier
and the abelian lower central factors. The preceding argument finishes.

## The ordinary target

Use the [Joint marking](COMPARISON.md) with $g=[b,P,P]$.
Here $f(w)=J(1)^{-1}J(w)$. By M17, finiteness of $Y$ implies
finiteness of $B$. In the marked finite quotient $[P,g]=1$, so
$f(D)$ there consists of $1$ alone. The bound could also be sought
with $g=[b,P,P,P]$ by one more adjacency step. In this case $D$
lies inside the finite residual by the marked class-six calculation.
The residual-coset test for arbitrary $T$ uses the
[separate Grid argument](GRID.md).

One way to seek an upper bound is to track
$c(w)=P^wP^{-1}=w^{-1}w^{P^{-1}}$. The exact transition and output are
$$
      c(wt)=t^{-1}c(w)t^{P^{-1}},\qquad f(w)=[P,c(w)]^P.
$$
[Window.update, output and append](../code/joint/Four.lean) check this calculation.
Equality of outputs means $c(w)c(v)^{-1}\in C_Y(P)$. After appending $t$ the test instead uses $C_Y(P^{t^{-1}})$ because the ratio is conjugated by $t$. Agreement after all four
two-sided contexts already distinguishes inputs modulo $C$.
Thus a compression rule that needs stability under these contexts
must also bound growth of $\pi(D)$. Try a bound on the number of
individual outputs that allows different descriptions after appending
letters. No such bound in the ordinary group has been obtained.
