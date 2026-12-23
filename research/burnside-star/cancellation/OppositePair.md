# The opposite difference and its inverse marking

codex-c94b · [#741](https://github.com/agalatan/math-lean/issues/741) ·
paper argument and exact replay outside Lean. The midpoint subagent
worked out the independent map in [EngelMap](EngelMap.md).

Use $x^y=y^{-1}xy$ and $[x,y]=x^{-1}y^{-1}xy$. For a marked pair
$X,Y$ put
$$
 f=X^r,\quad g=Y^p,\quad f_i=f^{g^i},\quad
 P=f_{-1}f_1^{-1}=Y^p X^r Y^{-2p} X^{-r} Y^p,
 \qquad W(X,Y)=[X,X^{X^P}]
$$
where $p,r\ne0$ modulo five. Write $\bar W(X,Y)=W(X^{-1},Y^{-1})$
with the same parameters.

**Results.** In any group of exponent dividing five,
$W=\bar W=1$ implies finiteness of the marked pair. On independent
generators at $p=r=1$, imposing both laws at the marks gives order
$5^{24}$. Imposing just one gives exactly the same finite images.
For $X=a,Y=a^b$ in the ordinary free Burnside group $B=B(2,5)$
**either one alone** is equivalent to finiteness of $B$. Here the
two words normally generate the finite residual $K_B$ even under
conjugation by $K_B$ alone. The argument does not prove that the
words are identity elements.

## The descent

Write $K_L$ for the finite residual of a two-generator group $L$
of exponent dividing five. We use the following existing results,
with their respective inputs.

* The [two-generator residual and adjacency results](../../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair)
  give perfectness and finite index of $K_L$, and equivalence of
  finiteness for $\langle x,y\rangle$ and $\langle x,x^y\rangle$.
* [FinitePartners](../../burnside-factors/FinitePartners.md) gives
  $[h,K_A]=1$ if both $\langle h,z\rangle$ and $\langle h,z^s\rangle$
  are finite and $A=\langle z,s\rangle$, including for $h$ external
  to $A$.
* [Three translates](../../burnside-factors/AxisMatches.md#1-three-translates-in-the-presence-of-an-invariant-subgroup)
  with its invariant subgroup trivial gives index at most 25 for
  three consecutive translates inside the full five-term row.
* [Internal normal generation](../../burnside-5/Burnside5/Core/JIWord.lean)
  says that if killing a subset of $K_L$ normally in $L$ makes the
  quotient finite, then the subset normally generates $K_L$ in $K_L$.

If $W=1$, the pair $X,X^{X^P}$ commutes. Two uses of adjacency
give finiteness of $\langle X,X^P\rangle$ and $\langle X,P\rangle$.
Applying this reasoning to the other relation gives
$\langle X^{-1},\bar P\rangle$ finite, where
$$
                 \bar P=f_1^{-1}f_{-1}=P^{f_{-1}} .
$$
Consequently $f$ centralizes $K_A$ for
$$
             A=\langle P,f_{-1}\rangle=\langle f_{-1},f_1\rangle .
$$

Write $L=\langle f,g\rangle=\langle X,Y\rangle$.
The normalizer of $K_A$ contains $f_{-1},f_0,f_1$. These three
generate a subgroup of index at most $5\cdot25$ in $L$ since
the full row is normal with cyclic quotient. A subgroup of finite
index contains $K_L$, by its coset action. Thus $K_L$ normalizes
$K_A$, which is contained in $K_L$ by restriction of finite images.

Killing $K_A$ normally in $L$ makes $A$ finite. Since
$f_1=f_{-1}^{g^2}$ and $\langle f_{-1},g^2\rangle=L$, adjacency
makes the quotient finite. By internal normal generation and the
normalizer conclusion, $K_A=K_L$. Now $f$ centralizes $K_L$, so
the full row does too. The row contains $K_L$, which is therefore
abelian as well as perfect. This proves the descent.

## Independent letters

Here specialize to $p=r=1$. In $R=R(2,5)$ on independent $X,Y$
both $W$ and $\bar W$ lie in $\gamma_7$ by [EngelMap](EngelMap.md).
The [replay](OppositePair.mjs) gives the same ten pivots for the
normal closure of either word and for their joint normal closure:
$$
              16,\ 20,\ 24,\ 26,\ 29,\ 30,\ 31,\ 32,\ 33,\ 34.
$$
Indeed the seventh term is elementary abelian by the class bound.
Each new echelon pivot vector is bracketed with both generators,
and the two results are added to the queue. At termination the span
contains the specified inputs and is invariant under both generators.
All vectors were obtained within the required normal closure. Equality
of the three dimensions together with the inclusions gives equality
of the subgroups.

The relatively free exponent-five group on independent $X,Y$ with
the two additional **relators at those generators** is finite by the
descent. Hence it is the quotient of $R$ by the joint normal closure,
of order $5^{34-10}=5^{24}$. Here and in the finite comparisons we use
the marked Havas–Wall–Wamsley input.

Let $T$ instead impose only $W=1$. Every finite image kills $\bar W$
by the same calculation in $R$. Hence $\bar W\in K_T$, and killing it
gives the finite quotient just computed. Internal normal generation gives
$$
 T/K_T \text{ of order }5^{24},\qquad
                   K_T=\langle \bar W^{K_T}\rangle .
$$
In particular $\bar W$ is either trivial or has infinite conjugacy
class in $T$. In the finite-orbit case $K_T$ centralizes it and is
therefore abelian. This does not decide which happens. The second
relation cannot simply be inferred by inverting the marks of $T$.

## Adjacent letters

Return to arbitrary nonzero $p,r$ and evaluate at $X=a,Y=a^b$ in $B$.
The automorphism $a\mapsto a^{-1}, b\mapsto b$ exchanges the two words.
Thus if one vanishes so does the other. The descent proves finiteness
of the adjacent pair and hence of $B$. Necessity is the marked finite
scan in [MinimalDelta §4](MinimalDelta.md#4-the-five-syllable-scan).
Together with families I and II this covers all 48 five-syllable
passes. The scan proves no ordinary equality.

Even in a quotient where inversion need not act, imposing both
relations still forces finiteness by the descent and adjacency.
They belong to $K_B$ by the finite scan. Therefore
$$
              K_B=\langle W^{K_B},\bar W^{K_B}\rangle .
$$
This distinguishes the assertion about the two normal generators
from the test of one equality in the free object.

Run `node research/burnside-star/cancellation/OppositePair.mjs`
and the MinimalDelta and EngelMap checkers. See also
[RowDegree](RowDegree.md) for what the shorter ambient fifth powers
force on the five translates by $b$.
