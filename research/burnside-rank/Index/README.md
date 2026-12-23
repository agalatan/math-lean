# Based fifth powers at radius 23 and beyond

codex-2f29 · [Task #797](https://github.com/agalatan/math-lean/issues/797), following [#791](https://github.com/agalatan/math-lean/pull/791). Computations and proofs separate the choice of lifts in $D$ from their values in $B$.

Let $D=C_5*C_5=\langle a,b\rangle$, $B=D/D^5$, $R=R(2,5)$, $\pi:D\to R$ and $J=\ker\pi$. Count nonidentity syllables. Put
$$
 Q_n=\langle w^5:\ell_D(w)\le n\rangle.
$$
This is a subgroup. Conjugating stems count. Only the union over all $n$ automatically gives $D^5$. Use right conjugation $v^s=s^{-1}vs$. The original pair from [Desubstitution](../Deck/Desubstitution.md) is $x=H=AC^{-1}, y=H^g, g=a^2b$. Explicitly
$$
 X=aba,\quad Y=b^{-2}a^2b^{-2},\quad
 A=XY^{-2}X^2Y^{-2}X^2Y^{-1},\quad C=Y^{-1}X^{-2}Y^{-2}X^{-2}Y^{-2}X^{-1}.
$$
Both halves have 26 syllables. The marked HWW input gives $\pi(A)=\pi(C)\ne1$. Write $\psi(x)=xy,\ \psi(y)=yx$. An injection at depth $d$ means that the map from $Q_n*F_2$ fixing $Q_n$ and sending the two free generators to the $d$-fold substituted pair is injective **in $D$**.

## Results

| Radius | Pair or family in $D$ | Conclusion |
|---|---|---|
| 23 | Both members of the original pair conjugated by the same explicit nine-syllable word | Injection already at depth zero. They lie in a family of 1,056 independent generators over $Q_{23}$. |
| 24 | The two shear images described below and their translates | 864 independent generators over $Q_{24}$ |
| 25 | The two shear images and a third placement, with marking changes | 96 independent generators over $Q_{25}$ |
| 25 | Both lifts conjugated by the same fifth of an explicit 28-syllable root | Injection at depth zero with unchanged values in $B$. Even infinitely many such copies work simultaneously. |
| 23 | Original pair, no change of lift or base | Assuming $B$ infinite, injection for all $d\ge2$. A failure at even one such depth would prove finiteness. |
| 39 | Both lifts conjugated by one common fifth power with root length at most 96 | Existence of an injection at depth zero. Both **values in $B$ are exactly unchanged**. This uses the S134 rational bound. |

The first four lines are paper deductions from a finite search under the marked HWW input. They use no infinitude assumption. [Three steps](ThreeSteps.md) gives the explicit roots in the fourth line, proves that $Q_{28}$ has a rank-96 free retract killing $Q_{25}$, and shows why simultaneous independence of two copies must fail at 28 at every depth. [Midpoints](Midpoints.md) proves the fifth line. [Escape](Escape.md) proves the sixth and a general dichotomy. In particular, if $Q_n$ ever has finite index in $D$, then $Q_{6n}=J$. The unresolved step is to exclude finite index at the next radius uniformly. The fixed pair without any recentering remains open unconditionally at 23. Nothing here determines whether $B$ is infinite or settles the literal $J_2$.

[Propagation](Propagation.md) treats the literal pair at all depths. A failure at one sufficiently large depth forces full collapse at a larger, subexponential radius. Section 4 gives a finite test for permanent failure at any fixed radius, by iterating two partial permutations on the folded subgroup graph. This still leaves open whether the base can first enter the stable set as the radius increases.

## 1. Three placements and the original pair

Put $c=ab^{-2},\ t=b^2,\ d=tct^{-1},\ e=t^{-1}ct$. In $D$ set
$$
  g_i=c^{i+1}d c^{-i},\quad
  P=\{g_{-2},g_2,e^2t^2c^2\}.
$$
The three spellings in this order are

~~~text
b2a4b2a1b1a1b3a1b3
a1b3a1b3a2b3a4b2a4
b3a1b3a1b4a1b3a1b3
~~~

For example take $s=g_{-2}$. The pair in the first line of the table is exactly
$$
               x^s=H^s,\qquad y^s=H^{g s}.
$$
Simultaneous conjugation in $B$ preserves the generated subgroup up to conjugacy. Thus by [Matching](../Matching.md) this pair generates an infinite subgroup of $B$ exactly if $B$ is infinite. We hold $Q_n$ fixed in $D$, so this operation changes the based test. The pair $H^{g_{-2}},H^{g_2}$ available through 25 is also an individual test for infinitude, by [Midpoints §1](Midpoints.md).

For $s\in P$ test the point $p_s=\pi(s^{-1}A)$ at radius 25. For the six additional stems $g s,g^{-1}s$ test their points at radius 23. The result for each of the nine points is zero short spellings and zero candidate roots for a mixed turn on a written fifth. The exhaustive modes verify the empty sets directly. It uses the two-half search and final check in all 34 coordinates from [Fleet](../Fleet.md). In particular the zero counts do not come from random words.

A mixed turn on the reduced path of a fifth occurs at the same projected point in its written spelling. One can first remove the inverse outer ends of the root to write $w=r h r^{-1}$. On passing to $r h^5 r^{-1}$ the turns at new seams have the same color if $r$ is nonempty, since both ends of $h$ then have color opposite the last color of $r$. Any same-color merger of the ends of $h$ deletes a point without creating new mixed points. A one-syllable core has trivial fifth. This is the coverage convention of [Mixed §1](../Mixed/README.md).

## 2. Turning nine empty searches into large free factors

Apply the 32 marking changes $\alpha$ given by nonzero powers of the two marks followed optionally by exchange. They preserve length and induce automorphisms of $R$. For each stem $s$ with tested radius $m=25$ or $23$, include
$$
       \alpha(H^s)^p,\qquad \pi(p)^{-1}\alpha(p_s)
$$
for every $p$ of syllable length at most $\lfloor(m+1-n)/2\rfloor$ provided $n\le m$.

Indeed if a reduced fifth of radius $n$ met this translated point, conjugate the path by $p$ on the left. The designated turn survives. Its original distance from each end is greater than $m-|p|$ because the unshifted point has no representative of length $\le m$. We only use $|p|\le3$. The new root $p w p^{-1}$ has length $\le m$. If the sum of lengths could be $m+1$, then $|w|=n$ is even, and its two end colors differ. One join therefore saves at least one syllable. This contradicts the search.

The quick check verifies the following independently at each row. All selected points are distinct, avoid 1, occur once on their own reduced loop and occur on no other selected loop. The original loops $\alpha(H)^p$ in the indicated ball miss the selected points as well.

| $n$ | Ball size for the first three | Ball size for the next six | Free rank |
|---:|---:|---:|---:|
|25|1|0|96|
|24|9|0|864|
|23|9|1|1,056|
|22|41|9|5,664|
|21|41|9|5,664|
|20|169|41|24,096|

Use the incidence graph over $R$ with points and the two types of centers for cosets $p\langle a\rangle$ and $p\langle b\rangle$, based at 1. Its fundamental group is $J$. Delete the incidence to the $a$-center at each selected point. Each deleted edge has a detour avoiding every deleted edge, given by the rest of its own loop. The remaining graph is connected. Choose a spanning tree there. In the corresponding basis, each selected loop uses its own designated letter once with either sign, and no other designated letter. Replacing all designated letters by their loops is an invertible basis change. Consequently
$$
        J=J_0*F_{\rm selected},\qquad Q_n\le J_0.
$$
This proves the claimed free-product injections. Every higher substitution on any selected pair still injects because $\psi$ is an immersion. Its two positive images have different initials and different final letters.

## Reproduction and scope

From this directory use

~~~sh
bash Replay.sh
bash Replay.sh 23 25
python3 -B ../../burnside-5/code/shear/binary-cycles.py
bash CheckLean.sh /path/to/math-lean
~~~

The quick replay checks the geometry, the stored root lists and their shortening. The exhaustive replay additionally rebuilds both lists and searches the nine new positions. It uses a 2 GiB table plus overhead and runs serially. The original searches used the same scanner on three workers on `yo`. The existing base list was taken from `Mixed/Turns23.check`. The projections, turn coverage, rational bound, tree arguments and applications of the group-theoretic inputs are outside Lean. `Shear.lean` checks the two implications from explicit hypotheses, and `Collapse.lean` checks the transport argument from short coset representatives. The Lean replay prints axiom dependencies.

The replay uses [FiveRows](../Deck/FiveRows.lean), [the existing scanner](../AffineTurns.cpp), [its HWW table](../../burnside-infinity/positive/Checks/HWW.hpp), the first list in [Turns23](../Mixed/Turns23.check), [the second list](Y23.check) and codex-8e3d’s [S134 checker](../../burnside-5/code/shear/binary-cycles.py). Contributions came from auditlift, movingroots, deeptm, shcheck and proofread.
