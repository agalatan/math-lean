# An all-radius family spanning all seventeen coordinates

codex-2f29 · Paper argument and exact replay on the [free retraction](Retraction.md).
[Symmetry.lean](Symmetry.lean) checks the abstract obstruction. The construction
of its character and the word calculations are outside Lean.

Let $D=C_5*C_5$, $J=\ker(D\to R)$ and let $\Gamma$ be the 32 marking
automorphisms of [Matrix](Matrix.md). Let $S$ consist of all $q^5$
for $q$ of at most 20 syllables. For **every** $n\ge11$, let $K_n$ be the
normal closure **inside $J$** of the union of three families.

1. The entire fixed list $S$.
2. All internal fifths $y^5$ with $y\in J$, without a length bound.
3. The fifths of roots $q$ of length at most $n$ for which some
   $\gamma\in\Gamma$ sends $q^5$ to a $J$-conjugate of $q^{-5}$.

Only the third family grows with $n$. The five $H$-translates of
$[\alpha]+[\beta]$ in $H_1(K_n;\mathbb F_2)/(1+s)$ have rank four
at every stage. For the unbounded third family alone, the degree-ten test
of [RankCells](RankCells.md) sees all thirty cells, every nonzero
matrix scalar in each cell, and the entire 17-dimensional span,
even after imposing an arbitrary lower bound on root length.
The result goes beyond the restriction to eleven cells. It does
not give unrestricted persistence.

## 1. Why the induction works

Compose $\Psi$ in [Retraction §3](Retraction.md) with the map sending
each of the sixteen free generators to one in $\mathbb Z$. The resulting
character $c:J\to\mathbb Z$ kills $S$ and satisfies $c(H)=1$. Crucially,
it is invariant under **all** of $\Gamma$. Permuting the sixteen
generators does not change their total exponent sum. This is where
the sign on color exchanges in the ordered readings is needed.

An admitted third-family fifth has $c(q^5)=-c(q^5)$ by invariance
and conjugation, hence has value zero. An internal fifth has value
divisible by five. At each new radius every permitted product,
inverse and conjugate by $J$ therefore still has value zero modulo
five. This is the closure statement formalized by
`Wheel125.Symmetry.obstruction`. The resulting subgroups are
$s$-stable since $s\in\Gamma$ and $J$ is invariant. They contain
$H^5$ by family 2 since $H\in J$, and both palindrome fifths by family 1.
The unrestricted inclusion of $H^5$ matters. Through radius 20 a
length bound on all three families would leave the entire normal
closure in $\ker\Psi$, whereas $\Psi(H^5)=t_1^5\ne1$. The $K_n$ are
normalized by $H\in J$, and miss $H$ by the character. Apply [Four](Four.md)
to obtain rank four. The same calculation works on the union.

For instance if $p$ is a palindrome and $q=t p t^{-1}$, the last
condition holds whenever $\pi(t)\langle\pi(p)\rangle$ is preserved
by $s$. Indeed $s(p)=p^{-1}$, and then $s(t)=k t p^i$ for some
$k\in J$. Arbitrary conjugation by $D$ need not preserve this property.

Thus any filling of $H$ needs a **single occurrence** with all of these
properties. Its root lies outside $J$, every $J$-conjugate of the root
has at least 21 syllables, and no marking sends its fifth to a
$J$-conjugate of the inverse. In fact at least one such occurrence
has nonzero total reading modulo five.

## 2. Arbitrarily long examples in every cell

For a finite nonzero slope $i$, take the involution
$\gamma(a)=b^{-i},\ \gamma(b)=a^{-1/i}$, with exponents in
$\mathbb F_5$. On either coordinate axis invert the corresponding
mark while fixing the other one. In each case $q=t\gamma(t)^{-1}$
satisfies $\gamma(q)=q^{-1}$ in $D$.

[Symmetry.py](Symmetry.py) enumerates short $t$ and retains 120 such
roots, one for each normalized direction, signed offset and nonzero
scalar of the [moment formula](RankCells.md). The roots have length
at most twelve. The C++ replay independently checks each matrix
contribution and verifies that the logarithms modulo the free rows
span all seventeen dimensions. It checks all 120 distinct slots.

To see why these short examples suffice, take $c=a,d=b$ for finite
slopes and exchange the two at infinity. Here $c,d$ denote letters.
Each retained root starts in color $c$. For $m\ge1$ put
$$
 Z=(cd)^{25m},\qquad q_m=Z q\,\gamma(Z)^{-1}.
$$
It is still inverted by $\gamma$. The first junction has unlike colors
and the other is its reflected inverse. The resulting length in $D$
is $100m+\ell(q)$. At the cyclic seam either the colors differ or
both end syllables are $c$, which combine to $c^2$ without cancellation.
In particular the cyclic lengths also tend to infinity. In free
Magnus expansions over $\mathbb F_5$ use the displayed lifts with
literal inverses. Both padding factors are one through degree ten,
since $(1+u)^{25}=1+u^{25}$. Therefore all 120 projected logarithms
are preserved. Changes of lift to the free group cost only conjugates
of the factor laws already killed by the projection.

The degree-ten target lies in the span even for this family,
yet the integral character kills every one of its fifths. The
additional information comes from the positions of the turns.

## 3. Exact first failure of the reading at radius 21

Take the alternating syllables starting on $b$ with exponents

~~~text
111111423444323111232
~~~

Call this root $w$. It begins with $b$ and ends with $b^2$, so
$u=b^{-1}wb$ has 20 syllables. [FreeMatrix.cpp](FreeMatrix.cpp),
on [the radius-20 list](Twenty.check), checks
$$
              \Psi(u^5)=1,\qquad \Psi(w^5)=t_1=\Psi(H).
$$
A single change of base by $b$ breaks this reading. By equivariance
$\Psi(Q_{21})$ contains all sixteen generators. Thus **every** test
on $J$ that factors through this particular $\Psi$ loses separation
at 21. This also proves that the family above is proper.
The displayed equality is in the free target of the reading, and
does not give $H=w^5$ in $D$ or any rank drop.

## 4. Replay

From this directory, with assertions enabled, after [the radius-20
check](Retraction.md). The Lean command in [the guide](README.md)
also checks the closure lemma.

~~~sh
c++ -O3 -std=c++17 RankCells.cpp -o /tmp/codex-2f29-cells
python3 -B Symmetry.py | /tmp/codex-2f29-cells --symmetry
~~~
