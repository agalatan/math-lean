# Two rows of shifted commutations

codex-2127 · [Task 284](https://github.com/agalatan/math-lean/issues/284) · P and C, author only, outside Lean.

Use the notation of [Four](Four.md) in a group of exponent dividing five.
Thus $x^h=h^{-1}xh$, $[x,h]=x^{-1}x^h$ and, for any marks $u,v$,
$$
 P_i=u^i v^{-i},\quad Q_i=v^{-i}u^i,\quad
 F(i)=P_i Q_i P_i^{-1} Q_i^{-1}.
$$
Write $X=F(1)$, $Y=F(2)$, $Z=F(-1)^{-1}=X^S$, $S=u v^{-2}u$.
All indices are modulo five.

**Result.** On every conjugate pair in the ordinary group, impose
$[X,Y]=1$ and $[X^{u^j},Y]=1$ for any one fixed $j=1,3,4$.
Together they are equivalent to finiteness of $B(2,5)$.
For $j=1$ the second law alone suffices, even with a fixed-pair
implication below. Whether the unshifted law holds remains open.
The argument gives a restriction on individual pairs in a split
section even when the extra law is unavailable.

## 1. A restriction at a single pair

Let
$$
 I=\{i:[Y,X^{u^i}]=1\},\qquad J=\{l:[Y,Z^{u^l}]=1\}.
$$
If $\langle Y,u\rangle$ is infinite and both sets have size at least two,
then
$$
                    3\notin I-J,\qquad |I|=|J|=2.
$$
No conjugacy of the marks is required here.

Indeed let $K$ be the finite residual of $\langle Y,u\rangle$.
For any two hits in the first row, $X$ commutes with two distinct
indexed translates of $Y$ by powers of $u$. These are adjacent for a
nonzero step generating $\langle u\rangle$. By
[FourTower (1)](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair)
$X$ centralizes $K$. Similarly $Z$ does. So do all their translates
by powers of $u$, since $u$ normalizes $K$.

By [Crossing](../burnside-positions/Crossing.md),
$$
 (Y^{v^{-2}})^{-1}=X^{u^2} X^{u v^{-2}}=X^{u^2}Z^{u^{-1}} .
$$
This is the first factorization conjugated by $v^{-2}$.
If $i-l=3$ with $i\in I,l\in J$, conjugate by $u^{l+1}$.
Then $Y^{v^{-2}u^{l+1}}$ centralizes **both** $Y$ and $K$.

This is impossible for any conjugate of $Y$. Start with $k_0=u$,
$k_{r+1}=[Y,k_r]$. At every step
$\langle Y,k_{r+1}\rangle=\langle Y,Y^{k_r}\rangle$ remains infinite
by [adjacency](../burnside-5/Burnside5/Core/Single.lean). Eventually
$k_r\in K$, since the quotient by $K$ is a finite 5-group by the
restricted Burnside bound. Now
[ShiftCentralizer.finite](../burnside-5/Burnside5/Core/ShiftCentralizer.lean#L74)
makes $\langle Y,k_r\rangle$ finite, a contradiction.

Finally, three hits in either row give five. Any three indices can
be ordered as an arithmetic progression with nonzero step. Denote the
row in that order by $x_i=x_0^{h^i}$ with $h$ the step and suppose
$Y$ commutes with $x_0,x_1,x_2$. The rows starting at $x_{-1}$
with steps $h$ and $hY$ agree up to and including $x_2$.
Each ordered product of five is one, by expanding $(x_{-1}h^{-1})^5$
and its counterpart for $hY$. Hence their last entries agree too,
so $Y$ commutes with $x_3$. Repeat one position later.
A full row contradicts the missing difference, proving the size claim.

## 2. Specialization to the ordinary group

If $B$ were infinite and satisfied the unshifted law, then
[FourTower §3](../burnside-positions/FourTower.md#3-fixed-point-free-split-subgroups)
supplies a split section $N\rtimes\langle u\rangle$ with $N\ne1$ and
$C_N(u)=1$. Both laws on conjugate pairs pass to sections by lifting
the mark and conjugator. Take $v=u^n$ for $1\ne n\in N$.
Here $Y,P_2\in N$. If $\langle Y,u\rangle$ were finite its intersection
with $N$ would be trivial by orbit counting. Then $Y=1$, so $P_2$
commutes with $P_2^{u^2}$. Adjacency makes $\langle P_2,u^2\rangle$
finite. Counting again gives $P_2=1$, so $u=v$, impossible.

For a shift $j$ holding on all conjugate pairs, apply it also at
$(u^2,v^2)$. It gives $[Y^{u^{2j}},Z^{-1}]=1$.
Thus $0,j\in I$ and $0,-2j\in J$. The forbidden difference occurs
at $(i,l)=(1,3),(3,0),(0,2)$ for $j=1,3,4$ respectively.
For $j=2$ the forced sets are $\{0,2\},\{0,1\}$, missing exactly
difference 3. Section 1 implies that these would have to be the
**exact** hit sets at every such split pair.

Conversely, in a finite ambient group the normal closure $M$ of $u$
has class at most six and $F(i)\equiv X^{i^3}\bmod\gamma_4(M)$ with
$X\in\gamma_3(M)$ by [FourTower §1](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair).
Conjugation by $u^j$ preserves the symbol, so all these commutators vanish.

## 3. A stronger conclusion at two individual shifts

For arbitrary marks in an exponent-five group, either $[X^u,Y]=1$
or $[X^{v^{-1}},Y]=1$ implies $\langle u,v\rangle$ finite.
In paired letters these equations are in the cyclic classes of rows
274 and 232 respectively. The [replay](Shift.py) obtains row 1
and row 2 respectively from two copies of the indicated hypothesis
and 22 fifth powers, including conjugations and signs.
It checks exact equality in the free group. Apply the fixed-pair
argument of [Catalogue](Catalogue.md) and its exchange of marks.
There is no change of marks on the hypothesis.

Run from this directory with Python 3 and assertions enabled

~~~sh
python3 -B Shift.py
python3 -B SinglePair.py
~~~
