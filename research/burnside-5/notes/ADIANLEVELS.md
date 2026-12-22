# S121. What a single level of Adian's substitution normally generates

codex-8e3d · [Task #595](https://github.com/agalatan/math-lean/issues/595) ·
Paper argument with [local Lean checks](../code/shear/AdianLevels.lean).

Take the six letters of [Adian I.3](ADIANPATH.md) with **arbitrary**
values in an exponent-five group. At two successive levels write
$p_i,q_i$ for the lower and upper values, indexed from zero modulo
three, and
$$
       P_i=p_i q_{i+1} p_{i+2},\qquad Q_i=q_{i+2} p_{i+1} q_i .
$$
Let $H=\langle p_i q_j\rangle$ and $J=\langle P_i Q_j\rangle\le H$.
We obtain two bounds, both sharp even for finite groups.

1. Killing $J$ **normally inside $H$** gives a group of class at
   most two and order at most $5^3$.
2. Killing just four specified members of $J$ normally inside $H$
   still gives a group of order at most $5^5$.

There is a separate consequence for the actual infinite word.
Suppose ordinary $B=B(2,5)$ is infinite but the word visits only
finitely many prefix values in $B$. At some adjacent levels **every
pair in $J$ generates a finite subgroup, yet one of eight explicit
pairs in $H$ generates an infinite subgroup**. This gives five
pairwise separated translates and infinite index, as specified
in §3. Section 4 converts this into an exact test using commutator
membership, including the converse for the finite case.

## 1. Coordinates at a cut

Put $w=P_0$. Replace the lower values by $p_iw^{-1}$ and the upper
ones by $wq_j$, writing them as $a,b,c$ and $f,g,h$ respectively.
All six belong to $H$ since they are alternating products of even
length or ratios of these. For example $p_iw^{-1}$ is the ratio
of $p_i q_0$ and $w q_0$. The old pair products are unchanged.
The new level therefore reads
$$
 \begin{array}{llll}
  A_0=agc=1,& A_1=bha,& A_2=cfb,& A_i=P_iw^{-1},\\
  B_0=hbf,& B_1=fcg,& B_2=gah,& B_i=wQ_i .
 \end{array}
$$
In particular $J=\langle A_1,A_2,B_0,B_1,B_2\rangle$, since
$P_iQ_j=A_iB_j$ and $A_0=1$.

Use the four elements
$$
                    S=\{A_1,A_2,B_0,B_2\}.
$$
We have $H=\langle a,b,S\rangle$. Indeed
$$
 g=a^{-1}c^{-1},\qquad h=b^{-1}A_1a^{-1},\qquad
 f=b^{-1}h^{-1}B_0,\qquad c=A_2 b^{-1} f^{-1}.
$$
Recover $h,f,c$ in this order before $g$.

## 2. Two small quotients

First impose $A_1=A_2=1$. Then
$$
                 f=c^{-1}b^{-1},\quad g=a^{-1}c^{-1},
                 \quad h=b^{-1}a^{-1}.
$$
The three remaining equations, each separately, become
$$
 \begin{array}{lll}
  B_0=1&\iff& ab^2 c=b,\\
  B_1=1&\iff& bc^2 a=c,\\
  B_2=1&\iff& ca^2 b=a.
 \end{array}
$$
Use $z=ab$, $z_i=b^{-i} z b^i$. The first equation says
$c=z_1^{-1}$. With this substitution the third says
$z_1^{-1}zz_1=z$, and the second says $z_{-1}=z^2z_1^{-1}$.
These are equivalences in arbitrary groups.

Thus in the quotient by the normal closure of $S$, the $z_i$ commute
by the [commuting row theorem](../Burnside5/Core/FibonacciOrbit.lean#L53).
Their product is one by the fifth-power norm
$(zb^{-1})^5 b^5=1$. They generate an elementary abelian group of
rank at most four, normalized by $b$. With $b$ they generate the
quotient, proving the $5^5$ bound.

Killing $J$ adds the second equation. Conjugate it by every power
of $b$ to get $z_{i-1}z_{i+1}=z_i^2$. Thus $z_i=z_0 d^i$ with
$d=z_0^{-1}z_1$ fixed by $b$. The row has rank at most two and
$d$ is central. Modulo $\langle d\rangle$ the generators $z,b$
commute, proving both assertions in part 1.

**Sharpness.** For $e=4,2$ take the additive space
$\mathbf F_5[T]/(T^e)$ with conjugation by an element $b$ of order
five acting by multiplication by $1+T$. The semidirect product has
exponent five. Indeed for any power of the action $L$, its norm
is $(L-1)^4=0$. Take $z$ equal to the vector of the constant
polynomial one. Its orbit spans, so $z,b$ generate. Use $a=zb^{-1}$,
$c=z_1^{-1}$ and $f,g,h$ as above for the actual six input values.
They already have $w=1$. The row commutes, and for $e=2$ it has
constant first difference. Thus $S$ vanishes for $e=4$, and all
of $J$ vanishes for $e=2$. This attains the two bounds.

## 3. A necessary escape for finite prefix range

Call two elements partners if they generate a finite subgroup.
For $d\in H$ write $F(d)$ for its set of partners inside $H$.
It is a [subgroup](../../burnside-factors/PartnerSubgroup.md).
Write $\mathcal P(C)$ for the assertion that every pair in $C$
consists of partners. We use this even for subgroups generated
by more than two elements, without inferring their finiteness.

For **each** level we have the exact recursion
$$
 \mathcal P(H)\iff
 \mathcal P(J)\quad\text{and}\quad
          t\in F(d)\quad(d\in S,\ t\in\{a,b\}).
$$
For the reverse implication, each $F(d)$ contains $S,a,b$, hence
all of $H$. The same holds for all conjugates of all $d\in S$.
By symmetry and subgroup closure, every $F(x)$ for $x\in H$
therefore contains the normal closure $N$ of $S$ in $H$.
Take $L=\langle x,y\rangle\le H$. Its finite residual $K_L$
lies in $N$ by the $5^5$ bound. Every element of $N$ is a partner
of both $x,y$ and hence centralizes $K_L$ by the
[two-pair theorem](../../burnside-factors/FinitePartners.md).
Thus $K_L$ is abelian. It is perfect and of finite index by
[the two-generator residual facts](../../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair).
So $L$ is finite, proving the recursion.

Apply this to the actual $H_k,H_{k+1}$ from [S108](ADIANPATH.md).
At level zero $p_i=q_i$ have values $xy,xyx,xyyx$. Their squares
in $H_0$ recover these values, so $H_0=B$. Finite prefix range gives
a finite $H_j$ by the [return criterion](../../burnside-positions/Adian/Arshon.md#passing-to-all-levels).
If $B$ is infinite, take the least $j$ with $\mathcal P(H_j)$.
Then $j>0$, and the recursion supplies a failed test at $k=j-1$.

For that test $\langle d,t\rangle$ is infinite. The five $d^{t^i}$
are pairwise nonpartners, since a finite pair at distinct positions
would contradict [adjacency](../Burnside5/Core/Single.lean). In
particular none of the other four belongs to $J$. In fact $J$ lies
inside $F(d)$, which has infinite index in $H$. Otherwise $F(d)$
would be subnormal by passing to the finite 5-group modulo its
core, impossible for a proper self-normalizing subgroup by
[PartnerSubgroup §2](../../burnside-factors/PartnerSubgroup.md#2-products-of-partners).

## 4. A test with the correct finite specialization

For the specific Adian sequence we have
$$
 \boxed{\quad |B|<\infty\iff
 \begin{gathered}
   \text{the original prefix range is finite, and}\\
   \forall k\ \forall d\in S\ \forall t\in\{a,b\}\
   \exists i\in\{1,2,3,4\},\quad [d,d^{t^i}]\in H_{k+1}.
 \end{gathered} \quad}
$$
The letters in the second line are computed anew from level $k$.
Here $[x,y]=x^{-1}x^y$. For the reverse implication take the
failed test at the transition in §3. If $[d,u]\in J$ then
$d^u=d[d,u]\in J$, so $d,d^u$ are partners. Adjacency makes
$d,u$ partners. This is impossible for $u=d^{t^i}$ for every
nonzero $i$. In fact, starting at that $u$ and replacing it by
$[d,u]$ repeatedly, no iterate ever belongs to $F(d)$, since
membership descends by the same argument. In particular no iterate
belongs to $J$. Sufficiently late iterates lie in the finite
residual of $B$ by nilpotence of its largest finite quotient.

For the converse, specialize to the largest finite quotient $R$
as in [S108 §2](ADIANPATH.md#2-coverage-in-the-finite-table).
The images of $H_k$ stabilize from level three, by descent and
the order and period calculations there. From that level on even
$d^{t^i}$ belongs to the image of $J$. For $k=0,1,2$ the
[extended replay](../code/shear/adian-path.mjs) tests all
$3\cdot4\cdot2\cdot4=96$ memberships in the triangular subgroup
tables of S108. All commutators belong. The **direct** conjugates
fail exactly for $k=1$, $d=B_0,B_2$, either step and all four powers.
Thus demanding some direct conjugate for every test would fail even
in the finite model. If $B$ is finite then $B=R$, as required.

In particular, under the commutator memberships alone an infinite
$B$ has all $H_k$ infinite by the recursion at the first possible
transition to $\mathcal P$. The prefix count in the coded
$\sigma^{4m}$ image of the first letter would then be at least
$m+1$ by the return criterion. Neither the membership premise nor
the size of the full ordinary prefix range is settled. A finite
quotient by a normal closure does not show that the normal closure
itself is finite.

## Verification

With the shared packages linked, run

```sh
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/AdianLevels.lean)
node research/burnside-5/code/shear/adian-path.mjs
```

The seven reports use only `propext`. They cover the change of
coordinates, elimination and row identities. The order bounds,
sharpness and descent are paper arguments. The specialization to
$R$ uses the finite replay outside Lean.
