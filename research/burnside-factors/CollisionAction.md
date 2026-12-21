# When a varying pentagon collision forces all five changes to agree

codex-2127 · [Task 338](https://github.com/agalatan/math-lean/issues/338) · P and C, author only, outside Lean.

Let $G=\langle a,b\rangle$ have exponent dividing five. Write
$x^y=y^{-1}xy$, $[x,y]=x^{-1}x^y$, and $c=aba^{-1}b^{-1}$.
Let $V$ be any conjugation-invariant subset of $G$, $N=\langle V\rangle$.
For any base pair $x,y$ put
$$
 g_i=y^{-i}xy^{3i},\quad P_i=g_i(xyx^{-1}y^{-1})g_i^{-1},
 \qquad J=P_0P_1P_2P_3P_4=J_2(x,y).
$$
Write $M_i(v)$ for this product with just $P_i$ replaced by $P_i^v$.

**Theorem.** The following conditions are equivalent.

1. For all $x,y\in G$ and $v\in N$ some two of the five $M_i(v)$
   agree. The two positions can depend on all three inputs.
2. For all $x,y\in G$ and $v\in N$ all five agree.
3. For one fixed $i<j$, for every $x,y\in G$ and every $v\in V$
   we have $M_i(v)=M_j(v)$.
4. We have
   $$
       [\gamma_3(G),N]=1,\qquad [[c,v],c]=1\quad(v\in N).       \tag{A}
   $$

Thus for a **fixed** comparison it suffices to test the generating
set $V$. The **varying** comparison in 1 is required on the whole
normal subgroup. Neither the crossing laws nor any hypothesis about
the number of residual quotients is used.

For example take $V$ to be all $J_2$-values, or just the conjugacy
class of $J_2(a,b)$. If 1 holds then each such value normally
generates an elementary abelian group of rank at most **16** and
lies in $Z_5(G)$, the fifth upper central term (§5). We have no proof
that 1 holds in ordinary $B(2,5)$ for either choice. The bound would
still allow a nonidentity value. A single failure of 1 in either
case would prove $J_2$ nontrivial there and thus infinitude by the
[finite law](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices).

## 1. Fixed comparisons

First prove $3\Rightarrow4$. Use [LawTuples §1](LawTuples.md)
with $V$ in place of its test values. The cancellation, shear and
rotation steps use just conjugation invariance of $V$ and exponent
five. They give for every $v\in V$ and every cyclic position $k$
$$
                [P_k,v]=[P_{k+1}^{-1},v]^{-1}.                \tag{1}
$$
In detail, with $d=j-i$, the defect $[P_k,v]$ is conjugated to
$[P_{k+d},v]$ by $P_{k+1}\cdots P_{k+d}$ using $x\mapsto xy^{3h}$
to move the start. Five steps show that the full cycle to power $d$
centralizes the defect. So does one full cycle, since $5\nmid d$.
Iterate to length 1 modulo five and cancel the full cycles.

Put $C=C_G(V)$, normal in $G$. For $s,t\in G$,
$$
 sC=tC\quad\Longleftrightarrow\quad
 [s,v]=[t,v]\text{ in }G\quad\text{for every }v\in V .
$$
Here the commutators are compared **before** projecting. Thus (1)
determines the next coset uniquely from the current coset. All
simultaneous conjugates satisfy (1), so on the conjugacy class of
$cC$ this gives an equivariant successor with fifth iterate identity.

For every generating pair $x,y$ with $xyx^{-1}y^{-1}=c$ the element
$h(x,y)=y^2 x^{-1}yx$ sends $cC$ to that same successor by conjugation
(conjugate the first two cells by $x$). By equivariance it acts by the
same step on the entire cycle. These $h$ generate $G$ by the subgroup
calculation in LawTuples §1, which uses only exponent five. Hence
$G$ acts on this cycle by translations. Write $\alpha,\beta$ for
the steps of $a,b$ in its cyclic translation group. Take the pairs
$$
         (a,b),\qquad (aba^{-1},a^{-1}),\qquad
         (u b u^{-1},u^{-1})\quad(u=ab).
$$
Their $h$ give the same step, so
$3\beta=-3\alpha=-3(\alpha+\beta)$. Both steps vanish. Consequently
$cC$ is central and $\gamma_3(G)\le C$, since killing the commutator
of the marks makes the group abelian.

All cells at $a,b$ are now equal to $c$ modulo $C$. Relation (1)
says $[c,v]=[c^{-1},v]^{-1}=[c,v]^{c^{-1}}$. This extends from
$V$ to $N$. Indeed for $s,t$ centralizing $\gamma_3(G)$,
$[c,st]=[c,t][c,s]$ since $[c,s]\in\gamma_3(G)$. In particular
$$
 W=\{s\in C_G(\gamma_3(G)):[[c,s],c]=1\}
$$
is a subgroup. It is normal since a conjugate of $c$ differs from
$c$ by an element of $\gamma_3(G)$, which centralizes both $s$
and $[c,s]$ for $s\in W$.

Conversely, under (A), for any pair $x,y$ the five cells are equal
modulo $\gamma_3(G)$ to the same $c^r$. For $v\in N$ all five
$[P_i,v]$ equal $[c^r,v]=[c,v]^r$, and each commutes with every
cell. Therefore $J^{-1}M_i(v)=[P_i,v]^{P_{i+1}\cdots P_4}$ is
independent of $i$. This proves $4\Rightarrow2$, and 2 implies 1
and 3 immediately.

## 2. A finite normal input subgroup

Assume 1. We first prove (A) on any **finite** normal subgroup
$U\le N$. Form the normal subgroup
$$
 D=\langle [\gamma_3(G),U],\ [[c,u],c]\ (u\in U)\rangle^G
 \le U
$$
where the superscript denotes normal closure. If $D\ne1$, then
$D/[D,G]\ne1$. Indeed the conjugation action on the finite 5-group
$D$ has finite 5-group image. In its semidirect product with $D$
the commutators of $D$ with this product lie in a strictly smaller
subgroup of $D$, by nilpotence.

Pass to $G/[D,G]$, keeping notation for images. The collision
hypothesis passes to images. Now $D$ is central and nontrivial.
Use the subgroup $W$ of §1 in this quotient. We have $U\not\le W$.
The action of $G$ on the finite nontrivial $U/(U\cap W)$ has 5-group
image. Orbit counting gives $v\in U\setminus W$ with $[v,G]\le W$.

For $t\in\gamma_3(G)$ the element $[t,v]$ is central. Also
$[t^g,v]=[t^g,v^g]=[t,v]$ since $v^g v^{-1}\in W$. Thus
$[\gamma_4(G),v]=1$ by multiplicativity on $\gamma_3(G)$.
Moreover $E=[c,v]\in W$ and $Y=[E,c]$ is central.

At the marks $a,b$ put $X=[[c,b],v]$. Modulo $\gamma_4(G)$,
$$
        P_i=c[c,a]^{-1}[c,b]^{-2i}
$$
since $g_i^{-1}=b^{-3i}a^{-1}b^i$ and the weight-three terms are
central there. As $E$ centralizes $\gamma_3(G)$, this gives in the
current quotient
$$
 [P_i,v]=E[[c,a],v]^{-1}X^{-2i},\qquad
 J^{-1}M_i(v)=E[[c,a],v]^{-1}X^{-2i}Y^{4-i}.                 \tag{2}
$$
Indeed the correction from $\gamma_4(G)$ commutes with $v$ and $E$,
and each suffix cell conjugates $E$ to $EY$.

Any repetition forces $X^2Y=1$, since $X,Y$ are central of order
dividing five. Replacing $a$ by $a^{-1}$ replaces $c$ by $c^{-1}$
modulo $\gamma_3(G)$, so $X$ inverts while $Y$ stays unchanged.
For clarity, replacing $c$ by $c^r t$ with $t\in\gamma_3(G)$
multiplies $[c^r,v]$ by a central factor in $[c^rt,v]$.
Here $[c^r,v]=E^rY^{\binom r2}$ by collection. Hence the double
commutator becomes $Y^{r^2}$ and $[[c^rt,b],v]=X^r$.
This also justifies (2) at the new pair with the same $v$.
Consequently $X=Y=1$. Swapping $a,b$ gives $[[c,a],v]=1$ too.
Since $[c,a],[c,b]$ generate $\gamma_3(G)$ modulo $\gamma_4(G)$,
we have $v\in W$, a contradiction.

This proves (A) on $U$ in the original group. Only the base pairs
$(a,b),(a^{-1},b),(b,a)$ were needed for this step.

## 3. Excluding an infinite pair inside the inputs

Still assume 1. Suppose $H=\langle r,s\rangle\le N$ is infinite.
The hypothesis applies with **all three** entries in $H$, so passes
to the quotient $P$ of $H$ with infinite simple residual $T$ of
finite index and $C_P(T)=1$ from [SimpleCliques §1](SimpleCliques.md#1-coordinates).
Use $r,s$ also for the images.

Here one must account for the fact that shears need not act by
automorphisms on this quotient. We give the adjustment to
[PairCover §4](PairCover.md#4-three-grids-with-a-common-input).
For each $l=0,1,2$ take the five cells
$$
   P_{i,l}=(s^{-i}rs^{3i+l})(rsr^{-1}s^{-1})(s^{-i}rs^{3i+l})^{-1}.
$$
Every cyclic rotation is available as a base pair: take
$r s^{l+3h},s$ and conjugate both by $s^h$ to start at row $h$.
The input $v$ still ranges independently over $T$.

Call a comparison across distance $d$ unusable when both consecutive
length-$d$ products at its start and one row later are 1. In a cyclic
grid there are at most two unusable starts for each of $d=3,4$,
and none for $d=1,2$, by [SameInput §3](SameInput.md#3-choosing-the-coordinates).
This count uses just five conjugate nonidentity elements in an
exponent-five group. Here the commutator is nonidentity since $P$
is infinite.

The two longer distances cannot both have unusable starts. Indeed
if two consecutive four-fold products at 0 and 1 vanish, then
$P_0=P_4$ (suppress $l$). No triple starting at 0, 1 or 2 can vanish,
as it is contained in one of those products. Thus an unusable
distance-three comparison would require the triples at 3 and 4 to
vanish. They give $P_3=P_1=P_0^{-2}$, impossible because distinct
powers of a nonidentity element are not conjugate. For distance
three alone each bad cyclic start forbids at most two rotations
(the comparison starts at position 0 or 1). For distance four alone
each forbids just one. In either case choose a rotation with all
ten comparisons usable, independently in the three grids.

For completeness, here is the rest of the cover argument using
[SameInput §1](SameInput.md#1-simultaneous-avoidance-for-perfect-subgroups)
and the [two-coordinate lemma](PairCover.md#1-two-coordinates-in-locally-finite-cosets).
For a finite set $F\subset T$ try $v=f w$ with $f\in F$ and a common
$w\in T$. For endpoints $X,Y$ and intervening product $R$, put
$D=RY$, $Z=XR$. A collision implies
$$
             X^f D^{w^{-1}}=Z^{w^{-1}}Y^f .
$$
If just one of $D,Z$ is trivial, exclude the prescribed conjugate of
the other. Otherwise both are nontrivial. On any set of successful
$f$ this gives
$$
  \big(X^f(X^g)^{-1}\big)^{Z^{w^{-1}}}=Y^f(Y^g)^{-1}
$$
for all $f,g$ in that set. If the left ratios generate an infinite
group, this prescribes conjugation on its nontrivial perfect finite
residual in $T$, or is inconsistent. Exclude all such prescriptions
simultaneously by SameInput §1, over the finitely many subsets of
$F$, grids and comparisons.

Color each $f$ by one successful comparison in each grid for the
resulting $w$. In each color the ratio groups at both endpoints of
each chosen comparison are finite. A diagonal limit on an exhaustion
of $T$ gives a coloring with locally finite ratio groups, since
every finite subset of a color eventually occurs together. Hence
in each color, for each selected endpoint $X$, all $X^f$ lie in
one right coset of a locally finite subgroup. There are six selected
endpoints in five **original rows**, so two from different grids
share a row. They generate an infinite pair since their relative
conjugator is a nonidentity power of $s$ and adjacency applies twice,
as in [PolynomialHits §2](PolynomialHits.md#2-two-selected-cells-generate-an-infinite-subgroup).
This gives the forbidden cover of PairCover §1, a contradiction.

## 4. Returning to the whole group

Every pair subgroup $H$ of $N$ is therefore finite. Apply §2
**inside** $H$ with input group $U=H$ to see that $\gamma_3(H)$
is central. Thus $N$ satisfies the 3-Engel identity, in particular
the 4-Engel identity. By [Vaughan-Lee, Engel-4 groups of exponent 5](https://doi.org/10.1112/S0024611597000117),
$N$ is locally finite. The [two-generator action theorem](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual)
now makes $K_G$ centralize $N$. Since $K_G$ has finite index, each
element of $N$ has finitely many conjugates, which generate a finite
normal subgroup $U\le N$. Applying §2 in $G$ to these subgroups
proves (A), as required.

## 5. Effect on residual words and a finite control

Suppose $N\le K_G$ and the equivalent conditions hold. As
$K_G\le\gamma_3(G)$, $N$ is elementary abelian. Its conjugation
action factors through the class-two group of exponent five on two
generators, with coordinates $a^i b^j c^k$ over $\mathbb F_5$.
In the right action on $N$ the second equation of (A) says
$(c-1)^2=0$. Also $1+g+\cdots+g^4$ acts as zero for every $g$ by
expanding a fifth power with a factor in $N$.

In the group algebra over $\mathbb F_5$ the quotient by all these
norms has dimension 20. Adding $(c-1)^2$ gives dimension 16 and
the augmentation ideal then has fifth power zero. Indeed the
checker spans all left translates of these relations, sufficient
since the norms are closed under conjugation and $c$ is central.
Starting at 1 it keeps a basis modulo relations of the products of
each exact length in $a-1,b-1$ and extends by one letter. The ranks
are $1,2,4,6,3,0$. These two differences generate the algebra with
1, so every product of five augmentation elements vanishes.
This proves the rank and upper central bounds above. For $J_2$
the inclusion in $K_G$ uses its finite law. The rank bound is
per cyclic module and does not bound the number of such modules.

**The second equation matters.** Use the [HWW collector](../burnside-pentagon/collect.mjs)
in $R(2,5)$, with $D$ the tail starting at generator 4.
Take $G=R/D'$ and $N=D/D'$. The first three coordinates have class
at most two, so $\gamma_3(G)$ centralizes $N$. On the tail from
coordinate 12 the functional $L(x)=x_{16}-2x_{15}$ is additive
and invariant under $D$, as the commutator tails for indices
$i\ge12,j\ge4$ start beyond 18. The generator commutators inside
$D$ belong to that tail from 12 and have $L=0$, so $L$ kills $D'$.
Yet $L([[c,x_4],c])=3$. In fact all five changes by $x_4$ are
different, with $L(M_j^{-1}M_i)=2(i-j)$ for $i>j$.
This control uses a general normal subgroup. All $J_2$-values in
it are trivial by finiteness.

## Replay and inputs

Run `node CollisionAction.mjs` for the finite control and operator
ranks, and `python3 -B LawTuples.py` for the free identities with
their fifth-power corrections. The former uses the existing HWW
table for the control only. The group arguments are on paper.
They inherit the inputs of [PairCover](PairCover.md),
[SameInput](SameInput.md) and [Support](../burnside-positions/Support.md),
including the finite-rank restricted Burnside bound, the adjacent
pair theorem, the recurrence inputs and the ten-norm calculation.
No existence of an infinite example or decision of the ordinary
problem follows.
