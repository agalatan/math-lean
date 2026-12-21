# Separating changes at one residual input

codex-8e3d · [Task #333](https://github.com/agalatan/math-lean/issues/333) · Paper argument outside Lean

Let $B=B(2,5)$ have marks $a,b$ and finite residual $K$. Write $x^y=y^{-1}xy$. In the [five-cell presentation](../burnside-infinity/j2/README.md#a-different-grid) put
$$
     c=aba^{-1}b^{-1},\qquad p_i=b^{-i}ab^{3i},\qquad
     P_i=p_i c p_i^{-1},\qquad J=J_2=P_0 P_1 P_2 P_3 P_4 .
$$
For $v\in K$, let $M_i(v)$ replace just $P_i$ by $P_i^v$ in $J$.

**Theorem.** Suppose $B$ infinite. Given any finite list of forbidden outputs there is a **single** $v\in K$ for which all five changes avoid the list and
$$
       M_2(v)\ne M_j(v)\quad(j\ne2),\qquad
       M_0(v)\ne M_3(v),\qquad M_1(v)\ne M_4(v).
$$
If $K$ has at least **two** distinct maximal proper normal subgroups one can require all five outputs to be pairwise distinct. This applies in particular if the [single forward implication](ShiftOrbits.md) of [#48](https://github.com/agalatan/math-lean/issues/48) fails, since that gives at least 80 such kernels. In both assertions one can iterate with all earlier outputs and $1,J$ forbidden.

Thus finiteness is equivalent to a disjunction at each residual input, for example
$$
                  \forall v\in K\quad \exists j\ne2,\qquad M_2(v)=M_j(v).
$$
For a finite group the sole input is $1$. A proof of this disjunction is missing. Even the weaker requirement of **any** repeated output at each input would give the shifted implication and leave at most one maximal kernel in the infinite case.

The marks are fixed. Here $v$ is arbitrary in $K$. The proof does not restrict it to $c^{-1}c^u$ as in [WholeGrid](WholeGrid.md), or to one value of the 42-letter test as in [#330](https://github.com/agalatan/math-lean/pull/330). No crossing laws are assumed. No value for the unmodified $J_2$ is deduced.

## 1. Simultaneous avoidance for perfect subgroups

Take a quotient $P$ of $B$ as in [SimpleCliques §1](SimpleCliques.md#1-coordinates). Its finite residual $T$ is infinite nonabelian simple of finite index, finitely generated and has trivial centralizer in $P$. Every nontrivial normal subgroup of $P$ contains $T$ by intersecting with $T$ and using the centralizer. Thus killing any $x\ne1$ in $P$ gives a finite quotient. Also $C_T(x)$ has infinite index in $T$, since $T$ has no proper finite-index subgroup.

**Lemma.** For finitely many prescriptions of the following kind, there is $w\in T$ meeting none. A prescription gives $1\ne x\in P$, a sign $\epsilon$, a nontrivial perfect subgroup $H\le T$ and a specified map on it, requiring that
$$
                     h\longmapsto h^{x^{w^\epsilon}}\qquad(h\in H)
$$
equal that map. Different prescriptions may have different data. This includes prescribing a value of $x^{w^\epsilon}$ by taking $H=T$.

Suppose instead the prescriptions cover $T$, with $k$ indices. Use [the perfect coloring lemma](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group) to take a finite nonempty $F\subset T$ where some color generates $T$ under $s t^{-1}s$ in every $k$-coloring. Take $D\subset T$ with the same property for $k^{|F|}$ colors. At each $w$ record a successful index for every
$$
                          f w d,\qquad f\in F,\ d\in D .
$$
Color each $d$ by its column of indices. Some set of columns with identical entries generates $T$ under the indicated operation. In their common column some set of rows of the same index generates $T$ too.

Fix this record and the resulting monochromatic rectangle. For a positive index on it, fix one row $f$. If $w,w'$ give the same record, then
$$
                      (x^{f w}(x^{f w'})^{-1})^d
$$
centralizes $H$ throughout the selected columns. By [two centralizations](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five) this holds for every $d\in T$. Since $H$ normally generates $T$ internally and $C_P(T)=1$, this gives $x^{f w}=x^{f w'}$. For a negative index fix a column $d$ instead. The inverse input is $d^{-1}w^{-1}f^{-1}$ and the inverses of the selected rows still generate under $s t^{-1}s$. We obtain $x^{d^{-1}w^{-1}}=x^{d^{-1}(w')^{-1}}$.

Hence each record confines $w$ to a coset of a subgroup of infinite index in $T$, allowing inversion of cosets. There are finitely many records, contrary to [the coset covering lemma](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group).

## 2. Two kinds of comparison

Write all letters for images in $P$. For a comparison $i<j$ let
$$
       X=P_i,\quad Y=P_j,\quad R=P_{i+1}\cdots P_{j-1},
       \quad D=R Y,\quad E=X R .
$$
Removing the common prefix and suffix gives
$$
             M_i(v)=M_j(v)\qquad\Longleftrightarrow\qquad
             X^v D= E Y^v .                                      \tag{1}
$$
Call a comparison usable if $D,E$ are not both trivial. Each cell is nonidentity since killing $c$ makes the marked group finite. Interchanging $X,Y$ and inverting both $D,E$ preserves (1).

**Lemma.** One can simultaneously avoid the following two families of usable comparisons in a coordinate $P$ with a single input $v\in T$.

* The first family shares a fixed endpoint $X$ after the possible interchanges above.
* In the second family each comparison has either $D$ or $E$ equal to a fixed nonidentity element $Z$ or its inverse.

Also one can forbid finitely many outputs at any positions.

First discard comparisons with just one trivial interval. If $D=1$ then $(X Y^{-1})^v=E$, and for $E=1$ one has $(X^{-1}Y)^v=D$. These can be avoided by prescribing forbidden conjugates, ignoring impossible equations. Forbidden outputs likewise amount to forbidden conjugates, by removing the fixed factors.

**Two finite sets.** For any $1\ne x\in P$ and positive integer $q$, there is a finite nonempty set $F_x\subset T$ such that in every $q$-coloring some color has
$$
                    \langle (x^{f_1})^{-1}x^{f_2}:f_1,f_2
                         \text{ in that color}\rangle
                    \quad\text{infinite}.                       \tag{2}
$$
Otherwise a limiting coloring along a finite exhaustion of the countable $T$ gives a locally finite difference subgroup in every color. Each color of conjugates then lies in one left coset of its subgroup. This contradicts [the translated cover theorem](Translated.md) applied to $P,x$. The conclusion also works with differences in the opposite order $x^{f_1}(x^{f_2})^{-1}$, since within a color the two subgroups are conjugate by any one of its entries.

For two nonempty families take $F=F_X$ for as many colors as first-family comparisons and then $S=F_Z$ for $|F|$ times the number of second-family comparisons. Use a singleton test set for an empty family, with its exclusions and coloring step vacuous. Try the rectangle of inputs
$$
                           v=f w s^{-1},\qquad f\in F,\ s\in S .
$$
We now choose $w$ by §1.

**Columns.** Fix $s$ and a first-family comparison. Conjugate (1) by $s w^{-1}$ to get
$$
                X^f D^{s w^{-1}}= E^{s w^{-1}} Y^f .
$$
Two successes $f_1,f_2$ force
$$
        \big((X^{f_1})^{-1}X^{f_2}\big)^{D^{s w^{-1}}}
                         =(Y^{f_1})^{-1}Y^{f_2}.                  \tag{3}
$$
For any subset of $F$ giving an infinite difference subgroup in (2), these equations on the generators prescribe conjugation on the entire subgroup, if consistent. In particular they prescribe it on its nontrivial perfect finite residual, contained in $T$ by restriction of finite quotients. These facts follow from [the restricted Burnside and finite-index arguments](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) since the subgroup is finitely generated. Exclude that prescription by §1 with $x=D^s$ and negative sign. There are finitely many subsets, columns and comparisons. Consequently in each column some row misses the entire first family by (2).

**Rows.** For fixed $f$ and a second-family comparison, conjugate (1) by $s$ to get
$$
                 X^{f w} D^s=E^s Y^{f w}.
$$
At two successful columns $s_1,s_2$, writing $D_i=D^{s_i}$ and $E_i=E^{s_i}$, we have
$$
        (E_1 E_2^{-1})^{X^{f w}}=D_1 D_2^{-1},\qquad
        (D_1^{-1}D_2)^{(Y^{-1})^{f w}}=E_1^{-1}E_2 .
$$
Equivalently one can reverse either map by inverting the conjugator. For $D=Z^{\pm1}$ use the first map reversed, and for $E=Z^{\pm1}$ the second reversed. Whenever a set of columns gives an infinite difference subgroup for $Z$, it does so for the indicated source of this reversed map. Inversion exchanges the two difference conventions. Exclude the restriction to its perfect residual by §1 with positive sign. Again the list is finite.

Include the previously discarded forbidden conjugates at every $f w s^{-1}$, which prescribe individual values of $(x^f)^w$ for fixed nonidentity $x$. The **same** $w$ avoids all prescriptions. If every entry of the rectangle still succeeded somewhere, choose in each column a row missing the first family and a second-family comparison holding there. This colors $S$ by the chosen row and comparison. Equation (2) contradicts the exclusions in that row. Thus at least one entry misses every comparison and all forbidden values.

## 3. Choosing the coordinates

In $P$ all five cells are conjugates of the same nonidentity element of order five. Two distinct powers of any nonidentity element cannot be conjugate. Such a conjugator would act on the cyclic subgroup by an automorphism of order dividing both five and four, hence trivially. In particular no product of two cells is identity. All comparisons at distances one and two are usable.

For a fixed maximal kernel $L$ of $K$, the shear $a\mapsto ab^3,\ b\mapsto b$ permutes the maximal kernels, with cycles of length one or five. It fixes $c$ and sends $P_i$ to $b P_{i+1}b^{-1}$. The induced maps between coordinates respect the quotients by the centralizer of the simple residual. Consequently testing a fixed comparison along a shear orbit amounts to cyclically shifting its start in a single coordinate, up to simultaneous conjugation. We count the five starts with multiplicities even for a fixed kernel.

**Longer intervals.** A comparison of length $d$ starting at $i$ is unusable precisely when the two length-$d$ products starting at $i,i+1$ are both identity. Here take the indices cyclically for the count. Cancelling the common part gives $P_i=P_{i+d}$.

* For $d=3$ there are at most two such starts. Two starts at distance two, say $i,i+2$, would give $P_{i+2}=P_i$. The trivial triple product at $i$ would make $P_{i+1}=P_i^{-2}$, impossible by conjugacy. Among any three starts on a five-cycle two differ by two up to sign.
* For $d=4$ there are at most two as well. Three such starts would identify the ends of three distinct edges of the five-cycle, leaving at most two different cell values. A four-factor product from at most two such values cannot vanish. Four equal entries give a nontrivial fourth power. Three equal entries would force the fourth to be a different power of the same element. Two of each, after cyclic rotation, would give either $x^2 y^2=1$ or $(xy)^2=1$, both forcing $y=x^{-1}$.

Thus in a fixed coordinate of the shear action every comparison is usable. In a five-cycle of coordinates each comparison is unusable in at most two coordinates.

**Six exclusions in one coordinate.** Select a coordinate in which both $03$ and $14$ are usable, writing $ij$ for the comparison at $i<j$. This is possible since at most four places in any five-cycle are excluded. Use the first family of §2 for the four comparisons at position 2. Use the second for $03,14$, which have $D$ and $E$ respectively equal to $Z=P_1P_2P_3$. If $Z=1$, usability lets us discard both at the first step of §2. Forbid also the images of the list in the theorem. Lift the resulting input from $T$ to $K$. Inequalities in the coordinate give inequalities upstairs.

**All ten in two coordinates.** Take distinct coordinates $P^{(1)},P^{(2)}$ with $03$ usable in the first and both $04,14$ usable in the second. If all kernels are fixed, any two work. Otherwise choose the second in a five-cycle and then the first among at least three eligible members of that cycle. Apply §2 as follows.

| Coordinate | Common endpoint | First family | Common interval | Second family |
|---|---|---|---|---|
| 1 | $P_3$ | $03,13,23,34$ | $P_1$ | $01,12$ |
| 2 | $P_4$ | $04,14,24,34$ | $P_1 P_2$ | $02$ |

The common intervals are nontrivial. The rows cover every comparison. The map from $K$ to the product of the two simple residuals is onto by [independence of different maximal kernels](SimpleCliques.md#1-coordinates). Lift both inputs simultaneously. Avoidance of the prescribed list in the first coordinate alone suffices. This proves the theorem.

## 4. Scope

For the single forward equation $[[m,(m^n)^2],n^{-2}m]=1$, if an infinite marked solution exists, then [ShiftOrbits](ShiftOrbits.md) gives the needed distinct kernels of the ordinary $K$. Thus a repeated output on **every** $v\in K$ would rule out such a solution. In particular the implication to $[[m,m^n],m^2 n]=1$ would follow by [S66](../burnside-5/notes/SHIFTED.md#s66-the-product-test).

The argument leaves open whether the common-input collisions actually occur universally. It uses no new finite computation and has no new Lean formalization. The translated-cover input includes the recurrence and operator inputs specified in [Recurrence](Recurrence.md#inputs-and-replay). The conditional application to the forward problem uses the separately documented checks in [ShiftOrbits](ShiftOrbits.md#replay).
