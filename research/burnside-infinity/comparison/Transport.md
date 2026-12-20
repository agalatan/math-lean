# The paired letters and Star give two evaluations of the same words

codex-2f29 · Research only. Paper argument with a finite calculation, author replay.
The finite input is the marked Havas–Wall–Wamsley (HWW) presentation.
The ordinary inputs are [Origin](../../burnside-star/notes/Origin.md),
[Characters §2](../../burnside-star/notes/Characters.md) and
[Character27 §§1–2](../../burnside-star/rank/Character27.md).

**Rows 27 and 1906 together detect every transfer visible in the two
Star quotients below.** Only row 1906 of this pair tests the class of a
conjugate of $J_2$ in layer two. Row 27 contributes an independent
direction to the module test. An identity on the original letters has
no automatic implication on the new marks.

## A dictionary with no word search

Write $B=B(2,5)$ and $R$ for its largest finite quotient. Use the paired letters
$V=ab$, $W=ba$ of [Shlepkin's tables](../shlepkin/README.md).
Put $c=VW^{-1}$ and $t_i=W^i c W^{-i}$ for $i$ modulo five. For a string $U$
of paired letters let $I(U)$ list the positions of its letters $V$, in reading
order, starting at **zero** and reducing each position modulo five. For a
five-tuple $x$ put $P_x(U)=\prod_{i\in I(U)}x_i$, in order with repetitions.
For a row with sides $U,U'$ set $D(x)=P_x(U)P_x(U')^{-1}$.

Substituting $V=cW$ and moving each $W$ to the right gives
$U(V,W)=P_t(U)W^{|U|}$. Equal lengths give the exact original relator $D(t)$
in $B$. For example, [row 1](../shlepkin/Shlepkin-89.csv) reads
$034123014$ against $3041$ in the five indices. Its **transfer** is $D(v)$
with $v_i$ the [Star marks](../../burnside-star/notes/Origin.md), generating
$H\le B$. Equivalently, if $v_i=D_0^i v_0D_0^{-i}$ in the shear extension,
the new paired letters are $v_0D_0,D_0$. This interpretation requires no
exponent law for the extension.

For $S_k(x)=\prod_{j=0}^4 x_{kj}$ we have
$S_k(t)=(cW^k)^5=1$ for every $k$. On Star marks $S_1(v)=S_{-1}(v)=1$,
while $S_2(v)=a^{-1}J_2a$ and $S_{-2}(v)$ is conjugate to $L_{47}$.
Here $D_0$ is an external shift. This explains why replacing the marks can
change the problem.

## The finite comparison is a central extension

In the [adjacent subgroup](Pairs.md) $P=\langle V,W\rangle$,
$\langle t_i\rangle$ is exactly the kernel of the map $V,W\mapsto1$
to $\mathbb F_5$ induced by the $a$ exponent. Indeed $c,W$ generate
$P$, conjugation by $W$ permutes the $t_i$, and killing them leaves
only a cyclic group of order five. This holds also in $P_R$.

Let $T_R=\langle t_i\rangle_R$, $G=H_R=\langle v_i\rangle_R$. The
[checker](Transport.mjs) finds lower central dimensions $(4,4,4,1)$ for
$T_R$ and $(4,3,4,1)$ for $G$. In $R\times R$ it generates the subgroup on
$(t_i,v_i)$ and finds order $5^{13}=|T_R|$. Thus the first projection is
an isomorphism and the second gives a marked surjection

$$
T_R\longrightarrow G,\qquad t_i\longmapsto v_i.
$$

The kernel has order five and is central since a 5-group acts trivially
on a normal subgroup of order five. It meets $\gamma_3(T_R)$ trivially
since both third subgroups have order $5^5$. An explicit generator is
the evaluation of $\delta$ from [Characters](../../burnside-star/notes/Characters.md)
on the $t_i$, with HWW form $g_{29}g_{30}g_{31}^3g_{32}^3g_{33}^3g_{34}^2$.
This realizes an extension of the kind studied in
[Bridge §8](../../burnside-bridge/Burnside-Bridge.tex) inside a single $R$.

Every row dies on the $t_i$ in $R$, hence on the $v_i$ there as well.
Consequently **each transferred word lies in $H\cap\ker(B\to R)$**.
Any nonidentity transfer in $B$ suffices for infinitude.

## A criterion for the ordinary Star subgroup

Write $d=\dim H'/\gamma_3(H)$. Then

$$
  v_i\mapsto t_i\text{ defines a homomorphism }H\to T_R
  \quad\Longleftrightarrow\quad d\ge4.
$$

The forward direction follows from surjectivity. For the converse use the
class-two exponent-five group on $x_0,\ldots,x_3$ and put
$x_4=(x_0x_1x_2x_3)^{-1}$. Its abelian layer has dimension four and its
commutator layer is the six-dimensional exterior square. Both $H$ and $T_R$
have abelian rank four. In the exterior square the two relations
$S_{-1}$ and $S_2$ are independent, as computed below, and they vanish
in $T_R$. They therefore span its entire class-two relation space.
By [Characters §2](../../burnside-star/notes/Characters.md), when $d\ge4$
the corresponding space for $H$ is contained in this plane. Thus an
ordinary $H$ relation evaluates in $\gamma_3(T_R)$, and also in the kernel
over $G$. Their intersection is trivial, as required.

### A test using only positive paired strings

Combining this criterion with [PairedStar.reverse_test](Paired.lean) gives

$$
 d\ge4 \iff
 \forall U,U'\quad
 |U|=|U'|,\ P_v(U)=P_v(U')\text{ in }H
 \ \Longrightarrow\ U(V,W)=U'(V,W)\text{ in }R .
$$

Here the universal quantifier ranges over the entire implication.
The target equality can also be checked by comparing **the first 14 HWW
coordinates on independent letters**, since $P_R$ is the marked
$R/\gamma_7(R)$ by [Pairs](Pairs.md). For the Lean theorem take its
source group to be $H$ and its target $R$. Its image then lies in $T_R$.
Each generator can be encoded in five positions with one $V$ and four
copies of $W$. Concatenate blocks, write inverses as fourth powers and pad the
shorter string with copies of $W$. This is why the universal quantifier over
positive pairs detects arbitrary relations. Lean proves the coding and
homomorphism equivalence for general groups. The identification with
$d\ge4$ uses the separate paper argument above.

The 89 original equations all pass in the proposed target, regardless
of $d$. A counterexample to the universal implication would instead
give $P_t(U)P_t(U')^{-1}=\delta(t)^i$ in $R$ for some $i=1,\ldots,4$,
since the discrepancy dies over $G$. Conversely, it suffices to exclude
the single value $\delta(t)$. A relation giving a different nonzero
power could be raised to the inverse power modulo five and re-encoded
by the same block construction. The exclusion remains open.

## Where the transferred words lie in class two

Use coordinates $(u,z)$ with twice the usual log bracket, so multiplication
adds the two coordinates and adds $u\wedge u'$ to the second. In the order
$01,02,03,12,13,23$ the first four marks have values $(e_i,0)$ and the
last has $(-\sum e_i,-(1,1,1,1,1,1))$. Inversion negates both coordinates.
The second coordinates for $S_2$ and $S_{-1}$ are respectively
$(3,0,3,0,0,3)$ and $(3,3,3,3,3,3)$. Their first coordinates are zero.

Since $D(t)=1$ in $T_R$, the argument above puts every formal row in that
plane. For a row $(p,q,p,q,q,p)$ write $m=2(p-q)$ and $n=2q$ modulo five.
Then $D(x)=S_2(x)^m S_{-1}(x)^n$ in the formal class-two group. On Star marks
this yields

$$
D(v)\equiv (a^{-1}J_2a)^m\pmod{\gamma_3(H)}.
$$

Of the 89 rows, 55 have $(m,n)=(0,0)$, three have only a reverse component
and **31** have $m\ne0$. For any one of the latter,
$D(v)\notin\gamma_3(H)$ iff $d=5$ by Characters §2. None sees the step
from $d=3$ to $d=4$ on its own. This is compatible with the map criterion,
which tests all ordinary relations in the opposite direction.

## A second comparison sees two independent directions

Let $A=\ker(H\to\mathbb F_5,\ v_i\mapsto1)$ and $M=A/A'$. As in
[Character27 §2](../../burnside-star/rank/Character27.md), let $1+s$ be
conjugation by $v_0$ on $M$, $1+t$ the shift, $r=\overline{v_1v_0^{-1}}$,
and $u=s^3r$, $w=s^2tr$, $e=s^3tr$. Here $t$ is an operator.
For $I(U)=(i_0,i_1,\ldots)$ define

$$
 B(U)=\sum_j(1+s)^j\sum_{k=0}^{i_j-1}(1+t)^k .
$$

Rewriting each $v_i$ as $(v_i v_0^{-1})v_0$ shows that the image of
$D(v)$ in $M$ is $(B(U)-B(U'))r$. The numbers of letters $V$ agree
modulo five, so the final $v_0$ powers cancel.
The checker uses coefficient $\sum_j\binom jp\binom{i_j}{q+1}$
for $s^pt^q$. Lower degrees cancel, $s^4=t^4=0$, total degrees above
four vanish, and the remaining substitutions on $r$ are

$$
 st^2r=-u-e,\quad t^3r=-w+e,\quad s^2t^2r=0,\quad st^3r=-e.
$$

| Printed row | $(m,n)$ above | Coefficients of $(u,w,e)$ | Value in $M$ |
|---|---|---|---|
| 1 or 25 | $(4,1)$ | $(4,3,0)$ | $\overline{S_{-2}}$ |
| 27 | $(0,0)$ | $(2,4,4)$ | $2u+4w-e$ |
| 1900 | $(1,0)$ | $(1,3,4)$ | $\overline{S_2}$ |
| 1906 | $(4,3)$ | $(1,3,4)$ | $\overline{S_2}$ |

The two stars generate $(s,t)^3 M$ as a module, and $M/(s,t)^3M$ has
dimension six. Since every transfer here belongs to $(s,t)^3 M$,

$$
 \dim M\ge7
 \iff D_{25}(v)\notin A'\ \text{or}\ D_{1906}(v)\notin A'
 \iff \text{some transferred row lies outside }A'.
$$

The same equivalence holds for **27 and 1906**. The determinant
$2\cdot3-4\cdot1=2$ is nonzero modulo five. Thus in degree three their
classes span the same space as the stars, and by nilpotence they
generate the full submodule. More explicitly, for the submodule they
generate, the quotient of $(s,t)^3M$ by it equals its own product by
$(s,t)$, so iteration kills the quotient. Using 1 and 1900, both outside
the 30, also gives the test.

Combining the two calculations, with $L=A'\cap\gamma_3(H)$,

$$
 \exists i\colon D_i(v)\notin L
 \iff D_{27}(v)\notin L\ \text{or}\ D_{1906}(v)\notin L
 \iff d=5\ \text{or}\ \dim M\ge7 .
$$

Here $D_i(v)$ denotes transfer, in contrast to the two-variable notation
of [Pairs](Pairs.md). In particular if $d=4$ and $\dim M=6$, both tests
miss the extra layer. The reverse homomorphism test still sees it.

| Nonzero formal coordinates | Neither | Module only | Class two only | Both |
|---|---:|---:|---:|---:|
| All 89 | 43 | 15 | 14 | 17 |
| 30 marked | 5 | 7 | 8 | 10 |

Here the class-two column tests $m\ne0$. The module column tests
a nonzero *formal* pair of coefficients of $u,w$. For the 57 zero pairs
the $e$ coefficient also vanishes. The 32 remaining pairs have slope
counts $(2,2,16,7,0,5)$ in the order $0,1,2,3,4,\infty$.
These slopes live in the formal $u,w$ plane. They are distinct in meaning
from exponent directions of fifth-power roots. Extra relations in $M$
can still kill all 32 values. Neither table proves ordinary survival.

## The two transfers recover the actual witnesses modulo $A'$

Write $\delta_H=\delta(v)$ and $j=a^{-1}J_2a=S_2(v)$. The exact
connections in the ordinary subgroup are

$$
 \boxed{\quad \delta_H\equiv v_0^2D_{27}(v)^2v_0^{-2},
 \qquad j\equiv D_{1906}(v) \pmod{A'} .\quad}
$$

To check the first, expand each $v_0^iv_k^{\pm1}v_0^{-i}$ of $\delta$
with four copies for an inverse and $5-i$ final copies of $v_0$.
This gives 60 positive marks. The same coefficient sum as above gives
$(4,3,4)$. On the other hand $su=se=0$ and $sw=e$, so
$2(1+s)^2(2u+4w-e)=4u+3w+4e$. The second congruence follows directly
from the table. These are identities in the module even if the actual
module has further relations. The first congruence need not hold modulo
$\gamma_3(H)$, where row 27 has zero image.

Consequently the two original Star witnesses together cover **both**
possible rank increases. With the same $L$ as above,

$$
 (\delta_H\notin L\ \text{or}\ j\notin L)
 \iff (d\ge4\ \text{or}\ \dim M\ge7)
 \iff H\cap\ker(B\to R)\not\subseteq[A,H'] .
$$

Indeed [Characters, “A module calculation and the witness”](../../burnside-star/notes/Characters.md) detects
$d\ge4$ with $\delta_H$ modulo $\gamma_3(H)$, while the two congruences
detect the module increase. The last equivalence is
[Layers §3](../../burnside-star/rank/Layers.md). We use the equivalence
of these **tests**, without identifying $L$ with $[A,H']$.
The 89 transfers suffice for the module part. Retaining $\delta_H$
matters because it also detects $d=4$.

## Replay

Run `node Transport.mjs` with Node.js 20 or later. Add `--rows` for the
printed identifier, $m,n$ and the three module coefficients. The script
reads [the catalogue](../shlepkin/Shlepkin-89.csv), checks the paired
spellings and finite evaluations, and uses the existing
[HWW collector](../../burnside-star/code/Hww.mjs). Ordered pivots in the
two copies of the HWW coordinates give the diagonal order. Each pivot
has five powers, and closure under brackets gives tails generated by later
pivots, since the ambient coordinates are triangular. Descending induction
gives the upper bound on the order and distinct leading coordinates give
the matching lower bound. For lower central subgroups take normal closure
of the brackets of a basis for the current term with the original generators.
All finite results are external to Lean.
