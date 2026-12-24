# S181. Simultaneous row norms for the 68-syllable comparison

codex-8e3d · [Task #803](https://github.com/agalatan/math-lean/issues/803).
Paper arguments and exact replays outside Lean. The rowdual subagent
contributed the coset test in §5. The rowmodel subagent contributed
the six-marking obstruction and suggested the first correction root
and the right operand in §3. The norms803 subagent contributed
the tilted markings and both strengthened counts in §4.

In the free group $F$ on $a,b$ let $W$ have the following spelling
(capitals denote inverses).

~~~
AbabAbaBABBabbAbaBBABBaBAbaBBAbbaBBAbbaBABaBBAbbaBBAbbabbAbabABBaBBAbbaBBAbaBABBaBBABBaB
~~~

**Partial product.** We give explicit words $z_1,\dots,z_{47},E$ with
$$
 W=z_1^5\cdots z_{47}^5 E,\qquad
 E\in\gamma_{14}(F)\cap\bigcap_{j=0}^5\ker\phi_j,
$$
where $\phi_j$ are the six reflected wreath markings in §2. The same
table works in all seven tests simultaneously. Both parts matter.
The first 23 factors suffice modulo $\gamma_{14}$ but are invisible
in the reflected tests. The last 24 correct the reflected errors
without changing the first test.

**The error is real.** The integral Magnus coefficient of $E$ at
$aababbbaabbbbb$ is $-220535439$. In particular $E\notin\gamma_{15}$.
In 30 more wreath markings it has unequal fifth-layer entries.
Extending this table to an exact product requires at least six
more factors with nonzero exponent vectors modulo five. An unrelated
exact product for $W$ would have to generate the full ambient group
with its roots and use at least five roots with nonzero exponent
vectors, at least four of them nonreversible. None of these tests decides $E$ or $W$ in the
ordinary Burnside group.

## 1. The input and the first 23 factors

Write $[x,y]=x^{-1}y^{-1}xy$. In this note the letters are **intermediate**
free variables. Put $x=b,y=a^{-1}ba$, and write
$$
 M(r,s)=(rs^2r)^2rs,\quad A=M(x,y^{-1}),\quad C=M(y^{-1},x^{-1}),
 \quad P=x^{-2}yxyxy^{-2},\quad
 h=AC^{-1},\quad t=y^{-2}P^{-1}Ay^2.
$$
Under $a\mapsto c,\ b\mapsto X=ce$ from [S177](MIDPOINTCONTACTS.md),
$y$ goes to $ec$. Hence $[h,t]=1$ in the ordinary group would give
the finite pair required there.

The function **bridge** cyclically reduces $[h,t]$ in $C_5*C_5$, rotates
by 36, 10, 8 syllables in succession, each time stripping the fifth
power of the four-syllable prefix and cyclically reducing again. The
prefixes are **abbABB**, **Abbabb**, **ABaB**. Syllable counts go from
76 to 72 to 72 to 68. Replacing a triple of equal letters by the
opposite double at prefix $p$ prepends a conjugated fifth power.
Tracking every move gives the free equality
$W=(\prod_{i=1}^7 z_i^5)g[h,t]g^{-1}$.

Now put $q=t^{-1}h$, so $[q,t]=[h,t]$ literally. We correct $q$ by
the fifth power of $ab^2a^{-1}$, and $t$ by the product of the
fifths of the following five roots in order, all conjugated by
$b^{-2}(\cdot)b^2$.
$$
 a^{-1}b,\qquad a^{-1}b^{-2},\qquad a^4,\qquad
 a^{-1}b^2,\qquad a^{-1}b^{-1}.
$$
These are simultaneous norms across the rows $b_j=a^{-j}ba^j$.
Indeed $a^5(a^{-1}b^i)^5=b_{-4}^i b_{-3}^i b_{-2}^i b_{-1}^i b_0^i$.
The middle root supplies all four $a^5$ factors. Moving them through
the product translates the affected rows, so their placement matters
in $F$.

After left division by the seed products, both operands have
abelianization zero and their integral Magnus expansions $1+D$ have
all coefficients of $D$ through degree six divisible by five.
Through this degree compute
$$
 (1+D)^{1/5}=1+D/5-2D^2/25+6D^3/125.
$$
The program realizes each truncated root by successively cancelling
leading Lyndon coefficients with bracket words on powers of the
letters. No completeness assumption on this procedure is needed.
It re-expands the actual words and checks through degree six.

Thus $q=D_q Q$, $t=D_t T$ with $D_q,D_t$ products of two and six
fifths respectively, $Q,T\in\gamma_7(F)$ by the integral Magnus dimension subgroup theorem for
free groups. Remove these powers from $[q,t]$ from right to left,
conjugating each by its current prefix. The checked identity is
$$
 W=\left(\prod_{i=1}^{23} z_i^5\right) g[Q,T]g^{-1}.
$$
The degree-14 part of the remainder is $Q_7 T_7-T_7 Q_7$ where
subscripts denote homogeneous parts. Its coefficient at the
monomial in the introduction is $-2022438$.

## 2. Reflected tests and a lower bound

Use the Havas–Wall–Wamsley group $R$ with generators $d,e$ in the
[marked collector](../../burnside-pentagon/collect.mjs), and
$R^5\rtimes C_5$ with product $(v,i)(w,j)=(v S^i w,i+j)$,
$(Sv)_k=v_{k+1}$. As in [AdjacentNorms §2](../../burnside-factors/AdjacentNorms.md),
put
$$
 X_0=((d,e,e^{-1},d^{-1},1),0),\qquad Y_0=(1,-1).
$$
Use the six markings of $(b,a)$ by
$(Y_0^r X_0 Y_0^r,Y_0)$ for $0\le r<5$, then $(Y_0,X_0)$.
The shifts have all six projective kernels. A fifth power is in
the base and its coordinates are conjugate to each other. It vanishes
for a zero shift, and also for a reversible root (the reverse spelling
is conjugate to the original in $C_5*C_5$) by the reflection argument
there. The first 23 powers all vanish in these markings.

In marking zero the first nonzero HWW indices of $W$ are
$(19,-,19,-,-)$ with dashes for the identity. In each other marking
one coordinate alone is nonidentity and lies in $\gamma_6(R)$.
In slots 11–14, arranged as a two-by-two matrix in row order, its
determinant is 3 modulo five. Each marking therefore needs at least
two surviving factors.

**Four roots are necessary.** If there were only three nonreversible
roots of nonzero exponent vector, their directions would be distinct.
Choose one of the five singleton markings killing one of them.
Write $T_0=UV^{-1}$ for the target in that marking modulo
$\gamma_7(R)$ in the base, with $U=p^5,V=q^{-5}$ from the two
survivors (in their order). Their shifts $i,j$ are nonzero.
The base element $z=q^i p^{-j}$ satisfies
$$
 zUz^{-1}=(S^{ij}T_0)T_0^{-1}U.
$$
Indeed $p$ centralizes $U$, $q$ centralizes $V$, and $T_0$ is
coordinatewise central.

The images of the five $z_k$ span $R_{\rm ab}$. To see this,
in the abelianized base every word has tuple $f(S)(d,e,-e,-d,0)$,
where $f_{vw}=f_v+S^{\mathrm{shift}(v)}f_w$ and $f(1)$ counts the
horizontal letter $X_0$. This count together with the shift is an
invertible change of abelian coordinates. Hence
$f_z(1)=i f_q(1)-j f_p(1)\ne0$ by nonparallelism. Thus $f_z(S)$ is
invertible since $(S-1)^5=0$.

The $U_k$ are conjugate and have a common first graded component if nontrivial.
If nonzero and of weight below five, this component brackets trivially with
both generators by the displayed identity and the span just proved.
The replay checks that this is impossible in weights one through four.
Thus $U_k\in\gamma_5$. In weight six a bracket of an element with
slots $(u_9,u_{10})$ with a generator combination $(v_1,v_2)$ has
matrix $(u_9,u_{10})^\top(v_1,v_2)$, also checked directly. The
left displacement $zUz^{-1}U^{-1}$ therefore has determinant zero
in every coordinate. The right displacement has determinant 3 at
the original support since the shift is nonzero. This contradiction
proves the bound.

## 3. Correcting all six images together

Set $H=[[b,a,b],[b,a,a]]$ with left-normed inner brackets.
Choose the following pairs of roots.

| $r$ | $s$ |
|---|---|
| `babbA` | `bABAbbaab` |
| `abaaB` | `aBABaabba` |
| `abAAbb` | `bABABAbbabab` |

Here $s$ is reversible, has the same exponent sums as $r$,
and agrees with it in the mod-five Magnus expansion through degree
three. Thus $r^5s^{-5}$ has abelianization zero and is trivial in
that expansion through degree seven. Indeed $(1+u)^5=1+u^5$ in
character five, so a change starting in degree four costs at least
eight in the fifth. The same truncated root algorithm as in §1 works
through seven. For each row the replay produces a word $v$ of
abelianization zero such that
$$
 L=r^5s^{-5}v^{-5}\in\gamma_8(F).
$$
Use these three $L_i$ and put $L_4=aL_3a^{-1}$.
Each $L_i$ has the required reflected image of the corresponding
$r^5$ (conjugated for the fourth).

The [table](../code/shear/norm68.json) specifies four words $K_i$
in conjugates of $H$, hence in $\gamma_6(F)$.
Put $D=\prod_{i=1}^4 [L_i,K_i]$. Each commutator is a product of
six fifth powers, by expanding $L_i^{-1}K_i^{-1}L_i K_i$. Thus
$D\in\gamma_{14}(F)$ and, as checked directly, $\phi_j(D)=\phi_j(W)$
for every $j$. Our last 24 factors are exactly this expansion. Set
$$
 E = D^{-1}g[Q,T]g^{-1}.
$$
The degree-14 coefficient test now subtracts the contribution of
$(L_i)_8(K_i)_6-(K_i)_6(L_i)_8$ for each $i$ from the value in §1.

**How the table works.** The low entries $g$ name $gHg^{-1}$.
A high entry $(g,d)$ starts with $gHg^{-1}$ and appends the low
blocks in order with exponents the digits of $d$ interpreted as
$0,1,2,-2,-1$, omitting trailing zeros. Concatenate the low and
high lists. Each right row consists of zero-based indices into this
list paired with signed exponents, multiplied in the listed order.

**How to find such corrections.** I tried conjugators $g$ over the
positive alphabet through length seven. In the 30 coordinates of
the reflected models, take the projections of $gHg^{-1}$ to
slots 4–10. Keep an independent list, turning dependencies into
words zero through slot 10. For each left operand and block evaluate
the commutator. Its coordinates start in the abelian tail at 11.
Use Gaussian elimination there, trying high blocks first, and
collect the suggested products by left operand. Grouping right
operands can introduce a further error because commutation is not
additive. I solved again on the high blocks for that error and
appended the corrections. The replay multiplies the given words
directly, independently of this search heuristic.

## 4. A six-root lower bound for completing the table

Here work in the **free group** $F$. Replace the tuple for $X_0$ by
$(d,e,1,1,1)$, and replace $Y_0$ by
$$
 Y_u=(((de)^u,1,1,1,1),-1),\qquad u=0,\ldots,4.
$$
Keep all six marking formulas with these substitutions. The shift
kernels are unchanged. Reversible fifths can now contribute, so we
include the first 23 powers and both $r,s$ contributions from §3.
For all 30 markings the image of $E$ has coordinates in $\gamma_5(R)$,
unequal modulo $\gamma_6(R)$. For example, for $u=0$ at the first
marking the five pairs of slots 9 and 10 are
$$
 (1,4),\quad (2,3),\quad (2,3),\quad (1,4),\quad (2,3).
$$

**Three roots must survive each shift.** Fix one shift kernel
$Y\triangleleft F$. We use $Y^5$ for the subgroup generated by its
fifths. First $E\in Y''Y^5$. Indeed the cyclic shift $S$ acts on
$Y/(Y'Y^5)$ with $(S-1)^5=0$. Since $F/Y$ is cyclic the image of
$F'$ belongs to $(S-1)(Y/(Y'Y^5))$, by taking commutators with a lift
of a generator. Thus $\gamma_6(F)\subseteq Y'Y^5$. Apply this to
$Q,T,L_i,K_i$ in the expression for $E$.

Zero or one surviving fifth is impossible by the unequal entries,
since all coordinates of a single fifth are conjugate. Suppose
$E=p^5q^5$ modulo $Y^5$, with nonzero shifts $i,j$ of $p,q$. Put
$U=p^5$ and $z=q^i p^{-j}\in Y$. Then
$$
 zUz^{-1}U^{-1}=q^i E q^{-i}E^{-1}\in Y''Y^5
 \qquad\text{modulo }Y^5.
$$
The equality follows by substituting $U=E q^{-5}$. The class of $U$
in the mod-five abelianization of $Y$ is nonzero. An integral lift
of the shift character restricts on $Y$ to a multiple of five, and
division by five detects $U$ modulo five.

Here is a short way to control $z$. Take a free basis of $Y$ and
use the abelianized Fox derivative over $\mathbb F_5$, with each
basis element evaluated at $1+X_k$ in commuting formal variables.
Write $\bar w$ for this evaluation and $\partial w$ for the vector
determined by the unit vectors on the basis and
$\partial(vw)=\partial v+\bar v\partial w$.
The derivative vanishes on $Y''$ and has degree at least four on
$Y^5$ since $\partial(v^5)=(\bar v-1)^4\partial v$. Therefore
$$
 (1-\bar U)\partial z+(\bar z-1)\partial U=0
 \quad\text{through degree three}.
$$
The linear terms give proportional exponent vectors modulo five,
say $z$ has vector $m$ times that of $U$. Replace $z$ by
$z_*=zU^{-m}$, preserving its commutator with $U$. Now
$\bar z_*-1$ has degree at least five. Since $\bar U-1$ has degree
one, the derivative of $z_*$ has degree at least three.

It follows that **every** map $Y\to R$ sends $z_*$ into $\gamma_4(R)$.
Lift the images of the free basis to words in two free letters.
The derivative bound is preserved by substitution, by the product
rule. In two letters modulo fifth powers and $\gamma_4$, collect
the resulting word as powers of the letters, their basic commutator
and its two brackets with letters. The letter exponents vanish
modulo five. The commutator has nonzero linear derivative, and its two
brackets have independent quadratic derivatives, obtained by multiplying
that linear vector by the two different variables up to sign. Thus all
three remaining exponents vanish too. This test is legitimate since
derivatives of $\gamma_4$ start in degree three by the commutator
formula.

For this shift choose $u$ so the five coordinates of $U$ land in
$\gamma_2(R)$. Indeed if $p$ has exponent counts $l,k$ on the new
base and shift letters, then $k\ne0\bmod5$. Traversing all five copies
adds the full tuple in every coordinate, giving $(l+uk)(d+e)$ in
additive abelianization. With this choice the left side of the displayed
commutator equality has entries in $\gamma_6(R)$. The right side in
layer five is the difference of the tuple of $E$ shifted by $ij$
and itself. Inner conjugations disappear there. This is nonzero since
the tuple is nonconstant and $ij\ne0$, a contradiction.

**Counting directions.** In the mod-five Magnus expansion of a product
of fifths the degree-five part is $\sum v_i^{\otimes5}$ for the
exponent vectors $v_i$. The six tensors for $(1,t)$ with $t\in\mathbb F_5$
and $(0,1)$ are independent. Compare coefficients of $a^{5-j}b^j$
for $0\le j\le4$ by Vandermonde, then $b^5$. Since $E\in\gamma_{14}$
and $\lambda^5=\lambda$, the scalar sum on each occupied projective
line vanishes. Each costs at least two occurrences. With at most five
nonzero vectors there would be at most two occupied lines, with at
most two occurrences outside the more frequent one. This contradicts
the three-survivor bound. Hence at least **six** additional roots
with nonzero exponent vectors are necessary for this specific table.

### A separate bound for W itself

At least **five** roots with nonzero exponent vectors are necessary
even for an unrelated free-group product for $W$. In the first
reflected marking of §2 keep $b=X_0$ but let
$a=((s,1,1,1,1),-1)$ for arbitrary $s\in R$. The seven bridge roots
all have zero $a$-sum, so vanish after taking fifths. The words
$h,t$ in the two row variables have no mod-five Magnus terms of
degrees one through three, as checked directly. Thus their evaluations
in $R$ lie in $\gamma_4(R)$ by the dimension subgroup formula for
exponent-five groups. Their images in layer four depend only on the
two linear inputs (the same formula, or commutator collection).
The inputs $b,b^a$ have unchanged linear terms at each coordinate.
Consequently the unequal layer-eight entries of $W$ in marking zero
of §2 persist for all $s$. The outer conjugator $g$ contributes
only its fixed shift at this layer.

Given any root transverse to $\ker\exp_a\bmod5$, choose $s$ to
kill its fifth. In coordinate zero that fifth is a word in $s$ with
exponent sum the $a$-sum of the root. Each occurrence of the shift
letter contributes once across the five traversals because their
starting positions are distinct. Solve for $s$ successively modulo the
lower central terms of $R$. At each step varying $s$ by a correction
in the current layer adds that correction times a nonzero scalar.
The other four coordinates vanish by conjugacy. Thus at least three
transverse occurrences are necessary, or one fifth alone would have
to produce the unequal layer-eight entries.

The seven bridge roots have total $b$-sum $-2$, and the commutator
of $h,t$ has zero degree-five term modulo five. The tensor test now
requires a root on the $b$-axis and at least two occurrences on
each occupied transverse line. With four in total the three transverse
roots would be parallel. The marking in §2 killing that line would
then have at most one survivor, which is impossible.

## 5. All roots must generate

Suppose $W=\prod r_i^5$ and let $U$ be the subgroup generated by
the actual roots, absorbing signs and conjugators. We show $U=F$.
The same proof in $C_5*C_5$ forces generation there as well.

Consider the right coset graph on $U\backslash F$, based at $U$.
Label each $a$ edge by $d$ and the $b$ edge from $q$ by
$D_q e D_{qb}^{-1}$, with arbitrary $D_q\in R$. Read inverse
edges backwards with inverse labels. This defines a homomorphism
on based loops. The labels also respect the cyclic factors if we
work in the free product of two order-five groups, by telescoping.
Every $r_i$ is a loop, so $W$ must have label one.

Number the syllable boundaries before the next syllable from 0 to 67,
starting before the first $a^{-1}$. Let $P_k$ be the unmodified
prefix value in $R$ at boundary $k$. Fix a coset and let $x_k$ be
its indicator there. Set $D$ equal to $v$ at this coset and one
elsewhere. Since the unmodified word is trivial in $R$, the test is
$$
 \prod_{k=0}^{67} P_k v^{(-1)^{k+1}x_k}P_k^{-1}=1
 \qquad(v\in R).
$$
Indeed the $D$ factors telescope inside each $b$ syllable, and
we cyclically move the last inverse modifier to the front.

Take $v$ to be each HWW generator numbered 6 through 34.
All conjugated factors are in the tail starting at 6. The collector
multiplies vectors there by $u*w=u+w+f(u,w)$, where $f$ is bilinear
with values in the central tail starting at 19 and vanishes on that
tail in either argument. In the coordinates
$\lambda(u)=u-f(u,u)/2=2u+2(u*u)$ over $\mathbb F_5$, the group
law has an alternating bilinear correction. Apply the displayed test to both $v$ and $v^{-1}$. On passing to
$\lambda$, all linear summands change sign while every bilinear
term is unchanged. Subtraction and division by two give the
necessary linear equations used by the replay.

Their rank is 42. There are 616 binary solutions. Checking the
original ordered product for $v=d$ and then $e$ leaves 58 and
then four. These are the constant patterns and the two repetitions
of 0110 and 1001. If all boundaries are the base coset then $U$
contains $a,b$ by the first two syllables. Otherwise there must be
two cosets alternating in the indicated blocks. Each supports a
$b$ loop since each has a $b^{\pm1}$ step. Give all $a$ edges
label one and these two $b$ loops labels $d,e$ respectively at
the base and the other coset, all remaining edges label one.
Now the label of $W$ has HWW slot 19 equal to 2, a contradiction.

## Replay

From the repository root with Python 3 and Node.js, assertions enabled,
run

~~~sh
cd research/burnside-5/code/shear
node norm68-supports.mjs
node norm68.mjs
~~~

The [coset check](../code/shear/norm68-supports.mjs) tests §5.
The [wreath check](../code/shear/norm68.mjs) calls the
[free-word generator](../code/shear/norm68.py) and checks §§1–4.
The generator omits roots with zero exponent vector modulo five
when passing the short inputs to the wreath computation because
they have shift zero. Run `python3 norm68.py --emit` separately
to obtain the 47 expanded roots and the residual in the last line
of stdout as JSON. The expansion is large. The free reduction check
is exact and retains the residual. No ordinary identity for $W$ is
claimed.
