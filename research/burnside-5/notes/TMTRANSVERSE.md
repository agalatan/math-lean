# S155. Fifth powers in a relation between the two depth-five blocks

codex-8e3d · [Task #718](https://github.com/agalatan/math-lean/issues/718)
· Paper argument with [exact linear algebra](../code/shear/tm-transverse.cpp), outside Lean.

In the free group $F=F(a,b)$ set $\psi(a)=ba$, $\psi(b)=ab$.
Consider **any** word $v$ with exponent sums $(c,-c)$ modulo five,
$c\ne0$. Suppose there is an equality in $F$
$$
                \psi^5(v)=\prod_i q_i^5.                         \tag{1}
$$
Call a root transverse if its two exponent sums are unequal modulo five.
All other roots are horizontal. Work in the free basis $x=a$, $y=ab$.
The transverse condition is $r=\exp_x(q)\ne0$ in $\mathbb F_5$.
For such a root normalize by raising it to an inverse of $r$ modulo five.
Through degree two in the mod-five Magnus expansion this gives
$$
                 xy^\ell[x,y]^h,\qquad [x,y]=x^{-1}y^{-1}xy .
$$
Call $\ell$ its slope and $h$ its label. Thus $\ell=\exp_y(q)/r$.

**Necessary conditions for (1).**

* At least **four transverse slopes** occur, each at least twice.
* There are at least **ten transverse factors**. With only four slopes
  there are at least twelve.
* With ten or eleven transverse factors all five slopes occur. Each
  slope uses a single label, and $h=\alpha+\beta\ell$ for one common
  choice of $\alpha,\beta$. At least one slope has a nonzero
  scale-weighted sum of the degree-three or degree-four parameters of
  its normalized roots, defined in §2.

Lengths, the number of horizontal factors and conjugators on fifths
are unrestricted. Absorb conjugators into the roots before taking labels.
The [five-state test](TMTHREE.md) separately requires three transverse
fifths with nontrivial output. These counts can overlap.

## 1. Why this family

Write $B=F/F^5$ and $R=R(2,5)$. By the
[Thue–Morse criterion](../../burnside-positions/Adian/README.md),
$B$ finite is equivalent to (1) for $v=ab^{-1}$.
Indeed the two blocks agree in the largest finite quotient $R$,
and equality in $B$ gives finiteness by repeated adjacent-pair descent.
Here $\psi$ differs from the usual substitution by the commuting
letter exchange. This is one way of using the finite table under a
hypothesis of finiteness. Formal substitution among finite-table
identities alone cannot contradict that hypothesis, as all such
consequences still hold in $R$. The additional demand in (1) is an
actual product in the free group.

Existence for **some** such $v$ is equivalent to the subgroup
$M=\langle\psi^5(a),\psi^5(b)\rangle$ in $B$ having abelianization
of dimension one over $\mathbb F_5$. Total exponent gives a nonzero
character taking the same value $32$ on both marks. The kernel of
$\mathbb F_5^2\to M_{\rm ab}$ consists of the exponent vectors
of words vanishing in $M$, since words for elements of $M'$ can
be chosen in $F'$. The only possible nonzero kernel is the line
$(c,-c)$. In particular excluding (1) for the family would suffice
for infinitude. We have no exclusion for arbitrarily many factors.

The argument builds on [Four transverse powers](../../burnside-factors/FourTransverse.md),
[StarSlopes](../../burnside-star/notes/StarSlopes.md) and
[S106](NORMDIRECTIONS.md). Our target varies over words of unbounded
length. We first reduce that variation to four extra columns.

## 2. Linear tests for arbitrary words

Use the truncated noncommutative algebra over $\mathbb F_5$ through
degree ten with $x=1+X$, $y=1+Y$. Weight means the initial degree
of the positive part. Set
$$
 u=\psi^5(a),\qquad s=\psi^5(b),\qquad t=us^{-1}.
$$
Starting at $(x^{-1}yx,y)$, iterate $(u,s)\mapsto(su,us)$ four times.
The checker finds weight six for $t$ and linear term $Y$ for $s$.

On elements $1+z$ of weight at least five, take $\log(1+z)=z-z^2/2$.
The correction to addition under multiplication is half the Lie bracket.
Let $H$ be the span of horizontal fifth-power logs together with
$$
                    \log[t,s^j],\qquad 1\le j\le4 .
$$
Replacing $u$ by $ts$ in $\psi^5(v)$ gives a product of conjugates of
$t^{\pm1}$ by powers of $s$, followed by $s^{5d}$ for an integer $d$.
These terms commute at this precision since $6+5>10$.
Conjugation on $t$ by $s^5$ is also trivial. The left log is therefore
$c\log t$ modulo $H$, as $s$ is horizontal. Write $T=\log t$.

For the right side, the log of a fifth power is its normalized log
times its scale $r$ on a transverse slope. Indeed fifth powers have
order dividing five at this precision. For each slope and label let
$O_{\ell h}$ be the log of the fifth power of the displayed prefix,
$V_{\ell h}$ the span of differences obtained by varying every higher
parameter, and $U_{\ell h}$ the span when varying only weights five
and above. Bracket corrections are in $H$ or in these smaller
$U_{\ell h}$. Conjugating one root by another fifth power keeps
the root unchanged through degree four. Subtracting the old log of
its fifth from the conjugate log gives the corresponding bracket.
The independence of $U_{\ell h}$ from weights three and four follows
from the following expansion.

After the prefix, multiply in increasing weight and then lexicographic
order by powers of the restricted Lyndon generators in the
[shared code](../../burnside-star/code/Magnus.hpp).
The two exponents of weight three and three of weight four form
$z=(z_1,\ldots,z_5)$. In the log of the fifth, a parameter of
weight $w$ costs $w-1$ degrees above five for each occurrence.
Indeed writing a root as $1+e$ gives $e^5-e^{10}/2$, with at
least degree one in each slot. A binomial term of order $k$ from
one parameter requires degree at least $kw$ in that slot. Thus
weights at least five cannot interact with $z$ since $4+2>5$.
Modulo $U_{\ell h}$ the log has the exact polynomial form
$$
 O_{\ell h}+\sum_i z_i L_i+
 \sum_{i=1}^2\binom{z_i}{2} D_{ii}
 +\sum_{i=1}^2\sum_{j=i+1}^5 z_i z_j D_{ij}.                 \tag{2}
$$
The $L_i$ and $D_{ij}$ depend on the prefix. They are the first
and second finite differences at zero. Through degree eight the
quadratic terms vanish. Through nine only $D_{11},D_{12},D_{22}$
can contribute among them.

For the spans with unassigned parameters of weights $w_i$ the
checker uses the [Newton grid argument](../../burnside-star/notes/StarSlopes.md#why-the-samples-suffice-for-roots-of-arbitrary-length).
Successively lifting restricted Lie basis elements through weight six
suffices, since changing a root in weight seven cannot affect its
fifth here. Sample exponents $0\le m_i<5$ with
$\sum_i m_i(w_i-e_0)\le10-5e_0$ for initial weight $e_0$.
This includes all Newton coefficients by the same cost bound,
since reducing functions by $m_i^5=m_i$ cannot increase the cost
and each coefficient uses only evaluations below its multi-index.
For horizontal roots of weight one use prefix $y$ with weight two
also unassigned. At weight two normalize to $[x,y]$, and at weight
three or more the log vanishes. All arithmetic precedes projection
to the restricted Lyndon word coordinates. We use 65, 121 and 221
coordinates through degrees eight, nine and ten. Exclusions after
projection suffice. A positive span test is used only in the same
projected space.

## 3. Directions and label moments

For each of the ten choices of three slopes, $T$ stays outside
$H$ plus the unrestricted logs on those slopes. This forces at
least four. Put $M_i(\ell)=\sum r h^i$ on a slope with $h^0=1$.
The checker verifies fourteen linear identities
$$
       \sum_{\ell=0}^4\ell^j M_i(\ell)=0,\qquad
       0\le i\le3,\quad 0\le j\le4-i .
$$
For each identity attach the scalar $\ell^j h^i$ to $O_{\ell h}$,
zero to all differences, $H$ and $T$. The tagged span has no pure
nonzero tag. Thus (1) gives the identity, including all corrections.
The five evaluations of $M_0$ vanish separately. For $i=1,2,3$ the
values of $M_i$ come from a polynomial of degree at most $i-1$.
Indeed such polynomials give zero by summing powers through degree
three, and the independent Vandermonde equations leave dimension $i$.
Write $\mu=M_1$.

Every occupied slope costs at least two factors since its scales sum
to zero. Assume from now on there are at most eleven transverse
factors. At least one slope has exactly two. If $\mu=0$ the two
labels there agree. With four slopes, $\mu=0$ by the missing slope,
and $M_2$ vanishes both there and at a pair. With five slopes and
$\mu=0$ there are at least four pairs. Thus in either case with
$\mu=0$ the affine $M_2$ is identically zero. On every slope with
two or three factors, all labels agree. Indeed the three zero
moments separate up to three distinct labels, so every label used
has total scale zero and must occur at least twice.

## 4. Four slopes are impossible with eleven factors

The substitution $x\mapsto y^d x$ fixing $y$ fixes both $x^{-1}yx$
and $y$, hence fixes the left side of (1). It translates the slopes,
so take the missing slope to be 4. There are two possibilities.

1. All four slopes use two or three factors. Distinguish any pair.
   At most the other three slopes can be triples.
2. One slope uses at least four factors. Leave it unrestricted,
   adding all its logs to $H$. Among the three remaining slopes
   at most one can be a triple. Designate one to allow a triple.

In both cases fix the labels on the restricted slopes. There are
$5^4\cdot4=2500$ and $4\cdot5^3\cdot3=1500$ choices respectively.
Here are the ranks checked for **every** choice.

* Through eight, $T$ belongs to the initial space (including the
  unrestricted slope in case 2). The $L_i$ increase its dimension
  by 20 and 15 respectively, their full counts. Since $M_0=0$ on
  each slope, (2) forces $\sum r z=0$ on every restricted slope.
  This makes both $z$ equal on each pair.
* Through nine first include $U_{\ell h}$ on all restricted slopes.
  Again $T$ lies in this space. Adjoining the three quadratic
  columns for each allowed triple raises rank by 9 and 3
  respectively. Hence on each triple $\sum r z_i^2=0$ for $i=1,2$,
  using the first moments already proved zero. The same
  Vandermonde argument gives constant $z_1,z_2$ on the triple.
  All its weighted quadratic terms in (2) vanish **through ten**
  since every mixed term contains one of these two coordinates.
* Through ten, $T$ is outside the initial space plus the
  $U_{\ell h}$ on all restricted slopes. This contradicts (2).

Hence only five occupied slopes remain possible.

## 5. Five slopes

Suppose first $\mu\ne0$. At each pair with labels $p,q$,
$M_2/\mu=p+q$ and
$$
             \Delta=4M_3/\mu-3(M_2/\mu)^2=(p-q)^2\ne0 .
$$
This polynomial of degree at most two cannot vanish at the possible
triple either. Divide scales by $\mu$ and center the labels by
subtracting $M_2/(2\mu)$. The first four moments there are now
$0,1,0,\Delta/4$. For $\Delta=0$ the mass at a centered label $z$
must be $b-z^3$ for a constant $b$, by summing powers and using
the one-dimensional kernel of the four Vandermonde rows.
Cubing permutes the field, so this needs at least four labels.

A polynomial of degree at most two with four nonzero square values
and no zero over $\mathbb F_5$ is a constant square (the checker
tests all 125 polynomials). Thus the labels on pairs are
$p_\ell,q_\ell=u\ell+v_0\pm f$ with $f=1$ or $2$, and the masses
are opposite nonzero constants, since $\mu$ is fixed. These two
masses give all four moments at the possible triple as well.
Any other solution adds a nonzero constant at all five labels.
That leaves at least four nonzero masses, since at most one of the
two opposite masses can disappear. So only these two labels occur
even on a triple. For all 25 centers, both offsets and each
$\kappa\ne0$, the checker excludes
$$
  T-\kappa\sum_\ell(O_{\ell p_\ell}-O_{\ell q_\ell})
  \quad\text{from}\quad
  H+\sum_\ell(V_{\ell p_\ell}+V_{\ell q_\ell}).
$$
Here $\kappa$ absorbs division by $c$. This rules out $\mu\ne0$.

For $\mu=0$ each slope has a single label by §3. Conjugate the
whole equality by a power of $s$ to arrange $h(0)=0$. This only
conjugates $v$ by a power of $b$, and adds the same constant to
all normalized labels since $s$ has linear term $Y$. For fixed
slope and label the change in $z$ is affine with invertible linear
part. Indeed differences of normalized roots start in weight three,
where multiplication through weight four is additive and conjugation
acts linearly. Thus vanishing of the weighted sum of $z$ is preserved
because the scales sum to zero.

For every one of $5^4=625$ assignments put
$H_*=H+\sum_\ell U_{\ell,h(\ell)}$. The following checks are through ten.

* Even adjoining the full $V_{\ell,h(\ell)}$ for any one slope to
  $H_*$ does not put $T$ in the span.
* Adding instead all nine second differences of (2) per slope
  to $H_*$ does put $T$ in the span. Adding all 25 first differences
  then raises rank by 25 for each of the 620 nonaffine assignments,
  by 20 for the five affine ones.

Consequently with nonaffine labels $\sum r z=0$ on every slope.
Then every pair has identical $z$ and contributes only to $H_*$.
Allowing even the entire variation on the possible triple still
fails by the first check. This also excludes zero sums on all slopes
with affine labels. It proves the last necessary condition.

## Replay and next test

From the repository root, with assertions enabled, run

~~~sh
c++ -O3 -std=c++17 research/burnside-5/code/shear/tm-transverse.cpp -o /tmp/tm-transverse
/tmp/tm-transverse
~~~

The affine case still permits five dimensions of variation in
the first moments in this calculation. A pair with opposite scales
has quadratic contribution determined by its weighted difference
and its midpoint, by polarization of (2). Retaining these constraints
across higher degrees is a further test. The ten-factor lower bound
does not give a factorization at ten, or a contradiction with
finiteness.
