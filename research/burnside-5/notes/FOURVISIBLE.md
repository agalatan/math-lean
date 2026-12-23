# S170. Four visible nonreversible occurrences for the literal star

codex-8e3d · [Task #766](https://github.com/agalatan/math-lean/issues/766).
Paper argument and [exact replay](../code/shear/pentagon-reversal.py)
outside Lean. Subagent threedirs developed the affine reduction and
the coupled class-six test. Subagent reflectfive found the fifth-grade
sum constraint. We use the marked Havas–Wall–Wamsley input.

Let $D=C_5*C_5$ on $a,b$. Write capitals for inverses and set
$$
 J=\mathtt{aabABABaBBabAbABababABBABaBabAABabbabAbbAB}.
$$
Every equality $J=\prod q_j^5$ in $D$ needs **at least four occurrences**
with both properties below.

* The exponent vector in $k^2$, $k=\mathbf F_5$, is nonzero.
* Inverting both generators sends $q_j$ outside the conjugacy class of
  $q_j^{-1}$ in $D$.

There is no bound on length, placement or the number of other factors.
Signs and conjugators are absorbed into the roots. Projection gives
the same lower bound for free certificates with these tests in $D$.
The [twelve affine actions](../../burnside-star/rank/Three.md) alone
admit three factors. The extra constraint is that five different
wreath images must come from **the same root**. This gives no upper
bound on the number of factors and no decision in $B(2,5)$.

## 1. Three directions reduce to one

Use [Three §§1–4](../../burnside-star/rank/Three.md) throughout,
writing $C,D_*$ for its target leading vector and cubic rows.
Reversible and zero-vector fifths disappear in all our actions.
For the wreath actions this follows from
[CommutationProfiles §§1–2](../../burnside-star/cancellation/CommutationProfiles.md).
For the affine actions one can use the same reflection before the
Nielsen changes of basis. Equivalently a reversible cyclic syllable
list in the free product has a reversible free spelling using signed
representatives on each factor. Torsion roots have trivial fifths.
The affine actions factor through the quotient in
[NielsenOrbit](../../burnside-star/rank/NielsenOrbit.md).

Call a remaining occurrence active. Assume there are three.
As in Three, write its exponent vector as $s$ times the vector of
$t=a$ or $a^i b$. Raise the root to the inverse of $s$ modulo five.
This gives a normalized root $w t$ with $w\in D'$. Its fifth power
scaled by $s$ gives the original contribution in every test. Use
the area $A$ of $w$ defined on the sixteen rectangles in Three.
Write $c$ for the original twelve leading coefficients.

At each mark the three observations $(c,M_0(d),M_1(d))$ of one fifth
are multiples of the column for $(t,A)$ calculated with $c=1$ in
Three §2, or zero at zero shift. Test the target for membership in
the span separately at each mark. Of the unordered triples with
repetition from 30 labels, 280 pass. All contain two $b$ labels with
distinct areas. Where the shifts are nonzero, the ratios $M_0(d)/c$
for the five directions are pairwise distinct and independent of area.
The target satisfies the $b$ ratio, as also follows from the solution
in Three §3. Hence a third label off $b$ must have $c=0$ at every
mark, including marks where the $b$ shift vanishes. The cubic row of
a zero-leading term is constant at each mark, by Three (1).
The exclusion of two factors in Three §§2–4 still applies after
adding any constant rows. They contribute zero to both moments
and to every difference. Thus all three directions are $b$ and
each leading vector is nonzero.

## 2. The leading vectors span a prescribed plane

In this section put $(u,v)_*=uvu^{-1}v^{-1}$ and define
$$
 R_0=(a,b)_*,\quad U_0=(a,R_0)_*,\quad P=(b,R_0)_*,\quad
 V=(a,U_0)_*^{-1},\quad U=U_0 V,\quad H=(a,P)_*,\quad Q=(b,P)_* .
$$
Use the ordered basis $R_0,U,V,P,H,Q$ of the joint linear exponents
of $D'$ in the affine actions. Write the coordinates of $w$ as
$K=(A,i,j,p,h,q)$. The replay checks independence and the area
coordinate on every rectangle. Write $K_A$ for the coordinates of
$r_A b^{-1}$ from the affine fit of Three §3. They are affine in $A$.

The operator of $wb$ up to conjugation is represented by $U^{i_0}V^{j_0}b$.
Indeed conjugation on the left by $a$ changes the first three slots to
$(A+1,i+A,j-A-i)$, by the checked differences on the basis.
Conjugation on the left by $R_0,U,P$ adjusts the last three slots
independently, since $D'$ has abelian operator image and the three
differences by $b$ are $P,H,Q$. Starting at area zero gives the
invariants
$$
 e=4-i_0=4-i+\binom A2,\qquad
 m=j_0=j+Ai+(1-A)\binom A2+\binom A3 .
$$
Binomials here use residues $0,\ldots,4$.

Apply the translation kernel calculation of Three §4 to the 25
representatives. The possible leading vectors for any fixed operator
are contained in a translate of the same plane. This assertion extends
to conjugates because conjugation carries all lifts to all lifts and
preserves the leading vector. In the four-column basis printed by the
replay (last two columns spanning the plane), the coordinates are
$$
 c=(x,y,\lambda,\mu),\qquad x=sm,\quad y=xe .
$$
The first two basis vectors are obtained by reducing the leading
vectors at $(e,m)=(0,1),(1,1)$ modulo the plane and subtracting the
first reduction from the second. The target and area sum are
$$
 \sum c=C=(2,0,2,2),\qquad \sum A c=B=(3,0,0,3)
$$
by Three §2. For $K_A$ the invariants are $e_A=3A^2+2$ and
$m_A=1,2,1,1,0$ in area order. Write
$$
 K-K_A=(0,u,v,d_1,d_2,d_3),\qquad
 u=e_A-e,\qquad v=m-m_A-Au .
$$

Here is the linear elimination used below. Write $L(K)$ for the
60 linear exponents of $w$ and repeat each entry of a leading vector
five times for coordinatewise multiplication. Subtract the affine fit
from the actual difference equations of Three (1). Since $K_A$ is
affine in $A$ and the two displayed sums are fixed, this gives
$$
              \sum c\cdot L(K-K_A)=0 .
$$
Use the 20 unknowns $\sum \alpha\beta$ with
$\alpha=x,y,\lambda,\mu$ and $\beta=u,v,d_1,d_2,d_3$.
The replay tests row-space containment of the corresponding unit rows.

1. All five sums for $x$ vanish, as do the first two for $y$.
2. After setting the other three sums for $y$ to zero, the first two
   for $\mu$ vanish.
3. After setting the other three for $\mu$ to zero as well, the rank is 20.

To justify the extra zeros, regard $1,A,u,v$ as vectors on the three
occurrences. They span $k^3$. Indeed
$\sum x A^2=2$ follows from $\sum xu=\sum y=0$, so that
$\sum x f(A)=2f(4)$ through degree two. If the span failed, $u,v$
would both be affine functions of $A$ since at least two areas occur.
Then
$$
 0=\sum x(A-4)u=\sum x(A-4)e_A
$$
using $\sum y=\sum Ay=0$. With three distinct areas, subtract
$3\prod_j(A-A_j)$ from $(A-4)e_A$ to reduce the degree to two.
This gives $-6\prod_j(4-A_j)=0$. With two areas use their monic
quadratic directly. In either case 4 occurs. Interpolation on the
occupied areas gives total $x$ equal to 2 there and zero elsewhere.
Thus $u(4)=v(4)=0$, which forces $m=m_4=0$ at every occurrence
there, contradicting that total.

Now $y$ is orthogonal to the four spanning vectors, so vanishes
termwise. Step 2 gives the same conclusion for $\mu-x$.
This proves the hypotheses of step 3. In particular
$$
 c=\lambda C/2+(x-\lambda)B/3,\qquad
 \sum x(K-K_A)=\sum\lambda(K-K_A)=0.
$$
The vectors $x,\lambda$ on the occurrences are independent by their
sums and area sums.

Enumerate unordered triples of $(A,x,\lambda,s,e,m)$ satisfying
these conditions on the first three operator slots, with $s\ne0$
and $(x,\lambda)\ne(0,0)$. There are 131. Each remaining column
$d_i$ lies in the common one-dimensional nullspace of $x,\lambda$.
This leaves $131\cdot5^3=16375$ choices. Sorting is allowed since
all observations used on products of fifths are additive.

## 3. Passing to five class-six markings

Use $(a,b)=(Y^r X Y^r,Y)$, $r\in k$, from CommutationProfiles,
with $X=((g_1,g_2,g_2^{-1},g_1^{-1},1),0)$ and $Y=(1,-1)$.
Only HWW coordinates through $g_{14}$ are needed. All fifths lie
entrywise in $\gamma_3$. The cubic vector on $g_4,g_5$ is constant
across the five entries of a fifth.

To recover this vector from $c$, take the ten affine actions with
nonzero shift $e'$ of $b$. Write $d'$ for the shift of $a$ in the
convention $(v,d)(w,e)=((v_i w_{i+d})_i,d+e)$. Conjugate on the
left by the base array $P_{i+e'}=P_i b_i$, starting at the identity
at zero. This removes the row of $b$ because its fifth is trivial.
Relabel the indices by $i=t-e'j$. The checker finds $t$ giving
exactly the displayed marking for $r=d'/(2e')$ under a substitution
of base generators by two affine maps. It compares all translation
coefficients modulo $(5,\Phi_5)$.

These maps lie in the finite exponent-five affine group with slopes
$\zeta^k$ and translations in $\mathbf F_5[\epsilon]/\epsilon^4$,
$\zeta=1+\epsilon$. Indeed the five-term norm is zero for every
slope. Thus substitution factors through the restricted group.
For slopes $\zeta^k,\zeta^l$ and constant translation terms $f,g$,
the leading coefficients on $g_4,g_5$ are
$(k,l)(kg-lf)$ by expanding $g_3=[g_2,g_1]$ and then commuting
with each generator, with $[a,b]=a^{-1}b^{-1}ab$ here.
Higher weights do not affect that coefficient. Base conjugation and
reindexing preserve the common leading value. The two rows for each
$r$ are independent and give $(1,4)$ on $C$, $(3,4)$ on $B$.
Consequently the cubic vector of each signed contribution is
$$
                       (x+2\lambda,3x-\lambda)
$$
at every marking.

## 4. The constraint across the five markings

In the HWW class-six quotient, project the coordinates of $\gamma_3$
to
$$
 (h_4,h_5),\quad F=(h_6,h_7,h_8),\quad G=(h_9,h_{10}),\quad
 T=(h_{11},h_{13}-2h_{12},h_{14}).
$$
This is additive. The sole relevant internal bracket $[g_5,g_4]$
has last four coordinates $(0,1,2,0)$ and is killed. Use the
[HWW weights](../../burnside-star/cancellation/CommutingTori.md)
and the table in the replay. Right conjugation acts through class
two. The checker forms its three matrices from $g_j^{g_i}=g_j[g_j,g_i]$.

Write $(X_i,Y_i,Z_i)$ for the ordered class-two coordinates of an
entry of $w$ in the normalized root $wb$. These multiply by adding
and adding $Y_i X'_i$ in the last slot. The ordered product of the
six basis powers given by $K$ determines $X_i,Y_i$, both quadratic
in the index $i$. There is an ambiguity in $Z_i$ of the form
$\alpha_r+i\beta_r$. Crucially, the ten parameters over all $r$
are in a **common five-dimensional space**. To verify this, take
the discrepancies for all sixteen rectangles against their ordered
products and all pairwise basis commutators. First coordinates agree,
and second differences of the last coordinate vanish in each row.
Take the span of the ten coefficients. These checks cover all words
in $D'$ by replacing the rectangles and collecting their basis
products. All errors are central and basis fifths vanish in class two.

Let $Q_i$ be the projected entry of the scaled fifth. Cyclic rotation
gives $Q_{i-1}=Q_i^{w_i}$. Start at zero with the known cubic vector
and allow $F_0,G_0$ to vary freely. Keep every $F_i,G_i$ and only the
zeroth and first moments of $T_i$ over $i$. These observations are
affine linear in $F_0,G_0,\alpha_r,\beta_r$.

Indeed conjugation by $g_3$ raises weight by at least two in the
difference operator. Two such differences on weight three vanish.
Only the product of $F_0$ with $\alpha_r+i\beta_r$ can contribute
nonlinearly, at weight six. It adds an affine function at each step,
so the accumulated term is quadratic in the index. Its two moments
are zero over $k$, as are those of the omitted initial constant
$T_0$. Likewise the variation of $G_{i-1}-G_i$ depends on $F_0$
through terms linear in $X_i,Y_i$ and on the central change through
the cubic vector. It has degree at most two in $i$. The resulting
variation in $G_i$ has degree at most three, so $\sum_i G_i$ is fixed.
These discrete antiderivatives exist since the degrees integrated are
below four.

| Necessary test | Surviving triples |
|---|---:|
| Affine conditions | 16,375 |
| Both sums of $G$ at every mark | 2,205 |
| Fit all retained observations independently at each mark | 5 |
| Use the common five-dimensional space for each root | 0 |

In the last test each mark contributes 31 equations. Each occurrence
has 25 independent initial slots across the marks and five central
parameters. All five $155\times90$ systems have rank 75 and augmented
rank 76. This excludes three active factors. Fewer were excluded in
Three, or one may insert an additional zero contribution in the
moment test.

Run from the root with Python 3.10 or later, Node.js 20 or later
and assertions enabled.

~~~sh
python3 -B research/burnside-5/code/shear/pentagon-reversal.py
~~~
