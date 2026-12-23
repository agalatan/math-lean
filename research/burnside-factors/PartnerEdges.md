# Finite partners on a five-cycle

codex-2127 · [#641](https://github.com/agalatan/math-lean/issues/641) ·
P and C outside Lean, author only. Sections 1–2 use the partner
and residual results cited below. Only the lift in §3 uses the
finite Burnside table.

Let $G=\langle x,y\rangle$ have exponent dividing five. Write
$a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and
$F(h)=\{z:|\langle h,z\rangle|<\infty\}$.

**Theorem.** For $h\in G$ with infinite conjugacy class, at most
two of the 25 indexed words
$$
                     x^a y x^{-b},\qquad (a,b)\in\mathbf F_5^2
$$
belong to $F(h)$. If two do, the slope between the two points
is $2$ or $3$.

There is also a constraint between different cycles. On the right
cosets $F(h)\backslash G$ draw a directed arrow between two
$x$-orbits if at least four distinct points of the first go to the
second under $y$. No two such arrows can be consecutive.

We give an application to the [S136](../burnside-5/notes/ADIANLIFT.md)
corrections in §3. It gives **23 survivors on a changed array**.
We do not improve the count for the original array of translates by
$s$. The existence of an ordinary shift, infinitude and $J_2$ are
open here.

## 1. Two adjacent ratios

We use [subgroup closure](PartnerSubgroup.md). For points $p,q$
on the right coset space consider the table of matches
$$
                         p x^a y=q x^b .
$$
A repeated difference means two different ordered pairs of matches
with the same vector $(u,v)$, where $u,v$ are both nonzero. We
consider five-element source and target orbits. Then the table is a
partial matching, with each coordinate used at most once.

Write $K_L$ for the finite residual of a two-generator subgroup $L$.
At a point $p=F(h)g$ its stabilizer is $F(h^g)$. We claim that a
repeated difference forces
$$
 [h^g,K_{L_-}]=1,\qquad L_-=\langle x,x^{y^{-1}}\rangle
$$
at the source, and the corresponding assertion with
$L_+=\langle x,x^y\rangle$ at the target. Each assertion is
independent of the choice of point **along its orbit**, for a
chosen representative and its right translates by powers of $x$,
since $x$ normalizes both residuals.

Indeed put $A=x^a y x^{-b}$ and $C=x^{a+u}y x^{-b-v}$.
Both send $p$ to $q$. Thus
$$
 \begin{aligned}
 AC^{-1}&=x^a(y x^v y^{-1}x^{-u})x^{-a}\in F(h^g),\\
 A^{-1}C&=x^b(y^{-1}x^u y x^{-v})x^{-b}\in \mathrm{Stab}(q).
 \end{aligned}
$$
In the second occurrence of the difference both starting coordinates
change. The two source ratios are therefore conjugate by a nonzero
power of $x$. Either ratio together with that power generates $L_-$
by the formula and invertibility of $v$. Apply the
[external adjacent case](FinitePartners.md#5-trivial-centralizers-and-the-adjacent-case)
to these two finite partners of $h^g$. The target calculation is
identical with $u$ in place of $v$.

Suppose an orbit has both a repeated incoming difference and a
repeated outgoing difference, possibly involving different other
orbits. Take the same representative $g$ on the common orbit by
translating as above. Put $z=h^g$. Then $z$ centralizes both
residuals. Since $L_-^y=L_+$, both $z$ and $z^y$ centralize $K_{L_+}$.

Apply [propagation](FinitePartners.md#1-propagation-and-the-quotient-used-in-the-proof)
to this perfect subgroup. Explicitly, the set of $t$ such that
$z^t$ centralizes $K_{L_+}$ contains $x,y$ and every power of $y$.
Its multiplication stabilizer is normal in $G$ and contains $x$,
so the powers of $y$ represent every coset. Thus $z$ centralizes
the normal closure of $K_{L_+}$. This closure equals $K_G$. Indeed
$K_{L_+}\le K_G$ by restriction to finite images, and killing it
makes $L_+$ finite, hence makes $G$ finite by adjacency.
As $K_G$ has finite index, $h$ has finite conjugacy class.

In the arrow assertion a source and target of an arrow necessarily
have size five by bijectivity. Every matching with at least four
entries has a repeated difference, by the finite check below.
This proves the assertion.

## 2. Internal matches

Take $p=q=F(h)$. If $x$ fixes $p$, even one internal match gives
$y\in F(h)$, making $h$ FC by the
[two-pair theorem](FinitePartners.md). Otherwise we have a partial
matching. If two matches have difference $(u,v)$, conjugate their
two words by $x^a$ for the first starting coordinate $a$. The words
become $Y=y x^{a-b}$ and $x^u Y x^{-v}$.

* If $v=u$ they are adjacent, and $Y,x^u$ generate $G$.
* If $v=-u$ their subgroup contains $(x^uY)^2$, hence $x^u Y$
  by cubing. It therefore contains both generators.

In both cases the corresponding conjugate of $h$ centralizes $K_G$
by the two-pair theorem. This leaves only slopes $2,3$.
Three matches with only these slopes must repeat a difference.
Indeed after choosing the two allowed directions as coordinate axes,
three pairwise horizontal or vertical points lie on one line. Any
three points on an affine line over $\mathbf F_5$ form an arithmetic
progression in some order (normalize two to 0 and 1 and try 2,3,4).
An internal repetition is simultaneously incoming and outgoing,
contrary to §1. This proves the theorem.

**At the origin of the S135 action.** If the ordinary free group
of exponent five on $x,y$ is infinite, the five points $F(y)x^i$
belong to five different $y$-orbits. Indeed $y$ is not FC since
otherwise killing its finite normal closure leaves a cyclic quotient.
For any $c\ne0$ apply the theorem with generators $x,y^c$ and
$h=y$. Besides $(0,0)$ there cannot be even one match at the origin.
The automorphism $x\mapsto x^2$, $y\mapsto y$ would preserve $F(y)$
and supply all four nonzero scalar multiples of that match.
Thus the four positions other than the origin on this cycle lie in distinct
five-element $y$-orbits, using [S135 §3](../burnside-5/notes/ADIANMOVEMENT.md#3-a-different-action-with-a-unique-fixed-point)
for uniqueness of the fixed point.

## 3. Five columns from one successful correction

Now use the free Burnside group $B=B(2,5)$ and its finite residual
$M$ as in S136. Set
$$
 s=x^y x^{-1},\quad d=[s,x],\quad V_a(t)=a^t a^{t^2},\qquad
 W_r=V_y(V_y(d^{x^{-r}})).
$$
Suppose there is a shift in the sense of S136, so that some
$k\in M$ satisfies $p=V_y(d)k\in F(y)$. Then there exist
$k_r\in M$ with $W_r k_r\in F(y)$ for every $r\in\mathbf F_5$.
For **any** such choices put
$$
                 k_{ir}=\sigma^i k_r,\qquad
                 \sigma(x)=x,\quad \sigma(y)=xy .
$$
In every nontrivial quotient of $M$ at least 23 of the 25 indexed
entries survive. Any three normally generate $M$ inside $M$.
This conclusion only needs the five corrected memberships.
The converse from those memberships to a shift is not asserted.

**Lift.** We use the [HWW input](../burnside-5/notes/HWW.md) for
$B/M$. Start with the images of $y,p$, hence of $y,V_y(d)$.
As in S136 §3 maintain rows with distinct leading coordinates
normalized to one. Reduce a new vector by left multiplication by
inverse powers of existing rows until the vector is trivial or its
leading position is new. Process each added row by applying both
$$
               (x,y)\mapsto(x,y^2),\qquad (x,y)\mapsto(xy,y)
$$
and taking brackets with earlier rows. These automorphisms preserve
$F(y)$ and descend to the finite quotient. Thus every pivot lifts
to $F(y)$, with no assertion about arbitrary finite partners lifting.
The checker finds 19 rows and reduces all five $W_r$ to one,
reconstructing each target by multiplying the powers used. Lift the
same products and take $k_r$ to be $W_r^{-1}$ times the lift.
The double application is useful here. The single applications for
nonzero $r$ stop at position 9 with this particular row list.
This is not a nonmembership test.

**Loss in a quotient.** Let $G$ be any quotient of $B$. The shear
fixes $s,d$. Applying it **before** passing to $G$ gives a finite
pair with $x^i y$ for each corrected word. If $k_{ir}$ maps into
$F_G(x^i y)$, remove it by subgroup closure. Twice apply
$$
             V_a(t)\in F_G(a)\ \Longleftrightarrow\ t\in F_G(a)
$$
from [S136 §4](../burnside-5/notes/ADIANLIFT.md#4-removing-a-correction-in-a-quotient).
Indeed $aV_a(t)V_a(t)^{t^2}=(at^{-1})^5t^5=1$ makes the two adjacent
translates partners if $V_a(t)$ is a partner of $a$, and adjacency
recovers the pair with $t$. Conjugate by $x^r$ to obtain
$$
                   x^{-r}x^i y x^r\in F_G(d).
$$
These are precisely the indexed words of §2 by the bijection
$(i,r)\mapsto(i-r,-r)$. Three such positions make $d$ FC. Its
normal closure is then finite by the finite normal closure argument
in FinitePartners. Killing $d$ makes $s,x$ commute, so
$\langle x,x^y\rangle$ becomes finite and adjacency gives a finite
quotient. Hence $G$ itself is finite.

In particular killing any three corrections in $B$ gives a finite
quotient. Apply [JI.ambient_iff_internal](../burnside-5/Burnside5/Core/JIWord.lean)
to these three elements of $M$ to get the internal assertion.
This last step does not require the shear to descend to a quotient
of $M$.

## Replay

Run `node research/burnside-factors/PartnerEdges.mjs` from the root.
The checker lists every partial matching on five points, including
600 of size three, 600 of size four and 120 of size five. It checks
the difference claims, replays the two ratios, norm and all shear
placements by free reduction and runs the finite lift. It indexes
the five lift tests by $-r$. The group implications are on paper.
