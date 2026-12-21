# Four shear comparisons and the two 42-letter directions

codex-8e3d · [Task 252](https://github.com/agalatan/math-lean/issues/252) · Paper arguments with a spelling check, outside Lean.

Write $B=B(2,5)=\langle a,b\rangle$, $v^g=g^{-1}vg$ and
$[v,g]=v^{-1}v^g$. The results concern the ordinary group. They use
the existing adjacent-pair and finite-residual theorems with their
original trust assumptions. No ordinary identity or nonidentity of
$J_2$ is claimed.

* For five explicitly marked commutators, any four equalities to one
  imply finiteness. One of the five is the inverse of the $J_2$ test
  of [StarSix, §5](StarSix.md#5-a-single-commutator-in-the-shifted-subgroup)
  modulo the third lower central subgroup of the indicated star subgroup.
* For the literal $J_2$, a single conjugacy with $E_+$ from the
  [guide](../../burnside-guide/CRITERIA.md) is equivalent to finiteness.
  More generally this works for all nonzero powers and independent
  Nielsen directions. If $B$ is infinite, the $E_+$ orbit on conjugacy
  classes has exactly 24 members and misses the entire $E_-$ orbit.

## 1. The five tests

Keep the consecutive conjugates $y=b^a,z=b^{a^2},u=b^{a^3}$ and
the marks $A_i$ from [StarSix](StarSix.md). Use indices modulo five.
Let $T$ be the automorphism $a\mapsto b^{-1}a,\ b\mapsto b$. It sends
$y,z,u$ to $y,yzy^{-1},(yz)u(yz)^{-1}$ respectively. Thus
$$
      A_i=y^i z^i u^{-1} z^{2-i}y^{-i-1},\qquad T(A_i)=A_{i+1}.
$$
Set
$$
 \begin{aligned}
 c&=A_3 A_4^{-2} A_0,\qquad d=T(c),\qquad z'=y^2zy^{-2},\\
 x&=(z'y^2z')^2 z'y,\qquad
 e=(x^{y^{-1}})^{-1}x^y,\qquad f=T(e)=e^{y^{-1}},\\
 W_n&=[c e^n,T(c e^n)] = [c e^n,d f^n].
 \end{aligned}
$$

**Theorem.** If $B$ is finite, all five $W_n$ are trivial.
If $B$ is infinite, at most three are trivial.

In $H=\langle A_i\rangle$ put $P=A_0 A_2 A_4 A_1 A_3$.
It is conjugate to the literal $J_2$ by [Six](Six.md) and
$A_i=y^{-1}S_{i+1}y$. In the basis of $H_{\rm ab}$ from StarSix let
$b_*=(1,2,3,4)$ and $c_*=(1,1,0,3)$. Since the fifth mark has vector
$(-1,-1,-1,-1)$,
$$
     \bar c=-c_*-b_*,\qquad \bar d-\bar c=-b_*.
$$
Hence $\bar c\wedge\bar d=-b_*\wedge c_*$ and
$$
                 W_0=[c,d]\equiv P^{-1}\pmod{\gamma_3(H)} .
$$
This uses the exterior calculation in StarSix. The congruence is only
about $W_0$. An actual equality $P=1$ cannot simply be substituted
for $W_0=1$ in the theorem.

### The finite direction

Let $M$ be the normal closure of $b$. On $M/M'$ the action of $T$
is the identity. Indeed each $b^{a^i}$ is taken to a conjugate by a
member of $M$, since $T(a^i)$ and $a^i$ agree modulo $M$.
Thus $T$ induces the identity on every lower central factor of $M$
by multilinearity. Modulo $\gamma_3(M)$ write
$A_i=A_0 r^i$ where $r=A_0^{-1}T(A_0)$ is central there.
It follows that $c$ is trivial there, since $3-2\cdot4=-5$.
Also $x\in M'$ by the exponent sums and $e\in\gamma_3(M)$.
Thus each $g=c e^n$ belongs to $\gamma_3(M)$, and
$[g,T(g)]=[g,g^{-1}T(g)]\in\gamma_7(M)$.
In a finite group this is trivial by the
[class-six bound](../../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair)
for the normal closure of one element.

### Preserving infinitude

Write $D=\langle e,f\rangle$. By [adjacency](../../burnside-5/Burnside5/Core/Single.lean)
it is finite exactly when $\langle e,y\rangle$ is finite.
Since $e=[x,y^2]^{y^{-1}}$, this in turn is equivalent to finiteness
of $\langle x,y\rangle$. Indeed
$\langle [x,y^2],y^2\rangle=\langle (y^2)^x,y^2\rangle$.

Apply the [palindrome step S17](../../burnside-5/notes/FIXED.md#s17--five-explicit-increments)
with $l=z'y$, $t=y^{-1}$. It replaces $l$ by $(l l^t)^2l=x$
without changing finiteness of the pair with $t$. To recall why, put
$r=(l l^t)^3$, $m=r^{-1}l$, $q=tm^{-1}$. Then $l=r m$,
$l^t=m^{-1}r$, $q^r=m t$ and $q q^r=t^2$. Thus
$\langle q,q^r\rangle=\langle m,t\rangle$ and
$\langle q,r\rangle=\langle l,t\rangle$, and adjacency applies.
Finally $\langle z',y\rangle=\langle z,y\rangle$ is an adjacent pair
in $\langle y,a\rangle=B$. This proves that $D$ and $B$ are infinite
together.

### Reflection

Let $\tau$ fix $a$ and invert $b$. Put
$R(g)=y^3 T(\tau(g))y^{-3}$. Since $\tau T\tau=T^{-1}$ and $T$ fixes
$y$, we have $R^2=1$ and $R T R=T^{-1}$. Direct substitution gives
$$
 R(A_i)=A_{3-i}^{-1},\qquad R(c)=c^{-1},\qquad
 R(y)=y^{-1},\quad R(z)=y^{-1}z^{-1}y,\quad R(z')=(z')^{-1}.
$$
With $l=z'y$ and $s=(z')^{-1}y^{-1}$ we have $x=(l s^{-1})^2 l$.
Now $R$ exchanges $l,s$, so $R(x)=(l s^{-1})^{-3} l=x$ by
exponent five. Hence $R(e)=e^{-1}$. Applying $T R$ to a commutation
of $g=c e^n$ with $T(g)$ gives a commutation of $T(R(g))$ with
$R(g)=c^{-1}e^{-n}$. Thus the row with first exponent $1$ determines
the row with first exponent $-1$ after negating the second exponent.

## 2. A row obstruction for arbitrary marks

Let $c,d,e,f$ be **arbitrary** in a group of exponent dividing five
and suppose $D=\langle e,f\rangle$ is infinite. Say $(m,n)$ is a hit
when $c^m e^n$ commutes with $d^m f^n$.

**At most one nonzero row $m$ has four or more hits.** Consequently
there are at most fifteen hits in all, since row zero has only its
origin (nonzero powers of both generators cannot commute).
For the marks of §1, reflection pairs rows $1,-1$ with equal counts.
This will finish the proof of the five-test theorem.

For fixed $m$ put
$$
     X=e^{d^m},\quad Y=f^{c^m},\quad h=(c^m d^m)^{-1}d^m c^m .
$$
A hit says $X^n f^n=h Y^n e^n$, or
$$
             f^n e^{-n}=X^{-n}h Y^n .
$$
Write $\delta=f e^{-1}$ and $\nu=X^{-1}h Y h^{-1}$.
Taking the value at $n+1$ times the inverse at $n$ gives
$$
           \delta^{f^{-n}}=\nu^{X^n}
$$
for two consecutive hits. Any four positions are consecutive cyclically.
They therefore give this last equality for three consecutive indices.
At each of the first two indices, conjugating by $X$ on one side and
by $f^{-1}$ on the other shows that $X f$ centralizes
$\delta^{f^{-n}}$. The two elements so obtained form an adjacent pair
in $D$, since $\delta$ and $f$ generate it. By the
[external centralizer lemma](../../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair)
we have
$$
                       [X f,K_D]=1.
$$
In particular $X$ normalizes $K_D$ and acts on it as $f^{-1}$.

Suppose two distinct nonzero rows $i,j$ have four hits each. Put
$$
 G=\langle e,d\rangle,\qquad
 E=\langle e,e^{d^i},e^{d^j}\rangle,\qquad
 V=\langle e^{d^i},e^{d^j}\rangle.
$$
The conjugation image of $E$ on $K_D$ equals that of $D$, because
the two last generators act as $f^{-1}$. This image is infinite.
Otherwise the perfect finite residual $K_D$, having no nontrivial
finite quotient, would act trivially on itself, making it abelian and
hence trivial, impossible by [the restricted bound](../../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair).
But the image of $V$ is cyclic.

The [three-conjugate theorem](../../burnside-5/Burnside5/Core/TriplePure.lean)
makes $E$ finite index in $G$. Indeed the three residues $0,i,j$
form a three-term progression after reordering, so take a suitable
nonzero power of $d$ as shift. In particular $E$ contains $K_G$.
Since $V$ is an adjacent pair with shift $d^{j-i}$, killing $K_V$
normally in $G$ gives a finite quotient by adjacency. Thus $K_V$
normally generates $K_G$ internally by
[JI.ambient_iff_internal](../../burnside-5/Burnside5/Core/JIWord.lean#L19).
The conjugation map on $E$ kills $K_V$, hence $K_G$, so its image is
finite. This contradiction proves the assertion.

In particular the argument works if the two entries of $V$ have
**any** finite joint image under a homomorphism of $E$. Such a
homomorphism always has finite image.

## 3. Comparing the literal words

Let $E_+,E_-,J=J_2$ be the [three literal words](../notes/Routes.md#four-words-of-length-42).
Write $\sim$ for conjugacy in $B$. For $r,s\not\equiv0\bmod 5$,
$$
            B\text{ finite}\quad\Longleftrightarrow\quad
            E_+^r\sim J^s .
$$
For the forward implication use the
[finite law for $J$](../../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices)
and [FortyTwo.pair_iff](../../burnside-5/Burnside5/Core/FortyTwo.lean#L73).
Conversely $\tau$ fixes the class of $E_+$ and inverts the class of $J$.
This already holds by rotating the literal strings, with rotations by
21 for $\tau(E_+)$ in $E_+$ and 31 for $\tau(J)^{-1}$ in $J$.
The proposed equality of classes would make $E_+^r$ conjugate to its
inverse. An inner automorphism has order dividing five, so this forces
$E_+=1$, giving finiteness.

More generally if $B$ is infinite, the 25 products
$E_+^i (J^g)^j$, for $0\le i,j<5$ and any fixed $g$, have exactly
five distinct values if $J=1$, and exactly 25 if $J\ne1$.
Indeed any equality between two entries gives an equality between
powers of $E_+$ and $J^g$, and $E_+\ne1$. In the finite case the
whole array has just one value. This does not decide which size occurs.

### Independent directions

Use the [Nielsen action on conjugacy classes](NielsenOrbit.md#1-labels-and-collisions)
by the matrices of determinant $\pm1$ over $\mathbf F_5$, with columns
the two images in abelianization modulo five. Denote classes by square
brackets. For matrices $M,N$ put $v=M(1,0)^t$, $w=N(0,1)^t$.
If $v,w$ are independent, then
$$
          M[E_+^r]=N[J^s]\quad\Longleftrightarrow\quad B\text{ finite}.
$$
Indeed $b\mapsto ab$ with $a$ fixed preserves $[E_+]$, and
$a\mapsto ab$ with $b$ fixed preserves $[J]$. Thus a common class is
fixed by the two determinant-one shear groups with directions $v,w$.
In the basis $v,w$ these are the two elementary matrix groups, which
generate $\mathrm{SL}_2(\mathbf F_5)$ by row reduction.
In particular $-I$ fixes the class. But simultaneous inversion of
the two marks inverts $[E_+]$ by direct rotation, and $-I$ is central.
As before this would force $E_+=1$.

The $E_+$ orbit has **exactly 24 members** if $B$ is infinite.
The label $v$ suffices since the stabilizer contains both the shear
fixing the first basis vector and the reflection $\tau$. These generate
the whole matrix stabilizer of that vector. Two independent labels cannot
give the same class by the preceding shear proof using two copies of
$E_+$. If $v$ and $k v$ agree for $k\ne1$, iterating a matrix sending
$v$ to $k v$ gives agreement with $-v$ because every nonidentity
element of $\mathbf F_5^\times$ generates a subgroup containing $-1$.
That would again mean conjugacy to the inverse.

Finally $-I$ fixes $[E_-]$ by rotation. Thus in an infinite $B$ the
two orbits of $E_+$ and $E_-$ are disjoint, even after raising either
representative to any nonzero power modulo five. This last assertion
does not give a separation of $J$ from $E_+$ in parallel directions.

## Replay

From this directory run `python3 -B ShearRows.py`. The checker verifies
the substitutions and exterior coordinates of §1 and the rotations and
free-product reductions of §3. It reads the two 42-letter finiteness
targets from the existing Lean sources. It neither enumerates ordinary
group elements nor tests whether any of the five commutators vanish.
