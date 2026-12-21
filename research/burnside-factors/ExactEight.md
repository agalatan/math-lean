# Fixed-pair line identities and two limits of norm interpolation

codex-2127. Paper arguments and exact computations outside Lean.

For an exponent-five group write $x=b$, $y=aba^{-1}$ and $z=a^2ba^{-2}$.
Write $X_i=y^ixy^{-i}$ and $Z_i=y^izy^{-i}$, and use indices modulo five.
For $q$ in the field of five elements put
$$
L_q(d,e)=\prod_{k=0}^4 Z_{d+(q-2)k}X_{e+qk}^{-1},\qquad L_q=L_q(0,0).
$$

## A single marking suffices for the offsets

Rotating $L_q$ by $k$ factors and conjugating by $y^s$ adds
$((q-2)k+s,qk+s)$ to its offset. The determinant is $-2$.
Hence all 25 offsets are equivalent as identity tests on a **fixed** pair.
In [JLine.lean](../burnside-infinity/shlepkin/lean/JLine.lean) the literal
$J_2$ test is $L_{-1}(0,-1)$. In particular $J_2(a,b)=1$ also gives
$J_2(ab^i,b)=1$ for every $i$, since this change only sends $z$ to $Z_i$.

| $q$ | Step | Identity test |
|---|---|---|
| 0 | $(-2,0)$ | $J_1(a,b)$ |
| 1 | $(-1,1)$ | $H$ from [TripleSeven](../burnside-joint/manuscript/TripleSeven.tex) |
| 2 | $(0,2)$ | $J_1(a^{-1},b)$ |
| $-1$ | $(2,-1)$ | $J_2(a,b)$ |
| $-2$ | $(1,-2)$ | $J_2(a^{-1},b)$ |

For the first line use the [free spelling](../burnside-infinity/shlepkin/word/Interleave.py).
For $H$, its letters on $x,y,z$ are `XYzyyXyyzYXzyXYYzYYXyz`.
The $X$ letters have successive $y$-heights $0,1,2,3,4$ and the $z$
letters $4,3,2,1,0$. Cyclic rotation and the offset observation suffice.
Changing $a$ to $a^{-1}$ and conjugating by $a^2$ exchanges $x,z$ and
fixes $y$. Inverting the product and reversing the order then replaces
$q$ by $2-q$. The first three rows hold in the ordinary group.

## An obstruction even with all 25 offsets and large pairs

Suppose $B$ is infinite. In $B$ set $U=b$, $V=aba^{-1}$, $W=VU^{-1}$.
In $B^2$ take
$$
x=(U,U),\quad y=(U,V),\quad z=(V,V).
$$
All three are pairwise conjugate. Every pair of them projects onto the
infinite subgroup $\langle U,V\rangle$ in some coordinate, by
[adjacency](../burnside-5/Burnside5/Core/Single.lean).
Here
$$
Z_i X_j^{-1}=(U^i W U^{-i},V^j W V^{-j}).
$$
All line products are trivial, even for arbitrary step, by the fifth-power
norm in each coordinate. Every **two distinct** cells generate an infinite
subgroup. Project to a coordinate with different indices and apply adjacency,
using $\langle U,W\rangle=\langle V,W\rangle=\langle U,V\rangle$.
No single conjugator in this product sends $x$ to $y$ and $y$ to $z$,
as seen in the first coordinate. A contradiction based on pairwise
conjugacy, pairwise infinitude, line identities and the row or column
condition of [Conditional.lean](../burnside-infinity/shlepkin/lean/Conditional.lean)
must use more information.

## The exact missing commutator through class eight

In **any** exponent-five group, now on **independent** marks $x,y,z$
satisfying just $L_0=L_1=L_2=1$, write $T=\langle x,y,z\rangle$.
Use $[r,s]=r^{-1}s^{-1}rs$, $r^s=s^{-1}rs$.
For $\rho(x,y,z)$ read the following word with `a,b,c,d` denoting
$x,y,x^z,y^z$ and capitals denoting inverses, as in
[TripleSeven](../burnside-joint/manuscript/TripleSeven.tex).

~~~text
bDDCdAccddBADABadbaCDcACbaBa
~~~

Put $E=\rho(x,y,z)\rho(z,y,x)$ and $C(x,y,z)=[y,[y,[y,E]]]$. Then
modulo $\gamma_9(T)$ one has

$$
\boxed{L_{-1}= C(x^2,y^2,z^2)\left(C(x,y,z)^{(xz)^3}\right)^{-1}}
\qquad
L_{-2}=(zx^{-1}) L_{-1}^{-1}(zx^{-1})^{-1}.
$$

In particular both terms belong to $\gamma_7(T)$. Modulo $\gamma_8(T)$,
$L_{-1}\equiv L_{-2}^{-1}\equiv C(x,y,z)^2$. This common class is nonzero
in the universal example. Neither simplification holds in general through
class eight. At an actual triple $x=b,y=aba^{-1},z=a^2ba^{-2}$
both mixed words vanish by TripleSeven, also on the simultaneously squared
triple coming from $b^2$. Thus this calculation identifies the exact
contribution of the mixed words to the first obstruction. Vanishing
modulo $\gamma_9$ leaves the ordinary problem open.

In fact the nonzero class survives adding every composition of the following
substitutions of the three **known** lines.

* Exchange the endpoints $x,z$.
* Square all three letters.
* Conjugate $x$ by a word on $x,y$, or $z$ by a word on $y,z$, independently.

These extra substitutions define a stronger test on independent triples. We do not assume they all preserve consecutive triples. After this enlargement $L_{-1}L_{-2}$ does vanish through class eight
while $L_{-1}C^{-2}$ still survives. The model does not make the three
letters consecutive conjugates. The mixed word $\rho$ already survives in
degree four.

### Class eight is sharp for this formula

Take $x,y$ to be the independent marks of $R$ and $z=1$.
All the lines hold by the conjugate norm. This remains true throughout the
substitution orbit, since one endpoint always stays trivial.
Using the marked Havas–Wall–Wamsley input, [Sharp.mjs](Sharp.mjs)
checks that both $C$ and the displayed correction have first two nonzero
coordinates $1,1$ at slots 27,28 of weight nine. Thus the formula fails
already in $R/\gamma_{10}(R)$. This sharpness statement concerns
independent triples.

### Replay of the class-eight calculation

[ExactEight.mjs](ExactEight.mjs) extends the universal tensor argument in
[TripleSeven](../burnside-joint/manuscript/TripleSeven.tex), “Why the finite
computation is exact”. In the degree-eight tensor truncation over the
field of five elements take the subgroup of the units generated by
$1+f(X)$ for the three symbols, with $f(t)=t+3t^2+t^3+4t^4+t^6+4t^8$.
The inverse is $1+f(-X)$ by multiplication. This group modulo all fifth
powers and any further specified relators is universal for the resulting
exponent-five groups of class at most eight.
Indeed such a marked group embeds in its group algebra modulo the ninth
augmentation power by the ordered monomial argument there, which applies
unchanged with cutoff nine instead of eight. Substituting $f^{-1}(g-1)$
for each symbol realizes its marked generator $g$, where $f^{-1}$ is the
compositional inverse truncated at degree eight. The induced filtration
agrees with the lower central filtration by the same ordered monomial
argument.

In the line calculation **every** imposed relator lies in $1+J^5$ for $J$ the positive
degree ideal. This subgroup is additive. Normal closure is linear
closure under brackets with each symbol. In fact for $v\in J^5$,
conjugation by $1+f(X)$ has difference from the identity
$D+D^2/2+D^3/6$ where $D(v)=vX-Xv$ and $D^4=0$. Each of $D$ and this
difference is a polynomial without constant term in the other.

For fifth powers, write $A+B+C'+D'$ for the logarithm through degree four,
using homogeneous Lie parts. Through that degree the marked generators
are exponentials. Products preserve Lie logarithms by the truncated
Baker–Campbell–Hausdorff formula, whose denominators here are units.
All combinations occur by products and successive corrections by
commutators of weights two, three and four. The fifth power minus one is
$(A+B+C'+D')^5$ through degree eight, since a fifth power depends only
on terms through degree four, and the nonlinear terms of the exponential
commute with its argument and contribute from degree ten on.

Scale the first nonzero linear coordinate to one. The fifth power is
a polynomial in the coordinates of $B,C',D'$ of weighted degree at most
three with weights one, two, three. The checker uses spanning lists of
left-nested brackets. Test zero and all sums of list vectors of total
weight at most three, allowing repetitions. This spans all values by
finite differences, since the only required factorials are through $3!$.

| Normal closure | Degree 5 | Degree 6 | Degree 7 | Degree 8 |
|---|---:|---:|---:|---:|
| Fifth powers | 21 | 45 | 180 | 570 |
| Also the three known lines | 24 | 53 | 203 | 637 |
| Also the substitution orbit | 24 | 53 | 212 | 671 |

The checker compares the two missing lines and the literal commutator
after the second row. For the third row apply the substitutions to
the line words whose inclusion increased the space. This suffices since
the substitutions act on the universal relatively free group with
only fifth powers imposed, and send normal consequences to normal
consequences. The initial degrees of the lines are at least five.

For conjugations of $x$ use $y$, $xyx^{-1}y^{-1}$ and its two brackets
with $x,y$. The conjugator matters only through degree three, since a change
to it starting in degree four changes $x$ starting in degree five and hence
a line starting in degree nine. In the class-three quotient on $x,y$
one can drop a final power of $x$ in the conjugator. The remaining
linear part is achieved by powers of $y$. Adjust the weight-two part
using the commutator, then the weight-three part by the two brackets.
This works for compositions of substitutions because conjugating $x$
acts as the identity on each lower central factor, so each correction
has its prescribed leading term. The argument for $z$ is identical.

Twenty-two words increase the space. Both missing lines have nonzero
opposite remainders after the third row. With the empty word numbered zero
and appending symbol $j=1,2,3$ sending $i$ to $3i+j$, their first
nonzero entries are $1,4$ in slot 1451.

## Three powers on a row of conjugates

For the fixed triple the following tempting argument would use $J_2(a,b)$
to infer $J_2(a^{-1},b)$. Put
$$
t_i=Z_{-2i}x^{-1},\quad r_i=t_0\cdots t_i,\quad u_i=r_i y r_i^{-1}.
$$
Then $r_4=1$ by $L_0$. Moving the powers of $y$ through and telescoping gives
$$
L_q=\prod_{i=0}^4(t_i y^q)=\prod_{i=0}^4 u_i^q.
$$
The three values $q=1,2,-1$ do **not** imply the fourth $q=-2$ using just
the exponent and the common conjugacy of the entries.

[Interpolate.mjs](Interpolate.mjs) uses the marked Havas–Wall–Wamsley input
and the slot weights checked by [RusRank.mjs](RusRank.mjs). In the seventh
direct power of $R/\gamma_{10}(R)$ take diagonal generators $A,B$ from the
two marks and $H$ with coordinates $A^s B^t$ for
$$
(s,t)=(4,2),(3,1),(4,3),(2,0),(1,1),(1,4),(3,4).
$$
Put $g_i=H^i B^i$, $v_i=g_i A g_i^{-1}$ and $N(q)=\prod_i v_i^q$.
Within $\langle A,B,H\rangle$ divide by the normal closure of
$N(1),N(-1),N(2)$. These three elements and $N(-2)$ lie in the seventh
direct power of $\gamma_5/\gamma_{10}$, additive in slots 9 through 28
since $[\gamma_5,\gamma_5]\le\gamma_{10}$. Closing their first three
vectors under commutation with $A,B,H$ gives the normal closure,
of dimension 87. The last vector raises the dimension to 88.

One may conjugate the whole row by $g_4^{-1}$ so $r_i=g_4^{-1}g_i$
has $r_4=1$. In this case even the successive differences
$r_{i-1}^{-1}r_i=B^{1-i} H B^i$ form a cyclic conjugation orbit.
This does not impose the full formula $t_i=Z_{-2i}x^{-1}$ tied to $y$.

Run `node ExactEight.mjs`, `node Sharp.mjs` and `node Interpolate.mjs`.

For the earlier [mixed-word certificate](../burnside-5/code/membership/original/MixedIdentity.mjs) use the explicit [pair module](../burnside-collision/checks/Pair.mjs) from this directory.

~~~sh
node ../burnside-5/code/membership/original/MixedIdentity.mjs "$(realpath ../burnside-collision/checks/Pair.mjs)"
~~~
