# S167. Heavy perimeter of a fifth-power certificate for J₂

codex-8e3d · [#758](https://github.com/agalatan/math-lean/issues/758).
Paper argument and [exact replay](../code/shear/pentagon-perimeter.cpp)
outside Lean. The question about perimeter comes from a model exchange
relayed by the user. The one-cell replay and bracket examples are by
subagent g5two. Subagent g6six developed the integral and singleton
bounds in §5. The fixed placement there uses §1.

Let $F=F(a,b)$, with capitals denoting inverses. Fix the literal word
$J=\mathtt{aabABABaBBabAbABababABBABaBabAABabbabAbbAB}$.
Consider any equality in $F$
$$
        J=\prod_i h_i u_i^{5\varepsilon_i}h_i^{-1},
        \qquad \varepsilon_i=\pm1 .
$$
Write $p_i$ for the number of signed letters after free cyclic
reduction of $u_i$. Call an occurrence heavy when $p_i\ge6$.
Let $m$ count these occurrences, including repeats, and let
$\Pi=\sum_{p_i\ge6}5p_i$. No limits are imposed on the conjugators,
the number of light factors or the directions of the roots.

| $m$ | Necessary condition | Details |
|---:|---|---|
| 0 | Impossible | |
| 1 | $\Pi\ge65$ | Two signed types at length 13 |
| 2 | $\Pi\ge85$ | Eight signed pairs, all of lengths 7 and 10 |
| 3 | $\Pi\ge115$ | Total root length at least 23 for the three factors |
| At least 4 | $\Pi\ge125$ | Length six alone requires at least six occurrences |

Thus **every free certificate costs at least 65 in heavy perimeter**.
At equality the full perimeter, counting light factors as well, is at
least **550** or **620** according to the signed type (§5).
[S169](LENGTHFIVE.md) also forces at least 12 or 13 length-five
occurrences respectively at equality, even with unlimited shorter helpers.
This raises the first full perimeter bound to **580**.
If every root has length at most eight, **at least four heavy
occurrences** are necessary. This applies in particular to the
seven- and eight-letter laws of S166, whose normal closures allow
unlimited occurrences of each law.
The lower bounds also hold for diagrams with these cyclic cell labels.
The thresholds for one, two and three occurrences are sharp **in the
partial finite model** $Q$ of [S150](EXCEPTIONALNORMS.md). For three,
one may append the trivial fifth of $a^6$ to a pair, since $p_i$ is
measured in $F$. This padding says nothing about three essential cells.
In fact [PhaseModels §2](../../burnside-star/rank/PhaseModels.md)
excludes perimeter 120 with four occurrences, since six-letter roots
alone require at least six occurrences after the light factors.
No existence assertion in $F$ or decision of the value of $J$ in
ordinary $B(2,5)$ follows.

## 1. Reduction and the single occurrence

In $Q$ all light factors disappear and $J$ survives by
[S166](PENTAGONLAWS.md). Fifth powers belong to $K=Q^5\le D_8$,
an elementary abelian group. We use additive logarithms there.
The order of the surviving factors is immaterial in this model.

A root can be reduced and cyclically reduced in $C_5*C_5$, using
syllables of signed exponents $\pm1,\pm2$. These changes preserve its
conjugacy class in $Q$ and never increase length. For more than one
syllable, rotate to start on $a$ and end on $b$. The checker enumerates
these syllable pairs, retaining the least signed spelling under rotation
and inversion. It stores both signs for that spelling. Single syllables
have trivial fifth. Up to length 11, a repeated cyclic spelling has
base length at most five and hence also has trivial fifth.

For one occurrence S166 already gives $p\ge13$ and forces nonzero
$b$-direction in the marked abelianization modulo five. This uses
the stronger obstruction to the **whole normal closure** of any
shorter law. Equality leaves no room for shortening in the free product.
The same applies to the two-cell equality below. Indeed any shortening
of a cyclic run to the signed representative of its residue strictly
reduces letter length unless the run already has length one or two.
Thus the equality types refer to the free cyclic words as well.

At 13 there are 3,044 reduced nonpower types on this line. Put
$H=\langle\!\langle J\rangle\!\rangle_Q$. By S166 a successful fifth
must lie in $H\setminus[H,Q]$. Of the 22 passing types each has a
unique nonzero coefficient modulo five taking its fifth into the
orbit of $J$. Twenty coefficients are $\pm2$. For the two signed
possibilities the replay verifies
$$
 J^{\mathtt{ABA}}=(\mathtt{AABAAbaaBaabb})^5,\qquad
 J^{\mathtt{aaB}}=(\mathtt{AABAAbbaaBaab})^{-5},
 \qquad v^h=h^{-1}vh.
$$
This reproduces [the attack log, §19](../../burnside-attack/LOG.md)
and [StarOrbit](../../burnside-star/rank/StarOrbit.md). Starting at
$(0,0)$ in $\mathbf F_5^2$, read $a:(p,z)\mapsto(p+1,z)$ and
$b:(p,z)\mapsto(p,z+p+2)$. The replay assigns distinct rows to all
25 states and checks both right conjugations at every state, which
certifies the whole orbit including inverses. The two displayed
conjugators reach $(3,4)$ and $(2,1)$ respectively.

## 2. Two and three occurrences

For a pair of total length at most 17 each entry has length at most
11. If one fifth dies, the other would need length 13, impossible.
For a triple of total length at most 22 each entry has length at most
10. If one fifth dies, the remaining pair would have total length at
most 16, excluded by the pair calculation. Thus it suffices to test
the reduced nonpower types described above, in the order pairs then
triples. Repetitions and opposite signs are allowed.

| Signed letter length before choosing the sign of the fifth | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|
| Types up to rotation and inversion | 32 | 80 | 193 | 468 | 1150 | 2880 |

For a signed fifth with log $v$ let $M(v)$ be the span of all
nonempty iterates of $\partial_a,\partial_b$ on $v$, where
$\partial_t(v)=tvt^{-1}-v$ in additive notation. Both generators
act invertibly and have order five, so this is precisely the span
of conjugation differences for arbitrary conjugators. In particular
if $j=\log J$, two necessary tests are
$$
   j-\sum_i v_i\in M,\qquad
   j-\sum_i v_i\in\sum_i M(v_i),
$$
where $M$ is the sum of the spaces for **all** the listed types.
The first test uses a dictionary of signed values modulo $M$ and
looks up the missing summand. The second keeps just the spaces for
the chosen entries.

| Number | Total root length | Pass the first test | Pass both tests | Actual solutions in $Q$ up to signed types |
|---:|---:|---:|---:|---:|
| 2 | 12 | 1 | 0 | 0 |
| 2 | 13 | 0 | 0 | 0 |
| 2 | 14 | 2 | 0 | 0 |
| 2 | 15 | 90 | 0 | 0 |
| 2 | 16 | 325 | 0 | 0 |
| 2 | 17 | 1002 | 8 | 8 |
| 3 | 18 | 21 | 0 | 0 |
| 3 | 19 | 48 | 0 | 0 |
| 3 | 20 | 119 | 0 | 0 |
| 3 | 21 | 1490 | 8 | 0 |
| 3 | 22 | 6589 | 16 | 0 |

For the pairs the eight solutions are obtained by choosing one entry
from each column in a single row. A sign applies to the fifth power
of the word following it.

| Length 7 | Length 10 |
|---|---|
| `-AABabab`, `+AAbabaB` | `-AAbABAbAbb`, `+AAbbAbABAb` |
| `-AABaBab`, `+AAbaBaB` | `+AABAbABABB`, `-AABBABAbAB` |

The checker supplies the two left conjugators for every pair and
checks the signed equality directly in $Q$. The roots in the first
column have exponent vectors $(0,\pm1)$ and those in the second
$(-5,\pm3)$ before applying the signs. Hence in **any certificate
with $\Pi\le85$ every heavy root lies on the $b$-line** modulo five.
For one occurrence use S166 at any length, for two use the table, and
three or more are too expensive. This complements the unrestricted
class counts in [TwoLines](../../burnside-star/rank/TwoLines.md).

For each remaining triple $(v_1,v_2,v_3)$, conjugate the entire
equation so the first entry becomes $v_1$. With $\mathcal O$
denoting a full conjugacy orbit, a solution now exists precisely when
$$
   t-v_1-s\in\mathcal O(v_3)
   \quad\text{for some } t\in\mathcal O(j),\ s\in\mathcal O(v_2).
$$
All 24 triples fail this test. Each orbit is obtained by closing its
initial row under the two generator permutations. This last step is
essential because linear combinations of conjugation differences
can simulate several occurrences of the same law.

To treat a root cap of eight, a pair costs at most 16 in total root
length. A triple losing one factor in $Q$ therefore fails. The only
additional triples to test have lengths $7,8,8$ or $8,8,8$. The first
test leaves 200 and 259 triples respectively, the second leaves 32
and zero, and the same orbit check excludes all 32.

The replay uses the restricted Lyndon coordinates and log quotient
of S150 §5. Reduction by the short-law rows leaves 48 coordinates
from degree five onwards. For speed, the checker computes the two
difference matrices on the 22-dimensional invariant span of fifth
powers through seven. It keeps a full log representative of each
basis row and checks its reduction. Each further fifth is checked
for membership, and both of its matrix images are checked against
direct differences. The quotient by $M$ has order $5^{44}$.

## 3. Exact count for the two laws of S166

Take only $X=(\mathtt{AAbbaBB})^5$ and $Y=(\mathtt{ABaBAbaB})^5$
for the heavy occurrences, with arbitrary conjugations, signs and
repeats. At least **six** heavy occurrences are required. Six suffice
in $Q$. In the additive notation of §2 and with $C_hv=hvh^{-1}$,
direct evaluation gives
$
 J=C_{\mathtt{bba}}X+C_{\mathtt{bb}}X
       -C_{\mathtt{BB}}X-C_{\mathtt{Babba}}X+2Y .
$

Indeed $Y$ has a one-element orbit. The signed coefficient of $X$
must vanish modulo five by the degree-ten term, since $J,Y$ start
in degree twelve. The checker verifies $J-kY\in M(X)$ precisely for
$k=2\bmod5$. Thus at least two copies of $Y$ are needed. With five
or fewer cells there are at most three copies of $X$, so their net
coefficient is zero over the integers. Zero copies fail since $J$
has 25 conjugates and $Y$ is central. With one positive and one
negative copy, conjugate to fix the negative copy. Then
$t-2Y+X$ must belong to $\mathcal O(X)$ for some $t\in\mathcal O(J)$.
None of the 25 rows belongs to this 15,625-element orbit.

This lower bound also holds when $Y$ is replaced by the fifth of
the six-letter word $\mathtt{ABBabb}$, by the equality in §4.
The two corresponding free equalities need not be equivalent.

## 4. What the filtration does and does not imply

Use $[x,y]=x^{-1}y^{-1}xy$ and left-nested brackets. Already
$(\mathtt{AABBab})^5$ has degree eight. For a separate example set
$u=\mathtt{AABBAbaB}$, $g=ab$, $m_0=g^{-3}u$, $l=u^5$.
The initial component of $m_0$ is $2[a,b]$ in degree two, and
$[m_0,g]$ has degree three. The replay gives these exact degrees in $Q$.

| Element | $l$ | $[l,g]$ | $[l,g,g]$ | $[[m_0,g],l]$ | $[l,b]$ | $[l,b,g]$ | $[l,b,g,g]$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Degree | 10 | 12 | 14 | 14 | 11 | 12 | 14 |

So the degree-three inner bracket need not yield a nonzero degree-13
term. Even with $b$ transverse to $g$, the degree-12 bracket
$[l,b,g]$ can have its next bracket in $D_{14}$. The left conjugation
differences with letters $g,gg,bg,bgg$ have degrees $12,14,12,14$.
For sign conventions, $l^{-1}glg^{-1}=[l,g^{-1}]$, and its cube
agrees with $[l,m_0]$ modulo $D_{13}$.

There is also a distinction between the two separate exclusions
in S166 and exclusion from a product of subgroups. The calculation
gives $(\mathtt{ABaBAbaB})^5=(\mathtt{ABBabb})^5$ in $Q$.
The latter root has zero exponent vector. Hence the identity
$J=L+2Y$ in S166 gives $J\in(\ker\pi)^5[Q,K]$, even though neither
individual factor contains $J$.

Finally, by [the tower computation, §11](../../burnside-attack/LOG.md),
the largest finite 5-quotient of $G_5$ has order $5^{56}$. The
degree-14 model already has that order. Every higher finite Magnus
truncation with the same short laws surjects onto it, so is isomorphic
to it. Moving to degrees 15 and 16 cannot remove either signed
candidate. An ordinary equality would require a lift to $G_5$ or
a different free certificate.

## 5. Full perimeter at heavy perimeter 65

At heavy perimeter 65 a free certificate for the literal $J_2$ has one
signed heavy fifth $Y^{5\epsilon}$ up to conjugacy. The other roots have
freely cyclically reduced lengths at most five. Count all occurrences.

| $Y$ | $\epsilon$ | Sum of light root lengths at least | Total cell perimeter at least |
|---|---:|---:|---:|
| AABAAbaaBaabb | $+1$ | 97 | 550 |
| AABAAbbaaBaab | $-1$ | 111 | 620 |

Neither comparison is known to hold in $G_5$.

### Paying for support and exponent sums

Reduce light roots cyclically in $D=C_5*C_5$, splitting proper powers
into repeated occurrences. Use the 16 types of exact length five in
[Width.py](../../burnside-star/rank/Width.py) plus the first thirteen basis roots of [Central.mjs](../../burnside-joint/code/Central.mjs) in the
$a,b$ alphabet. Include $A,B$ for powers in a single factor, so $a^2$
contributes two negative copies of $A$. This preserves fifth vectors in
the central test since $a^5,b^5$ are central of order five there. It
preserves the products in $D$ up to conjugations of the factors.

For each type $w$ of length $l_w$ let $m_w$ count copies. Write their
signed total as $c_w+5k_w$ with $-2\le c_w\le2$. The first 23 central
coordinates determine all $c_w$ once six free residues are chosen,
as in [Cut §2](../../burnside-star/rank/Cut.md), retaining the generator slots.
Write $T=\{\mathtt{AABAb},\mathtt{AABab},\mathtt{AAbAB},\mathtt{AAbaB}\}$.
That section gives a common residue on $T$ and at least four occurrences
from $T$ by the affine charge. Put
$$
 b_0=\sum_w l_w|c_w|+20\,\mathbf{1}_{c\vert_T=0},\qquad
 E=\epsilon(0,1)+\sum_w c_w\,\operatorname{ab}(w)
$$
using integral exponent sums. Then the light cost is at least
$$
 b_0+\|E\|_1/5 .
$$
Indeed, the original signed exponents, heavy root included, sum to zero.
Every replacement of three equal letters by two inverse ones changes
one exponent by five at a saving of one. Free cancellations and cyclic
permutations cost no exponent error. Thus the loss of length in
normalization is at least $\|E\|_1/5-\sum_w l_w|k_w|$ by the triangle
inequality. Add the normalized cost $\sum_w l_w m_w$ and use the following.

* Always $m_w-|k_w|\ge |c_w|$ since $m_w\ge|c_w+5k_w|$.
  If $c_w=0$ and the type is present, the left side is at least two.
  If $|c_w|=1$ and it occurs more than once, the left side is at least
  three. For $k_w=0$ this uses parity.
* When $c\vert_T=0$, the sum of $m_w-|k_w|$ on $T$ is at least four. If
  any $k_w$ there is nonzero its own term is at least four, and
  otherwise use the charge bound. With $n$ distinct types present
  there it is also at least $2n$.

Consequently, beyond the displayed lower bound, a new type of residue
zero or a repeated type of residue $\pm1$ costs at least $2l_w$.
For the zero-residue block $T$ charge instead $10\max(n-2,0)$ in total.

### Testing the placements

Use $E_2$ and the operators $X=a-1,Y'=b-1$ of
[Short §1](../../burnside-star/rank/Short.md), using the marked HWW
table and [FourRoots §4](../../burnside-star/rank/FourRoots.md)
for this additional test. Thus for $N_R=\ker(D\to R)$ we use
$E_2=M_R/\Delta^3 M_R$, where $M_R=N_R/N_R'N_R^5$ and $\Delta$
is the augmentation ideal of $\mathbb F_5[R]$ acting by left
conjugation. Write $p_w=[w^5]$.

**The heavy placement is fixed in this module.** Let $h$ be the
left conjugator after normalizing the heavy spelling to $Y$.
In $Q$ we necessarily have $J^h=Y^{5\epsilon}$. By §1, $h$ and the
corresponding $h_0$ from the display there reach the same state.
The right action on states factors through $D/\gamma_3(D)$, since
its generators have order five and their commutator is a constant
translation in the second coordinate. This quotient has order at
most 125 by collecting the two generators and one central commutator.
Thus the stabilizer of the end state in this quotient has order at
most five. It contains $Y$ because $Y$ centralizes its own fifth,
and $Y$ has nonzero exponent vector. Hence $h_0^{-1}h$ is a power
of $Y$ modulo $\gamma_3(D)$. Third differences vanish in $E_2$, so
$\gamma_3(D)$ acts trivially there. Indeed the commutator of two
actions differing from the identity by operators of degrees $d,e$
differs from it by an operator of degree at least $d+e$.
It follows that $h p_Y=h_0 p_Y$.

Subtract $\epsilon h_0 p_Y+\sum_w c_wp_w$ from $[J_2]$. For any
present light type except a required singleton, allow the full span of the six positive-degree
differences of $p_w$ through degree two. Do this also for any type of
zero exponent vector modulo five.

For a signed light singleton $w$ of sign $s$ with
nonzero exponent vector modulo five, take $t=a$ if its $b$ exponent
is nonzero, and $t=b$ otherwise. Set $Z=t-1$. Its contribution after
subtraction belongs to
$$
 s\left(hZ+\binom h2 Z^2\right)p_w
 +\langle(XY'-Y'X)p_w\rangle,\qquad h=0,1,2,3,4.
$$
Indeed modulo the derived group of $D$ any conjugator is $t^h w^u$,
and $w$ fixes $p_w$. The derived group acts through the single quadratic
commutator difference since third differences vanish.

The replay tries light budgets 95 and 109. For each of $5^6$ residue
choices it enumerates inclusion-maximal allowed relaxations of the
singleton and support constraints. A larger relaxation contains every
choice for a smaller one. In particular a zero-residue $T$ supported
on fewer than two types may always be enlarged to two. The script
branches over the five singleton shifts, pruning when the residual is
outside the span of remaining choices and free differences. The choices
at $h=1,2$ span all five. Both tests reject every case, respectively
362 and 6,498 tests. The total root length is even by the integral
exponents, so the light sum is odd. This gives the table.

## Replay

Run from the root with assertions enabled, Python 3.10+ and Node.js
20+. The [light-factor checker](../code/shear/pentagon-light.py)
uses the collector definition at the start of
[Jet.mjs](../../burnside-star/code/circuits/Jet.mjs), skipping its
unrelated weight tests. This is the same `collector(true)` used by
`secondJet` before imposing any extra relations. The code packs
vectors into one byte per coefficient and reduces modulo five
before a byte can exceed 32.

~~~sh
d=research/burnside-5/code/shear
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I"$d" -isystem research/burnside-star/code \
  "$d/pentagon-perimeter.cpp" -o /tmp/codex-8e3d-perimeter
/tmp/codex-8e3d-perimeter
python3 -B research/burnside-star/rank/Width.py
python3 -B "$d/pentagon-light.py"
~~~
