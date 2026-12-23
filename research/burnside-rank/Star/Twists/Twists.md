# Twenty more short fifth powers follow from the listed laws

Use the groups $D=C_5*C_5$, $I_n$, $I$, $P$ and $U$ of LawCut.
The input for the word equalities is just the list in Basis.check.
The 20 individual implications are now also verified in Lean, in Audit7/Local.lean and Audit7/Twists.lean. The search, costs, orbit ranks and finite radii remain outside Lean.

**Results.** Twenty of the 140 classes surviving radius thirteen in
Collapse already vanish in $P$. They have literal products of signed
conjugates of the listed laws in $D$. Together with Collapse this
leaves at most **120** independent short tests. The 116-type profile
of Four has dimension **77 at radii ten through thirteen**, and
**at most 69 from radius nineteen on** after imposing the 31 zeros.
In particular the apparent independence through twelve fails.

| Unoriented cyclic class | Four based codes | Placements per code |
|---|---|---:|
| 1131 | 1131 2444 3111 4424 | 14 |
| 2131 | 2131 2434 3121 3424 | 14 |
| 1213 | 1213 1312 4243 4342 | 16 |
| 2223 | 2223 2322 3233 3332 | 19 |
| 2324 | 2324 2423 3132 3231 | 19 |

For 1131 and 2131 these costs are **exact** even allowing arbitrary
commutators and fifths of elements of $I$ for free, by the independent
lower bound in Cover/Prices. The other costs are upper bounds. The
word identities do not use that lower bound, HWW or any assumption
about the ordinary Burnside problem.

## 1. Direct verification in the free product

In Products.txt each row gives a code, a count, a radius and a list
of signed words $z_1,\ldots,z_m$. Capitals are inverses. Check.py
verifies by free-product reduction that
$$
          w^5=z_1^5\cdots z_m^5
$$
where $w$ is the based word of the given code. Every $z_i$ reduces
cyclically to a rotation of a listed root or its inverse. Each
placement therefore lies in the prescribed normal closure.

The radius in a row is the second largest reduced syllable length
among the roots $z_i$, or four if that is larger. All but at most
one placement then belong to $I_n$, as does the target $w^5$.
Solving the identity for the remaining placement puts it in $I_n$
as well. The whole identity is therefore valid in $I_n$ with every
term on the right an allowed placement. This proves upper bounds
for first vanishing, without assuming $I_n$ is normal in $D$.

| Radius reached | Newly certified codes in this list | Rank at most on the original 156 |
|---:|---:|---:|
| 13 | 0 | 140 |
| 19 | 7 | 133 |
| 21 | 7 | 126 |
| 25 | 4 | 122 |
| 27 | 2 | 120 |

## 2. How to obtain the products

The following construction explains the short certificates. Their
validity can be checked independently by §1.

Use the free group on $x,y$. Put $c=xyx^{-1}y^{-1}$ and compose
automorphisms from right to left. Define two fifth powers of twists by
$$
 L:(x,y)\mapsto(x,yx^5),\qquad
 M:(x,y)\mapsto(xy^{-5},y).
$$
Start with the following twelve integer vectors, indexed from zero.

~~~text
(2,1) (5,2) (1,0) (2,-1) (3,-2) (1,-1)
(1,-2) (0,1) (2,5) (1,2) (1,1) (3,2)
~~~

These are one lift of each nonzero pair modulo five up to sign.
Choose $P_i$ fixing $c$ with first column the corresponding vector.
Twists.py makes the choices by a breadth-first search in the two
unit twists and their inverses. It verifies all inverses on the
free generators. Set $A_i=P_i L P_i^{-1}$. A direct free reduction
on both generators gives
$$
        A_0 A_1\cdots A_{11}(w) = c^{-5} w c^5 .
$$
The equality holds for all words, and for every cyclic rotation of the
list since every $A_i$ fixes $c$. The vector description motivates
the construction. Equality of exponent matrices alone would not
check the identity.

Omit two indices $i,j$, write the cyclically ordered product beginning
at $i$ as $A_i B A_j E$, and put $Q(x)=P_i(x)$,
$Q(y)=P_i(y)P_i(x)^t$. For each of the following rows the same
free check on the generators gives
$$
          A_i= Q L Q^{-1},\qquad B A_j B^{-1}=Q M Q^{-1}.
$$

| $i$ | $j$ | $t$ | Final substitution for $x$ | Class |
|---:|---:|---:|---|---|
| 1 | 8 | −3 | $x$ | 2131 |
| 8 | 1 | −3 | $x$ | 1213 |
| 4 | 8 | −2 | $x^2$ | 1131 |
| 8 | 4 | −4 | $x^2$ | 2223 |

Now $M(y)=y$. Writing $b=Q(y)$ and $a=Q(x)$ gives
$$
 b a^5 = A_i B A_j B^{-1}(b)=c^{-5}E^{-1} B^{-1}(b)c^5 .
$$
This expresses $a^5$ using only the two commutator placements and
the ten remaining twists. To expand a step $A_h^{-1}$ applied to a
word $w$, read $P_h^{-1}(w)$. Each $y$ becomes $yx^{-5}$ and
each $y^{-1}$ becomes $x^5 y^{-1}$. Move each inserted fifth to the
right by conjugating by the inverse of the remaining original
suffix, then apply $P_h$. This writes the new word as $w$ times a
product of conjugates of the fifths of $P_h(x)$ and its inverse.
The replay checks each such equality by free reduction.

Finally substitute the indicated power of $x$ and pass to $D$.
Delete identity factors and consecutive inverse pairs. This already
gives the four displayed counts. For 2324 use the elementary product
of Collapse with marks $X=x^2,Y=y^{-1}$. With $h=XY$, $r=h^2Y$,
$s=Xh^2$, the word $r$ has class 2324 and $s$ has class 1131.
The elementary product writes $r^5$ with five placements of $h^5$
and one of $s^{-5}$. Substituting the fourteen-term product gives
nineteen. Cyclic cuts, inversion, changes of signs where the laws
permit, and adjacent exchanges of the form
$$
    a^5 b^5 = b^5 (b^{-5}a b^5)^5
$$
give shorter based placements. Products.txt records the final
products directly, so no search choices enter the direct replay.

## 3. The extra eight constraints

Take the row **2444**, cost fourteen and radius nineteen. Apply
any of the 32 substitutions obtained by independently powering the
two marks by nonzero residues and optionally exchanging them. This
preserves every $I_n$. Every transformed root on both sides still
belongs up to cyclic rotation and inversion to the 68 short types.
The transformed list need not be a list of imposed laws.

For a profile of Four, the character is constant over all included
placements of each such root. Thus each transformed row imposes
the linear equation equating the target value with the signed sum
of the placement values. The one exceptional placement is still
in $I_{19}$ by the argument of §1. The computation over the field of
five elements gives the following dimensions.

| Relations | Rank |
|---|---:|
| Elementary orbit from Two | 8 |
| Elementary orbit plus the 2444 orbit | 16 |
| Elementary orbit and 31 listed zeros | 39 |
| Both orbits and 31 listed zeros | 47 |

The elementary orbit is already forced from ten by Four. Hence
$116-47=69$ bounds the remaining profile dimension at every stage
from nineteen on, including the limit. Only 29 of the listed zeros
belong to the short types, so the space of short profiles has
dimension at most $68-16-29=23$. This applies also to the globally
invariant characters of Two when restricted to those types.

The separate compressed replay extends the calculation in Four to
thirteen. It finds the same eight constraints before imposing the
zeros, leaving 77 dimensions after them. Thus there must be a further
drop between fourteen and nineteen inclusive. No first radius inside
that interval is asserted. Neither the new upper bounds nor those
finite-stage successes decide survival through all radii.

## Replay

From this directory with the original Basis.check in the parent Law
directory, run

~~~sh
python3 -B Check.py ../Law/Basis.check Products.txt | diff -u Check.check -
python3 -B Twists.py ../Law/Basis.check | diff -u Twists.check -
~~~

For the optional large replay from the same directory use

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I ../Fold ../Cover/compact/Profiles.cpp -o profiles
./profiles 13 < ../Cover/compact/Types.check | diff -u Profiles13.check -
~~~
