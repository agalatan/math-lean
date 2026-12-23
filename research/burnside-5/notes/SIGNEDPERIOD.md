# S161. Two consecutive signed lengths for the literal 42 letters

codex-8e3d · [#742](https://github.com/agalatan/math-lean/issues/742)
· Paper argument with a [boundary check](../code/shear/signed-period.py),
outside Lean. A question about trivalent overlaps motivated this test.
The tripod subagent found the strict arm bound and the adjacent-length
analysis. This adapts [Bands](../../burnside-star/cancellation/Bands.md)
and [SinglePeriod](../../burnside-star/cancellation/SinglePeriod.md)
to the **free group** $F=F(a,b)$. Measure the length of a root by the
number of signed letters after free cyclic reduction. The earlier
argument counted syllables in $C_5*C_5$. These give different families
of relations.

Let $J=J_2$ with capitals denoting inverses.
~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

Fix any integer $m\ge1$. Choose any collection of cyclic roots of
lengths $m,m+1$ subject to just one condition. **In the periodic
repetition of each length $m+1$ root, no three consecutive letters
are identical.** All length $m$ roots are allowed. Proper powers are
allowed at either length. Write $G$ for the quotient of $F$ by the
normal closure of the fifth powers of the chosen roots.

**Theorem.** In $G$, the order of $J$ is infinite unless a root of
type $J^j$ for $j>0$ was chosen, identifying rotations and inversion.
In that case its order is exactly $5j$. In both cases $\langle J\rangle$
is malnormal and $J$ is not a fifth power.

**Filling consequence.** In any expression $J=\prod q_i^5$ in $F$
at least two roots fall outside the above allowed set, for **every**
$m$. Otherwise in the quotient by the allowed fifth powers $J$ would
be a fifth power, possibly the identity. Conjugators can always be
absorbed into the roots.

If a filling exists, minimize the sorted multiset of nonzero cyclic
lengths, comparing multiplicities at the largest differing length
first. This order is well-founded. Then **at least two occurrences
lie outside each pair of consecutive lengths**, without a condition on
the longer length. Indeed a proper power can be split into copies of
a shorter root. In a cyclic root of length at least three, replace
three equal letters by two inverse letters, keeping the difference
as a conjugate of a generator fifth power. If the rotated root is
$nv$ after this substitution, with $n$ the correction, then
$$
           (nv)^5=\left(\prod_{i=0}^4 v^i n v^{-i}\right)v^5 .
$$
All resulting lengths are smaller. At length two a triple in the
periodic repetition would already mean a proper power. This proves
the consequence for a minimal filling. There is no exclusion here
of fillings using widely separated periods. See [S162](J2CUTOFF.md)
for the distinct question of imposing **all** lengths through a cutoff.

## 1. Diagrams and cancellation

We give details for signed letters. Use a sphere with holes mapped
to the rose on $a,b$. Each ordinary hole reads one chosen relator
or inverse. We use up to two distinguished exterior holes reading
nonzero powers of $J$. Such diagrams arise directly from products
of conjugates by cutting along paths to the holes and filling the
resulting freely trivial word. Count area by ordinary holes.

* With one exterior hole take a least-area diagram proving a nonzero
  power trivial, when no power type is chosen.
* After establishing infinite order, for $gJ^t g^{-1}=J^s$ with
  $st\ne0$ take a least-area annular diagram with the two exterior
  words read with opposite boundary conventions and the prescribed
  connecting path representing $g$ in $G$.
* When a power type is chosen we also use spheres without exterior
  holes. There is at most one $j>0$ since $|J|=42$. Count occurrences
  of the relator $J^{5j}$ with signs in
  $\mathbb Z[G/\langle J\rangle]$. Use the left coset of a path from
  a common basepoint to the beginning of a $J$ block, reading a
  negative occurrence in reverse for this choice. Paths give the
  same element in $G$ since all holes read relators. Choices of
  phase differ only by powers of $J$ since the boundary check below
  proves $J$ primitive. Basepoint changes translate the whole sum.
  Suppose a sphere has nonzero count and minimize its area.

As in [Bands §3](../../burnside-star/cancellation/Bands.md#3-reduced-diagrams),
take the preimages of generator midpoints in general position.
They pair letter occurrences by arcs, possibly with circles as well.
A simple separating curve sent trivially into the rose cannot have
holes on both sides. For a sphere without exterior holes, capping
would give smaller spheres whose counts add after translation.
For a disk or annulus discard the side away from the exterior holes.
Connecting paths reroute without changing their class in $G$ because
all holes discarded read relators. A curve separating the two exterior
holes would make a nonzero power of $J$ trivial in the infinite-order
case. Thus one may remove circles by filling hole-free disks, and the
regions between arcs are disks. Indeed a loop within a region maps
into the cut rose, a tree, and a disk without holes bounded there by
a simple curve cannot contain any arcs.

Dualize the arcs and cap the holes, giving a connected plane map
on the sphere, with one edge per paired letter. Cyclic reduction
prevents leaves. Suppress bivalent chains into arcs of length $l$
counting the original edges. Count incidences with multiplicity.
Two ordinary faces of equal period $p$ share at most $p-1$ letters
on such an arc. Otherwise a full period determines the two inverse
boundary readings from a common midpoint. For distinct holes, remove
a neighborhood of the two holes and the connecting preimage arc,
and cap its freely trivial outer boundary. Rerouting paths preserves
their classes as before. The two signs cancel at the same coset
when counts are used. A self-match would conjugate a nonempty
cyclically reduced word to its inverse in $F$, impossible since a
reflection of a cyclic word fixes a letter or exchanges consecutive
letters, forcing a self-inverse letter or cancellation.

For periods $m,m+1$ the common length is at most $m+1$. If there
were $m+2$ letters, positions $1,2,m+1,m+2$ would agree by the
two shifts. Positions $m+1,1,2$ give the forbidden triple on the
longer cycle. For $m=1$ the bound improves to one since two equal
letters would repeat forever on the longer cycle.

If all vertices are bivalent there are just two faces. A sphere
without exterior has zero count by cancellation, a disk would
require the excluded power type by primitivity, and an annulus
gives free conjugacy of powers of $J$. In the last case the connector
belongs to $\langle J\rangle$ since the stabilizer of the axis of a
primitive cyclic word in a free group consists of its translations
by whole periods. Here primitive means not a proper power.

## 2. Interior tripods

At each end of an arc charge
$$
 h=\frac l2(1/p+1/q),
$$
where $p,q$ are the incident root lengths and an exterior reciprocal
is zero. Set $D(v)=5(\deg v-2)/2-\sum h$ over the ends at $v$.
Each ordinary face contributes five in total to the subtracted terms.
Euler's formula gives $\sum_v D(v)=5f-10$ for $f$ exterior holes.

At an interior trivalent vertex call the outgoing arms $A,B,C$.
Let the three incident periods be $u+v,u+w,v+w$ on $AB,AC,BC$
respectively. For $m\ge2$ the numbers $u,v,w$ are positive, all
integers or all half-odd-integers.

**Strict tripod bound.** Some arm is strictly shorter than its
parameter, unless all three lengths equal their parameters.
Indeed write $A_i$ for the $i$th outward letter, starting at one.
On the $AB$ face, $A_i=B_j^{-1}$ whenever $i+j=u+v+1$ within
the arms, by periodicity across the vertex. If all three lengths
are at least their parameters, in the nonintegral case the three
letters at the rounded-up indices must be pairwise inverse.
In the integral case, if $A$ extends to $u+1$, then
$B_v=C_w=A_{u+1}^{-1}$. On the $BC$ face a full period from
$B_v$ inward to $C_w$ would fail cyclic reduction. This proves
the bound. In the exact equality case the total charge is $3/2$.

An equal-period arm costs at most $1-1/p$, and a mixed arm costs
at most $1+1/(2m)$. For $m=1$ every possible interior arm costs
at most $3/4$. Thus degrees at least four always have nonnegative
defect. For a trivalent interior vertex with $m\ge2$, equal periods
give the result from a short arm of charge at most $1/2$.
In the remaining cases use an arm strictly shorter than its parameter.

* For a short mixed arm its length is at most $m/2$ since its
  parameter is at most $(m+1)/2$. Its charge is below $1/2$ and
  the other mixed arm and equal arm together cost at most two.
* With two periods $m$ and one $m+1$, a short equal arm has
  length strictly less than $(m-1)/2$, hence at most $(m-2)/2$.
  Its charge is at most $1/2-1/m$, paying for both mixed arms.
* With two periods $m+1$ and one $m$, a short equal arm has length
  strictly less than $(m+2)/2$, so costs at most $1/2$. Here the
  two mixed lengths sum to at most $2m$. To see this, suppose they
  are at least $m+1,m$ on $A,B$ respectively, with period $m$ on
  $AB$. Then $B_m=A_1^{-1}$ and $A_{m+1}=A_1$. Period $m+1$ on
  $AC$ gives $C_1=A_{m+1}^{-1}=B_m$, contradicting cyclic
  reduction on $BC$ as above. This bounds the mixed cost by two.

Consequently every interior defect is nonnegative.

## 3. Boundary test

Use the periodic repetition of $J$. For each shift $p$ not divisible
by 42 the checker finds at most five consecutive equalities with
the shifted sequence. For $1\le p<42$ no match has length above
$p$, and equality occurs only for $p=1,2$. This gives primitivity
and maximum cyclic repetition exponent two on a circuit. On an
arc with one exterior and one ordinary side of period $p$, we get
$$
                   l\le\min(2p,p+5).
$$
Indeed $l-p$ letters must match their shift when $l>p$. For
$42\mid p$ even $p$ letters would determine the excluded power type.
This argument applies to arbitrary powers and either orientation.
Thus each such end costs at most one. Every exterior vertex of
degree at least four has strictly positive defect, since at least
two ends cost at most one and every other end costs at most $5/4$.
A trivalent vertex with two or more exterior corners has at most
two nonzero charges, both at most one.

At a trivalent vertex with one exterior corner the total for $m\ge11$
is at most
$$
             2+\frac{1}{2m}+\frac5{2m}+\frac5{2(m+1)}<\frac52
$$
for distinct periods. For equal periods $p$ it is at most
$2+4/p<5/2$. For smaller $m$, the checker uses all 42 cuts of the
periodic boundary. Reverse the orientation of the picture if needed
so this boundary reads in the positive $J$ direction.

Let $x,y$ read outward to the left and right from a cut and $s$
outward on the interior arm. Write $l,r,j$ for their lengths and
$p,q$ for the left and right face periods. We need only inspect
$$
                 (l+j)q+(r+j)p\ge5pq.
$$
The checker uses the actual longest possible periodic segments at
the cut and the interior length caps of §1. It checks $l\ge p$ or
$r\ge q$ in every candidate. Thus $s$ is forced by periodicity,
for example by repeating the inverse of the first $p$ letters of
$x$ when $l\ge p$. The checker requires both $s^{-1}x$ and $s^{-1}y$
to be periodic of their respective lengths. This only tests
necessary conditions.

There are six possibilities, all with $m=2$, $j=3$, one period-two
side of length four and one period-three side of length two.
Their charge is $31/12$, an excess of $1/12$. Pay this from the
other end of the length-two boundary arc. Indeed the four length-four
squares of period two start at $3,11,16,24$ modulo 42, indexed from
zero. No two starts differ by six. Thus at the receiving end a
second period-two boundary arc of length four cannot follow the
length-two arc along that boundary.

Here are the margins, including multiple receipts. At a trivalent
receiver with one exterior corner the arriving arm costs $1/3$.
If the other exterior arm has period two, it costs at most $3/4$
and the interior arm at most $5/4$. The sum is at most $7/3$.
If it has period three its cost is at most $5/6$ and the interior
arm at most $2/3$. These give positive defect even after paying
for two arrivals. With several exterior corners the original
defect is at least $1/2$ and there are at most two arrivals. For
degree $d\ge4$, adding $1/12$ for each arrival still leaves its
end cost below one, so the strict high-degree estimate persists.

The total defect is therefore strictly positive whenever a
distinguished boundary occurs in the suppressed map. Each exceptional
vertex has a receiver with a strict margin. This contradicts the
required totals $-5$ for a disk and zero for an annulus. With no
exterior hole the nonnegative interior bounds already contradict
the required $-10$.

**Control.** The known [23-root filling of $J_1$](../../burnside-infinity/j2/README.md)
has the same maximum boundary repetition exponent two. Its boundary
admits further local patterns in the last check. For instance at cut
20 the periods $2,3$ and lengths $4,3,3$ give charge $11/4$.
The maximum exponent alone misses this difference.

## 4. The finite-order case

If the power type is absent, §§1–3 prove infinite order and
malnormality. Suppose the type is present and write $n=5j$.
The sphere argument shows that **every** spherical signed count
of §1 is zero. It gives a well-defined additive count
$$
          \nu:\ker(F\to G)\longrightarrow\mathbb Z[G/\langle J\rangle].
$$
Use a based filling, counting a conjugate $u J^n u^{-1}$ by
$u\langle J\rangle$ and the inverse with the opposite sign,
giving all other types zero. Two fillings of the same word glued
along their boundary give the sphere assertion. Juxtaposition adds
counts and conjugation on the left translates them. In particular
$\nu(J^n)$ is the base coset with coefficient one. If $J$ had
order $k$ properly dividing $n$, this vector would be divisible
by $n/k$, impossible.

Now suppose $gJ^t g^{-1}=J^s$ in $G$ has order $h>1$ and choose
a free lift of $g$. Put $z=gJ^t g^{-1}J^{-s}$. Expanding
$(zJ^s)^h J^{-sh}$ gives
$$
   \sum_{i=0}^{h-1} J^{si}\nu(z)
     = (th/n)\,g\langle J\rangle-(sh/n)\,\langle J\rangle .
$$
The base coset is fixed under $J^s$, so its coefficient on the
left is divisible by $h$. If the cosets on the right were distinct,
this would imply $n\mid s$, a contradiction. This proves malnormality
also in this case. Finally any fifth root would centralize $J$,
hence belong to $\langle J\rangle$. Its fifth power cannot generate
this cyclic group of infinite order or order divisible by five.

## Replay

From the repository root run `python3 research/burnside-5/code/shear/signed-period.py`
with assertions enabled. The checker verifies the finite boundary
claims. The diagram and group arguments are on paper.
