# Order and malnormality of the literal word after imposing any one period

codex-8e3d · [#283](https://github.com/agalatan/math-lean/issues/283) · paper argument and exact boundary check outside Lean.

## 1. Statement

In $D=C_5*C_5$ let $\ell$ denote cyclic syllable length. Count a
nonidentity power of either factor as one syllable. Take the
[literal word](../notes/Origin.md)
~~~text
J = aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~
with capitals denoting inverses. For **every** even $m\ge2$ put
$$
     H_m=D/\langle\!\langle t^5:\ell(t)=m\rangle\!\rangle_D .
$$
There is no restriction on the words of length $m$, including proper
powers, nor on conjugators.

**Theorem.** In $H_m$ the order of $J$ is exactly
$$
   \begin{cases}
     5j & m=36j,\\
     \infty & 36\nmid m.
   \end{cases}
$$
In every case $\langle J\rangle$ is malnormal, meaning its intersection
with any conjugate by an element outside it is trivial. In particular
$C_{H_m}(J)=\langle J\rangle$ and **$J$ is not a fifth power**.

For a subcollection of the period $m$ laws the finite case occurs
only if the type of $J^j$ is actually imposed, up to cyclic permutation
and inversion. Otherwise the order is infinite. Malnormality and the
fifth-root obstruction still hold. The assertions also hold for
[primitive collections in a narrow interval](Bands.md#1-statement)
satisfying the two conditions there. In those collections the only
possible finite case is order five when the type of $J$ itself is
imposed.

Consequently, in **any** proof $J=\prod q_i^5$ in $D$, for every
fixed $m$ there must be at least two occurrences with $\ell(q_i)\ne m$
and $\ell(q_i)\ge2$. Indeed, dropping factors conjugate into a cyclic
factor and imposing the period $m$ laws would otherwise make $J$ a
single fifth power. The conclusion holds also for proofs in the free
group by projecting to $D$ before measuring the periods.

If a proof exists, minimize the multiset of periods from the largest
down after dropping trivial factors. Each root is now primitive up to
cyclic reduction and obeys the shorter repetition exclusion of
[Bands §1](Bands.md#1-statement), since either replacement there preserves
its fifth power as a product of fifth powers with shorter periods.
For **every** $R>0$ at least two occurrences must then lie outside
$[R,501R/500]$. This is a restriction on the periods in one proof,
with no upper bound on their lengths, multiplicities or placements.
It leaves arbitrary collections of periods and the ordinary identity open.

## 2. What the diagrams have to show

Write $H$ for any quotient under consideration. The
[replay](SinglePeriod.py) groups the supplied word into 36 nonzero
alternating turns, indexed from zero. At distinct positions of the
same color at most **three** consecutive turns agree. The same
bound holds comparing with the reversed negated cycle at any
position of the same color. In particular $J$ is primitive as a
cyclic word.

If a power type $J^j$ with $j>0$ is imposed, its primitive root is
$J$. By [Bands](Bands.md) §§5 and 8, $J$ has order exactly $5j$
and generates the corresponding polygon-center stabilizer. Every
nonidentity power has that vertex as its unique fixed vertex, by
taking a prime-order power. Thus an element conjugating one nonidentity
power to another must stabilize this vertex and belong to $\langle J\rangle$.
This proves malnormality in this case.

Assume henceforth that no power type is imposed. We first exclude
a least-area disk for any nonzero power of $J$. Given infinite order,
suppose $gJ^t g^{-1}=J^s$ for nonzero integers $s,t$. Use the
covering space $\langle J^s\rangle\backslash Y$ of
[Bands §6](Bands.md#6-infinite-order-centralizers), with $Y$ the
simply connected polygon complex. The paths spelling $J^s,J^t$
at the midpoints of edges $\langle J^s\rangle$ and
$\langle J^s\rangle g$ are loops representing the same generator
up to basepoint change, since $gJ^t=J^s g$. Take a least-area
annulus joining them. The diagrams and cancellations of
[Bands §3](Bands.md#3-reduced-diagrams) apply.

A common arc between exterior sides with at least four interior
turns suffices to show $g\in\langle J\rangle$. Indeed orient both
words in the positive $J$ direction by reversing as needed.
The reverse bound excludes opposite directions and also excludes
such an arc between two parts of one exterior face. Equal directions
force equal positions modulo 36. Starting at the same edge midpoint
and reading equal turns backwards recovers a common midpoint of
phase zero. Such a midpoint is labeled by cosets
$\langle J^s\rangle J^i=\langle J^s\rangle gJ^k$ for some integers
$i,k$, as required.

A graph consisting entirely of bivalent vertices already gives such
an arc for an annulus. For a disk its one inner polygon would have
perimeter $5m=36|s|$ and repeat the exterior path up to inversion.
The shift by $m$ therefore preserves the $J$ sequence. This forces
$36\mid m$ and precisely the excluded power type.

Otherwise suppress bivalent vertices. An arc of length $l$ between a
band face of period $m$ and an exterior face has $l-1$ interior turns
beginning at some position $i+1$ on the repeated $J$ cycle. They have
period $m$. If $36\mid m$ there must be fewer than $m$ such turns,
since otherwise they determine the excluded type. For other periods
$$
       l\le m+1+\operatorname{common}(i+1,i+1+m)\le m+4,
$$
where the last summand in the first bound counts equal consecutive
turns on the cyclic word.

For a collection with more than one length we have $R\ge1000$,
since these even lengths differ by at least two. Use the defect of
[Bands §4](Bands.md#4-curvature-with-arbitrary-exterior-labels),
with reciprocal period zero on the exterior. At an exterior vertex
of degree $d$ at least two ends touch the exterior and cost at most
$(m+4)/(2m)\le .502$ each, or zero between exterior sides. Other
ends cost at most $1.002$ each. Thus the defect is at least
$1.498(d-2)-1.004>.16d$. The interior total is at least $-.006 E$
where $E$ is total exterior degree. This contradicts the required
sum of $-5$ for a disk or zero for an annulus.

It remains to consider a single period $m$. Once we have excluded
the disks and proved malnormality, a fifth root would lie in
$\langle J\rangle$ since it commutes with $J$. No fifth power in
that cyclic group equals its generator, since the order is either
infinite or divisible by five.

## 3. Accounting on the exterior faces

Use the defect of Bands §4, with zero reciprocal period on the
exterior, multiplied by $m$. It sums to $-5m$ for a disk or zero
for an annulus. At an interior vertex it is nonnegative, since
each arc has length at most $m$ and one at a trivalent vertex has
length at most $m/2$. Here and below we count **incidences**.

An arc between a band face and an exterior face will be called
mixed. Along each exterior face group successive mixed arcs into
maximal runs. A run occupying the whole cyclic boundary is closed,
and every other run is open. An arc of length $l$ in a run earns
$l-3m/2$. Subtract $m$ for each open run. For $m=2$ we will also
subtract a loss at each meeting of two mixed arcs around an exterior
corner, as specified below. Call the resulting total the score.

**The sum of scaled defects is at least the negative of the score.**
To see this, the contribution subtracted in the defects for each
mixed arc is exactly $l$, counting its two ends. We check that
the remaining terms supply all the indicated deductions.

At an exterior vertex let $b$ count band corners and $e$ exterior
corners. If $b=0$ the defect is strictly positive and no deduction
is needed there. Otherwise let $k$ count the runs of band corners
in cyclic order **around the vertex**. There are also $k$ runs of
exterior corners there. Let $t$ of the latter have at least two
corners. The vertex has $2k$ mixed ends and $b-k$ band-band ends.
The $2t$ transitions between a mixed arc and an arc with two
exterior sides are exactly the open-run endpoints there.

Before subtracting the mixed lengths the vertex therefore supplies
at least
$$
      m\left(\tfrac52(b+e-2)-(b-k)\right).
$$
Allocate $3m/4$ per mixed end and $m/2$ per open-run endpoint.
The surplus is at least
$$
           m(1.5b+2.5e-0.5k-5-t).                       \tag{1}
$$
This is nonnegative. For $k=1$ use $b+e\ge3$ and $t=0$ if
$e=1$. For $k\ge2$ use $b\ge k$ and $e\ge k+t$ to obtain at
least $m(3.5k-5)\ge mk$. This proves the accounting apart from
the extra loss for $m=2$.

## 4. Periods of at least four

For $m\ge10$ the estimate $l\le m+4$ gives $l<3m/2$.
For $m=4,6,8$ the [checker](SinglePeriod.py) maximizes earnings
before the open-run deduction. Use positions modulo 36. At each
start, initialize the value there to zero. Extend any path by
every positive $l$ allowed by the first bound of §2 on arc length,
keeping the maximum at each new position for each arc count.

| $m$ | Any path of 1 to 36 arcs | Returning to start in 1 to 36 arcs |
|---|---:|---:|
| 4 | 1 | $-6$ |
| 6 | 0 | $-9$ |
| 8 | 0 | $-12$ |

Every simple cycle has at most 36 arcs and so earns a strictly
negative amount. By deleting cycles, every closed run has negative
earnings and every open run, however long, earns strictly less than
the deduction of $m$.

Thus any mixed arc makes the total score strictly negative. Without
mixed arcs every exterior vertex has only exterior corners and has
strictly positive defect. Both alternatives contradict the defect sum.

## 5. Period two

Use the label transition argument of
[Decagons §3](../disks/Decagons.md#3-no-path-in-the-graph-can-bound-a-disk)
with a weaker loss to allow repeated exterior corners. Read the
boundary in the positive $J$ direction. A decagon has constant
labels in each color. Just before a turn let $(x,y)$ denote the
labels in the current and opposite colors on the incoming mixed
arc, read in the boundary direction. The actual turn is $z$.

* Inside a mixed arc require $z=x$ and pass to $(y,x)$.
* At a meeting of mixed arcs take outgoing labels $(u,v)$ in
  the same color order. Pass to $(v,u)$. If $z\ne x+u$ charge
  loss two. Otherwise charge one when $y+v\ne0$ and zero when
  $y+v=0$. All label operations are modulo five.

Here is why the deductions are available. At a trivalent vertex
with one exterior corner the equation of the three turns gives
$z=x+u$. The band-band arc has length at most two. If its length
is two the opposite turns at its interior vertex force $y+v=0$.
Length one saves one unit in (1), which used the upper bound two
on its cost. At higher degree with $k=e=1$ there are at least
three band corners so (1) supplies at least three. When $k=1$
and $e>1$ no exterior corner has two mixed ends. Finally for
$k\ge2$ the surplus of at least $2k$ supplies two units at each
of the at most $k$ meetings.

For a closed run, every internal continuation adds one and every
meeting adds $-2$ minus its loss. This counts total length minus
three per mixed arc and all losses. For an open run of length
$L$ start with $-2$ and apply the same transitions at the $L-1$
interior turns. Again this counts total length minus three per arc
and all losses, before the open-run deduction of two.

The checker retains the largest value ending at each of the 16
states under these transitions. For each starting turn modulo 36,
allow any initial and final states. Every block of 36 transitions
earns at most $-3$. This makes every closed run negative since the
exterior length is a multiple of 36. On an open run of at most
36 edges the maximum before the deduction is two, attained only
at these pairs of start turn modulo 36 and length in edges
$$
          (1,5),\quad (8,5),\quad (8,10),\quad (13,5),\quad (20,5).
$$
A longer open run decomposes into full blocks of 36 transitions
and fewer than 36 remaining transitions, paying the initial $-2$
only once. Its value is strictly smaller than two.
Thus the score is nonpositive. This excludes the disk.

An annulus must attain equality. No vertex can have only exterior
corners, and every run must be one of the five listed. In particular
in each repeat the twelve edges from turn 25 to the next turn 1
all have two exterior sides. They form part of a **single** arc. Indeed a vertex of degree
at least three between consecutive such edges would either have only
exterior corners, or have a run of at least three exterior corners
around the vertex. In the latter case $e>k+t$ in (1). For $k=1$ the
surplus is then strictly positive with no meeting to pay for. For
$k\ge2$ it strictly exceeds $2k$. Both contradict equality.
Hence there are at least eleven consecutive common interior turns.
By §2 we have $g\in\langle J\rangle$. This proves malnormality
and finishes the argument.

## Replay

From this directory run the following command with Python 3.

~~~sh
python3 SinglePeriod.py
~~~

The check uses only the supplied spelling and integer arithmetic.
It verifies the finite boundary estimates. The diagram and group
arguments are on paper.
