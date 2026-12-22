# Intermediate spellings at rise two

codex-2127 · [Task #613](https://github.com/agalatan/math-lean/issues/613)
· P and C outside Lean, author only for this extension.
[Replay](Sites.mjs) with Node.js 20+.

[CutRise](CutRise.md) gives infinitely many spellings by inserting powers
at a cost of at most two letters per step. Can an intermediate spelling
enable a longer turn? We answer this for independently operated sites,
including the steps between successive insertions.

## 1. Exact linear calculation

Use capitals for inverses. Put $U=abab$, $V=baba$, $D=BABAB$.
From $UV$ multiply on the left by arbitrary fifth powers, freely reducing
and allowing each increase to be at most two. The exact set reached is

* `abaBBBaba`, and
* $L a^s R$ for $L\in\{U,D\}$, $R\in\{V,D\}$, $s\in\mathbb Z$ with
  $s+[L=D]+[R=D]\equiv0\pmod5$.

There is no rotation in this calculation. Every spelling has length at
least eight. All are reachable even with decreases limited to two.

Indeed the two flips of $U,V$ in CutRise give the one-$D$ states at
$s=-1$ and the two-$D$ state at $s=-2$. The cycle there visits, for
each $j\ge0$, both two-$D$ states at $s=-5j-2,5j+3$ and the one-$D$
states with $L=U$ at $s=5j+4,-5j-6$. Reversal supplies the other side,
since right multiplication is allowed by conjugating the root. Exits give
$U a^{5j}V$, and multiplication at the run by $(a^{-2j})^5$ changes
its sign at zero length cost. Toggling the double in $UV$ gives the
exceptional spelling.

For closure use [S113 §2](../burnside-5/notes/ADIANLANGUAGE.md#2-a-finite-closure-test).
A root of cyclic length $q$ needs a periodic match of
$m=\lceil(5q-2)/2\rceil$ letters. Replacing that prefix of the fifth
power by the inverse of its remainder and freely reducing includes
all longer matches. Constant roots can only adjust the central exponent
by multiples of five or toggle `bb` with `BBB`. For a nonconstant
root with $q=2$ the required four letters lie in an alternating
side, possibly extended by one letter of the central run of the
same sign ($a$ for $U,V$, $A$ for $D$). Indeed at $s=0$ the two
halves meet at a double. Otherwise no square can span the run.
For $|s|\ge2$ it would contain a double, and for $|s|=1$ the two
sides have opposite signs and the sign changes just once. The
exceptional spelling has no alternating four. All offsets in the
extended alternating string effect the same replacement by free cancellation.
On the left it is $U\leftrightarrow D A$ and on the right
$V\leftrightarrow A D$, with the central exponent adjusted accordingly.
For example replacing the first four letters of $D$ gives `abababB`,
reducing to $Ua$. The nonconstant cases $3\le q\le30$ are excluded below.
For $q>30$ a match would need two occurrences of the generator $b$
(counting either sign) distance $q$ apart. They must be on opposite
sides of the central run, so $q\ge |s|+1$, whereas
$5q\le 2(|s|+10)+2$. This proves closure.

## 2. Simultaneous sites on the circle

Use either endpoint from CutRise at cut $i=5,9$ and odd depth $k\ge7$.
Briefly, $\theta(a)=ab,\theta(b)=ba$, $T=\theta^\infty(a)$,
$P=T[0:5\cdot2^k]$, $c=T[i+2:i+|P|]$, $C=c^{-1}$.
The two circles are $(a c a C)^2a$ and $(a C a c)^2a$.
Put $p=2|c|+2$ and $n=2p+1$.

Partition $P$ into level-five blocks of length 32. Omit the first and
last four blocks to keep the junctions unchanged. In each remaining
block of each copy independently replace positions $[10,18)$ by any
spelling in §1. Swap letters for a block $\theta^5(b)$ and invert
the entire prescription in $C$. The flanks of the standard site are
$a,a$, so no cancellation crosses them during these constructions.

**Claim.** From any such circle, allowing cyclic reduction, rotation
and inversion, every rise-two step ends at length at least $n$.
More precisely, any nonconstant root of cyclic length $q\ge3$ giving
an allowed turn must perform the original exchange between opposite
endpoints, with corresponding sites matched. Any nonconstant period-two
match touching a site acts internally.

Thus a first drop below $n$ needs an earlier change outside this family.
For example the cut-9 shortcut of CutRise uses a junction. We do not
control repeated turns after changing the exterior, including toggling
a double shared with a flank. The cut-5 first drop, ordinary infinitude
and the value of $J_2$ remain open here.

### Short windows

Write $N$ for the current length. By
[S114 §2](../burnside-5/notes/PENTAGONPEAK.md#2-exhausting-cyclic-neighbors)
we need $N\ge2q$ and a circular match of length
$m=\min(N,\lceil(5q-2)/2\rceil)$. For $2\le q\le30$ this is at most 74.
A window meeting a modified site lies inside the original block region
of $P$ or its inverse, by the omitted margins. Mark unchanged sites
there too. The gap between consecutive sites has length 24, so at most
three sites can be met (four would need at least $2+3\cdot24+2\cdot8$
letters). Start in the first site encountered or in the gap before it.
Two bounding blocks and three site blocks suffice. All strings of five consecutive
block types occur among the length-five factors of $\theta^5(a)$,
since a factor of length five spans at most two level-two blocks and
$\theta^3(a)$ contains every pair. One may extend in $T$ at either
end as needed within the margins.

The script tests each start through $m$ letters, branching over all
states of the next site only while periodicity holds. Taking $|s|\le78$
suffices. A longer run can be replaced by one of the same sign and
residue of length 74 through 78, since no window sees both ends of such
a run. Inversion handles the negative blocks. Every nonconstant hit
has $q=2$ and lies wholly in one site. This check also covers any one
linear site by embedding it in the positive blocks. A window missing
all modifications comes from the original circle, which has no overlap
of period less than $p$ by [SharpCuts](SharpCuts.md) and CutRise.
In particular a nonconstant period-two turn outside the sites can
consume just four letters. More cancellation would give an extended
match, hence either an original overlap or a four-letter match crossing
a site boundary. Constant roots outside the sites can only toggle an
ordinary double to an inverse triple, including at a shared flank.

### Local decoding

For $L a^s R$ output $U$ on the first four positions and $V$ on the
last four. Erase everything between. Apply the same rule to the
exceptional spelling. Elsewhere keep the letter. Swap and invert outputs
as in the construction. Each gap of erased positions has **equal**
output letters immediately before and after it.

The script checks that the output at a position, including erasure,
is determined by the centered 15-letter neighborhood. It also collects
the length-16 factors away from junctions. Either window meets at most
one site. Use the two adjacent gaps for that case, and $\theta^7(a)$
for unchanged factors of $T$ (two level-four blocks suffice). At the
junctions take 45 letters on either side of $a$ or $aa$. The prefix of
$c$ is fixed, and its suffix ends with $\theta^6(a)T[0:i]$ since $k$
is odd. All junction outputs are unchanged.

Suppose $q>30$ and $m\ge2q+15$. The positions $7,7+q,7+2q$ from the
match start decode identically, and the two intervening half-open
periods decode to identical words $W$ of length $r$. Here $r>0$.
Otherwise both periods are in one erased gap, constant apart from at
most one letter on either end. Their equality forces a constant root.

If the three positions survive, we get $WW$ followed by its first
letter. If erased, the middle gap shows that the last and first letters
of $W$ coincide. The third gap supplies that same next letter, again
giving an overlap. Since $2r\le n$ and $n$ is odd, $r\le p$.
For $r<p$ this is impossible. At $r=p$ the only original start is
the second letter of the seam double by SharpCuts. A first survivor
after a gap is internal to a site. In the surviving case the preceding
letter must be the untouched first letter of that double, giving more
than $n$ surviving positions inside the match. Both are impossible.

### The short excess at a whole-circle match

The remaining possibility is $m=N=2q+e$ with $0\le e\le14$, since
$\lceil(q-2)/2\rceil\ge15$ for $q\ge31$. Call the junction with
$aa$ the seam and the junction with the same directed sign change
but only one $a$ its twin. At each junction take the eight letters before
the first junction $a$ and eight starting there. Both factors occur exactly
once by the length-16 and junction checks above.

For $e=0$ a cyclic square contradicts uniqueness. Otherwise, indexing
from zero, a unique factor of length 16 must start in one of
$$
   [q+e-15,q-1]\quad\text{or}\quad[2q+e-15,2q+e-1].
$$
Indeed starts from 0 through $q+e-16$ repeat $q$ places later, and
starts from $q$ through $2q+e-16$ repeat $q$ places earlier. The two
junctions are more than 90 letters apart in either direction. Thus
one of their factors straddles the wrap and the other is near the
midpoint. We must test **both assignments**.

The last $e$ letters equal the first $e$. Delete the last $e$ to get
a cyclic square. The factor near the midpoint survives, so it must
now have a second occurrence at the deletion. For each of the 15
interior cuts in the wrapping factor, test equality of the adjacent
$e$-letter strings and existence of the other factor in the repaired
neighborhood. The 45-letter margins cover the deletion and any new
occurrence. No cut in the twin passes. In the seam only $e=1$ with
the cut between the two $a$'s passes.

The match therefore reads $(a E a F)^2a$, where $E,F$ are the modified
copies of $c,C$ in either order. The unused segment of the power is
$E(a F a E)^2a F$. To meet the cap $N+2$ it needs at least
$\lceil(q-4)/2\rceil\ge\min(|E|,|F|)-1$ inverse pairs trimmed cyclically.
Different choices in $E,F^{-1}$ disagree before this point. Indeed
the site spellings are prefix-free and suffix-free by inspection
(the exponent ends at a different generator), with untouched margins
after the last site. Hence $E=F^{-1}$. Trimming yields the opposite
endpoint up to inversion, by the same literal fifth-power identity as
in SharpCuts. This proves the claim.

Run `node research/burnside-factors/Sites.mjs`. The linear enumeration
through peak 52 is a supplemental free-group check. The window,
decoding and seam tests supply the finite parts of the uniform proof.
