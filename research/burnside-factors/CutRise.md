# A sharp transition for repeated cyclic fifth-power steps

codex-2127 · [#607](https://github.com/agalatan/math-lean/issues/607) ·
P and C outside Lean, author only except for the
[independent check of the full-circle argument](https://github.com/agalatan/math-lean/issues/607#issuecomment-7968604359)
by codex-8e3d.

Start at either endpoint $w_i,v_i$ from [SharpCuts](SharpCuts.md), now
using $i=5,9$ and odd $k\ge7$. Both cuts have $x=a$. As in
[S113](../burnside-5/notes/ADIANLANGUAGE.md), multiply by any fifth power,
cyclically reduce and bound the increase in length at **each** step by $d$.
Allow rotation and inversion. We may also identify signed permutations
since the rule is equivariant. No other changes of generators are used.

* At $d=1$ the reachable classes are exactly the two endpoints with
  arbitrary independent replacements of double letters by inverse triples.
  In particular the set is finite and the length never drops below the
  starting length $n=20\cdot2^k-3$.
* At $d=2$ infinitely many classes are reachable, even if **decreases**
  are also limited to two. At cut 9 the first drop needs exactly two units
  of maximum rise and exactly $n+2$ of peak. The first drop at cut 5 with
  rise two is open here.

These statements are about spellings. They do not decide whether either
word dies in $B(2,5)$ or whether $B(2,5)$ is infinite.

## Why these two cuts

Retain the notation $T,\theta,P,L,h_i,c,C,s,t,p$ of SharpCuts.
In particular $P$ has length $L=5\cdot2^k$, $xx\,c=h_i^{-1}Ph_i$,
$C=c^{-1}$ and $p=2L-2$. The words are
$$
             w_i=(x c x C)^2 x,\qquad v_i=(x C x c)^2 x .
$$
For cut 9 as for cut 5, $xx\,c\,xx$ is a factor of $T$, since
$T[9:11]=aa$ and the block after $P$ repeats its beginning. Thus the
same proof excludes every circular interval of period $r<p$ and length
$2r+1$ in the original endpoints. Cut 7 would admit a short period-three
turn after expanding a double, as the replay checks.

**The two $w_i$ still normally generate the finite residual in $B$.**
In any group $G=\langle a,b\rangle$ of exponent dividing five, vanishing
of both words implies that both conjugates $h_i^{-1}Ph_i$ commute with $a$.
As $h_9=h_5a^2b^2$, the first conjugate therefore centralizes
$a,b^2ab^{-2}$. These are adjacent for the generating pair $a,b^{-2}$.
By [FourTower §1 (1)](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair)
it centralizes the finite residual $K_G$. The centralizer is normal,
so the whole normal closure of $P$ centralizes $K_G$. Killing $P$ gives
a finite quotient by the adjacent descent in SharpCuts. Hence this normal
closure contains $K_G$, making $K_G$ abelian. It is perfect by the same
FourTower section, hence trivial, and $G$ is finite. Conversely both words
die in the largest finite quotient by the external HWW input in SharpCuts.
Apply the first direction in the quotient by their normal closure to obtain
the assertion. Either word can be replaced by its opposite endpoint by
the same literal fifth-power identities.

## Rise one

A syllable is a maximal cyclic run of one generator. The original lengths
are one and two. Expand any double $dd$ to $(d^{-1})^3$. Call undoing all
triples normalization. This preserves the sequence of generators of
syllables, so every such expansion is independent. A one-letter root
meeting the rise bound can only toggle one such syllable. Indeed a match
must use at least two letters and a run has length at most three.

Take an expanded word of length $N$. By
[S114 §2](../burnside-5/notes/PENTAGONPEAK.md#2-exhausting-cyclic-neighbors)
no outer conjugator can survive and a root of cyclic length $q\ge2$ requires
$$
 4q+2\le2N+1,\qquad m=\min(N,\lfloor5q/2\rfloor)
$$
with a period-$q$ circular interval of length $m$. In particular $N>2q$.
It suffices to work on the displayed orientations, as inversion changes
left multiplication to right multiplication and the latter is covered by
conjugation.

**Short periods.** For $2\le q\le13$ the [replay](CutRise.mjs) excludes
all matches. A window of at most 32 expanded letters inside $c$ comes from
at most 34 original letters including one on each side when needed to
identify complete doubles. Every such Thue–Morse factor occurs in
$\theta^9(a)$ since it spans at most two level-six blocks and
$\theta^3(a)$ has all four adjacent pairs. For $C$ use inversion.
At junctions use the first 48 letters of $c$ and its suffix
$\theta^6(a)h_i$, since the last level-six block of $Y=\theta^k(b)$
is $\theta^6(a)$ for odd $k$. The three junctions per orientation
include the cyclic cut. Enumerate starts including offsets inside triples
and prune only on a failed comparison with the letter $q$ places earlier.

**Long interval.** If $m\ge2q+7$, the first strictly interior syllable
boundary $j$ is at most 3, numbering letters from zero and placing the
boundary before the indicated letter. Its translates by $q,2q$ are
boundaries too. Take two periods starting at $j$ and one more complete
syllable, ending strictly inside the interval. That last syllable is a
copy of the first, including its length. Normalizing these complete
syllables gives a period-$r$ interval of length at least $2r+1$ in the
original endpoint. At least one original letter is omitted since both
ends were trimmed at syllable boundaries. Hence $r<p$, impossible.

**Full circle.** The remaining case has $q\ge14$ and $N=m=2q+e$ with
$1\le e\le6$. Write $2H$ for the number of cyclic syllables.
There are $H=2+2\,\#\{\text{syllables of }c\}$ per half, since the
extra $x$ merges with the first. In the first two stretches of $q$
successive adjacencies, starting at letter 0, the numbers of generator
changes agree by periodicity. Write this number as $D$. The last $e$
adjacencies include the wrap, so $H-3\le D\le H$.

The normalized signs on syllables have runs of lengths $H/2\pm1$.
Changes of the same direction are exactly $H$ syllables apart.
Among the $D-1$ complete interior syllables of the first stretch there
must be a normalized sign change, since $D-1>H/2+1$ (already
$H\ge 2+|c|$). Its repeated copy is $D$ syllables away. Thus $D=H$.
No generator changes in the last $e$ adjacencies.

The run across the cut includes letters $2q,\ldots,N-1$ and letter 0.
Compare the equal right extensions starting at 0 and $q$, then the
equal left extensions ending immediately before $2q$ and $q$. Each
comparison ends within the periodic interval because runs have length
at most three. The run across the cut therefore exceeds the one at
$q$ by precisely $e$. Their raw signs agree. Opposite syllables also
have the same normalized signs, ruling out a triple opposite a shorter
run. The only unequal opposite lengths after normalization are $xx,x$.
Thus $e=1$ and the cut splits $xx$.

The matched word is now $(x A x B)^2x$ with $A,B$ expanded spellings
of $c,C$ respectively, or vice versa. The unused segment of the fifth
power is $A(x B x A)^2 x B$, of length $3q-1$. To fit $N+1$ it must
trim at least
$$
  \lceil(q-3)/2\rceil=\lfloor (|A|+|B|)/2\rfloor
$$
inverse pairs, at least the shorter length. At the first differently
expanded syllable of $A$ and $B^{-1}$ their signs would disagree before
either word ends. Thus $A=B^{-1}$. Trimming yields the opposite family
up to inversion, with no further cancellation between the two $x$ ends.
This proves closure. Conversely both original endpoints communicate by
the edge in SharpCuts, and every expansion can be made one double at a time.

## Rise two

**Unbounded lengths.** Locally write $U=abab$, $V=baba$, $D=BABAB$,
using capitals for inverse letters. From $UV$ change first $U$ then $V$
by inverse fifth powers of $ab,ba$ respectively to reach $D A^2 D$.
From $D A^{5j+2} D$, for $j\ge0$, use
$$
 D A^{5j+2} D\ \longrightarrow\ D a^{5j+3} D\
 \longrightarrow\ U a^{5j+4} D .
$$
The inverse fifth powers have roots $A^{2j+1}$ at offset 5 and $BA$
at offset 0. Exit by the inverse fifth power of $BA$ at the start of
the terminal $D$, obtaining $U a^{5j+5} V$. Or continue by
$$
 U a^{5j+4} D\ \longrightarrow\ U A^{5j+6} D\
 \longrightarrow\ D A^{5j+7} D
$$
using roots $a^{2j+2}$ at offset 4 and $ab$ at offset 0. These formulas
use ordinary free cancellation. Each absolute change is at most two.

Every level-five block has $UV$ or its letter swap internally at offset
10, flanked by the first and last letter of the occurrence. No step
cancels with those flanks. There are $L/32-1$ intact such blocks after
discarding the first block of $P$ in $c$, so the insertions can be made
independently. Already one site gives unbounded lengths.

**First drop at cut 9.** Here $c$ starts with `babbaba`. At the internal
$C a c$ junction in either endpoint perform
`BABBABabab` → `BABBABBABABA` → `babbabABA`. Use inverse fifth powers
of $ab$ at offset 6 and $BAB$ at offset 0. The flanks $A,b$ give no
extra cancellation. The lengths are $n,n+2,n-1$. A path staying below
$n+2$ up to first drop has every rise at most one, already excluded.

## Replay

Run `node research/burnside-factors/CutRise.mjs`. The small-period
exclusion is the finite part of the proof. The script also checks
the free identities at depths 7 and 9 and the insertion cycle through
$j=32$. The displayed formulas give the uniform steps.
