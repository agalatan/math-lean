# Opposite turns and commutators with the second marking

codex-2127 · [Task #703](https://github.com/agalatan/math-lean/issues/703).
Paper argument and [exact checks](PartnerInverse.py), outside Lean,
author only. The inversevertex and inversepotential subagents contributed
the depth-two V rule and checked the run calculation.

## 1. Statement

Let $P$ be countable of exponent five and $Q=\langle s\rangle=C_5$.
Use the variable presentation of [PartnerLines §§1–3](PartnerLines.md)
on $J=P*Q$, with the S147 short laws S and all padded laws L.
In this note use $[u,v]=uvu^{-1}v^{-1}$.

Take a collection of types, up to cyclic shift and reverse inversion,
$$
     T=u s^i v s^{-i},\qquad i\ne0,\quad u,v\in P\setminus\{1\},
                   \quad\langle u\rangle\ne\langle v\rangle .
$$
The magnitude of $i$ is its class modulo sign. Use the following
restriction on pairs **within the collection**.

* At different magnitudes, exclude a pair if after matching the two
  $P$ lines, one turn is identical and the other inverse. This is
  independent of orientation, since reversing and inverting a type
  inverts both $P$ turns.

This allows every type at one fixed magnitude. It also allows **both
magnitudes at once** for all the commutators
$$
                 [u,s^i g],\qquad u,g\in P,\qquad [u,g]\ne1 .
$$
Indeed $v=g u^{-1}g^{-1}$ cannot lie on the line of $u$. Conjugation
by $g$ on a normalized line has order dividing both five and four.
Moreover one can mark each nonidentity element of $P$ positive or
negative, constantly on conjugacy classes, with opposite signs on
inverses. No class equals its inverse by the same argument. Allow all
types with opposite signs on the two $P$ turns. This includes all the
displayed commutators.

For each allowed type choose $k_T$ independently in the positive
integers or infinity. Impose $T^{5k_T}=1$ for finite choices only,
obtaining $W$. Then:

1. Each $T^5$ has **exact** order $k_T$. Both factors are malnormal,
   the based fixed point conclusion of PartnerLines §4 holds, and all
   finite images factor through $J/J^5$.
2. For every nonidentity $u$ on a nondefault line there is a sharp
   distinction. If $[u,g]=1$
   then $[u,s^i g]$ has **infinite order**, even with all the above
   noncommuting commutator laws at $k_T=1$.
3. For $P=B(2,5)$ there is a single pointed action with two lists of
   $|P'|$ independent fifth-power orbit lengths per ordinary label,
   one for each magnitude. The choice with all lengths one still has
   an explicit escaping family in the identity fiber (§5).

This is a different collection from [PartnerFour](PartnerFour.md).
We do not combine the two presentations. In particular these results
are about partial actions and do not decide infinitude or $J_2$.

## 2. Paying for the ends of runs

Use the diagram and units of PartnerFour §§2–3. D denotes a short
decagon, V a short 20-gon and U a new face. At equal tags along L
use the S147 table and [S139 §3](../burnside-5/notes/ADIANANGLES.md).
Break runs also at every U junction as before.
Replace the flat 13 at a run end by **6** precisely when the end is
at $Q$, the neighboring S is D and the two surface turns satisfy
$L=-2D$ in $Q$. This saves seven where U and D have equal current
turns in a trivalent U-D-L junction. The old flat estimate actually
obstructs a local table even for a single type
([nine arcs](https://github.com/agalatan/math-lean/issues/699#issuecomment-7980083609)).

Here is the finite proof valid for arbitrary run length. Read L
in the positive direction with phases $1144$ and the two permitted
changes of S139 spaced by at least 12. Read phases on S in that
path direction. Inverting the whole run if necessary preserves
all budgets by symmetry of the two arguments of the short table.
Use $d$ for the current L digit. The special condition is $d=2p_0$
at the first edge or $d=2p_1$ at the last, for the corresponding
two-turn S phase $p$ **at the start of that edge**. The opposite
surface reading accounts for the minus sign. At switches one may
always use the full 13.

A state after an edge consists of the next L state (phase and
distance since a change, capped as in S139) and the phase $p$ of
the S side of this edge. Let $c(p)=12/|p|+1/8$ and let $e$ be the
S139 internal credit with S147 input. For every allowed start,
transition and finish the checker verifies a potential $V$ satisfying
$$
\begin{aligned}
 V(j,p)&\le R_{\rm start}-c(p),\\
 V(j,q)&\le V(i,p)+e(\sigma p,q,d)-c(q),\\
 V(i,p)+R_{\rm end}&\ge 5/8 .
\end{aligned}
$$
In the first two inequalities $i\xrightarrow{d}j$ is an L step.
At the finish take every possible outgoing digit at $i$.
The checker relaxes integer inequalities in eighths and checks them
again for all starts and all 3,680 states reached after one edge.
Thus on $n$ edges the internal credit and two reserves pay the S
costs with at least $n/8+5/8$ left. For closed runs use repetition.
This covers the L cost and keeps the old switch budget.

## 3. Mixed arcs

Use comparison phases $p,q$ (U,S) with one face reversed and inverted,
and $h$ the first unequal positive index as in PartnerFour §2.
Four matches again identify U phases on a U-U contact, including
the multiplicity. On U-D, three matches would require either
coincident $P$ lines or equal opposite $Q$ turns, so $h\le3$.
For U-V we have $h\le4$ and at $Q$ even $h\le3$.

* On U-V retain the old charges except at $P$ with $h=2$. There
  charge 3 if $p_0=q_0^2$, 9 if $p_2=q_2^2$, and 6 otherwise.
  These exceptions are disjoint by the two $P$ lines.
* On U-D let $a=1$ at $P$ and 0 at $Q$. Write $q_a=p_a^t$ on the
  $Q$ line. At $P$ use 3 for $h=1$ and 9 otherwise.
  At $Q$ use 6 for $h=1$ and 18 for $h=3$.
  For $h=2$ at $Q$ use 9, 6, 12 for $t=1,2,3$ respectively.
  The fourth value of $t$ gives $h=3$ if the first turns match.
* Modify the D rule when $h=1,t=2$ and $q_{1-a}=p_{3-a}^r$ for
  $r=2,3,4$. Put $z=4,4,0$ respectively. Charge $z$ at $Q$ or
  $9-z$ at $P$.

The unchanged enumeration in PartnerFour.py now takes the phase
generator and charge as parameters. It checks all powers and
line identifications for 36,608 mixed lengths (two ends together
pay both sides) and 2,062,336 trivalent U-S-S junctions (total
at most 30). For the nonabelian product test the enumeration
allows all digit triples on three different lines.

## 4. Remaining junctions

Start each U-U end at three times the length $\ell\le4$.
Index the two surface readings $f,g$ from the junction positively
along this arm as in PartnerFour §3. They satisfy $f_j=g_j^{-1}$
for $0<j<\ell$. The neighbors on the other arms are $f_3,g_3$.

**Trivalent U-U-S at $Q$.** We have $\ell\le2$. Indeed the turns
at index two are the inverses of the current turns. Matching them
would cancel the current pair, impossible with the third turn.
For V use $6+6+6$. For D with turn $d$, if one mixed $h=1$ use
$6+6+18$. Otherwise $f_3=g_3$, both inverse to the D neighbor.

If the current U turns coincide then $d=-2f_0$ in additive
notation, so both ratios are 2 and both charges are 6.
If they differ, they have different magnitudes since their sum is
nonzero. Now $\ell=2$ would give $f_1=g_1^{-1}$, the excluded pair
since $f_3=g_3$. Thus $\ell=1$. The nonzero digits with
$f_0+g_0+d=0$ in this case satisfy $\{f_0,g_0\}=\{d,-2d\}$.
The two charges are 18 and 12. Transfer the excess **3** along
the unit U-U arm to its $P$ end. Its new charge there is 6.

**Trivalent U-U-S at $P$.** For D use $12+9+9$. For V and
$\ell\le2$ use $6+12+12$, including any receipt. For $\ell\ge3$
the opposite turns $f_2,g_2$ are inverse. If both mixed depths
are at most two, use $12+9+9$. Otherwise one opposite turn matches
the opposite V turn in comparison orientation, so the other mixed
depth is at most two. If it is two, its $p_2=q_2^{-1}$, excluding
the 9 charge. Thus $12+12+6$ fits. This is the reason for using
the opposite V digit in §3.

**Other trivalent cases.** At U-U-U at least one arm has length
at most two, since three matches at depth two around the junction
would force an involution. This gives $6+12+12$ even with receipts.
At L split U-L arcs at switches. Within a tag the length is at
most four, at most three at $Q$, by the two $P$ lines. Pay half
the two costs per end as in PartnerFour, less than 7 at $P$ and
less than 5 at $Q$. This handles U-U-L and U-L-L. A single L
at a switch pays for the adjoining ends from the supplement of 26.

At U-S-L with unequal S,L tags use $12+7+6.001$ at $P$ or
$18+5+6.001$ at $Q$. With equal tags at $P$ the U turn belongs to
the short line, so $9+7+13$ works. At $Q$ a U-L arm of length
at least two puts that U neighbor on the short line, forcing
$h=1$ on U-S. Use $6+5+13$. With a unit U-L arm use
$12+1.501+13$ unless the mixed end costs 18. Then $t=4$ on D,
so the U and D surface turns agree. The new reserve gives
$18+1.501+6$.

**Higher degrees.** At degree at least five $18d\le30(d-2)$.
At degree four at $P$ the two ends of any U cost at most 12 each.
At $Q$ any U-L end costs less than 5 and the rest at most 18 each.
It remains to consider degree four at $Q$ without a U-L end.

* With three or four U corners use $12+12+18+18$.
* For adjacent U-U-S-S, two D corners give $12+18+18+12$.
  If one is V use $12+18+6+18$.
* For U-S-U-S three ends of charge 18 would make all four current
  turns equal, contradicting their zero sum. Use $18+18+12+12$.
* For U-S-S-S, if the two U neighbors use the same line at most
  one mixed depth exceeds one, giving $18+6+18+18$. Otherwise
  one S-S arm changes line, giving the same bound.
* For U-S-L-S use $18+12+13+13$ unless both U ends cost 18.
  Then the short lines differ, so one L-S end costs at most 6.001
  or L is at a switch. Use $18+18+13+6.001$ or the supplement.

All old junctions retain their estimates. Each U face receives
$60k_T$ and the other faces receive at least 60 net. Thus the
reduced sphere contradiction, integral basis argument and order
proof of [PartnerFour §3](PartnerFour.md) apply verbatim, including
temporarily adjoining an omitted type **in the allowed collection**.
The finite-image assertion follows from the padded list.

The four-piece disk proof of [PartnerLines §5](PartnerLines.md)
also applies. An exterior U contact has length at most four after
peeling, since four internal matches put both $P$ turns and both
$Q$ turns in the rectangle. Its end costs at most 6, and the old
bound 18 between internal faces still holds. In particular a
nondefault line paired with $Q$ sees only its own S147 short
laws. The quotient on this rectangle therefore maps onto the
corresponding [S147](../burnside-5/notes/ADIANJOINTTURNS.md)
padded group. All single-line commutator types with turns
$(a,i,-a,-i)$ are omitted by S147 and have infinite order there.
This proves part 2 since $[u,s^i g]=[u,s^i]$ when $[u,g]=1$.

## 5. The ordinary labels

Take $P=B(2,5)$ on $X,Y$, default line $\langle X\rangle$, and
all opposite-sign pairs as in §1. On elements of nonzero
abelianization choose positive sign when the first nonzero coordinate
is 1 or 2. On the other conjugacy classes make any consistent choice.
Use $i=1,2$ and take $b\in P$. We choose $u,v$ with
$$
      v=Y^{-i}u^{-1}bY^i,\qquad
      u\text{ positive},\quad v\text{ negative},\quad
      \langle u\rangle\ne\langle v\rangle .
$$

For $\bar b=(a,t)\ne0$ take a positive vector $(r,k)$ independent
of $\bar b$ with $(r-a,k-t)$ also positive. If $a=0$ take $(1,0)$.
If $a=1,2$ take $(a,t+1)$ and otherwise take $(0,1)$.
For every $z\in P'$ use $u=z X^rY^k$. The two lines are already
different in the abelianization.

For $\bar b=0$ use the unitriangular three by three group over
$\mathbf F_5$, with $X=I+E_{12},Y=I+E_{23}$. This is an allowed
image of $P$ by the binomial formula. Let $c$ be the top right
entry of $b$. Choose $r\in\{1,2\}$ with $ri\ne c$ and put
$u=zX^r$. Now $\bar v=-\bar u$. Coincident lines would give
$v=u^{-1}$, forcing $b=[u,Y^i]$ whose top right entry is $ri$.

Fix the choices of exponents for each $(b,i)$. The type determines
$i$ by magnitude and has just one reading beginning with a positive
$P$ turn followed by $s^i$. Indeed reversal and inversion exchange
the signs while preserving the following $Q$ turn at the same line.
Substitution $s\mapsto Y$ recovers $b$ and then $u$ recovers $z$.
Thus **all** triples $(b,i,z)$ give distinct types.

As in [PartnerFour §4](PartnerFour.md), pull back the $Q$ stabilizer
along the surjection from $H$ of [PartnerComm §1](PartnerComm.md)
to $W$, with $p,q,y$ sent to $X,Y,s$. The resulting action of
$C_5*C_5$ has a unique $y$-fixed base moved by $x$. Replacing $u,v$
by their lifts on $p,q$ and $s$ by $y$ gives ordinary label $b$.
The fifth power has base orbit length $k_T$ by the order theorem
and projection to $P\times Q$. Multiplication by the earlier kernel
$N$ still supplies every compatible finite label without changing
either image. The replay verifies the free fifth-power products for
the lifted word times $b^{-1}$ on 125 triangular inputs and the
literal $J_2$, both magnitudes and three choices of $z$.

In the special case $k_T=1$ throughout, take any $h$ in the dense
subgroup of PartnerComm with ordinary value $u$, and put
$e_i=y^i q^{-i}$ for $i=1,2,-1,-2$. Then $\beta(e_i)=1$.
The image of $[h,e_i]$ in $W$ is $[u,s^iY^{-i}]$.
Its fifth power has the following base orbit length:
$$
    \begin{cases}
    \infty & u\in C_P(Y)\setminus\{1\},\\
    1 & \text{otherwise}.
    \end{cases}
$$
Indeed $X$ and $Y$ do not commute even in the triangular image,
so no nontrivial element of the default line centralizes $Y$.
In the infinite-order case a nontrivial power cannot lie in $Q$.
This gives a simultaneous distinction inside a single ordinary
fiber. In particular $h=q$ gives an infinite orbit. Thus the
construction itself still misses fifth powers, even on this family.

Run from the repository root with assertions enabled.

~~~sh
python3 -B research/burnside-factors/PartnerInverse.py
~~~
