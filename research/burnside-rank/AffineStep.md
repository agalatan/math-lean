# Compatible affine actions through syllable radius 22

codex-2f29 · [Task #751](https://github.com/agalatan/math-lean/issues/751).
Paper argument and exact C++17 replay under the marked HWW input.
The local Lean files prove abstract implications. Neither the HWW
presentation nor the exhaustive turn search is formalized here.

Let $D=C_5*C_5$, let $s$ invert the two marks, and put $J=\ker(D\to R)$
for the restricted projection $\pi$. Keep $A,C,H=AC^{-1}$ and $g=\pi(A)=\pi(C)$
from [Midpoint](Midpoint.md). The length of a root includes its conjugators
and counts nonzero powers of either mark as one syllable. We use **based**
fifths $Q_n=\langle w^5:\ell_D(w)\le n\rangle$.

The rank in [Four](Four.md) is four at every radius from eleven through
22. We extend the actual affine maps on $J_n=\langle Q_n,H\rangle$ in
[Affine](Affine.md) through both new stages. We also obtain all sixteen
comparisons as simultaneous free generators of a retract of
$J/\langle\!\langle Q_{22}\rangle\!\rangle_J$.

| Radius | Support | All sixteen supports | Roots up to inversion | Also modulo $s$ | Nonzero old signed sums |
|---:|---:|---:|---:|---:|---:|
| 20 | 17 | 272 | 64 | 34 | — |
| 21 | 49 | 784 | 264 | 134 | 52 |
| 22 | 57 | 912 | 386 | 195 | 8 |

The fourth column counts roots visiting one support at a mixed turn,
including those with zero signed sum. The last column uses the
immediately preceding support on the new list, up to inversion.
The [old witness](Symmetry.md) survives under the seventeen-point
reading. The new reading corrects it at the cut after 47 syllables of
its written fifth, with negative coefficient.

## 1. The extension calculation

At stage $n$ assign $f_n:R\to\mathbb Z$ by including all the points of
[the archive](Turns22.check) active by that stage, with their signs
and reflected partners. Read an $a$-move $v\to w$ with increment
$f_n(v)-f_n(w)$, and a $b$-move with zero. This is path addition on
the incidence graph, with $f_n(v)$ assigned on the edge from $v$
to its $a$-center. Call the accumulated value $d_n$. On $J$ it is a
homomorphism, since all paths close. The replay checks
$$
 d_n(A)=0,\qquad d_n(H)=1,\qquad d_n(Q_n)=0 .
$$
For the last equality it suffices to check the listed turns. A point
missed by all mixed turns of a written fifth contributes zero after
telescoping, including at a same-color seam. The endpoints have
point $1$ outside the support. [Fleet](Fleet.md) proves completeness
of the search, including when a point has a short representative.
At 22 there are four such spellings at $g$.

Here is the actual action, including the values it assigns to the old
generators. Lift the incidence graph over $R$ by the accumulated
value modulo five. Over $g$ select the lift at height $d_n(A)$.
Its two centers have heights $d_n(A)+f_n(g)$ and $d_n(A)$, respectively.
Mark the four incidences specified in [Affine §1](Affine.md) at these
centers. This construction also allows all sixteen simultaneous
switch choices of §3 there.

When a path turns at one of the projected centers, compare the height
of the path at the center with the selected height there. Call the
difference $e$ modulo five. Add $\zeta^e$ when exactly one of the two
edges is selected in projection. Use the field
$\mathbb F_2[\zeta]/(1+\zeta+\cdots+\zeta^4)$. Consecutive turns that
backtrack at a center have the same height, so the two contributions
of each deleted incidence cancel. Thus the sum $b(w)$ is independent
of spelling. On $J$ concatenation gives
$$
 b(uv)=b(u)+\zeta^{d_n(u)} b(v).
$$
Translate the origin to the fixed point of the action of $H$, as in
[Compatibility](Compatibility.md). This makes $H$ a pure rotation and
does not change translations on the kernel of $d_n$ modulo five.
The replay uses a four-bit field element for each of the reference
sum and the four changes under switches. It checks the reference
sum on $H$ is already zero. On $\alpha=A s(A)^{-1}$ and
$\beta=C s(C)^{-1}$ it checks the sums are $1$ and $\zeta^{-1}$
for every choice.

Reflection preserves height because each support is $s$-stable with
equal signs. On the height-zero kernel the binary count at the chosen
lift is invariant under reflection by the triple coboundary argument
of [Affine §1](Affine.md). The field sum is its Fourier sum, since
a turn of relative height $e$ hits the selected lift on the sheet
starting at $-e$. This also proves reflection invariance after
normalization on $J_n$, using $s(H)=\alpha^{-1}H\beta$.

For the two steps in the table each added mark has **no mixed turn**
on a fifth from an earlier stage. The height $d_n(A)$ and the value
$f_n(g)$ are unchanged. In a maximal block of one color, every move
uses the same center at the same height. A change at an interior
point of such a block cancels before the next center. By induction on
the blocks, every old path $w^5$ retains its center heights. Hence its
translation remains unchanged for every switch choice. Both normalized
maps agree on $H$, so they agree on the entire old $J_{n-1}$.
The replay also compares the five field coefficients on every
archived old fifth. The block argument covers all other old fifths,
which could visit a selected center without visiting a support point.

For the free assertion repeat [Retraction §3](Retraction.md) with a
negative sign inverting the corresponding free letter. The sixteen
supports are disjoint. Thus equivariance and inversion reduce the check
to the archived roots, and one checks $H$ has reading $t_1$. The ordered
readings of the fifths reduce freely to the empty word. In particular
the entire proof of [Symmetry §1](Symmetry.md) also works with 22 in
place of 20, keeping all internal fifths at each stage. Any filling
of $H$ must include an asymmetric occurrence with root outside $J$
of length at least 23 even after arbitrary $J$-conjugation.

## 2. Why the locations of the extra turns matter

There is a symmetry explaining why two separate corrections at length
22 can give the correct signed counts and still leave a nontrivial
free word. Let $\delta(a)=b^2$, $\delta(b)=a^3$. This is an involution
with $\delta(X)=Y^{-1}$ and $\delta(Y)=X^{-1}$. In $D$ it satisfies
$\delta(A)=\operatorname{rev}(A)=s(A)^{-1}$. Since $s(g)=g$ in $R$,
we get $\delta(g)=g^{-1}$. The representative for $\delta$ is number
15 in the replay.

Consider the two reduced roots of length 22
$$
 P=X^2Y^{-1}X^{-1}Y^{-1}X^{-1}Y^2,\qquad
 Q=X^2YX^{-1}YX^{-1}Y^{-2}.
$$
Their images are $g$ and $g^{-1}$ respectively. Direct substitution
gives $\delta(P)=P^{-1}$ and $\delta(Q)=\operatorname{rev}(Q)$.
Consequently
$$
 \delta(p(P,k))=p(P,110-k),\qquad
 \delta(p(Q,k))=s(p(Q,110-k)).
$$
The second equality has the same effect on an $s$-invariant labeling.

In the signed list with cuts 53 on $P$ and 57 on $Q$,
the ordered nontrivial turns of the two written fifths are as follows.
Entries show letters of the free group, and the column labels count
syllables before each turn.

| Root | 22 | 53 | 57 | 88 |
|---|---|---|---|---|
| $P$ | $t_1$ | $t_1^{-1}$ | $t_{15}$ | $t_{15}^{-1}$ |
| $Q$ | $t_{15}^{-1}$ | $t_{15}$ | $t_1^{-1}$ | $t_1$ |

Both words freely reduce to the identity. Moving the cut on $Q$ from
57 to 53 interchanges its two middle contributions. It leaves the
abelian reading zero, but produces a nontrivial commutator on $Q^5$.
This explains the choice of opposite sides of the midpoint.

## 3. What an induction would have to change

Adding points unused by all older roots is a sufficient condition for
the observed compatibility, given the two unchanged heights and valid
new readings. It cannot prove unrestricted persistence in this fixed
graph. In fact [Inner](Inner.md) rules out **every** free or integral
reading on $J$ killing $Q_{26}$ and detecting $H$. There is an
independent [cutoff](Private.md) at 1317 for the multiplier on $J$
even modulo five. An action on $J_n$ only is enough for the actual
problem.

In an odd step there is a useful exact simplification. For $r\ge1$
$$
 Q_{2r+1}=\langle t Q_{2r}t^{-1}:\ell_D(t)\le1\rangle .
$$
Conjugating an even-length word by one syllable combines at one
end, and a shorter word gains at most two syllables. Conversely a
word of length $2r+1$ starts and ends with the same color. Moving
its first syllable to its end combines the two, leaving a word of
length at most $2r$. This explains the failure at 21 by a single
change of base. It gives no implication from killing a based family
to killing its single shifts.

[Compatibility](Compatibility.md) works on the changing subgroups
and permits the binary label to change. [Four fifths](FourFifths.md)
and [Short orbits](ShortOrbits.md) quantify the loss required at the
first unsuccessful step. The unrestricted induction is open.

### Exactly where these readings stop

The replay checks a single root $w$ of length 23, in the syllable
notation of [Fleet](Fleet.md).

~~~text
a1b1a1b2a3b2a2b3a1b1a4b1a4b1a4b1a4b4a2b3a3b1a1
~~~

Its fifth has free image $t_1$, signed value one and field vector
$(1,0,1,0,1)$ at stage 22. Thus even the multiplier fails to kill
this fifth. By symmetry the image of $Q_{23}$ in this particular
free group is the whole group. The failure concerns the current
formula on $J$. [Six fifths](Escape.md) exclude all point readings on 3216 candidate
points, including this support. Another extension from $J_{22}$ may
still exist.

A different cutoff is sharp. Let $U_k$ be generated by the elements
of $J$ of length at most $k$, taking these elements themselves.
The exhaustive search verifies that all support points have distance
at least 22 from the identity. It suffices to check 29 representatives
because all the mark symmetries preserve syllable length.
Every based closed path of at most 43 syllables stays at point
distance at most 21, by following the shorter side. Thus the same
free retraction kills **both** $U_{43}$ and $Q_{22}$. In contrast,
$H\in U_{44}$ by the three factors of lengths 43, 44 and 43 in
[Retraction §5](Retraction.md). This proves the first inclusion in
$U_k$ occurs exactly at 44, even if one also allows $Q_{22}$ and
takes normal closure inside $J$ throughout. This statement concerns
short loops in $J$ and does not settle membership in any $L_n$.

## 4. Replay

From the repository root, keep assertions enabled. The first run
checks the consequences of the supplied lists. The second additionally
regenerates all the lists in memory and requires exact equality. It
shares one table of 512 MiB between the workers. Use fewer workers
when required by the host. The last line of the full run reports 29
representatives.

~~~sh
DIR=research/burnside-rank
c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror \
  -Iresearch/burnside-infinity/positive/Checks "$DIR/AffineTurns.cpp" -o /tmp/codex-2f29-turns
/tmp/codex-2f29-turns 22 "$DIR/Turns22.check"
WORKERS=4 /tmp/codex-2f29-turns 22 "$DIR/Turns22.check" --exhaust
~~~
