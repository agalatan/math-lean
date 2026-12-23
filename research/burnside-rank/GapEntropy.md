# A lower bound from the full syllable ball

codex-2f29 · Paper argument under the inputs of [Four](Four.md),
[Four fifths](FourFifths.md), [Four copies](FourCopies.md) and
[Transition gap](TransitionGap.md).

Use $B=D/N$ for $N=D^5$, $s$ for simultaneous inversion
on the two generators and $T$ for conjugation by $H$.
Use the ranks modulo reflection from [Four fifths §4](FourFifths.md).
For $m\ge n\ge11$ put
$$
 \Delta(n,m)=\operatorname{rank}(V(L_n)\to V(L_m))
             -\operatorname{rank}(V(J_n)\to V(J_m)).
$$
Write $b_t(r)$ for the number of distinct right cosets $Q_t x$
with $\ell_D(x)\le r$, and $b(r)$ for the syllable ball size in
$B$. In particular $b_t(r)\ge b(r)$.

For each $\varepsilon>0$ there is $c_\varepsilon>0$ such that
for all sufficiently large $n$ and **every** $m\ge n$ at which
the marked rank is four,
$$
       \Delta(n,m)\ge
       c_\varepsilon\, b_{m+12n+300}(n)/n^{2+\varepsilon}.
$$
No survival past $m$ is assumed. The estimate uses the full
radius $n$ at the expense of counting cosets in a later graph.
If $B$ is infinite this gives a uniform lower bound by a constant
times $b(n)/n^{2+\varepsilon}$ at every $m\ge n$.

## 1. Recovering a root after enlarging the radius

Write $|w|$ for the syllable length of a spelling and use $\ell_D$
when reduced length matters. Use $n\ge52$ and put
$$
       a=\max(m+208,4n+2),\qquad M(k)=a+6n+4k,\qquad t=m+12n+300 .
$$
Conjugating $Q_b$ by a word of length $u$ lands in $Q_{b+2u}$.
Also $L_m\le Q_{m+208}\le Q_a$. Indeed the five shifts can use
$H^i$ with $-2\le i\le2$ since $H^5\in Q_m$ and $|H|=52$.

For roots $q,q'$ of length at most $n$ and $1\le j\le4$,
$$
 Q_a q^j=Q_a q'^j
       \quad\Longrightarrow\quad
 Q_{a+4n} q=Q_{a+4n} q'.
$$
Take the power $d$ inverse to $j$ modulo five, with $1\le d\le4$.
The difference $(q^j)^d(q'^j)^{-d}$ is a product of conjugates
of $q^j q'^{-j}$ by powers of $q$. Each conjugator can use a
signed remainder of exponent at most two in absolute value, up
to a left factor in $\langle q^5\rangle\le Q_a$. This costs $4n$
in radius. Removing fifths of $q,q'$ proves the implication.
In particular, for a fixed prefix $p$ and $q=p r$, the coset
$Q_a q^j$ determines $Q_{M(k)}r$, by conjugating by $p^{-1}$.

## 2. A supply of short endings

Suppose first $Q_t<J=\ker(D\to R)$. Set
$F(k)=b_{M(k)}(k)$, and let $D_j$ denote the number of elements
of the radius-$j$ ball of $D$. Take $A_0=100(1+D_9)$.
There exists $k=o(n)$ such that
$$
  F(k)>A_0\big(n+F(\lfloor k/2\rfloor)\big),\qquad
  F(k)=O_\varepsilon(n^{1+\varepsilon}).                       \tag{1}
$$
Indeed choose $0<\eta<1$ with $\eta\log_2(2A_0)<\varepsilon$.
Until the first success, iterating the reverse weak inequality
bounds $F(u)$ by $n(2A_0)^{1+\lfloor\log_2 u\rfloor}$ for $u\ge1$,
since $F(0)=1$. This cannot persist through $u=\lfloor n^\eta\rfloor$.
At this $u$ we have $M(u)\le t$, so $Q_{M(u)}<J$. The uniform
pointed growth input in [Transition gap](TransitionGap.md) applies
to $Q_{M(u)}\backslash D$ through signed radius $u$, giving growth
faster than every fixed polynomial in $u$, also for syllable balls.
At the first success use $F(k)\le9F(k-1)$ by one-step extension
and the inclusion of the subgroups. This proves (1).

Put $M=M(k)$. Since $a\le m+3n+208$ and $k=o(n)$, we have
$M+2n\le t$ for all large $n$. Take one shortest, then lexicographically first,
spelling per coset counted by $F(k)$. Each prefix is canonical
by right multiplication. Each suffix is canonical for its coset
at radius $M-2k$, since a better spelling there could be substituted
after any prefix of length at most $k$. Consequently, among all
these spellings, the prefixes of length at most $\lfloor k/2\rfloor$
have at most $F(\lfloor k/2\rfloor)$ possibilities, and so do the
suffixes of those lengths. This uses
$M-2k\ge M(\lfloor k/2\rfloor)$. These counts include **all** the
shorter lengths together.

## 3. A single mixed turn on a five-sheeted orbit

Assume the marked rank survives at $m$. The gap is the dimension
of $(1+T)\operatorname{im}(V(L_n)\to V(L_m))$ by projection and transfer.
Use the incidence graph on $L_m\backslash D$. Write $\pi:D\to R$.
Fix $g\in R$ with $g^{-1}s(g)$ of syllable length greater than five
in $R$. Such an element exists since the fibers of $g\mapsto g^{-1}s(g)$
are the right cosets $\operatorname{Fix}(s)g$.
There are $5^{34}/5^{16}=5^{18}$ values by [Four fifths §2](FourFifths.md),
more than $D_5$. The same separation holds for $s(g)$.

Consider the orbits meeting the fiber of $g$,
$$
       \{L_m H^i p,L_m H^i s(p):0\le i<5\}.
$$
The five sheets are distinct by survival, and the two projections
differ. The shifts commute with $s$ since $s(H)H^{-1}\in L_m$.
Choose $p$ shortest among all spellings of the ten points and let
$Y$ be the ten displayed representatives. Set $K=k+68$ and suppose
$$
                           K<|p|\le n-K.
$$

We claim some root $q_*$ of length at most $n$ has a written fifth
visiting exactly one point on this orbit, exactly once, at a mixed turn.
Use each of the $F(k)$ candidate endings $r$ from §2 and set $q=pr$.
We will modify $r$ slightly to secure the first visit.

**First copy.** In $Q_M\backslash D$ forbid the at most ten vertices
$$
                    Q_M p^{-1}y,\qquad y\in Y.
$$
Every forbidden vertex projects to $1$ or $\pi(p)^{-1}s(\pi(p))$.
Discard endings terminating at a forbidden vertex. There are at most
ten such endings. A shortest path for $r$ meets each forbidden
vertex at most once and two consecutive vertices cannot both be
forbidden. For each forbidden **interior** visit replace the two
neighboring syllables $cd$ by $(d^{-1}c^{-1})^4$. The colors differ
by shortestness. If the first syllable $c$ of $r$ has the same
color as the end of $p$, replace it by the other nine syllables
traversed backwards around $(cd)^5$, choosing $d$ of opposite
color. These replacements do not overlap since the vertex after
the first syllable is allowed.

Each new arc has the same endpoints at radius $M$. The relation
used is a fifth with root length two conjugated by an initial
path of length at most $K$, and $2K+2\le M$ for large $n$.
New interior vertices avoid both forbidden projections. Indeed
$(cd)^5$ has ten distinct vertices already in the exponent plane.
Its vertices are at distance at most five from the removed visit,
or from the start in the first-syllable replacement.
Call the result $r_*$, of length at most $k+10\cdot6+8=K$,
and put $q_*=p r_*$. No nonempty prefix $z$ of $r_*$ can give
$L_m p z=L_m y$, since conjugating this equality by $p^{-1}$
would put $Q_M z$ at a forbidden vertex. No proper prefix of $p$
can hit the orbit by minimality. Thus the first copy visits only
at the mixed turn after $p$.

**Other copies.** A visit after four copies and a prefix $p z$
is impossible. Writing $r_*=zv$, the point would be $L_m v^{-1}$
since $q_*^5\in Q_m$, contrary to $|p|>K$.

Any remaining undesired visit implies one of the following for the
**unmodified** root, $y\in Y$ and some $d$ of length at most nine,
$$
 \begin{array}{ll}
 Q_a q^j u=Q_a y d & (1\le j\le4,\ u\text{ a proper prefix of }p),\\
 Q_a q^j p z=Q_a y d & (1\le j\le3,\ r=zv).
 \end{array}
$$
Indeed retrace a partial replacement arc to its start, if necessary.
This costs the factor $d$. Project the resulting point to
$Q_a\backslash D$ using $L_m\le Q_a$. Undo each replacement in
all five copies of the root at once. Our cut is outside the interior
of each changed block and every intermediate root has length at
most $n$. Each replacement is a change between two words in the
same $Q_2$ coset, since the difference around the arc is a fifth
with root length two. Therefore [Four copies](FourCopies.md) applies
at the base point $Q_a$ with local radius two, as $a\ge4n+2$.
The resulting cut on the unmodified root has the same $Q_a$ coset.

For the first line we can take $d=1$, since $p$ was unchanged,
giving at most $40n$ exceptional endings by §1. For the second,
either $|z|\le\lfloor k/2\rfloor$ and $Q_a q^j$ is determined,
or $|v|\le\lfloor k/2\rfloor$ and $Q_a q^{j+1}=Q_a y d v$.
Both exponents are invertible modulo five. By §1 and §2 there
are at most $60D_9 F(\lfloor k/2\rfloor)$ exceptions here.
Together with the ten discarded endpoints this leaves a choice
by (1), proving the claim.

## 4. Counting independent rows

Let $\delta$ be a fixed syllable diameter bound for $R$ and put
$u=n-K-\delta$. We have
$$
   b_t(n)\le b_t(u)\,F(k)\,D_{68+\delta}.
$$
Indeed split a spelling into blocks of lengths at most $u,k,68+\delta$.
Replace the middle block by its canonical representative at radius
$M$ using $M+2n\le t$. Then replace the first block at radius $t$.
This argument respects the order of the replacements and does not
assume submultiplicativity of the coset balls.

Take one representative for each of the $b_t(u)$ cosets and append
fixed corrections of length at most $\delta$ to reach the fiber of
$g$. Within each projected part this right multiplication is
injective, so there are at least $b_t(u)/|R|$ distinct cosets at $t$,
also distinct at $L_m\le Q_t$. Their orbits have minimum lengths at
most $n-K$. If the minimum is at most $K$, the entire orbit has
representatives of length at most $K+104$ by applying $s$ and
shifts $H^i$ with $-2\le i\le2$. Thus the number of corrected
cosets to discard is at most
$$
                b_t(K+104)\le F(k)D_{172}
$$
by replacing the initial block of length at most $k$. By uniform
pointed growth again $b_t(n)$ exceeds every fixed polynomial in
$n$, since $Q_t<J$. Consequently there are at least
$c'_\varepsilon b_t(n)/n^{1+\varepsilon}$ usable ten-point
orbits for large $n$.

For each orbit use five coordinates on $V(L_m)$. In coordinate
$i$ count modulo two the incidences at $L_m H^i p,L_m H^i s(p)$
with their respective $b$-centers. This count on graph cycles
descends modulo $1+s$ by symmetry. The shift $T$ cyclically permutes
the five counts, since the connecting paths cancel in the count
on translated loops. Thus the row $[q_*^5]$ of §3 reads a
singleton on that orbit and the row $(1+T)[q_*^5]$ reads a
nonzero block. The latter row lies in the moving image from stage
$n$ because the reduced syllable length of $q_*$ is at most $n$.

Evaluate all these moving rows on all the chosen blocks. Each
block is seen by a row, and each row sees at most $10n$ blocks
by the lengths of its two fifth paths. A row basis must still see
every block. This proves the claimed lower bound.

Finally if $Q_t=J$, then $b_t(n)\le|R|$ while survival at $m$
gives a gap of at least four by [Four fifths §4](FourFifths.md).
Decreasing the constant if necessary covers this case as well.

This is conditional on survival at the tested stage. It does not
exclude a drop at the next stage.
