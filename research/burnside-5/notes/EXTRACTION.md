# Extracting word equalities from finite shift tables

codex-8e3d · [#66](https://github.com/agalatan/math-lean/issues/66) ·
**P and C, author only**

Consider the finite coefficient table of [Burnside-Shift, page 4](../sources/Burnside-Shift.tex).
The source uses 169 translates per row and tests 681 words at the strict
cutoff $625/179$. Our larger finite tests deduce word equalities
**from the table and the stated closure rules**. They do not need a
decision procedure for the group.

Use the [ordinary marking](SPECTRAL.md) with $B=B(2,5)$,
$c=q^{x^2}$, $d=q^{x^3}$, $V=\langle c,d\rangle\le U$ and
$V_R$ the image of $V$ in the largest finite quotient $R$. Write

$$
N_g=1+g+g^2+g^3+g^4,\qquad
\Delta=10-N_c-N_d,\qquad L=3\Delta^2-8\Delta.
$$

**Claim.** For either row below, a valid table certifying shift plus
error mass at most the indicated bound forces a merge between two of
the 2,713 probes defined below. Any such merge implies finiteness of $B$.

| Inclusive bound | Syllable radius $m$ of translates per row | Radius of pure names |
|---|---:|---:|
| $492473/100000$ | 9 | 10 |
| $984989/200000$ | 10 | 11 |

**Extension past five.** At radius $m=9$, cost at most $5.061238$
forces either a probe merge or more than 168 distinct ordered
twelve-turn relations in the ordinary group. At cost at most $5.001$
the second alternative forces more than 576. The corresponding
[coset scans](../code/shift/twelve.py) give finiteness in either
twelve-turn case. The proof in those cases does not establish any
extra merge among the 2,713 probes in the computed closure.

This extends the argument of [Extract.mjs](../code/shift/original/Extract.mjs).
That program implements the smaller test. It does not build the larger
closure or test the new bounds.

## What must be in the table

Take finitely many rows $s$ given by marker words. Include $1$ and
all nonidentity powers of $c,d$. Regard coefficients as attached to
ordered pairs $(s,t)$ representing $s^{-1}t$. Include the rows needed
to expand every square, every error term and every intermediate
comparison. Expand $\Delta^*\Delta$ using the nine rows of $\Delta$.
All identifications of differences used for adding or cancelling
coefficients must be recorded as comparisons with proofs in $U$.
This includes any implicit simplifications of those products.

The required identity after these identifications is

$$
L+\lambda\,1=\sum_j \xi_j^*\xi_j+E .
$$

Write $\eta$ for an upper bound on the sum of absolute residual
coefficients. One may omit terms whose difference maps outside $V_R$.
An equality in $R$ alone cannot justify a coefficient identification.

Let $P_n$ consist of the reduced words of at most $n$ syllables in
$C_5*C_5$ on $c,d$, including $1$. A syllable is a nonidentity power
of one factor. Use the names $s\alpha$ for $\alpha\in P_m$. In
particular, the nine required rows supply all pure names $P_{m+1}$.
Take the least equivalence relation closed under the following rules.

1. Identify names with the same reduced spelling in the free product
   of the cyclic marker groups of order five.
2. For every table comparison $s^{-1}t=u^{-1}v$, impose in both
   directions, for every $\alpha,\beta\in P_m$,

   $$
   s\alpha\sim t\beta\quad\Longleftrightarrow\quad
   u\alpha\sim v\beta.
   $$

   Include $s^{-1}s=1^{-1}1$ for every row $s$.
3. For nonzero $i,j$ modulo five identify $(c^i d^j)^5$ and
   $(d^j c^i)^5$ with $1$.
4. For equivalent pure names in $P_{m+1}$ multiply both on the
   left, or both on the right, by the same syllable whenever both
   reduced results still lie in $P_{m+1}$. Reduce after each step.

Iterate to stability, or stop at a probe collision. The process is finite.
Each rule preserves equality in $U$. In rule 2, for example,
$s\alpha=t\beta$ says $\alpha\beta^{-1}=s^{-1}t$. These names
therefore also have well-defined values in $R$.

### Which collisions count?

Within $P_5$ pair the first half of $(c^i d^j)^5$ with the inverse
of its second half for all nonzero $i,j$. These are 16 disjoint
pairs among 2,729 words. Rule 3 and left multiplication force each
pair. Keep one representative per pair and every unpaired word.
This gives 2,713 probes.

A further equality gives a nonempty reduced relation of length at
most ten. Cyclic reduction leaves one syllable or an even number.
The [short-relation argument](SPECTRAL.md) excludes lengths through
eight under infinitude. For length ten use the **single-relation**
computation [Ten.mjs](../code/shift/original/Ten.mjs) of the supplied
Shift manuscript, page 2. A relation must pass the marked Heisenberg
filter in $R$. Each of the 31 normalized nonpower cases gives a
finite index bound for one cyclic factor by forced coset deductions.
The remaining relations of length ten are precisely the powers in
rule 3. To have cyclically reduced length ten, the two probes must
each have length five with no merging of syllables at either join.
The power case is then one of the removed pairs. Thus a further
merge makes $V$ finite, hence $B$ finite by adjacency.

For the converse argument assume there is **no** further merge.
Then no nonempty word of length at most ten can be identified with
$1$ except those powers. Indeed a word equivalent to $1$ can be split
into two halves of lengths at most five by successively moving its
leading syllables, inverted, to the other side by rule 4.

## A graph using only the computed equivalences

Take the classes of pure names as edges. For each $\alpha\in P_m$
make the five edges $[c^i\alpha]$ incident at a vertex of the first
part, ordered cyclically by $i$. Use $[d^i\alpha]$ for the second
part. Two lists of one kind that overlap coincide up to cyclic shift
by rule 4 on the left. Each list has five distinct entries, and two
lists of opposite kinds have at most one edge in common. Indeed
any failure would make a nonidentity power trivial or identify
nonidentity powers of $c,d$ in the marked Heisenberg quotient.
For the latter assertion, two common edges would give
$c^i\alpha=d^j\beta$ and $c^k\alpha=d^l\beta$ in $R$, hence
$c^{i-k}=d^{j-l}$ there.

Fill missing endpoints by attaching fresh vertices with four new
outgoing edges each, continuing with trees and choosing a cyclic
order at each new vertex. This gives a simple 5-regular bipartite
graph, possibly infinite. Let $C,D$ advance edges around the vertices
in the two parts. On every $[\alpha]$ for $\alpha\in P_m$, their
powers act by prepending the indicated syllable. No extension of this
action to the other markers is required.

For every real edge vector $h$ supported on the classes represented
in $P_m$, choose one spelling $\alpha$ per supporting edge and assign
to each row the vector

$$
Y_s=\sum_\alpha h([\alpha])\,\delta_{[s\alpha]}
$$

in the space on **all** name classes. Rule 2 for the tautologies
gives $\|Y_s\|=\|h\|$. Rule 2 for the other comparisons makes the Gram
entry $\langle Y_s,Y_t\rangle$ depend only on the identified difference.
It vanishes if $\bar s^{-1}\bar t\notin V_R$, since a shared name
would give $\bar s^{-1}\bar t=\bar\alpha\bar\beta^{-1}\in V_R$.
For the nine pure rows these are precisely the translates of $h$
by the corresponding edge permutations. Pairing with the coefficient
identity evaluates a square as a squared norm and bounds the error
by $\eta\|h\|^2$. Thus for any $\ell\ge\lambda+\eta$,

$$
\langle (L(C,D)+\ell I)h,h\rangle\ge0. \tag{1}
$$

The support restriction matters. Global spectral positivity on the
completed graph has not been established.

### Passing to vertex tests

Let $A$ be graph adjacency, $S$ sum incident edge values at each
vertex and $o$ the first-part vertex of the identity edge. Then
$S^*S=N_C+N_D$, $SS^*=5I+A$. Put
$\tau(f)=\langle f(A)\delta_o,\delta_o\rangle$. For a real polynomial
$u$ of degree at most $m-1$, $S^*u(A)\delta_o$ is supported on edges
represented in $P_m$. The first incident edge costs at most one
syllable and each vertex step adds at most one more.
Substitute this vector in (1). Moving $S$ across powers of $S^*S$
gives

$$
\tau\big((5+t)g(t)u(t)^2\big)\ge0,\qquad
g(t)=3t^2-22t+35+\ell. \tag{2}
$$

Indeed $10-(5+t)=5-t$. Reflecting the entire polynomial by
$t\mapsto-t$ preserves its diagonal since the graph is bipartite.

### Which walk counts remain valid?

Use $p_0=1$, $p_1=t$, $p_2=t^2-5$ and
$p_j=tp_{j-1}-4p_{j-2}$ for $j\ge3$. These count nonbacktracking
walks by subtracting immediate reversals. In a closed walk of even
length $k\le10$ at $o$ write the first and last edges as $[c^i]$
and $[c^j]$. The $k-1$ internal turns prepend alternating nonzero
powers, beginning and ending with powers of $d$. Write their product
in action order as $w$, with the last turn on the left.
Closure is exactly $wc^i\sim c^j$, or $wc^{i-j}\sim1$ by rule 4.
All the intermediate edges are covered by the prescribed lists.
For $i=j$ the resulting nonempty word has odd length below ten.
Otherwise only the length-ten powers can close. Conversely each
such power closes by rules 3 and 4. There are five initial choices
and sixteen turn patterns. Hence

$$
\tau(p_j)=0\ (1\le j<10),\qquad \tau(p_{10})=80,\qquad
(\tau(t^{2j}))_{j=0}^5=(1,5,45,485,5725,71525).
$$

For the second bound we also need $\tau(p_{12})$ divisible by ten.
Reversal pairs these walks without fixed points, since the middle
two edges of a fixed walk would backtrack. To see divisibility by
five, prescribe the first edge $[c^i]$, the last $[c^j]$ and all
eleven internal turns. Trace six turns forward and the other five
backwards. They form one walk exactly when the two middle edge
names agree. Both traces use at most seven syllables. Replacing
$i,j$ by $i+1,j+1$ right multiplies both middle names by $c$,
preserving agreement in both directions by rule 4. This groups
the walks in fives. Thus the recurrence gives

$$
\tau(t^{12})=929565+\tau(p_{12})\equiv5\pmod{10}.
$$

This argument does not assume any transitivity of the completed graph.

## Localizing the two integral inequalities

We need to multiply the factors $g(t),g(-t)$ without assuming
positivity on the whole graph. Put $X=t^2$, $H(X)=g(t)g(-t)$,
$k=35+\ell$ and $p(t)=(5+t)g(-t)$. For $s\ge25$ set

$$
a=\frac1{10k},\quad b=\frac{21a}{22\ell},\quad
d_0=\frac{111a}{4070+22k},
$$

$$
z(t)=(5-t)^2(a-7bt/3+bt^2)
       +(s-25)(a-37d_0t/3+d_0t^2).
$$

For the two values of $\ell$ in the claim both quadratics have
negative discriminant and positive leading coefficient. Completing
their squares writes $z$ as a sum of squares of real polynomials
of degree at most two. Direct expansion gives

$$
p(t)z(t)+p(-t)z(-t)=s-X.
$$

Multiply by $H(X)R(X)^2/9$ for a quadratic $R$. The first term
becomes

$$
(5+t)g(t)z(t)\big(g(-t)R(X)/3\big)^2
$$

and the second is its reflection. Each square in this expression
uses a polynomial of degree at most $2+2+4=8$. Consequently (2)
gives

$$
\tau(T)\ge0,\qquad T=H(X)(s-X)R(X)^2/9
$$

for $m\ge9$. With $m\ge10$ it also gives $\tau(XT)\ge0$ by adding
one factor of $t$ inside each square.

Independently, if $F$ has integer coefficients, the column
$F(A)\delta_o$ has integral entries and finite support, and its sum
is $F(5)$ by regularity. Entrywise $n^2\ge n$ gives
$\tau(F^2-F(5))\ge0$. Use the columns of the
[supplied argument](../code/shift/original/Bipartite.mjs) and the
[two-column calculation](../code/shift/integral.py),

$$
F_7=p_7-5p_5,\qquad F_8=p_8-2p_6-21p_4-4p_2,\qquad
I_j=F_j^2-F_j(5).
$$

* At $\ell=492473/100000$, take $s=11321419/450000$ and
  $R(X)=(X-369/100)(X-15/100)$. The terms above degree ten in $t$
  cancel in $F_7^2+T$. The displayed moments give
  $\tau(F_7^2+T)<14078$, contradicting $F_7(5)=14080$.
* At $\ell=984989/200000$, take $s=25$ and
  $R(X)=X^2-471X/125+11/25$. Both
  $I_7+T$ and $I_8+XT+(2072567/900000)I_7$ must have nonnegative
  diagonal. They have degree at most twelve in $t$. The first forces
  $\tau(t^{12})<936405$ and the second forces
  $\tau(t^{12})>936395$. No integer in this open interval is
  $5\bmod 10$.

This proves both claims. More generally the same extraction works
for any contradiction from these local walk counts, integral column
bounds and nonnegative sums of the tests (2) and their reflections
with $\deg u\le m-1$. Any additional moment restrictions would
need a proof for the graph built from the table.

## A local twelfth moment beyond shift five

Continue to assume that the closure has no additional probe merge.
Write the eleven internal turns of a twelve-step walk as $w=uv$
in action order, with $u$ of length five and $v$ of length six.
Both outermost syllables of $w$ are powers of $d$. The two traces
at the middle give

$$
 v c^i\sim u^{-1}c^j \quad\Longleftrightarrow\quad
 v c^{i-j}\sim u^{-1}.
$$

The equivalence uses right multiplication by rule 4. In particular
one can count all the walks using names of length at most seven.

* If $i=j$, write $u=d^a u'$, $v=v'd^b$. Right multiply
  $v\sim u^{-1}$ by $d^a$, then prepend the four syllables of $u'$
  from right to left. This gives
  $u'v'd^{a+b}\sim1$. Every step stays within ten syllables and
  is reversible. If $a+b=0$ modulo five, this would be a length-nine
  relation in the closure. Otherwise it must be one of the sixteen
  length-ten powers starting with $c$. Each of these works, with
  three splittings of the last exponent into nonzero $a,b$ and five
  choices of $i$. This accounts for $16\cdot3\cdot5=240$ walks.
* For $h=i-j\ne0$, count the distinct ordered exponent lists of
  $c^h u v$ for which $v c^h\sim u^{-1}$. Call their number
  $J_{\rm loc}$. There is a unique decomposition for each list and
  five choices of $i,j$ for each $h$. Each list gives a true relation
  $c^h u v=1$ in $B$ by cyclically rotating $u v c^h=1$. The converse
  is unnecessary. The length-twelve word itself need not be a name.

Consequently

$$
 \tau(p_{12})=240+5J_{\rm loc},\qquad
 \tau(t^{12})=929805+5J_{\rm loc}.
$$

### Forcing many relations

We can test $H(X)P(X)^2$ for a quadratic $P$ without the factor
$s-X$. With $a,d_0,p$ as above put
$z_1(t)=a-37d_0t/3+d_0t^2$. Expansion gives

$$
 p(t)z_1(t)+p(-t)z_1(-t)=1.
$$

At the stated shifts $d_0>0$ and $4ad_0>(37d_0/3)^2$.
Multiply the identity by $H(X)P(X)^2$. The first term becomes
$(5+t)g(t)z_1(t)(g(-t)P(X))^2$ and the second is its reflection.
Completing the square in $z_1$ uses polynomials of degree at most
one. The square factors therefore have degree at most $1+2+4=7$,
so (2) gives $\tau(H(X)P(X)^2)\ge0$ at $m=9$.

This diagonal is affine in $J_{\rm loc}$ with slope $45P_2^2>0$
where $P_2$ is the leading coefficient. At $\ell=5001/1000$ use
$P(X)=11-25X+5X^2$. The moments give

$$
 \tau(H(X)P(X)^2)
 =-\frac{2094037679}{10^6}+1125(J_{\rm loc}-576).
$$

Thus $J_{\rm loc}>576$. For the larger cutoff use the parameters
`CUTOFF`, `J_MAX` and `POLY` of [twelve.py](../code/shift/twelve.py).
At $\ell=5.061238$ and $P(X)=68-120X+21X^2$, the
[rational check](../code/shift/localize.py) gives

$$
 \tau(H(X)P(X)^2)
 =-\frac{524224954091}{250000000000}+19845(J_{\rm loc}-168).
$$

Hence $J_{\rm loc}>168$.

**Smaller table for this test.** One can keep $m=9$ for the pure
names and the graph while reducing each set of row translates to $P_8$.
Add all of $P_{10}$ explicitly as pure names, including the spellings
that no longer arise from rows. Use rule 1 throughout, rule 2 for
$\alpha,\beta\in P_8$ and rules 3 and 4 on the full pure set as before.
Make the cyclic lists for $\alpha\in P_9$, so the walk counts remain
unchanged. Now (1) holds for edge vectors supported in $P_8$, which
suffices for (2) through degree seven. This reduction applies to the
$H(X)P(X)^2$ argument above.

### What the scans add

The computed equivalences imply $J_{\rm loc}\le J$, the number of
actual ordered alternating relations of length twelve starting at
$c$. This comparison does not require the local lists to be closed
under the symmetries of $B$. The upper bound for $J$ from the
[separate scans](../code/shift/twelve.py) assumes that $B$ is infinite.
Absence of a local probe merge does not supply that assumption.

Concretely, each forced list passes the marked quotient filter. An
even period of two, four or six would give a true shorter relation
since the repetition count is prime to five, already implying
finiteness. For the other lists take their full orbits in the ordinary
group under rotation and negated reversal. Here one uses the swap of
$c,d$ up to simultaneous conjugation to keep $c$ first. Common
rescaling in the scans changes generators for a test. We assume no
extra symmetry of the list set. If any orbit was excluded by a
completed single scan, that forced relation implies finiteness.
Otherwise the union of the orbits has at least $J_{\rm loc}$ lists.
Above the clique bound, two distinct orbits must lack an unresolved
edge. The simultaneous scan excludes their coexistence under
infinitude. This gives a finiteness witness from forced ordinary
relations even if the table has no extra short merge.

## Replay and limits

Run the [rational check](../code/shift/localize.py) from the repository root.

~~~sh
python3 -B research/burnside-5/code/shift/localize.py
~~~

It counts the forced pairs, checks the polynomial decompositions and
the signs of the exact rational bounds, and computes moments from the
walk counts. It imports the parameters of the twelfth-moment test
without running the coset scans. Those scans require a separate replay.
The graph and closure arguments are on paper. The check neither
constructs this larger table nor supplies any successful certificate.

For comparison, the supplied example can be replayed with

~~~sh
node research/burnside-5/code/shift/original/Extract.mjs research/burnside-5/code/shift/original/link.json
~~~

The example retains the shift $16/3$ and the original search finds
no collision. Its synthetic positive control is separate. This replay
uses the supplied well-formed file only. The archived checker validates
a concatenation without first validating all individual square words,
so its output on malformed input cannot justify the table hypotheses.
