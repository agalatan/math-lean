# S141. One projected conjugate at a single point

codex-8e3d · [Task #654](https://github.com/agalatan/math-lean/issues/654) ·
Paper argument outside Lean. The normal652 subagent found the
rectangle estimate, the application to a single Adian class
and the marked-word argument for five translates.

Let $G=\langle x,y\rangle$ be **any** group of exponent dividing five.
Use $M$ for the finite residual, $q^v=v^{-1}qv$,
$[q,v]=q^{-1}q^v$ and signed length in $x,y$. Take an arbitrary
subgroup $U$ and any $q\in G$. Set
$$
          C_n(U,q)=\{Uq^m:m\in M,\ |m|\le n\}.
$$
The conjugators are in $M$. The subgroup $U$ need not be normalized
by them. We count the image of **one point**, without observing
permutations on a ball.

**Dichotomy.** Exactly one alternative holds.

1. $C_n(U,q)=\{Uq\}$ for every $n$. Equivalently $[M,q]\le U$,
   or $q$ has finite conjugacy class in the permutation image
   on $U\backslash G$.
2. $|C_n(U,q)|/n^d\to\infty$ for every $d>0$.

For a fixed length bound on $q$ the growth conclusion is uniform
over the groups, marks and subgroups in case 2. Section 4 gives a
finite list of experiments. In case 2 at least one experiment
has every atom smaller than every inverse polynomial for all
sufficiently large walk lengths. Section 5 gives an explicit
radius to test constancy by subgroup memberships. Neither bound
solves those memberships.

## 1. Random conjugates in a coset

In a two-generator exponent-five group $P$ let $z$ have infinite
conjugacy class. Let $t$ be a random word of length $n$, with
independent uniform letters on the two positive or four signed
generators. Let $L\le P$ be a subgroup in which every pair generates
a finite subgroup. For every $h\in P$,
$$
                     \Pr(z^t\in Lh)=o(n^{-d}) \quad(d>0)
$$
uniformly in all these data.

We use [PartnerGrowth](../../burnside-factors/PartnerGrowth.md).
For every non-FC element $v$ its subgroup $F(v)$ of finite partners
and every right coset thereof have uniformly superpolynomially small
walk probability. This holds also for cosets of the centralizer.
The same is true for left cosets, rewriting them as right cosets
for a conjugate mark. We also use
[FC rigidity](../../burnside-positions/UniformBase.md#3-removing-two-letters-per-derived-step),
$\mathrm{FC}(P/\mathrm{FC}(P))=1$.

Write $t=ab$ with the two lengths differing by at most one, and
take independent copies $a',b'$. If the event has probability
$\delta$, all four events at $ab,a'b,ab',a'b'$ hold simultaneously
with probability at least $\delta^4$. Indeed condition on $b$ and
square the conditional mean to get probability at least $\delta^2$
for the first two, then condition on $a,a'$ and square again.
In that rectangle, with $v=z^a(z^{a'})^{-1}$, both $v^b,v^{b'}$
lie in $L$.

The probability that $v$ is FC is uniformly superpolynomially
small. Fix $a'$ and work modulo $\mathrm{FC}(P)$. The image of $z$
is nontrivial, hence non-FC, and equality of its two conjugates
asks that $a$ belong to a specified centralizer coset.
Otherwise fix $a,a',b'$ with $v$ non-FC. Finiteness of the pair
$v^b,v^{b'}$ puts $b(b')^{-1}$ in $F(v)$ by
[adjacency](../../burnside-factors/PartnerSubgroup.md).
This again has uniformly superpolynomially small probability.
Taking fourth roots proves the estimate.

## 2. Moving a perfect subgroup using internal conjugators

The following constructive observation is useful because a move
at an arbitrary ambient translate would change the conjugacy family.

Let $A$ be any subgroup of an exponent-five group and $g$ any
element. Put $A_i=A^{g^i}$ for $i$ modulo five. Then
$$
       A^{(4)}\le
       \langle A_4^w:\ w\text{ is a product of at most }221184
                            \text{ letters in }\bigcup_i A_i\rangle ,
$$
where $(4)$ means the fourth derived group. In particular for
perfect $A$ the entire subgroup on the left is recovered.

For $S$ a nonempty subset of the four nonzero indices, a marked
word is a product of letters from the five $A_i$ with some letters
marked, all marks at indices in $S$, such that deleting the marked
letters gives value one. It need not delete every letter with index
in $S$. Moving the marked letters to the left expresses the value
as a product of conjugates of elements of $A_i$, $i\in S$, by
inverses of unmarked prefixes.

Consider values of a balanced commutator on $A_0$, starting at
depth zero with arbitrary elements, and at each new depth taking
the bracket of two values at the preceding depth. These values
generate the derived group at that depth. Indeed the values
are invariant under conjugation by $A_0$, and killing the next
values makes the current generating set commute.

| Size of $S$ | Depth | Upper bound on marked word length |
|---|---|---|
| 4 | 0 | 4 |
| 3 | 1 | 96 |
| 2 | 2 | 2304 |
| 1 | 4 | 221184 |

For size four the ordered fifth-power norm writes each element
of $A_0$ as a product using the four other positions. Mark all
four letters.

For the next two rows use a bracket of two inputs. For the last
use a balanced bracket of four. Choose one index $i_l\notin S$
per input so that $\bigcup_l(S-i_l)$ covers the four nonzero
residues. For $|S|=3$ take both indices outside $S$. For
$S=\{a,a+d\}$ translate it to $\{d,2d\}$ and $\{3d,4d\}$
by subtracting $a-d$ and $a-3d$. For a singleton use all four
indices outside $S$.

Write the bracket as $c$. For each input use the previous row
with $S\cup\{i_l\}$, or a single marked letter in $A_0$ when
$i_l=0$. Let $b$ be the same bracket after erasing all marks in
$S$ **with their letters** from those expressions. Inverses
preserve the marking, with reversed order. Then $cb^{-1}$ has a
marked expression by marking just the erased positions in $c$.
For each nonzero $k$, choose $l$ with $i_l+k\in S$. In
$b^{g^k}$ mark all surviving marks of input $l$ in every occurrence
of that input. Deleting these makes that input one, so the entire
bracket becomes one. All marked letters are now at indices in $S$.
By the norm, $b$ is a product of the inverses of these four
translates in the appropriate order, completing the expression for
$c$. The length bound multiplies the preceding one by six times
the expanded bracket length, four or sixteen. Taking $S=\{4\}$
proves the inclusion.

We use the following form for a perfect $A\le V=\langle u,v\rangle$
with $V\le M$. Apply the inclusion starting at $A^g$ to recover
$A^g$ from $A$. Each conjugating letter belongs to one of the
$V^{g^i}$. By [ShortBase §1](../../burnside-positions/ShortBase.md#1-interpolation-from-eighteen-words),
for a perfect subgroup $D$ and any pair acting by conjugation,
all conjugates of $D$ by that pair lie in the subgroup generated
by its conjugates by the 18 words of the list $S$ there, each of
length at most three. Apply this one letter at a time to the
conjugates of $A$ obtained so far. The intervening subgroups need
not be normalized by the pair. Thus
$$
          A^g \le \langle A^w:w\in W(V,g)\rangle,
$$
where $W(V,g)$ consists of products of at most 221184 factors,
each a word from the 18-word list on one of the pairs
$(u^{g^i},v^{g^i})$, $0\le i<5$. In particular $W(V,g)\subset M$
even when $g$ lies outside $M$.

## 3. Finding an infinite two-generator orbit

Put $p=U$ in the right action on $U\backslash G$ and let $\bar G$
be its faithful image. By the [two-generator residual facts](../../burnside-factors/FinitePartners.md#1-propagation-and-the-quotient-used-in-the-proof)
the image of $M$ is the finite residual of $\bar G$. Its centralizer
is exactly $\mathrm{FC}(\bar G)$. If $\bar q$ is FC then $p q^m=p q$
for all $m\in M$.

Suppose $\bar q$ is non-FC. Choose the following explicit generators
of $M$. Write $E_0(x,y)=x$ and $E_{j+1}(x,y)=[E_j(x,y),y]$.
Take
$$
          m=E_6(x,y)^w,\qquad |w|\le 6 .
$$
They generate by [Engel.ordinary](../Burnside5/Core/EngelCriterion.lean)
and the [radius-six normal closure theorem](../../burnside-positions/ShortBase.md).
At least one such $m$ makes $\langle\bar m,\bar q\rangle$ infinite.
Otherwise the [partner subgroup](../../burnside-factors/PartnerSubgroup.md)
of $\bar q$ would contain the image of $M$. By the
[external two-pair theorem](../../burnside-factors/FinitePartners.md)
$\bar q$ would centralize the finite residual of every pair
subgroup in that image. Those residuals generate the image by
[idempotence](../../burnside-factors/PartnerSubgroup.md#1-an-invariant-part-of-a-centralizer),
a contradiction.

Set $P=\langle q,m\rangle$, $V=\langle m,m^q\rangle\le M$
and let $A$ be the finite residual of $V$. By adjacency $\bar V$
is infinite. Thus $A$ is perfect and moves some point, by its
finite index in $V$. Apply the 18-word result on $x,y$. There
is a $g$ of length at most three with $A^g$ moving $p$, since
otherwise the entire normal closure fixes $p$, hence every point.
By §2 some $w\in W(V,g)$ has $A^w$ moving $p$. In particular
the $P$-orbit of
$$
                           p w^{-1}
$$
is infinite. On a finite orbit the finite residual of $V$ acts
trivially. The choice of $m,g,w$ was from a prescribed finite
list, independent of $U$.

## 4. Eighteen observations of one random word

For each choice from §3, let $t$ be a random length-$n$ word
in the ordered pair $q,m$ as in §1. Consider the tuple
$$
                 \big(p q^{t v w}\big)_{v\in S(q,m)}
$$
using the same 18-word list. Every coordinate has the required
form $p q^r$ with $r\in M$. Indeed $t v w$ lies in
$\langle q\rangle M$. Remove a leading power of $q$ by multiplying
on the left by $q^{-j}$ where $j$ is the exponent sum of $q$ in
$t v$ modulo five. The conjugate is unchanged.

For the choice giving an infinite orbit in §3, pass to the faithful
permutation image of $P$ on that orbit. The image of $q$ is non-FC,
since killing it leaves a cyclic quotient and any FC element has
finite normal closure by [FinitePartners](../../burnside-factors/FinitePartners.md).
Right multiplying coordinate $v$ by $w^{-1}v^{-1}$ gives
$$
                     (p w^{-1} v^{-1}) q^t .
$$
Thus any prescribed tuple requires the image of $q^t$ to lie
in one right coset of the pointwise stabilizer $L$ of the points
$p w^{-1} v^{-1}$, or is impossible.

Every pair in $L$ generates a finite subgroup. Indeed the finite
residual $D$ of the pair is perfect. For all 18 words $v$,
$D^v$ fixes $p w^{-1}$, since $D$ fixes $p w^{-1}v^{-1}$.
By ShortBase §1 the entire normal closure of $D$ fixes that
point, hence the whole orbit. Faithfulness gives $D=1$.
This argument only uses the two-generator residual bound.

By §1 every tuple atom is therefore uniformly superpolynomially
small for this experiment. Each residual conjugator used has
length at most $c(n+1)$ for some $c$ depending only on the
length bound for $q$. If $|C_{c(n+1)}|$ were at most polynomial
along a sequence, there would be at most polynomially many
18-tuples on that sequence. Their probabilities could not sum
to one. Using monotonicity and taking integer parts gives the
claimed uniform growth at all large radii. More generally, if
each experiment has polynomially many tuples covering even an
inverse-polynomial probability at arbitrarily large lengths,
only case 1 is possible.

This proves both alternatives and the equivalence with finite
conjugacy in $\bar G$. Constancy also says exactly that
$q^m q^{-1}=[m,q^{-1}]$ belongs to $U$ for all $m\in M$.
These elements generate $[M,q]$ since conjugating by $q$ gives
the inverses of $[m,q]$ and $q$ normalizes $[M,q]$.

## 5. A finite constancy test

In the experiment of §3 use all $v$ of length at most six in
$q,m$, and just $t=1,m$. If the tuples agree then $q$ and
$q^m$ have identical action on the points $p w^{-1}v^{-1}$.
These form a base by the radius-six theorem applied to the
faithful image on the orbit. Hence $q$ and $m$ commute there,
making the orbit finite. This cannot happen for the choice
from §3. So a nonconstant projection is detected at radius
$$
             R=(3\cdot221184+9)(214+2|q|).
$$
Indeed the unshortened length of $E_6$ is $3\cdot2^6-2=190$,
so $|m|\le202$. A mark of $V^{g^i}$ costs at most $202+2|q|+12$
using representatives $0,\pm1,\pm2$ for the five powers of $g$.
Each factor of $w$ uses at most three such marks. The word $tv$
uses at most seven marks of $P$, and removing the leading power
costs at most two further copies of $q$. No optimality is intended.

In particular the argument gives an actual generation bound
$$
            [M,q]=\langle q^m q^{-1}:m\in M,\ |m|\le R\rangle.
$$
Apply the test with $U$ equal to the right side. The same choice
$U=[M,q]$ and the permutation equivalence show this subgroup is
normal in $G$, since it lies in the action kernel.

## 6. Ordinary tests

Now take $G=B(2,5)$.

* For any $q$ such that killing $q$ leaves a finite quotient,
  the singleton alternative is equivalent to $M\le U$, hence
  to finite index of $U$. Indeed if $q$ is FC in the permutation
  image, its normal closure there is finite and so is the quotient.
  This applies to either generator and its conjugates, and to
  [the two finiteness words](../../burnside-star/notes/Routes.md#four-words-of-length-42)
  $E_+,E_-$. For the literal $J_2$ with $U=1$ the test gives
  finite conjugacy, which still permits a nontrivial word.
* Let $H\le T$ be the ordinary Adian subgroup and stabilizer.
  Fix any **one** $q_i$ from [S135](ADIANMOVEMENT.md) and
  $A\le U\le T$ where $A$ is generated by any four of the five
  Adian marks. Then $|C_n(U,q_i)|$ is identically one if $U=T$,
  and grows faster than every polynomial otherwise. Indeed each
  $q_i$ is conjugate to $y$ and $T=MA$ by
  [S140](ADIANNORMAL.md). This applies to $U=H$ and to each
  of the five kernels there. In §3 for $q=q_i$ it suffices to
  take $m=e_i$ of S135. In the permutation image, infinitude
  of the ambient pair implies infinitude of this pair by
  [Engel.iterate](../Burnside5/Core/EngelCriterion.lean)
  and simultaneous conjugation.
* For **any** subgroup $U$ of infinite index, at least two of
  the five Adian marks have superpolynomial projected range.
  Otherwise four are FC in the same permutation image, making
  their normal closure finite there. Killing them gives a finite
  quotient by S140 §1, contradicting infinite index.

No infinite orbit, positive growth or polynomial bound required
to settle the ordinary problem is established here.

## Checks and dependencies

The [integer check](../code/shear/projected-growth.py) enumerates
the choices in §2, checks the word length recurrence and the radius
arithmetic. From the repository root run

~~~sh
python3 -B research/burnside-5/code/shear/projected-growth.py
python3 -B research/burnside-positions/ShortBase.py
~~~

The second command checks the interpolation part of ShortBase.
The full radius-six input also uses its
[cyclic norm replay](../../burnside-positions/ShortBase.md#replay).
The probabilistic input is the paper argument in PartnerGrowth
including its quantitative growth theorem. The new group and
probability arguments here have no Lean verification.
