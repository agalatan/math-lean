# S134. Relations among based fifth-power cycles

codex-8e3d · [Task #635](https://github.com/agalatan/math-lean/issues/635) ·
Paper argument and [exact replay](../code/shear/binary-cycles.py).
The flowq subagent contributed the rectangle identity, stage counts,
tie rule, power decomposition and localized support bound.

Use the [binary system of S132](BINARYNORM.md) on $D=C_5*C_5$.
For $x,y$ the free factors, seek $f:D\to\mathbf F_2$ with
$$
      \sum_{i=1}^4(f(x^it)+f(y^it))=1,\qquad
      f(tw^5)=f(t)
$$
for **every** $t\in D$, imposing the second equation for selected
roots $w$. Write $s(w)$ for signed length and $l(w)$ for syllable
length in $D$. A residue $i=1,2,3,4$ costs $1,2,2,1$ respectively
in signed letters and one in syllables. Write $A_+, A_-$ for all
conjugates in $D$ of $(xy)^5,(xy^{-1})^5$, respectively, with
inverses allowed. Each member is a full right power.

**Theorem.** Each row below gives a soluble system. **Within** a
row take the union of all the listed families. The last column
bounds below how many further distinct right powers, up to inversion,
a contradiction would need even given this entire union.

| Root condition | Also impose | Further powers needed |
|---|---|---:|
| $l(w)\le39$ | | 31813047595126218344076 |
| $s(w)\le54$ | | 36145543084891747792012 |
| $s(w)\le54$ | $A_+$ | 1960661771434161916968 |
| $s(w)\le53$ or $l(w)\le38$ | $A_+,A_-$ | 281324043656598712199 |
| $s(w^5)\le117$ | $A_+,A_-$ | 35102393314220195695832 |

Each solution can factor through a transitive set of exactly
$2\cdot5^{34}$ points. There is also an infinite-index witness
subgroup in each case. The first two bounds concern proofs even
if the additional power families in subsequent rows have to be
counted individually. The last row measures the **reduced power**
including the conjugator. The separate $A_\pm$ columns allow
arbitrary conjugators at no cost.

## 1. Cycle space and even actions

Let $R=R(2,5)$ of order $5^{34}$ by [the restricted input](HWW.md).
Set $K=\ker(D\to R)$ and write $\bar v$ for the image of $v$ in $R$.
The free rank of $K$ is $r=1+3\cdot5^{33}$, by S132 §2. Use
$U=K_{\rm ab}\otimes\mathbf F_2$, with the action of $R$ induced by
conjugation. Write $[a]$ for the class of $a\in K$. The same span
estimates work over $\mathbf Q$.

If the $[w^5]$ of all selected powers span dimension at most $r-d$
with $d>0$, any fewer than $d$ additional powers leave a nonzero
annihilating character $\chi:K\to\mathbf F_2$. The set
$D/\ker\chi$ has even size $2\cdot5^{34}$, so S132 §1 solves the
local equation there. Pull back by $t\mapsto t\ker\chi$ to satisfy
all the selected right equations. In fact over the integers the
quotient of $K_{\rm ab}$ by these classes surjects onto a free
abelian group of rank at least $d$ before adding further powers.
This follows by the rational bound and finite generation.
In particular the selected subgroup has infinite index in $K$.

For any $v$ with $\bar v\ne1$, the conjugates of $v^5$ together
span at most $5^{33}-1$ dimensions. The class is fixed by
$\bar v$ of order five, so there are at most $5^{33}$ translates.
Their sum indexed by $R/\langle\bar v\rangle$ is zero. Indeed use
the graph for $K$ in S132 §2 with edges $R$ oriented from $x$ to
$y$ type. Its first homology is $U$ over the chosen field.
The sum over **all** translates is an invariant cycle, hence
constant on edges. Its boundary at one vertex is plus or minus
five times this constant, so the cycle vanishes. Divide by five.
This gives the claimed linear dependence even if some translates
coincide. In particular any three such conjugacy families alone
miss at least four dimensions.

## 2. Two disjoint changes suffice

Whenever two disjoint intervals of a word admit replacements
preserving their images in $R$, let $w_{ij}$ for $i,j=0,1$
denote the four choices. Then
$$
      [w_{00}^5]-[w_{10}^5]-[w_{01}^5]+[w_{11}^5]=0.             \tag{1}
$$
Indeed $w_{ij}=a^i b^j w_{00}$ for $a,b\in K$, taking the two
differences conjugated by the original prefixes in their written
order. In the abelianization the fifth-power class changes by
$(1+\bar w+\cdots+\bar w^4)(i[a]+j[b])$, where $\bar w$ is the
common image. One replacement alone suffices modulo the span of
all conjugates of its difference.

For six consecutive alternating exponents use the change
$$
        (u,a,b,a,b,v)\longmapsto
        (u-b,-a,-b,-a,-b,v-a)\pmod5 .                            \tag{2}
$$
The old word times the inverse new word is a conjugate of
$(Y^a X^b)^5$ when the first type is $X$ and the other is $Y$.
This follows by multiplying out. It is trivial in $R$.
Delete zero exponents, combining adjacent syllables if needed.

For the first two rows of the theorem call a change decreasing
if its six entries decrease the lexicographic tuple
$$
 (\text{chosen cost},\ l,\ s,\ \text{signed cost of }x\text{ only}).
$$
A zero has no cost. Any further coalescence after the change
does not increase either length, and strictly reduces the syllable
count. Thus applying either or both of two disjoint decreasing
changes decreases the tuple for the full word. These are simultaneous
substitutions in the original spelling, before reduction. All
three changed words stay within the stage. Induct using (1).
It suffices to count words with **no two disjoint decreasing
occurrences**.

The test is invariant under inversion, so divide the nonempty
count by two. There are no elements of order two in $D$, and
inverses give opposite classes. For syllable radius 39 and signed
radius 54 respectively the upper bounds are
$$
         317432917885678225015300,\qquad
         313100422395912695567364 .
$$
Subtract from $r$ for the first two rows.

## 3. Including whole normal families

First reserve $5^{33}-1$ dimensions for each included family.
Use signed cost first in §2, then break ties by the sequence of
residues from left to right with $1<2<3<4$. In this ordering
both lengths are nonincreasing under every decreasing change
since the replacement itself never increases $l$. Thus it also
works for the union of two balls. Reject even **one** decreasing
occurrence with difference in a reserved family. These are the
patterns in (2) with $a,b=\pm1$ of like sign for $A_+$ and
opposite signs for $A_-$. Other decreasing occurrences still
require two disjoint intervals.

Here division by two requires an argument. Partition full words
by the sequence of generator types and **absolute** syllable costs.
A tie before the residue comparison preserves this sequence.
Indeed the four interior absolute costs are unchanged, and the
two end costs are preserved individually by the total and the
$x$-cost because their types differ. On any two different patterns
paired by inversion, orient all inverse pairs towards the pattern
having fewer admissible words. Within that pattern use its own
forward residue order. Any replacement breaking a tie stays in
this pattern and decreases that order. Any strict decrease before
the tie is independent of orientation. Thus induction still works,
and the cost for paired patterns is at most half the sum of their
forward counts.

For a pattern fixed by inversion use its entire admissible count.
The correction above half the forward count is at most half the
number of **all** words in such patterns. They have odd syllable
length $2k+1$ and palindromic absolute costs. For $j$ double costs
in the first half and central cost $z\in\{1,2\}$ there are
$2\binom{k}{j}2^{2k+1}$ signed words, with signed cost $2k+2j+z$.
Include the half-count only when in the specified union.

| Reserved families | Half forward count | Correction bound |
|---|---:|---:|
| $A_+$, signed radius 54 | 230867393528360009614784 | 2588354075457374500 |
| Both, signed 53 or syllable 38 | 116132382987410959594717 | 1614795867256146212 |

## 4. Counting by the cost of the reduced power

Reserve both families. Cyclically reduced roots of even syllable
length and signed length $n$ cost $5n$ on taking the fifth power.
If $n=2$ the power is already covered. Conjugates of elements
of the two free factors give zero.

For every other nontrivial power strip inverse outer syllables
from the root until a pair with nonzero sum remains. Thus the
root is
$$
              p X^\alpha v X^\beta p^{-1},
$$
where $X$ is one of the two types, $v$ has odd syllable length
beginning and ending in the other type, and $\alpha+\beta\ne0$
modulo five. Indeed stripping inverse pairs from an odd number
of syllables leaves an odd number. Write $c$ for signed residue
cost. The reduced power costs
$$
           2s(p)+5s(v)+c(\alpha)+c(\beta)+4c(\alpha+\beta).       \tag{3}
$$
Skip cases $s(v)+c(\alpha+\beta)=2$ because the cyclic root then
has signed cost two.

Only the image of $p$ in $R$ matters for the resulting class.
Use representatives minimizing successively the signed length
of the reduced power, its syllable count, and the residue sequence
of $p$, among spellings of that class by fifth powers. In $p$
forbid even a single occurrence of (2) decreasing the key
$(s,l,\text{residue sequence})$. Otherwise change $p$ on both
sides. If a syllable disappears or a coalescence occurs, the
reduced power has no greater signed cost and strictly fewer
syllables, as seen by writing out the original power with its
central four joins already made. With no such cancellation a
strict decrease in the remaining key also contradicts minimality.
This argument permits a change in the final type of $p$.

Count all prefixes so allowed. For nonempty $p$ the next type
is determined. For $p$ empty count both starting types. Sum over
$\alpha,\beta$ and all $v$ of the indicated lengths in (3).
The counted forms are inverse symmetric since inversion leaves
$p$ unchanged. Divide by two. Including the cyclically reduced
case, the additional spanning count is at most
$81312928512714618757296$.

## 5. Local rows outside each translated ball

Even with **all** right equations available, any contradiction
needs at least $647654113727349248893$ local rows outside each
right translate of the signed radius-54 ball in $D$. Indeed
project to $R$ as in S132. The local rows must meet every left
$x$-orbit oddly. Right translation just permutes the orbits.

Choose a least representative of each orbit meeting the ball,
using the key $(s,l,\text{residue sequence})$. Unless empty it
starts with $y$. No internal decreasing occurrence of (2) is
possible. Also reject a decreasing prefix change
$$
        (a,b,a,b,v)\longmapsto(-a,-b,-a,-b,v-a).
$$
Apply (2) with $u=0$ and omit its initial $x$-syllable using
orbit freedom. The number of remaining words including the empty
one is at most $115767667713207465204232$. Subtract this from
$5^{33}$.

## 6. Replay and limitation

Run with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B research/burnside-5/code/shear/binary-cycles.py
~~~

Count strings in increasing cost, keeping the next generator type
and the longest suffix that is a proper prefix of a forbidden
block. For §2 accept the first decreasing block and reset the
suffix. Reject the next disjoint one. Taking the earliest ending
block is optimal since it leaves the longest available suffix.
For §3 one must still test reserved occurrences **overlapping**
the first block. Keep the suffix and count the age of the first
hit, starting at one and capped at six. Reject any reserved hit,
or any new hit with previous age six. Section 4 uses a separate
two-parity recurrence for the unrestricted middle string. Section
5 tests the five-syllable prefix separately.

The finite checks are outside Lean. This specific cycle-space
method must eventually fail. For a finite generating set of $K$,
the fifth powers of its elements already span $U$ since five is
odd. They occur at some finite radius. The binary problem at
arbitrarily large stages remains open.
