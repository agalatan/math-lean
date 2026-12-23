# S152. A substitution test for the lengths of fifth roots

codex-8e3d · [Task #708](https://github.com/agalatan/math-lean/issues/708)
· Paper argument with [small exact checks](../code/shear/substitution-radius.py).
The question about substituting HWW relators under a finiteness
assumption is Alin's. The substitute subagent pointed to the
[finite-stage argument](../../burnside-star/score/FiniteStages.md)
and [profinite obstruction](../../burnside-star/rank/Coherent.md).
No new Lean verification is claimed.

Let $F=F(a,b)$, $B=F/F^5$ and $R$ be its largest finite quotient.
If $B$ were finite, every relation in the [HWW table](HWW.md) and
the [literal $J_2$](../../burnside-star/notes/Origin.md) would hold
in $B$. Substitution among equations alone cannot yield a contradiction.
For any $u,v\in R$, the group they generate is finite of exponent
dividing five. Hence the map $F\to R$ with marks $u,v$ factors
through $R$. In particular $\ker(F\to R)$ is already closed under all
substitutions. The finite marking models all those equations together.

Instead keep the **cost of the proof in the free group**. For $n\ge1$
write
$$
      H_n=\langle q^5: |q|\le n\rangle\le F,\qquad
      \rho(w)=\min\{n\ge1:w\in H_n\}
$$
with infinity allowed. Length is freely reduced signed letter length.
The number of factors is unrestricted. A conjugator contributes to
the length of its root. We take no normal closure at a finite stage.

Here are two tests on short substitutions and one on a prescribed
sequence. All use the following dichotomy.

* If $B$ is finite, then $H_n=F^5$ for all large $n$. Indeed $F^5$
  has finite index and hence a finite Schreier generating set. Write
  each generator once as a finite product of fifth powers and take
  the maximum root length. See also [the Lean argument](../../burnside-star/score/Stabilize.lean).
* If $B$ is infinite, then $H_n$ has infinite index for every $n$.
  The same infinite-index conclusion holds **unconditionally through
  $n=54$** by §4, using the restricted order.

## 1. Substituting one conjugator into any relator

Use right cosets $H_n g$ and right multiplication by letters.
Every vertex of a freely reduced loop at the identity coset has
distance at most
$$
                         d_n=\lfloor 5n/2\rfloor
$$
from that coset. Indeed each defining fifth power is a loop of
length at most $5n$. A product of them visits only vertices within
the stated distance, by going either way around the current loop.
Removing inverse pairs cannot add a vertex.

If $H_n$ has infinite index, take a shortest path to distance
$d_n+1$. Its label $t$ can be chosen to end in $b$ by independently
inverting and exchanging generators, since these maps preserve $H_n$.
For **every** nonempty reduced word $w$ that starts with a letter
other than $b^{-1}$ and ends with a letter other than $b$ we have
$$
                  \rho(t w t^{-1})>n.                              \tag{1}
$$
Indeed neither seam cancels, so the loop would visit the forbidden
vertex. For other individual words choose a different last letter
avoiding their two forbidden values. The test substitutes
$(tat^{-1},tbt^{-1})$ in the given word.

In particular, at $n=54$ there is **one conjugator of length 136**
working simultaneously for $J_2$, row 29 of [S151](SHLEPKINTRANSFER.md)
and even $a^5$. Thus each resulting word requires at least one root
of length 55 or more if it has a proof. This gives no such lower
bound on the original unconjugated words. The control $a^5$ shows why
a single large radius cannot settle the issue.

**The whole HWW table with the same substitution.** For the 529
nondefining commutator defects take exactly [the table expansion](../code/hww/table.py),
using $b$ for its second mark. All their reduced spellings begin with
a negative letter and end with a positive letter. Thus choosing a
geodesic $t$ ending in $a^{-1}$ gives (1) for **all 529 at once**.
Alternatively take the original $t$ ending in $b$ and set $s=t a^{-1}$.
For every one of the 529 words and the three preceding controls,
$a^{-1}w a$ reduces to a nonempty word neither starting with $b^{-1}$
nor ending with $b$. The replay checks both assertions. Thus **one
conjugator of length 137** at $n=54$ forces the same
lower bound on every member of this combined list. We use the
whole commutator times inverse tail, excluding the 32 freely
trivial defining rows.

For any fixed nonempty reduced $w$ trivial in $R$, infinitude is
equivalent to (1) for some $t$ of length $d_n+1$ at arbitrarily large
$n$. In fact if the group is infinite there is a witness at **every**
$n$. No implication from $J_2=1$ alone to finiteness is needed.

## 2. One fixed letter of conjugation

There is a shorter alternative in which the word being substituted
varies, but the substitution is always conjugation by $a$. Set
$$
              L_n=\max_{|u|\le n}\rho(a u^5 a^{-1}).
$$
If $H_n$ has infinite index, then
$$
                    n+1\le L_n\le n+2.                           \tag{2}
$$
The upper bound uses the single root $aua^{-1}$. If $L_n\le n$,
then $aH_na^{-1}\subseteq H_n$. Iterating five times gives equality
since $a^5\in H_n$. Exchange $a,b$ to get the second normalizer.
Now $H_n$ is normal. For any reduced $t$ choose $c=a$ or $b$ from
the generator type different from its last letter. The reduced word
$t c^5 t^{-1}$ belongs to $H_n$, so by §1 every coset is within
$d_n$ of the identity coset. This contradicts infinite index.

In particular **one failure** of the lower bound in (2) proves
finiteness. Conversely finiteness bounds all $L_n$ uniformly by the
Schreier argument. To prove infinitude it would suffice to find,
at unbounded radii $n$, one reduced $u$ of length $n-1$ or $n$ whose
conjugated fifth is missing from $H_n$. Shorter $u$ cannot witness
a failure. This tests a precise possible obstruction to shortening
a conjugated fifth by using arbitrarily many other fifth powers.
The first 54 radii are covered by §4.

## 3. A predetermined sequence for the literal word

Fix $w=J_2$ or $a^5$. The following word $T_m$ depends only on
$m\ge1$. Use the order $a,b,a^{-1},b^{-1}$ to resolve all choices.

1. For each reduced word $u$ of length $m$ in lexicographic order
   choose the first letter $r$ making $ur$ cyclically reduced.
   Append a bridge $c^5$ then $(ur)^5$, choosing the first $c$
   avoiding cancellation with both the preceding block and $u$.
2. Finish with one more bridge and $b^5$ by the same rule.

At most two letters are forbidden at any choice. This constructs a
freely reduced product of fifth powers of roots of length at most
$m+1$. Conjugation by $T_m$ acts trivially in $B$ without any
finiteness hypothesis. For the based proof radius, however, we have
$$
 \begin{array}{ll}
 B\text{ finite} &\Longrightarrow
       \sup_m \rho(T_m w T_m^{-1})<\infty,\\
 B\text{ infinite} &\Longrightarrow
       \rho(T_m w T_m^{-1})\ge\lceil2m/5\rceil\quad(m\ge1).
 \end{array}
$$
The first line follows from finite-stage stabilization. For the second,
apply the loop argument of §1 in the Cayley graph of $B$. There
are no seam cancellations. At the start of every $u$ block we are
back at the identity, so the path visits the image of every length-$m$
word. In an infinite group one of them has distance exactly $m$.
Thus $m\le\lfloor5n/2\rfloor$ for any successful radius $n$.

For $a^5$ the upper bound $m+1$ holds unconditionally. For $J_2$
the same upper bound holds once $m+1\ge\rho(J_2)$, if such an $m$
exists. The constructed conjugators have exponential length in $m$.
The linear lower bound refers to the parameter $m$.

## 4. An unconditional range

Project $H_n$ to $D=C_5*C_5$, with both generators of order five.
Its image $S$ lies in $K=\ker(D\to R)$. A finite-index $S$ has free
rank $1+3[D:S]/5\ge1+3\cdot5^{33}$, using $|R|=5^{34}$.
Indeed $S$ acts freely on the free-product tree and its quotient
has $[D:S]$ edges and $2[D:S]/5$ vertices. This is the rank count
of [S132 §2](BINARYNORM.md#2-two-lower-bounds-on-any-finite-contradiction).

For a direct estimate in signed letters count the elements of $D$
with final syllable of cost one or two. The initial pair is $(4,0)$
at length one. The next pair from $(p,q)$ is $(2(p+q),p)$, by
appending a letter of the opposite type or repeating a single letter.
Sum the two entries through radius 53 and divide by two for inversion.
At most
$$
             169328939159456725685588
              < 349245965480804443359376=1+3\cdot5^{33}
$$
powers generate $S$, which excludes finite index.

For radius 54 use [S134 §2](BINARYCYCLES.md#2-two-disjoint-changes-suffice).
The rational span in $K_{\rm ab}\otimes\mathbf Q$ of the power
classes with signed root length at most 54 has dimension at most
$313100422395912695567364$. The proof uses the rectangle identity
for two disjoint replacements of subwords by equal words in $R$.
Thus it is a substitution calculation on the **classes of powers**.
If $S$ had finite index, every element of $K$ would have some positive
power in $S$, forcing full rational span. This proves infinite index
in $D$, hence in $F$, and gives the claimed range.

A simultaneous version quantifies the number of different large
roots needed. Fix $n\ge54$ and allow proofs in $H_n$ for every
$t J_2 t^{-1}$ with $|t|=d_n+2$. If such proofs exist, **their union**
uses at least
$$
               36145543084891747792012
$$
distinct projected roots of signed cost above 54, up to inversion.
Indeed let $U$ be the subgroup of $F$ generated just by the fifths
used. The proof of §1 bounds all its reduced loops as before. If
$U$ had infinite index, take any path word $t$ of length $d_n+1$
reaching that distance. Append either $a$ or $b$ without cancellation.
This gives a forbidden conjugate, with both seams reduced. Here
the extra letter avoids assuming any symmetry of $U$. Thus $U$
has finite index and its projection has
full rational span. Subtract the S134 bound from the required rank.
The number counts distinct roots across the family, not factors
required for any particular word.

## 5. Small checks and the open step

From the repository root run

~~~sh
python3 -B research/burnside-5/code/shear/substitution-radius.py
python3 -B research/burnside-5/code/shear/binary-cycles.py
~~~

The first replay attaches based loops in the free group for all
freely reduced roots through $n$, up to inversion. It repeatedly
identifies endpoints of edges with the same initial vertex and
letter, keeping the inverse edges. Every prescribed power still
reads a loop. A freely reduced word that fails to read a loop
cannot belong to $H_n$, since deleting inverse letters in an
existing path preserves its endpoints. No converse is needed for
these nonmembership tests. The second replay is the S134 count.

The first script prints the radius, vertex count, a conjugator
missing both target loops and a word $u$ for (2). For example at
seven it gives $t=$ `aaBaaBab` and $u=$ `aaabab`
with capitals denoting inverses. Thus $a u^5 a^{-1}$ has based
radius exactly eight despite allowing arbitrarily many factors
of radius seven.

The open step is to force misses beyond every bound. Neither
substitution in $R$ nor these finite ranges achieve that. The
[profinite calculation](../../burnside-star/rank/Coherent.md)
explains a limitation of keeping only the number of factors while
testing finite images. Actual bounded root length restricts the
roots to a finite set of ordinary words.
