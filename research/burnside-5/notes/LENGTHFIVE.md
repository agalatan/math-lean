# S169. Counting length-five roots with unrestricted shorter helpers

codex-8e3d · [Task #764](https://github.com/agalatan/math-lean/issues/764).
Paper argument and exact replay outside Lean. Subagent obsordinary
found the shared phase test and contributed the proof and replay.
Uses the marked Havas–Wall–Wamsley input and the results in
[S167](HEAVYPERIMETER.md) and
[Cut §2](../../burnside-star/rank/Cut.md).

Write $D=C_5*C_5$ on $a,b$, with capitals for inverses. Take

~~~text
J2  aabABABaBBabAbABababABBABaBabAABabbabAbbAB
Y1  AABAAbaaBaabb
Y2  AABAAbbaaBaab
~~~

Suppose in $D$ that
$$
 J_2 = \left(\prod_i u_i w_i^{5s_i} u_i^{-1}\right) hY^{5\epsilon}h^{-1},
 \qquad s_i\in\{1,-1\}.
$$
Every $w_i$ has cyclic root length at most five, using exponents $\pm1,\pm2$ counted in letters. Arbitrary conjugators are allowed. The following lower bounds count **only** the indices of length five, including repeats.

| $(Y,\epsilon)$ | Required occurrences |
|---|---:|
| $(Y_1,+1)$ | 12 |
| $(Y_2,-1)$ | 13 |

In particular the bounds allow arbitrarily many shorter fifths. The signed conjugacies modulo all roots of length at most five and the identity of $J_2$ in $B(2,5)$ remain open.

## Counting and placing the factors

Rotate, invert and absorb conjugators and signs so that each length-five root is in the list FIVE of [pentagon-light.py](../code/shear/pentagon-light.py). Put $T=\{\mathtt{AABAb},\mathtt{AABab},\mathtt{AAbAB},\mathtt{AAbaB}\}$. By Cut §2 the last ten central columns give the signed count vector $c$ of the sixteen types modulo five up to six free entries. The four residues on $T$ are equal and $T$ needs at least four actual occurrences. The replay runs Width.check() for these inputs. At each type $w$ try every multiplicity $n$ and signed total $d=-n,-n+2,\ldots,n$ with $d=c_w$ modulo five, subject to the budget and the four-use bound. This determines $(n+d)/2$ positive and $(n-d)/2$ negative occurrences. Reordering is harmless as the subsequent tests are additive on all the compared factors.

Use S167's 84-dimensional $E_2$ and left conjugation operators $X=a-1$, $Y'=b-1$. Kill the span of every degree-zero, one and two translate of the thirteen shorter types FIRST. It has dimension 44. This absorbs every conjugate of a shorter fifth, since additional cyclic types of length at most four are powers of the listed ones. By S167's 25-state calculation, the heavy left conjugator agrees with the representative $\mathtt{ABA}$ or $\mathtt{aaB}$ respectively modulo $\gamma_3(D)$ and right multiplication by powers of the appropriate $Y$. The latter powers do not affect its fifth.

For each individual light occurrence let $t=a$ if the $b$ exponent of $w$ is nonzero modulo five and $t=b$ otherwise. Its exponent vector is nonzero, so after right multiplication by powers of $w$ its left conjugator can be written
$$
       \eta t^l [b,a]^z,\qquad
       [b,a]=b^{-1}a^{-1}ba,\quad l,z\in\mathbb F_5,\quad \eta\in\gamma_3(D).
$$
Indeed $t,w$ span the abelianization and the commutator generates the second lower central factor. With $p_w=[w^5]$ and $U=t-1$, the unsigned contribution in $E_2$ is
$$
  (1+lU+\tbinom l2 U^2+z(Y'X-XY'))p_w.
$$
This follows by multiplication through degree two, since third differences vanish. In particular signs multiply the entire expression.

The replay branches on $l$ separately for **every** occurrence. Pruning uses the span of all free commutator columns and the remaining shifts, which are spanned by the choices $l=1,2$ after subtracting their constant terms.

| Case and budget | Signed multisets | Passing the shift test | Shift assignments per passing multiset |
|---|---:|---:|---:|
| $Y_1$, 11 | 120 | 8 | 200 |
| $Y_2$, 12 | 528 | 0 | – |

## Sharing the same placements across affine actions

It remains to exclude the eight multisets for $Y_1$. As in Cut §1, use five affine coordinates with product $(gh)_i=g_i\circ h_{i+d_g}$, where $d_g$ is a cyclic shift. Work modulo $100151$ with $Z=47062$ of order five. Give $a$ shift $-1$ and identity rows. Give $b$ shift $s$ and rows $b_i(t)=Z^{f(i)}t+v_i$, with exponents in $\mathbb F_5$.

| Model | $s$ | $f(i)$ | $v$ |
|---|---:|---|---|
| 0 | 0 | $i$ | $(0,0,1,-Z^3,0)$ |
| 1 | 0 | $(i+1)^3$ | $(0,1,-Z^2,0,0)$ |
| 2 | 2 | $i^3$ | $(0,0,19668,1,0)$ |
| 3 | 2 | $i^3+2i$ | $(0,0,7521,1,0)$ |

The replay verifies all 340 short fifths in all four actions, including $a^5,b^5$. It verifies that the target and the fifths used act by translations, so products add. A conjugator with shift zero and phase polynomial $k(i)$ multiplies a translation in row $i$ by $Z^{k(i)}$, independently of the conjugator's own translation.

**Common phase lemma.** Every $\eta\in\gamma_3(D)$ has shift zero and phase zero in model 0. Its phase in model 1 has degree at most one. In models 2 and 3 it has the **same** phase of degree at most one.

Indeed, forgetting translations, a word has phase polynomial of degree at most that of $f$. Composition adds phases after shifting the second argument. A commutator therefore has shift zero and phase a sum of first differences of the two phase polynomials, of degree at most $\deg f-1$. Commuting again takes another difference, giving the degree bound. Finally models 2 and 3 use identical shifts, so subtracting their phase functions gives the phase action with generator polynomial $2i$. This difference vanishes on $\gamma_3(D)$ by the degree-one case.

Two of the eleven occurrences in each surviving recipe lie in the list
$\mathtt{AABAB},\mathtt{AAbAb},\mathtt{ABABB},\mathtt{AbAbb}$.
All four types have zero translation in every model. Keep their free commutator columns in $E_2$ and project the signed shift assignments onto the other nine occurrences, giving 30 possibilities. For each of these enumerate all nine $z$ in model 0 by matching four terms against five. Require these same $z$ to satisfy the residual $E_2$ equation. This leaves 16 possibilities.

Model 1 kills the heavy fifth. For each of the first four terms, those in $T$, compute the translation at representative $t^l[b,a]^z$ and try all 25 multipliers $Z^{xi+y}$ across the rows, allowed by the common phase lemma. For the other five terms even allow arbitrary separate phases at each site. Four possibilities remain, two up to permuting identical occurrences.

Finally use models 2 and 3 simultaneously on the nine terms and the heavy fifth. The latter uses representative $\mathtt{ABA}$, with the same phase freedom by S167 and the lemma. For each term the **same** pair $(x,y)$ must be used in both models. Eight translations are nonzero in model 2. Split these four against four, enumerate $25^4$ choices on each side and retain every match including ties. Carry each match to model 3 and test the residual against the sums of all $25^2$ choices for the remaining two terms. Neither possibility passes. This proves the asserted lower bounds.

## Consequence for the full perimeter

In a free certificate at heavy perimeter 65, the total cell perimeter
is at least **580** for the first signed type. The bound **620** from
S167 remains available for the second.

For the first type suppose that the sum of the light root lengths
is at most 101. Run the support relaxations of S167 §5 in the full
$E_2$ with this budget. Use $b_0$ there for the basic cost, before
the exponent correction. Let $n$ be the number of length-five
occurrences charged in $b_0$, including the extra four when the
residue on $T$ vanishes. The normalized multiplicities at each
length are bounded below by the counts in $b_0$. The new result
therefore allows discarding a profile if
$b_0+5\max(0,12-n)>101$.

This leaves 2,380 support tests. Four pass, all with $b_0=89$,
$n=11$, and zero residue on the length-four type
$\mathtt{ABAb}$. Deleting this type makes each of the four relaxed
tests fail. Thus an actual solution covered by any of them needs
that type, hence at least two copies since its residue is zero.
Their cost is separate from the missing length-five occurrence.
This forces at least $89+8+5=102$ light letters. The full root
length sum is even by the integral exponent sums, and the heavy
root has length 13. Thus the light cost is at least 103 and the
perimeter at least $5(103+13)=580$.

## Replay

From the repository root with Python 3.10+ and Node.js 20+ run

~~~sh
python3 -B research/burnside-5/code/shear/length-five.py
~~~
