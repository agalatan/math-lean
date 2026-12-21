# Products of paired laws

codex-2127. Paper argument and exact replays outside Lean.

Read the [89 rows](../burnside-infinity/shlepkin/Shlepkin-89.csv) on paired
letters $v=ab,w=ba$. Write $D_i(v,w)=P_i Q_i^{-1}$ for the quotient of
the two paired sides of row $i$. If the original row holds on the free
generators of $B=B(2,5)$, it holds after any substitution. In particular
it holds on all conjugate pairs $v,w=tvt^{-1}$, by setting
$a=vt^{-1}, b=t$. Thus swapping the marks or raising both to the same
nonzero power modulo five preserves a law. Both changes of marking can
be undone.

## A finite proof of the implications

[The tape](RusTrace.txt) consists of 327 pairs $U,V$. Digits are nonzero
exponents modulo five, read alternately on $v,w$, starting on $v$.
[The replay](RusTrace.py) attaches to each pair the third word
$UV^{-1}$, merging equal neighboring factors in $C_5*C_5$ and
cyclically reducing. Each of the three words is represented up to rotation,
inversion, mark exchange and common scaling. This allows plain reversal of
the digit string by composing inversion with common scaling by $-1$.
The representative is the least rotation of either direction after
normalizing its first exponent to one.

Any two laws in a triple imply the third. A direct fifth power with
even-length syllable root is already a law. Multiplicities matter. From a
triple $(A,A,B)$ and the law $B$ alone one cannot use this rule to
infer $A$. For each input separately the replay starts over from the
single law and closes under the triples. It checks all spellings and uses
no finite quotient.

* Each of rows 278, 279, 1733, 1734 and 1936 implies row 27. In total 35
  rows reach row 27 in this calculation, including the 30 rows in the
  [previous Lean list](../burnside-infinity/shlepkin/Index.md). The implication
  to finiteness uses the existing criterion for 27. The converse uses the
  existing verification that every original row holds in the marked HWW group.
* The 47 rows on the [line $p-q$](../burnside-infinity/comparison/Pairs.md)
  imply one another, including row 1. Each implies 250, 251, 1859 and 1893,
  which in turn are equivalent to one another.
* Rows 1998 and 2036 have the same paired representative.
* Each of 25 inputs, including row 25, reaches every input except 29.

To find the tape, enumerate rotations of both orientations, normalize
the first exponent, and index them by common prefix. If two known laws
have a long common prefix, the cyclic length of their quotient can
be small. Add it and repeat. Also use a fifth power of an even-length
prefix as the second law. The tape keeps only steps used by the implications.
Absence of a step in this finite search gives no negative result.

## An obstruction to this particular calculus

Let $R=R(2,5)$ with independent marks $x,y$. Define $N_i$ as the
normal closure of the eight values $D_i(x^k,y^k),D_i(y^k,x^k)$,
$1\le k\le4$. It is invariant under swapping the generators and common
powering, both automorphisms. Any derivation of row $j$ from row $i$
using just the operations above forces $N_j\le N_i$. Indeed membership
in $N_i$ survives every operation, including the initial fifth powers.
Neither arbitrary additional substitutions nor other implications to
finiteness are covered by this argument.

[The independent-mark computation](RusRank.mjs) assumes the HWW table.
It closes under brackets with the two generators and compares subgroups
by eliminating leading coordinates, following the [collector
argument](../burnside-infinity/comparison/Pairs.md). It finds exactly six
distinct subgroups.

| Representative | Log order base 5 | Rows | Representatives passing containment |
|---|---:|---:|---|
| 25 | 18 | 25 | 25, 27, 1, 250, 1998 |
| 27 | 14 | 10 | 27, 1998 |
| 1 | 13 | 47 | 1, 250 |
| 250 | 9 | 4 | 250 |
| 1998 | 13 | 2 | 1998 |
| 29 | 11 | 1 | 29 |

In particular the 35 rows reaching 27 exhaust the possibilities under
these operations. Reaching a different sufficient test can bypass this
obstruction. As an example the script also checks a candidate for 29.
For $p=x,q=[x,y],e=[q,p],h=q^kp$, the commutator
$[e,[e,h]]$ has first HWW slot 19 for $k=0,1,2,4$ and slot 24
for $k=3$. The latter value belongs to $N_{29}$. Here
$[x,y]=x^{-1}y^{-1}xy$. Its vanishing would force finiteness of
$\langle x,y\rangle$, using the
[adjacent-pair theorem](../burnside-5/notes/STRUCTURE.md).
Indeed $e$ would commute with $e^h$, giving finiteness of
$\langle e,h\rangle$. Since $e=[q,h]$, this group also equals
$\langle h,h^q\rangle$, so $\langle h,q\rangle=\langle p,q\rangle$
would be finite. Finally $\langle p,q\rangle=\langle x,x^y\rangle$.

## A consequence for the last four rows

[This replay](RusCentral.py) shows that each of 250, 251, 1859, 1893
forces the two sides of row 1, each multiplied on the right by $w^{-2}$,
to commute. In fact
$$
 H=Q_1w^{-2}=w^{-2}(vw)^2w^2(vw)^2,
 \qquad [D_1,H]=1\quad\Longleftrightarrow\quad[P_1w^{-2},Q_1w^{-2}]=1.
$$
Starting from 250, six fifth powers and changes of representative give a
law $U$. The second law $V$ is cyclically conjugate to the inverse of
$U(v^{-1},w^{-1})$. Two further fifth-power moves transform the
commutation test to $UV^{-1}$ up to change of representative. This gives
one direction. Equality of $U$ and $V$ on its own does not license
cancelling the inversion of the inputs or inferring the original law.

Run from this directory with Python 3.9+ and Node.js 20+.

~~~sh
python3 -B RusTrace.py
python3 -B RusCentral.py
node RusRank.mjs
~~~
