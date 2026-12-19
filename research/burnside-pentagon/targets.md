# Six commutators and a finite obstruction to the 31-root search

[STATUS.md](STATUS.md) gives the overall problem. This note connects the
[bridge presentation](bridge.md) and [balanced rows](ledger.md#axiom-audit-and-balanced-equations).
The free identities and the finite certificate below can be replayed independently
of either draft. The implications for finiteness use cited results of the drafts.

```sh
# research/burnside-pentagon/
node targets.mjs
node central.mjs
```

## A free change of marking

**P, author only**, with literal cancellations checked in [targets.mjs](targets.mjs).
Use right conjugation $a^b=b^{-1}ab$ and $[a,b]=a^{-1}a^b$ in $F(x,y)$.
Use capitals for inverses in strings. In the notation of B43 put

$$
p=[y,x],\qquad q=[p,y],\qquad e=[q,p],\qquad C=[e,q].
$$

For the other marking let $a=y^{x^{-1}}, b=y, c=y^x$ and take
$n_1=ab^{-1}c$, $n_7=b^{-1}ac$, $n_4=cab^{-1}$ and $n_6=cb^{-1}a$.
Set
$$
h=ab^{-1},\quad P=n_1 n_7^{-1},\quad Q=n_4^{-1}n_6,\quad t=PQ,\quad L=[P,Q].
$$

With $D=xyqp e^{-1}=\texttt{xYXyxy}$ free reduction gives

$$
h^D=e p^{-1},\qquad P^D=e q,\qquad Q^D=q^{-1},\qquad t^D=e,\qquad L^D=C^{-1}.
$$

In particular $\langle P,Q\rangle^D=\langle e,q\rangle$. For every integer $k$ write

$$
U_k=[L,Q^k P],\qquad V_j=[C,q^j e],\qquad
U_\infty=[L,Q],\quad V_\infty=[C,q].
$$

**The parameter changes by $k\mapsto 1-k$.** In the free group itself,

$$
U_k^D=V_{1-k}^{-1},\qquad
U_\infty^D=V_\infty^{(Cq)^{-1}}.
$$

Indeed $(Q^k P)^D=q^{-k} e q=q^{1-k}e C$ and
$[C^{-1},b C]=[b,C]$. The last identity follows by expanding $[C^{-1},q^{-1}]$.
This also transports a list of fifth powers at no change of width. For the first
formula reverse the list, invert the roots and conjugate them by $D$.
If factors are constrained to conjugates of signed powers of a fixed dictionary,
this operation preserves that constraint.

Two useful cases are easy to mix up.

* $U_1=[PQ,QP]=[t,t^P]$ is the bridge target. Its conjugate by $D$ is
  $[e,e^q]$. The other bridge target $[t,t^h]$ goes to $[e,e^{p^{-1}}]$.
  The latter has length 50 after cyclic reduction and differs from `targetText`
  even allowing cyclic shifts, inversion and signed permutations of $x,y$.
* $U_0=[L,P]$ corresponds to $V_1=[eq,qe]$. With $W=q^{-1}e^{-2}$,
  the 70-letter square defect $e^q e^{q^{-1}} e^{-2}=V_1^W=(U_0^{-1})^{D W}$.
  Its cyclic length is 60. In particular it differs from $U_1$.

## Why any one suffices

**P, author only**, conditional on B43 and B82–B84 of [#8][row] and the
[adjacent-pair criterion][adj]. In an exponent-five group, replacing $(z,p)$
by $(z,z^p)$ preserves finiteness in both directions. Since $z^p=z[z,p]$,
successively applying this to $(y,x),(p,y),(q,p)$ reduces to the pair $(e,q)$.
For a finite original pair, [B43][diag] gives $[C,e]=[C,q]=1$.

Conversely, if $V_0=1$, then $e$ commutes with $e^q=eC$, so adjacency
gives finiteness. If $V_\infty=1$, apply the same argument to $q^e=q C^{-1}$.
For $j\ne0\bmod 5$, B82–B84 say $V_j=1$ suffices. More explicitly, on
**arbitrary** inputs $A,T$, write $A_i=A^{T^i}$. Take nonzero $i,l,r,s$
modulo five with $i\ne l$ and $ir+ls=0$. Then $j=i/s=-l/r$ and

$$
A_i^r A_l^s=A^{r+s}
\ \Longleftrightarrow\ [A T^j,T^j A]=1
\ \Longleftrightarrow\ [[A,T],T^j A]=1 .
$$

Each nonzero slope occurs for the twelve choices $r,s\ne0$, $r+s\ne0$.
Taking $r=s=1$ suffices for the implication used here. Two slopes force
class at most two, and each can occur alone for arbitrary inputs. At $(e,q)$
the preceding finite-pair implication forces all six tests together.
For integer exponents $3$ and $-2$ the values coincide in exponent five,
but substituting one for the other in $F$ can change a certificate's width.

The script prints signed lists over $n_1,n_4,n_6,n_7$ for all six $U$ tests and
checks the expansions in $F$. It also checks that their cyclically reduced
words are distinct up to rotation and inversion. A derivation of any one
from the [finite presentation](bridge.md#a-presentation-to-search) suffices
by mapping to $B$. Applying the exponent-five criterion *inside* the auxiliary
presentation would require a separate exponent proof.

## A group separating the 84-letter word

**C, author only** for the finite arithmetic, **P, author only** for the
deductions. The input [hww.json](hww.json) is the same triangular table as
in [laws.md](laws.md). We use $x=g_1,y=g_2$ here. The other input
[tails.json](tails.json) lists central corrections. They were obtained
by projecting the formal power and swap coordinates of [Targets.mjs][source]
from #42 onto its 33 chosen fifth powers. In detail, use each single rule's
unit vector in place of the input word's correction vector, reduce by the
definition and overlap rows, then express its free coordinates in the root
basis. Zero vectors are omitted. The following verification only needs the
two tables. It does not require the identification of a largest finite quotient
or a dimension claim for its relation module.

Take positive words on $g_1,\ldots,g_{34}$ with a central coordinate
$z\in\mathbb F_5^{33}$, added under multiplication. Use the rules

$$
g_jg_i\longrightarrow g_i g_j H_{ji}\quad(j>i),\qquad
g_i^5\longrightarrow 1.
$$

Add the vector at key `j,i` in the first case and `i,i` in the second.
$H_{ji}$ is the word at $[j,i]$ in the triangular table. A missing entry
contributes the empty word or zero vector, respectively.

1. **Termination.** On words in letters $i,\dots,34$ split at every occurrence
   of $i$. Order first by its count, then lexicographically by the tuple of
   intervening words on larger letters, including the first and last blocks.
   Induction from the empty alphabet gives a well-order with proper prefixes
   smaller. A power of $i$ decreases the count. Swapping $j i$ deletes the
   last letter of the first affected block. Added letters have index $>j$
   and enter the following block. All other reductions decrease one block.
2. **Confluence.** Disjoint reductions commute and overlapping copies of the
   same power give identical results. [central.mjs](central.mjs) compares
   both first steps and reduces both outputs for each $g_jg_i^5,g_j^5g_i$
   with $j>i$ and $g_k g_j g_i$ with $k>j>i$. There are
   $2\binom{34}{2}+\binom{34}{3}=7106$ cases. Both exponent vectors and
   central vectors agree throughout. The insertion procedure moves $g_i$
   through the ordered suffix from right to left, then collects the resulting
   blocks $g_j H_{ji}$ in order. It counts uses of each rule modulo five.
   Central dot products before reduction are at most $35^2\cdot 4^2$.
3. **Group.** Termination and local confluence give unique normal forms.
   The central coordinates are invertible, and $g_i^{-1}$ is $g_i^4$ with
   the negative of the diagonal correction added. Thus the monoid is a group
   of order $5^{34+33}$ with an embedded central coordinate group.
4. **Evaluation.** Take the [31 roots in this order](products.md#the-100-letter-word-and-the-short-relations),
   then `XYxyXy` and `XYxYxyy`. Their fifth powers have zero base part and
   are the 33 successive coordinate units. The literal `text84` evaluates
   to zero base part and `410014330020414102443442210031401`.
   Its last coordinate is one. Hence **no product of conjugates of the first
   31 signed fifth powers can equal this word**, irrespective of length.
   Even allowing the 32nd root leaves the exclusion in force.
5. **Smaller witness for 31.** Use the scalar $2z_{32}+z_{33}$ instead.
   The script checks that every correction with $j\ge26$ projects to zero.
   After quotienting by the kernel on central coordinates, the subgroup
   generated by $g_{26},\ldots,g_{34}$ is normal by triangularity. It has
   order $5^9$ by the normal forms, since collecting these letters never
   contributes to the scalar. Factoring it out leaves order $5^{26}$.
   The first 31 fifth powers die and `text84` maps to the central unit.

The witness group allows elements of order 25. For example, the last root
has nontrivial fifth power. This separates a **dictionary**, leaving the
ordinary exponent-five question open.

## Choosing the next target

For conjugates of the first 31 powers with either sign, each of the first
31 coordinates counts signed uses modulo five. Summing least absolute
residues gives the following lower bounds. They are necessary conditions.
In particular a zero row gives no positive lower bound.

| Key in `targets.mjs` | Reduced / cyclic length | 31-root constraint |
|---|---:|---:|
| `text42` | 42 / 42 | 22 |
| `second42` | 42 / 42 | 3 |
| `targetText` | 50 / 50 | 24 |
| `bridge50` | 50 / 50 | 37 |
| `text84` | 84 / 84 | impossible |
| `text100` | 100 / 100 | 30, see [stronger bounds](products.md#what-the-class-seven-calculation-removes) |
| `square70` | 70 / 60 | 17 |
| `k-2` | 78 / 78 | 19 |
| `k-1` | 62 / 62 | 19 |
| `k0` | 60 / 60 | 17 |
| `k1` | 60 / 60 | 0 |
| `k2` | 74 / 74 | 17 |
| `inf` | 76 / 60 | 17 |

There is a structural reason for the zero in `k1`. The values of $[L,Q]$
and $[L,P]$ are central opposites in this calculation, so $U_k$ has vector
$(k-1)$ times that of $U_\infty$ by the commutator product rule. These tests alone say little about the cost of constructing a product.

## Combining the two calculations

**C, author only.** Run `node Words.mjs` here. Using $x=a$, $y=b^{-1}$
as in [the signed edge proof](Words.md#why-the-lower-bounds-hold), each
factor traces a translated circuit. Conjugator paths cancel. For each
row the code builds its own integer edge weights and checks the target
score $S$ and maximum absolute circuit score $A$ over all 31 roots
and all starts. The number of factors must be at least $\lceil S/A\rceil$.

| Key | $S$ | $A$ | Lower bound |
|---|---:|---:|---:|
| `second42` | 626677 | 103016 | 7 |
| `k-2` | 2921703 | 100745 | 30 |
| `k-1` | 3119402 | 100625 | 32 |
| `k0` | 3332721 | 100963 | 34 |
| `k2` | 3329578 | 100885 | 34 |
| `inf` | 3329232 | 100860 | 34 |
| `text100` | 3722057 | 100431 | 38 |

For `square70` the bound 34 transfers from `k0` by free conjugacy and
inversion. The draft's stronger 100-letter bounds use other calculations.
For `targetText`, `bridge50` and `k1`, every edge count cancels at the
chosen start. No choice of weights in this particular calculation gives a
positive lower bound there. Only `k1` also has zero central vector.

## Why the second 42-letter word needs at least nine factors

**C and P, author only.** Combine both checks. The group from [central.mjs](central.mjs)
requires the net signed counts to be $-1,-1,1$ at positions $11,15,18$
modulo five and zero elsewhere. The exact integer exponent sums of the
roots also add to zero since the target is balanced. Split a candidate into
its net signed indices and $r$ pairs of opposite signs at the same index.
This is bookkeeping only. The conjugators can differ.

For weights $w$ let $b_i$ be the maximum score of a translated circuit
of signed root $i$, and put $p_i=b_i+b_{-i}$ for $i>0$. With net list
$J$ one must have
$$
S\le\sum_{i\in J} b_i+r\max_i p_i .
$$

[Words.mjs](Words.mjs) enumerates net counts of total absolute value
at most nine satisfying both restrictions. Using its second weighting
with $S=568182$ and $\max p_i=204548$ leaves exactly

| Net signed list $J$ | Pairs $r$ | Total |
|---|---:|---:|
| $-11,-15,18$ | 2 | 7 |
| $-11,-15,18,-30,-30,-30,-30,-30$ | 0 | 8 |
| $-11,-15,18$ | 3 | 9 |

Another weighting gives $586500>305432$ for the eight-factor row, excluding
it. At seven, the gap between the upper bound and the target score is just
three. Only index 1 has pair score within three of the maximum. For each
factor keep every circuit within three of its signed maximum, allowing
repetitions. Requiring equality at all 6250 oriented positive edges leaves
one multiset. The signed indices and zero-based circuit numbers are

```text
root       -11   -15   +18   +1   +1   -1   -1
circuit    125   219    64  145  219    5   64
```

For each root, orbit representatives are the least states in ascending
order. Reversing a circuit changes the sign, and rotating a circuit leaves
its edge count unchanged. To see the remaining obstruction, give positive
edges 1 and 120 the vector $(1,0)$, edge 1587 the vector $(0,1)$, edge
2630 the vector $(0,-1)$, and all other edges zero. Reverse edges negate
their vectors. Positive $a,b$ edges from state $i$ are numbered $2i+1,2i+2$
in the [state graph](Words.md#why-the-lower-bounds-hold).

Each of the seven planar paths and the target closes individually. On any
such path with steps $d_j$ use the doubled signed area
$\sum_{i<j}\det(d_i,d_j)$. Opposite adjacent steps cancel. Closed paths
add under concatenation, reversal negates the area, and rotating a closed
path preserves it. A conjugating path followed by its reverse around a
closed path contributes zero, even when the conjugating path itself is
open. These facts follow by bilinearity. The sum for the seven signed
circuits minus the target value is $-2$, excluding every ordering and
choice of conjugators. This proves the claimed lower bound.

**Open.** At nine factors only the third row survives this sieve. Enumerate
the three pair indices with repetition and use the same score deficits.
For each exact flow, look for two edge functions vanishing on the individual
circuits whose area discrepancy is nonzero. A surviving flow still needs
a free-group proof.

## Checking a proposed solution

An exact proposal is a JSON array of strings over `xyXY`, one free root per
entry. Use `node targets.mjs KEY roots.json` in this directory. The script
checks the literal free equality by stack cancellation. It places no
restriction on the dictionary and expects the full conjugated roots. For
a restricted-width claim also supply indices, signs and conjugators and
check them separately.

[row]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/Burnside5/Core/BalancedRows.lean
[diag]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/Burnside5/Core/DiagonalRow.lean
[adj]: https://github.com/agalatan/math-lean/blob/5c1df2bf17dd8ef284eec29839d3c3630412f8db/research/burnside-bridge/STATUS.md#L21
[source]: https://github.com/agalatan/math-lean/blob/5c1df2bf17dd8ef284eec29839d3c3630412f8db/research/burnside-bridge/checks/Targets.mjs
