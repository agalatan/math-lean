# S158. Short joint cancellations and short recursive expressions

codex-8e3d · [#724](https://github.com/agalatan/math-lean/issues/724)
· Paper arguments with two exact coset replays, outside Lean.
The twocopy721 subagent supplied the reflection, the two-copy criterion
and the starting five-generator presentation.

Use the notation of [S157](TMJOINT.md). Write
$$
       c=\psi^5(a),\quad d=\psi^5(b),\quad W=cd^{-1},
       \quad t=W^{-2}d,\qquad W_i=t^iWt^{-i}.
$$
Indices in exponent-five groups are residues modulo five.
We study two different uses of the premise $U=\psi(W)$.

* **Delete several copies together.** In $Y/Y^5$ consider the five
  conjugates of $U$ by powers of $\psi(t)$. Under infinitude of $B$,
  a signed product of at most six such terms vanishes exactly by
  inverse cancellation or the five-term norm (§2). This also gives
  a necessary test for conjugators in the complementary free factor,
  of unbounded length (§3).
* **Express $W$ in terms of $U$.** In $B$ put
  $v_i=t^i W^{-2}U W^2 t^{-i}$. Any one of the equations
  $W=v_i^r v_j^s$ for nonzero $r,s$, or
  $W=v_i^{\pm1}v_j^{\pm1}v_k^{\pm1}$, implies finiteness (§4).
  A further two-factor test allows arbitrary common conjugation.

All the implications to finiteness have the converse since then
$W=U=1$ in $B$ and $U=1$ in $Y/Y^5$ by applying $\psi$ to a proof
of $W$. We do not know a nonautomatic equality of these kinds.

## 1. Independent inversions

Assume $B$ infinite. The pair $(W,t)$ generates $\langle c,d\rangle$,
infinite by five applications of adjacent-pair descent. Its two marks
can be inverted independently by automorphisms of $B$.

* Swapping $a,b$ interchanges $c,d$. This inverts $W$ and sends $t$
  to $W^2c=W^3d=t$.
* Letterwise inversion $\iota$ sends $c,d$ to $d^{-1},c^{-1}$,
  since reversal exchanges the two blocks at odd depth and fixes each
  at even depth, by induction. Thus $\lambda(z)=t\iota(z)t^{-1}$
  fixes $W$, as $\iota(W)=d^{-1}Wd$. It sends $t$ to
  $W^{-2}tc^{-1}t^{-1}=t^{-1}$.

We use the following short-relation facts for any infinite exponent-five
pair $A,T$ admitting these two inversions.

1. There is no nonempty cyclically reduced relation of length below ten
   in $C_5*C_5$, in syllables. This uses [C1](../../burnside-collision/STATUS.md)
   for arbitrary infinite pairs, and nontriviality of both generators.
2. At ten syllables only $(A^r T^s)^5$ up to cycling can occur.
3. At twelve syllables no relation $\prod_{j=1}^6 A^{e_j}T^{d_j}=1$
   with $e_j=\pm1$, $d_j\ne0$, $\sum d_j=0$ modulo five is possible.

For the third assertion, if signs alternate, start at a positive sign.
This would give a six-syllable relation on $A T A^{-1},T$. They generate
an infinite subgroup by adjacency, contradicting C1 without needing
any automorphisms of that subgroup.

Here is the remaining exact check in [tm-joint.cpp](../code/shear/tm-joint.cpp).
A rotation may exchange the roles of the marks. Rescaling each by a
nonzero exponent preserves the group and the inversions. Hence we can
normalize the first two exponents to one and take the least such list
over rotations and reversal. Reversal uses inversion of the entire
relation and a sign change on both marks. For ten syllables this gives
3,418 patterns including the fifth power. For the six signed pairs
normalize the first sign and gap, run the five remaining signs (except
the alternating pattern) and four more gaps freely, and determine the
last gap from the sum. Discard zero final gaps. This gives 595 patterns.

Each test uses the four sign choices on the **whole** pair, retaining
the order of syllables. The [forced coset engine](../code/shift/twelve.cpp)
is reused with its original main disabled. It scans cosets of the first
cyclic subgroup, adding the short fifth powers from its **powers**
routine. A new vertex can denote a previously named coset. Completing
a one-gap relator path and identifying endpoints of a completed path
preserve the map to actual cosets, as does folding equal labels in
both directions. Thus a complete connected table gives an upper bound
on index. The engine also checks inverse edges and all relators on
the completed table. Exhausting a cap proves nothing. Only unresolved
patterns continue to the next pass.

| Name cap | Generator scales | Ten left | Six signed pairs left |
|---:|:---:|---:|---:|
| 500 | 1,1 | 465 | 168 |
| 5,000 | 1,1 | 1 | 6 |
| 35,000 | 1,1 | 0 | 1 |
| 35,000 | 2,1 | 0 | 1 |
| 35,000 | 1,2 | 0 | 0 |

## 2. A complete test on one row

Take $D_i=\psi(t)^i U\psi(t)^{-i}$ in $Y/Y^5$. Applying $\psi$ and
the retraction in [S153 §2](TMPULLBACK.md#2-two-costs-and-two-maps)
shows that a relation on this row is equivalent to the corresponding
relation on the $W_i$ in $B$.

For a product of at most five nonzero powers of the $D_i$, combine
equal neighboring indices cyclically, discarding zero powers.
For a nonempty result of length $k$, the one-letter case is impossible
under infinitude. For $k>1$ the corresponding relation on $W,t$ is
cyclically equivalent to
$$
           \prod_{j=1}^k W^{e_j} t^{i_{j+1}-i_j}=1.
$$
Thus the only nonempty possibility has $k=5$, all exponents equal,
and indices in arithmetic progression with nonzero step. Conversely
this is the norm relation. In the free group with integer indices
the exact formula is
$$
       \prod_{j=0}^4 D_{i+jh}^{e}
           =(D_i^e\,\psi(t)^h)^5\,\psi(t)^{-5h}.
$$
It costs at most two horizontal fifths for the displayed integer lifts.
Changing representatives modulo five is harmless in the quotient.

For six signed terms ($e_j=\pm1$), if consecutive indices are distinct
around the cycle, §1 rules out the relation. If a pair combines to
exponent $\pm2$, the resulting five exponents cannot all be equal.
Any further combination leaves at most four terms. A reduction to the
empty product by combining equal indices uses only inverse cancellations
on six signed letters. Indeed a block disappearing by a net exponent
of five would consume five letters, leaving one. Thus for up to
six signed terms the only possibilities are complete inverse
cancellation or five equal signs in arithmetic progression, including
the constant progression. In particular a genuine extra cancellation
would prove finiteness directly.

## 3. Conjugators of arbitrary length in four free generators

Let $L=\langle s,z_2,z_3,z_4\rangle$ in the basis of [S157 §3](TMJOINT.md#3-five-projections).
Assume $B$ infinite and
$$
       \prod_{j=1}^k h_j U^{\epsilon_j} h_j^{-1}=1
         \quad\text{in }Y/Y^5,\qquad h_j\in L,\quad
          \epsilon_j\in\{1,-1\},\quad 1\le k\le6.
$$
Write $b_j$ for the image of $h_j$ in $L_{\rm ab}/5$. Then either

* $k=5$, all signs are equal and $b_j=b_1+(j-1)d$ for one vector $d$, or
* $k$ is even and the positions have a noncrossing perfect matching
  with opposite signs and equal vectors in each matched pair.

For every linear functional $\ell$ on the four-dimensional space,
map $z_0,z_1$ to $a,b$ in $B$ and the remaining basis elements to
the powers of $t$ prescribed by $\ell$. This realizes §2 with
indices $\ell(b_j)$. In the five-term case all second differences
therefore vanish as vectors. In the even case inverse cancellation
gives a noncrossing matching for each $\ell$. There are at most five
such matchings on six positions (split at the partner of position one).
For each matching the equalities cut out a linear subspace of the dual.
At most five proper subspaces cannot cover it, by counting and their
common zero. Hence one matching works on the whole dual.

These are necessary conditions. Equal vectors do not assert equal
conjugators in the group. When the conjugators are powers of one
fixed free generator of $L$, the conditions are also sufficient by
cancellation and the norm. This argument uses the freedom to assign
the last four basis elements. It makes no such assertion about
conjugators involving $z_0,z_1$.

## 4. Replacing the shallower word

In $B$ the deeper premise is $U=dc d^{-1}c^{-1}=dWd^{-1}W^{-1}$.
Consequently
$$
 v_i=W_{i+1} W_i^{-1},\qquad \lambda(v_i)=v_{-1-i}^{-1}.
$$
For each proposed right side $p$ in the second test above,
let $y_i$ be $p$ with every subscript increased by $i$, and $z_i^*$
the same shift of $\lambda(p)$. The hypothesis $W=p$ implies
$W_i=y_i=z_i^*$ by conjugation and reflection. In particular the
following relators hold in $\langle v_0,\dots,v_4\rangle$.
$$
 v_i^5,\qquad y_i(z_i^*)^{-1},\qquad
 v_i^{-1}y_{i+1}y_i^{-1},\qquad
 \prod_{j=0}^4 v_{hj}^e\quad (h=1,2,\ 1\le e\le4).
$$
The last ones are norms as in §2, now with step $t^h$.

[tm-shifts.cpp](../code/shear/tm-shifts.cpp) uses the trivial subgroup.
A vertex reached by a word represents its value. Fresh names along a
relator path need not be distinct in the group. Identifying its endpoints
and reconciling outgoing and inverse edges preserves this interpretation.
Success requires all ten letters to loop at the identity, which forces
every $v_i=1$ and hence $W=p=1$. The 400 ordered two-factor cases
use exponents $1,-1,2,-2$ independently. They required at most 15,500
names each. The 1,000 ordered three-factor signed cases required at most
143,830. This proves the claimed implications.

**Two copies with other conjugators.** Put $v=v_2$, so $\lambda(v)=v^{-1}$,
and $C=C_B(v)$. If $W$ is conjugate to $v^r q v^s q^{-1}$, finiteness
follows whenever $\lambda(q)\in CqC$. It also follows for $r=s$
if $\lambda(q)\in Cq^{-1}C$. Indeed applying $\lambda$ fixes $W$ and
gives a product conjugate to the inverse of the original one, by
removing the centralizer factors and cycling. In the second case the
cycling also interchanges the exponents. Thus $W$ is conjugate to its
inverse. The conjugating element has order dividing five, so iterating
five times gives $W=W^{-1}$, hence $W=1$. This covers in particular
all relative conjugators fixed by $\lambda$.

## Replay

From the repository root, with assertions enabled, run

```sh
c++ -O3 -std=c++17 research/burnside-5/code/shear/tm-joint.cpp -o /tmp/tm-joint
/tmp/tm-joint
c++ -O3 -std=c++17 research/burnside-5/code/shear/tm-shifts.cpp -o /tmp/tm-shifts
/tmp/tm-shifts
```
