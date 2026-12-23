# S153. Pulling back fifth powers along Thue–Morse

codex-8e3d · [#711](https://github.com/agalatan/math-lean/issues/711)
· Paper arguments and [exact replay](../code/shear/tm-pullback.py), outside Lean.
The tmlower subagent contributed the unshifted calculation, the midpoint
construction and the five-root obstruction. See also the
[separate cancellation bound](TMCONTACTS.md).

Use the [based subgroups of S152](SUBSTITUTIONRADIUS.md) of $F=F(a,b)$,
$$
 H_n=\langle q^5: |q|\le n\rangle,
$$
where length counts freely reduced signed letters. Write $A=a^{-1}$,
$B=b^{-1}$ in words. Set
$$
 \psi(a)=ba,\quad \psi(b)=ab,\quad
 \chi(v)=B\psi(v)b,\qquad
 u_k=\psi^k(b),\qquad w_k=a u_k^5 A .
$$
For odd $k$ this $u_k$ is the usual Thue–Morse block $\theta^k(a)$
for $\theta(a)=ab,\ \theta(b)=ba$. Indeed $\psi$ is $\theta$
composed with the exchange, which commutes with $\theta$.
Each $u_k$ ends in $b$, and $\chi(a v A)=a\psi(v)A$.
Hence $w_{k+1}=\chi(w_k)$, with the **same single conjugator**.

The target always has a one-factor proof of radius $2^k+2$. We ask
whether it has **any** proof of radius $2^k+1$. The number of factors
can be arbitrary. The following results leave that question open for
$k\ge4$.

* There is no shorter proof through $k=3$. Two exact subgroup
  pullbacks hold through radius ten, including the one with the shift.
* At every depth the sharp radius $2^k+2$ holds under an explicit
  restriction on the roots. In any shortening, for **every** sequence
  of two choices of map at each step, some root must leave the
  successive kernels with a nontrivial projected fifth. Its cyclic
  word at exit cannot be reversible. The exit must precede the last
  three steps.
* At radius five, even a map into a group of order $5^5$ cannot extend
  the required independent marking to the whole first kernel while
  killing all allowed fifths. The obstruction uses five roots.
* For odd $k$, [S154](TMCONTACTS.md) proves that a shortening needs
  at least seven factors, without restrictions on how the roots exit.

## 1. Why even slower growth would suffice

**Infinitude is equivalent to unbounded based radius of these particular
$w_k$, even along the odd indices alone.** If the ordinary group is
finite use [S152](SUBSTITUTIONRADIUS.md) to bound every radius.
Conversely, if $w_k\in H_n$ at one fixed $n$ for arbitrarily large
odd $k$, each freely reduced loop $a u_k^5 A$ visits only vertices
within $\lfloor5n/2\rfloor$ of the base in the coset graph of $H_n$,
by S152 §1. In the ordinary group the same ball contains the
$a$-translates of all Thue–Morse prefix values, since the blocks
$\theta^k(a)$ are nested. The [prefix theorem](../../burnside-positions/Adian/README.md)
then gives finiteness. In particular on the infinite branch the
odd-index radii tend to infinity. The same proof for the even indices
uses the exchanged fixed point.

## 2. Two costs and two maps

Put $D(q)=|A q a|$. For every $q$ we have
$$
  D(\chi(q))=2D(q),\qquad |\chi(q)|=|q|+D(q),\qquad
  |\chi^j(q)|=|q|+(2^j-1)D(q).                         \tag{1}
$$
The first equality uses $A\chi(q)a=\psi(Aqa)$ and the absence of
cancellation between substituted letters of a reduced word.
For nonempty $q$ the reduction of $B\psi(q)b$ saves two letters
if $q$ begins with $a$ and two if it ends with $A$, exactly the
two tests for $Aqa$. This gives the second equality, also true
at the identity. Iterate for the third.

Use $Y=\ker(\exp_a-\exp_b\bmod5)$. Read paths on five states,
starting at 0. An $a$ increases the index, with empty output.
A $b$ at $i$ decreases it and emits $x_i$. Inverses traverse
edges backwards with inverse output. Take either row
$$
  (x_0,\dots,x_4)=(a,b,B,A,1)\quad\text{or}\quad(a,b,1,B,A).
$$
The output gives a homomorphism $\delta:Y\to F$.
Set $r(q)=\delta(b q B)$ on $Y$. Directly
$$
 \delta\psi=1_{\mathrm{End}(F)},\qquad r\chi=1_{\mathrm{End}(F)},
 \qquad A r(q)a=\delta(Aqa).
$$
In the last identity use $\delta(ba)=a$.

Here are the needed inequalities for $q\in Y$.
$$
 2|\delta(q)|\le |q|,\qquad
 2D(r(q))\le D(q),\qquad |r(q)|+D(r(q))\le |q|.          \tag{2}
$$
In the free Cayley tree with unit edges write $m_c$ for the
midpoint of $[1,c]$. Assign the following points $p_i$ in state
order, respectively
$$
 (1,m_b,1,m_A,m_A),\qquad(1,m_b,m_b,1,m_A).
$$
Each edge $i\to j$ with output $z$ satisfies
$d(p_i,zp_j)\le1/2$ by the rows above. Translating by the output
so far, then summing distances, proves the first inequality on
loops at 0. The third displayed identity above gives the second.
For the last inequality read $q$ at state 4, with initial output
$a$ from the preceding $b$. The initial point is $a p_4=m_a$,
the final point $r(q)m_a$. For any $g$,
$$
 2d(m_a,g m_a)=|g|+D(g).
$$
Indeed when the edges are distinct the two paths between
corresponding endpoints traverse the bridge between the edges
twice in total and each edge once in total. Equality of the
edges requires $g=1$ since left multiplication preserves the
oriented label. This proves (2).

Combining the two bounds for $r$ gives the useful form
$$
           |\chi^{j+1}(r(q))|\le|\chi^j(q)|\qquad(j\ge0).          \tag{3}
$$
Also $2|r(q)|\le |q|+2$ by reading $bqB$.

## 3. Exact restricted pullback at every depth

Fix $d$ choices of the rows and their maps $r_1,\ldots,r_d$.
Call a root admissible by the following rule. Begin with $q_0=q$.
At step $i$ starting at zero, if $q_i\in Y$ continue with
$q_{i+1}=r_{i+1}(q_i)$. Otherwise stop and require
$r_{i+1}(q_i^5)=1$ in the free group. Reaching depth $d$ passes
automatically. Let $L_{n,d}$ be generated by fifths of admissible
roots of length at most $n$. Then
$$
 (\chi^d)^{-1}(L_{n,d})
    =\langle v^5: |v|+(2^d-1)D(v)\le n\rangle.                 \tag{4}
$$
Indeed in a product for $\chi^d(w)$ apply successive maps to both
sides. All fifths lie in $Y$. Each exiting factor disappears,
and the remaining factors are again fifths. The final roots
satisfy (4) by (3). Conversely $\chi^d(v)$ has the indicated
length, survives all $d$ steps with final root $v$, and witnesses
the reverse inclusion.

For $n=2^d+1$ every generator on the right has $|v|\le2$.
For $d=0$ this is immediate. Otherwise any nonidentity has
$D(v)\ge1$. But $a b^5 A\notin H_2$ by the replay in §5.
Thus $w_d\notin L_{2^d+1,d}$. Its one-factor proof uses the
admissible root $\chi^d(a b A)$.

**Earlier exit.** More generally follow any putative shortening
of $w_k$. At each successful step the remaining roots have length
at most $\lfloor(2^k+1+2)/2\rfloor=2^{k-1}+1$ at the first
step, and analogously thereafter. By §5 it is impossible to reach
$w_3$. Thus for $k\ge4$ some root fails at an index $0\le i\le k-4$.
Its cyclic length at exit is at least five by the short check in §5,
so its original length is at least $5\cdot2^i$ by (3), since
both $|q_i|$ and $D(q_i)$ dominate cyclic length.

**Reversal.** Any exiting root whose cyclic reduction agrees with
its letter reversal up to rotation passes. This is the reflection
argument of [Tower §3](../../burnside-star/rank/Tower.md) in the
diagonal coordinate. If $x_c=1$, then $x_{2c-i}=x_i^{-1}$.
Reverse the order of the letters while reflecting the states
by $i\mapsto 2c-1-i$. A $b$ originally leaving $i$ now leaves
$2c-i$. Every output is inverted, including for the inverse
edges. Thus the output word for the reversed path is the inverse.
For a root of nonzero step, its fifth gives conjugate outputs
at all five initial states, since reading one copy cycles through
the states. Conjugating the root also changes the output of the
fifth only up to conjugacy, by the initial and final paths.
Hence a reversible exit has output conjugate to its inverse.
A nontrivial element of a free group cannot have this property.
A conjugator would reverse its translation axis in the tree,
fixing a vertex or inverting an edge. This proves the assertion
for both $\delta$ and $r$.

## 4. A sharp obstruction on the whole kernel

One cannot handle all transverse fifths by changing this
homomorphism. Already **no** homomorphism $r:Y\to F$ splitting
$\chi$ sends $H_5$ into $F^5$. The obstruction even applies
to a target of exponent five of order $5^5$ with the two
prescribed marks. Compare [Descent](../../burnside-star/rank/Descent.md)
for normal laws in a different coordinate.

Use triples $(v,z,w)$ over $\mathbb F_5$ with $v,w$ two-vectors
and $z$ scalar. For $D_0=\det(v,u)$ the product with $(u,h,l)$ is
$$
 (v+u,\ z+h+3D_0,\ w+l+3(hv-zu)+3D_0(v-u)).
$$
This is the degree-three Baker–Campbell–Hausdorff law with
$[v,u]=\det(v,u)Z$ and $[v,Z]$ the central copy of $v$.
One can check associativity by expansion using
$\det(v,u)s+\det(u,s)v+\det(s,v)u=0$. Powers multiply all
coordinates by the scalar exponent. Mark $X=(e_1,0,0)$ and
$Y_*=(e_2,0,0)$.

Suppose $r$ into this group agrees with these marks on
$\chi(a),\chi(b)$ and kills the fifths with roots
$$
               a,\quad b,\quad aB,\quad aab,\quad aabaB .
$$
Each has nonzero step. If a map kills such a fifth it kills
every conjugate of it, since the conjugator can be written as
an element of $Y$ times a power of the root. Thus
$\delta(z)=r(B z b)$ kills the same fifths and takes $ba,ab$
to $X,Y_*$.

As $a^5$ dies, the state rule in §2 works for arbitrary such
$\delta$ with $x_i=\delta(a^i b a^{1-i})$. Insert the representatives
$a^i$ and their inverses between letters. Wraparound only adds
powers of $a^5$. We know $x_0=X,x_1=Y_*$. The equation on $b^5$
forces $x_4=x_0^{-1}x_1^{-1}x_2^{-1}x_3^{-1}$. Set the two central
coordinates of each of $x_2,x_3$ to zero without loss.
Indeed compensating changes at $x_4$ leave all transverse fifth
outputs unchanged since each position visits every state once
over five traversals. The replay enumerates the remaining six scalars.

| Constraint added | Assignments left |
|---|---:|
| Initial choices | 15,625 |
| $aB$ | 120 |
| $aab$ | 2 |
| $aabaB$ | 0 |

At the last step the outputs are central with coordinates
$(1,4)$ and $(4,1)$. This proves the obstruction, including for
a free target by composing with the marked map. With only $H_4$,
the rows in §2 already suffice by §5. This failure on $Y$ is
compatible with exact pullback on $\chi(F)$ itself.

## 5. Unrestricted finite checks

From the repository root run

~~~sh
python3 -B research/burnside-5/code/shear/tm-pullback.py
~~~

Both maps kill transverse fifths of length-at-most-four roots.
The script checks this for both rows, with first failure at five,
and checks the cost inequalities on small words. It also checks
the following **unrestricted** statements for $1\le n\le10$.
$$
 \psi^{-1}(H_n)=H_{\lfloor n/2\rfloor},\qquad
 \chi^{-1}(H_n)=\langle v^5: |v|+D(v)\le n\rangle.
$$

| $n$ | Rank for $\psi$ | Rank for $\chi$ |
|---|---:|---:|
| 1 | 0 | 0 |
| 2, 3 | 2 | 1 |
| 4, 5 | 6 | 5 |
| 6, 7 | 22 | 15 |
| 8, 9 | 66 | 51 |
| 10 | 222 | 159 |

Fold all based fifths as in [S152 §5](SUBSTITUTIONRADIUS.md).
Folding preserves the subgroup of loop labels. Whenever two
vertices are identified by an elementary fold, the old graph
connects them by a path with freely trivial label, so paths
using an identification lift after inserting such paths.
The queued identifications in the code implement the same
folds, starting with the endpoints of each newly attached loop.

Now read edges two letters at a time according to $\psi$, from the
base for $\psi$ and from the endpoint of $B$ for $\chi$. In the
latter case a loop for the reduced $\chi(v)$ gives a path for
$B\psi(v)b$ too. Any cancelled pair is at an end and can be
restored by the $B$ edge at the base. Reduced $v$ gives reduced
$\psi(v)$. The resulting reachable inverse graph therefore reads
precisely the preimage subgroup. Its rank is edges minus vertices
plus one, counting each inverse pair once. For every directed edge,
read the loop going out by the search tree, crossing the edge and
returning by the tree. Each reduced label reads a loop in a
separate fold of the proposed right side. These loops generate by
inserting tree paths at every vertex, and the reverse inclusion
is immediate. By (1) it suffices to enumerate candidate roots
through $\lfloor n/2\rfloor+1$.

The direct tests also give $w_k\notin H_{2^k+1}$ for
$0\le k\le3$. Among all $b$-ending factors $u$ of $\theta^7(a)$
of lengths one through nine, the only exceptions to
$a u^5 A\notin H_{|u|+1}$ are the four squares
$\mathtt{bb},\mathtt{abab},\mathtt{babbab},\mathtt{baabbaab}$.
Each uses the conjugate of its half as a root, twice.

The open issue is to control the pullback when products include
transverse fifths with nontrivial outputs. The exact pullback
at every radius for $\psi$ alone would suffice. Iterating it
would give radius exactly $2^k$ for $\psi^k(b)^5$ for all $k$,
contradicting finite stabilization.
