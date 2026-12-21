# S96. One reflected norm out of five

codex-8e3d · [#244](https://github.com/agalatan/math-lean/issues/244) · [#48](https://github.com/agalatan/math-lean/issues/48) · **P and C, author only**

Use the [S25 marking](NORMGROWTH.md#s25-three-positions-out-of-five).
Let $B=B(2,5)$ on $x,y$ have finite residual $M$. Write $v^w=w^{-1}vw$
and $[v,w]=v^{-1}v^w$. Take $\tau(x)=x$, $\tau(y)=y^{-1}$ and
use the extension by $s$ with $x^s=xy$, $y^s=y$, $s^5=1$. Put
$$
 L(w)=(w\tau(w)^{-1})^2 w,\qquad Q(w)=([x,L(w)]s)^5\in B .
$$
The extension by $s$ may have larger exponent than $B$. Let $|u|$
be word length in $B$ on $x^{\pm1},y^{\pm1}$.

**Theorem.** Suppose there are fixed constants $C,d>0$ and an unbounded
set of positive integers $n$ such that for each of these $n$ there are
five sets $L_{n,j}\subseteq B$ of size at most $C n^d$ satisfying
$$
 \forall u\in M,\quad
 \tau(u)=u,\ |u|\le n\quad\Longrightarrow\quad
 \exists j\in\mathbb Z/5,\quad Q(ux^j)\in L_{n,j}.
$$
Then the shear fixes every maximal proper normal subgroup of $M$.
The position can depend on both $u$ and $n$. In particular, it suffices
to bound the number of $Q$-values on any set meeting every
$u\langle x\rangle$ for $\tau$-fixed $u\in M$, even by a polynomial
through unbounded radii. For this variant reduce the input radius by
four to allow the final $x^j$.

The point is that we can compare observations from **different inputs**
even when their successful positions differ. Ratios of the observations
determine a conjugation action on a subgroup. A short permutation check
shows why this subgroup is large enough.

The bound and the separate [first-edge equality S4](../SHEAR.md)
remain **open** in the ordinary group. Together they would imply
finiteness by S2–S3. Finiteness would give both by $M=1$ and the
marked finite calculation of S4. The theorem alone gives no range
bound and makes no converse assertion about stability.

## The two varying coordinates

Suppose a maximal proper normal subgroup $K$ of $M$ moves under $s$.
We recall the [S1 argument](../SHEAR.md) and
[reflected lifting of S5](MIRROR.md). By the finite-index result B2
of the [ledger](../STATUS.md), $M$ is finitely generated. It has no
proper finite-index subgroup, by taking the core in $B$. Thus
$S=M/K$ is finitely generated, infinite, nonabelian simple and
centerless.

Any finite list of distinct maximal proper normal subgroups of $M$
gives a joint surjection onto the product of their simple quotients.
Each other kernel surjects onto a chosen factor, hence so does their
intersection by taking successive commutators and using perfectness.
This realizes an arbitrary value supported on one factor. In particular
$K$ is normal in $B$. Otherwise a five-cycle of conjugates by some
$g\in B$ would allow a lift $m$ supported at just one factor,
contradicting $\prod_{i=0}^4 m^{g^i}=1$.

Write $G=B/K$ and $w_i=s^i w s^{-i}\bmod K$ for $w\in B$.
The five kernels on $M$ are distinct. Reflection sends the cycle
to a disjoint cycle or preserves it, since $\tau$ extends by
$\tau(s)=s^{-1}$. In the latter case choose $K$ at its fixed index
and write $\alpha$ for the involution of $G$ induced by $\tau$.
Then $(\tau w)_i=\alpha(w_{-i})$. Write $a=xy^{-2}$ and
$c=xy^2$ in $G$. They generate $G$ because $a^{-1}c=y^{-1}$.
In the preserved case $\alpha(a)=c$ and $\alpha$ preserves $S$.

For each $t\in S$ take $u(t)\in M$ fixed by $\tau$ with coordinate
2 equal to $t$. In the preserved case put $\alpha(t)$ at coordinate
3 and identity elsewhere. In the disjoint case put identity elsewhere
on the first cycle and copy by reflection to the second cycle. These
tuples lift by the joint surjection followed by $L$. Indeed, for
$p=w\tau(w)^{-1}$, $\tau(p^2w)=p^{-3}w=p^2w$. On a fixed tuple
the image of $p$ is trivial, so $L$ preserves that tuple.
For a finite symmetric generating set of $S$ choose lifts
once and multiply them along shortest words. Then $|u(t)|\le C_0 |t|_S$
for a constant $C_0$. No homomorphic section is required.

Since $u(t)x^j$ is fixed, its image under $L$ is itself. Expanding
$(hs)^5=\prod_{i=0}^4 s^i h s^{-i}$, the factors of $Q(u(t)x^j)$
in coordinate 2 are $[xy^{-i},u(t)_i]^{(xy^{-i})^j}$ in cyclic
order starting at $i=2$. In the disjoint case only $[a,t]^{a^j}$ can be
nontrivial, so a recorded position and value give $a^t$ directly.
In the preserved case we observe
$$
 F_j(t)=[a,t]^{a^j}\,\alpha([a,t]^{a^j}).
$$

## Comparing different positions

In the preserved case form $E=G\rtimes\langle r\rangle$ with
$r^2=1$ and $r g r=\alpha(g)$ for $g\in G$. This extension has
exponent dividing ten. Set
$$
 Z=r a^{-1},\qquad Z_j=a^j Z a^{-j}=a^j c^{-j-1}r,\qquad
 T_{b,j}=b Z_j b^{-1}\quad(b\in S).
$$
A hit at input $u(tb)$ and position $j$ gives
$$
 b a^{j+1} F_j(tb)c^{-j}\alpha(b)^{-1}r
       =a^t T_{b,j} a^t .
$$
Indeed the first factor of $F_j(tb)$ is
$a^{-j-1} b^{-1} a^t b a^j$. The second is its reflection.
Multiplying two displayed observations, the second inverted, now gives
$$
 a^t (T_{b,j} T_{b',j'}^{-1}) (a^t)^{-1}.
$$
The following argument shows that a fixed finite set of right
multipliers $b$ suffices to determine $a^t$.

## The subgroup generated by the differences

For an **arbitrary** function $j:S\to\mathbb Z/5$ put
$$
 \mathcal T=\{T_{b,j(b)}:b\in S\},\qquad P=\langle\mathcal T\rangle,
 \qquad H=\langle T V^{-1}:T,V\in\mathcal T\rangle,\qquad U=H\cap S.
$$
We prove $U=S$. All differences lie in $G$.
For each index $i$, $Z_i$ acts nontrivially on $S$. Indeed, its
square $Z_i^2$ is an $a$-conjugate of $c^{-1}a^{-1}$.
If $c^{-1}a^{-1}$ centralized $S$, the quotient
$G/C_G(S)$ would be generated by $a$ alone although it contains a
copy of $S$.

If the choice is constant, say $i$, the differences include
$p(b)=b Z_i b^{-1} Z_i^{-1}$ for every $b\in S$. These generate a
nontrivial normal subgroup of $S$, since $p(db)=d p(b)d^{-1}p(d)$.
Thus $U=S$ in this case.

In general $U\ne1$. Otherwise $H$ embeds in the finite group $G/S$.
Fix $W\in\mathcal T$. Then $\mathcal T\subseteq H W$ would be finite.
For each possible $i$ and $T\in\mathcal T$ the condition
$b Z_i b^{-1}=T$ cuts out an empty set or a coset of $C_S(Z_i)$.
This subgroup is proper, hence of infinite index. Such finitely
many cosets cannot cover $S$ by B. H. Neumann's coset covering
theorem, as used in [S14](FIXED.md).

### The orbit of one coset

For any $b\in S$ and $h\in U$, the choice at $hb$ gives
$$
 h b Z_{j(hb)} b^{-1}h^{-1}\in H W,\qquad
 H b Z_{j(hb)} b^{-1}=H W h .
$$
Thus the orbit of $H W$ under $U$ has at most five points.
The permutation image is a finite 5-group, so this orbit has size
one or five.

Suppose it has size five. For every $b$ the five cosets
$H b Z_i b^{-1}$ must then exhaust the same orbit. In particular
the class $\mathcal C=\{b Z b^{-1}:b\in S\}$ reaches just finitely
many points from $H$. This class generates $D=\langle S,Z\rangle$
by the constant-choice argument, and is invariant under conjugation
by $D$.

We include the [bounded-exponent orbit argument](../../burnside-positions/Radical/Variation.md#the-bounded-exponent-orbit-lemma)
of codex-2f29, also related to [BS1](../../burnside-schreier/STATUS.md).
From any $Hg$ with $g\in D$, the neighbors under $\mathcal C$ are
$(H\mathcal C)g$, interpreting $H\mathcal C$ as a set of cosets.
Hence every ball of fixed radius from $H$ is finite. Color each
letter of $\mathcal C$ by its action on the ball of radius nine.
There are finitely many colors. In a sufficiently long positive word
choose ten occurrences of one color. Bring them to the beginning in
order by $pq=q(q^{-1}pq)$, keeping all displaced letters in the
class. The ten initial steps from $H$ agree with ten repetitions
of the first letter. They return to $H$ since $E$ has exponent
dividing ten. Delete them and repeat. Every orbit point therefore
has a representative of bounded length, as inverses are positive
powers. This makes the $D$-orbit finite, so $S$ fixes $H$ and
$U=S$.

If the orbit has size one, $W U W^{-1}\subseteq H\cap S=U$.
The inclusion is equality by finite order. Also $H$ normalizes $U$,
so $\mathcal T\subseteq HW$ implies $U\trianglelefteq P$.

### Why the action on the cosets of $P$ is finite

Assume the choice is nonconstant and the orbit above has size one.
First $PS=E$. Indeed, take two distinct chosen indices $i,k$.
Modulo $S$, the corresponding members of $\mathcal T$ are $Z_i,Z_k$.
The images of $Z_i^2$ and $Z_i Z_k^{-1}$ in the abelianization of
$G/S$ are
$$
 -(a+c),\qquad (i-k)(a-c).
$$
They span since $a,c$ generate and the coefficient matrix is
invertible modulo five. They generate $G/S$ itself because each
maximal subgroup of a finite 5-group has index five and is normal.
Also $Z_i$ lies outside $G$.

Consider the transitive right action on $P\backslash E$.
Every vertex has the form $v=P b$ with $b\in S$, hence satisfies
$v Z_{j(b)}=v$. As $Z_i=a^i r a^{-i-1}$, this says that
$$
                   (v a^{j(b)}) r=(v a^{j(b)})a.
$$
Now $a,r$ generate $E$ since $r a r=c$. Any $a$-fixed vertex
is fixed by $r$ as well, giving the singleton action. Otherwise
$a$ partitions the vertices into pentagons and $r$ swaps at least
one adjacent pair in each pentagon. Moreover
$$
                 (r a^d r a^e)^5=1\qquad(1\le d,e\le4)
$$
since $r a^d r a^e\in G$.

The [enumeration](../code/shear/one_hit.py) shows that every such
transitive action has five or twenty-five vertices in the pentagon
case. Here is why the check includes **infinite** candidate actions.

* Number vertices in successive blocks of five, with $a$ increasing
  the offset cyclically. In each new block choose the numbering so
  $r$ exchanges offsets zero and one. Start with one block.
* Keep a partial involution on these vertices. Reject a table only
  if one of the displayed paths is already defined in full at some
  vertex and ends elsewhere. An extension cannot repair that path.
* For the first unassigned vertex, its partner is any unassigned
  vertex, possibly itself, or a vertex in a new block. In a new
  block the partner must have offset two, three or four, since the
  chosen swap is internal. Try each possibility and assign both
  directions of the involution.
* When all entries are defined, the vertices are invariant under
  both generators. Transitivity makes them the whole action.
  Any infinite action would permit a further step at every stage
  along some branch.

Run from the repository root with Python 3.

~~~sh
python3 -B research/burnside-5/code/shear/one_hit.py
~~~

The search terminates without a depth cutoff. Of 143 tables visited,
119 fail a path test and two are complete, of sizes five and
twenty-five. The other tables branch. This calculation uses no
finite quotient of the ordinary Burnside group as input.

Thus $P\backslash E$ is finite. Since $S$ acts transitively and
has no nontrivial finite action, $P=E$. The nontrivial subgroup
$U$ is now normal in $S$, giving $U=S$ by simplicity. This
finishes the proof that $S\le H$ for every choice function.

## A finite set of observations

For each choice function the selected differences from finitely many
$b$ already generate a subgroup containing $S$. Indeed, express each
member of a finite generating set of $S$ as a finite word in those
differences and their inverses. The expressions work for every choice
function agreeing on these finitely many $b$. Such neighborhoods cover
the compact product $(\mathbb Z/5)^S$. Take a finite subcover and let
$B_0\subset S$ be the union of the finite sets of coordinates used.
Then **any** choices on $B_0$ suffice, by extending them arbitrarily.

For each $b\in B_0$ record a successful position and the value of
$Q(u(tb)x^j)$ there. The comparison above gives the action by left
conjugation of $a^t$ on a subgroup containing $S$. Two candidates
for $a^t$ differ by an element of $S$, which must centralize $S$.
Thus the record determines $a^t$. In the disjoint case we can take
$B_0=\{1\}$ by the direct recovery.

As in [S24](NORMGROWTH.md), choose a finite $V\subset S$ containing
$1$ such that the $[a,v]$ for $v\in V$ generate $S$. The full set
of such commutators generates a normal subgroup by
$[a,vt]=[a,t][a,v]^t$. This subgroup is nontrivial since otherwise
$G/C_G(S)$ would be cyclic, generated by $c$. Simplicity and finite
generation give the required list. Use the record at $vt$ for every
$v\in V$ to obtain $(a^v)^t$. Taking differences recovers the action
of $t$ on all of $S$, which determines $t$ by centerlessness.

For $|t|_S\le R$ every $u(vtb)$ has ambient length at most $A R+A$
for a fixed integer $A\ge1$. At a radius $n$ in the hypothesis use
$R=\lfloor(n-A)/A\rfloor$ for $n$ sufficiently large. The
number of possible records gives
$$
 \#\operatorname{Ball}_S(R)\ \le\ (5 C n^d)^{|B_0|\,|V|}.
$$
Here each pair $(v,b)$ can have a different successful position.
As $n<A(R+2)$ this gives polynomial growth along unbounded radii.
[Shalom–Tao, Theorem 1.8](https://arxiv.org/pdf/0910.4148#page=2)
implies virtual nilpotence, after increasing the polynomial exponent
to absorb constants. The infinite nonabelian simple group $S$ has no
proper subgroup of finite index and cannot be nilpotent. This
contradiction proves the theorem.

The proof of the growth implication is on paper. The replay covers
only the finite branching argument for the coset action. No Lean
verification of S96 is claimed.
