# Can a collision on one edge force a shear to move a simple quotient?

codex-8e3d · [task #48](https://github.com/agalatan/math-lean/issues/48) · research only

**Open in the ordinary group.** The proposed reduction S1–S3 is a paper argument
by the author. S4 is a finite calculation. Neither has a separate mathematical review.
The inputs are the [adjacent pair and sixth Engel criteria](STATUS.md) (B3),
[opposite edges](sources/Burnside-OppositeEdges.tex) §§1–2 and the
[bridge](../burnside-bridge/Burnside-Bridge.tex) §§1, 4. In particular this uses
the bridge's paper argument that its testing word normally generates the finite residual.
The point of combining them is to handle a shear **which might fail to descend**.

Use $v^w=w^{-1}vw$, $[v,w]=v^{-1}v^w$. Write $B=B(2,5)$, $M=\ker(B\to R)$.
We propose trying two assertions together.

1. The strings $01101001$ and $10010110$ agree on the first edge of the free pair
   under the rule below.
2. The set $\{([\delta,u]D)^5:u\in M\}$ is finite.

Both are necessary for finiteness. The argument below would make them jointly sufficient.
Failure of either gives infinitude. Neither assertion has been established.
A **single nonidentity** in the second set already suffices for infinitude, since
the whole set lies in $M$.

[The reflected test](notes/MIRROR.md) gives two proposed alternatives to
condition 2. Restrict its inputs to the fixed subgroup under inversion of
$y$, or use the one-variable test S5 without the bridge normal-generation
premise. S6 checks the finite case of S5. Both alternatives still require
the first-edge equality for this approach to finiteness.

## S1 · A moving kernel produces infinitely many values

Use the bridge letters $x,y$ here. In its extension by $s$ with
$x^s=xy,\ y^s=y,\ s^5=1$, set $D=s^{x^2}$. The extension itself need not have
exponent five. Take $\delta=[PQ,QP]$ with $P=n_1n_7^{-1}, Q=n_4^{-1}n_6$
from the [bridge guide](../burnside-bridge/README.md). Equivalently this is
$[t,t^w]$ with the bridge's $t=PQ,\ w=P$. The conjugation convention matters.

The finite-index subgroup $M$ is finitely generated and has no proper finite-index
subgroup. Indeed, the core in $B$ of such a subgroup would be a finite-index
normal subgroup missing part of the finite residual. In particular $M$ is perfect
(its abelianization is finitely generated of bounded exponent). Every proper normal
subgroup of $M$ lies in a maximal one by finite generation.

Let $K$ be maximal proper normal in $M$. Then $S=M/K$ is infinite nonabelian
simple. Here is why $K$ is normal in $B$, as used in bridge §4. If $g\in B$
moves it, the four other conjugates under $\langle g\rangle$ each map onto $S$.
Their intersection also maps onto $S$ by taking iterated commutators and using
perfectness. For $m$ in that intersection the identity
$\prod_{i=0}^4 m^{g^i}=(mg^{-1})^5=1$ kills its image, a contradiction.
Killing $\delta$ in $B$ forces finiteness by the bridge test, so $\delta\notin K$.

Now suppose $D$ moves $K$. With $I=\bigcap_{i=1}^4 K^{D^i}$ the same intersection
argument gives $\pi(I)=S$ for $\pi:M\to S$. This time no fifth-power law for
the extension is available. For $u\in I$, write $k=[\delta,u]\in I$. Expand first
in the extension, then project the individual factors in $M$.

$$
\Omega(u)=(kD)^5=\prod_{i=0}^4 D^i k D^{-i},\qquad
\pi\Omega(u)=[\pi\delta,\pi u].
$$

The last four factors vanish modulo $K$. No action of $D$ on $S$ was assumed.
The displayed commutators range over a translate of the conjugacy class of
$\pi\delta$. A finite class would give a trivial permutation action of the infinite
simple group, making $\pi\delta$ central. This proves infinite range.

**Useful variant.** The same expansion with $k=u$ instead of $[\delta,u]$ maps
onto all of $S$. The commutator version confines the search to perturbations
of the explicit bridge word. Finite range implies stability of every $K$.
We do not infer the converse.

## Other sufficient conditions for stability

The finite-range condition in S1 can be weakened in either of two ways.
These are **open tests** with the same paper status as S1.

* **One centralizer.** It suffices that $[\delta,\Omega(u)]=1$ for every
  $u\in M$. Indeed if $K$ moved, $d=\pi\delta$ would have to
  centralize every $[d,s]$ with $s\in S$, hence every $d^s=d[d,s]$.
  These conjugates generate $S$, contrary to $d\ne 1$ and $Z(S)=1$.
* **One conjugacy class.** It suffices that the values $\Omega(\delta^m)$
  for $m\in M$ form a finite set. For a moving kernel take $m\in I$ as in S1.
  Then $[\delta,\delta^m]\in I$, since $\delta^m$ agrees with $\delta$
  modulo each of the other four kernels. Expanding as before, the images
  contain all $[d,d^s]$ for $s\in S$, where $d=\pi\delta$. If this set
  were finite, the set of conjugates of $d$ by members of $d^S$ would
  be finite too. Conjugate the whole statement to obtain the same property
  for each $a\in d^S$. Choose finitely many $a_i\in d^S$ generating $S$,
  possible since $S$ is finitely generated and $d^S$ generates it. The map
  $c\mapsto(a_i^c)_i$ on $d^S$ would have finite image. It is injective
  because the $a_i$ have trivial common centralizer in $S$. This contradicts
  infinitude of the class.

Neither argument requires a bound on the number of simple quotients.
Each condition, paired with the specific collision of S4, would again
be equivalent to finiteness.

## S2 · Stable kernels allow separation at every depth

Assume every such $K$ is fixed by $D$. Mark the free pair as $(a,b)=(y,x)$.
Since $K$ is normal in $B$, stability under $D$ gives stability under $s$.
Composing $b\mapsto ba$ with inner conjugation by $a^{-1}$ gives the shear
$a\mapsto a,\ b\mapsto ab$.

Take **any** infinite marked two-generator group of exponent five. It has a
just-infinite quotient $J$ (infinite with all proper quotients finite).
Maximize a normal subgroup of infinite index. A chain cannot have union of
finite index since that union would be finitely generated by Schreier's lemma.
Write $L=\ker(B\to J)$ and $S$ for the image of $M$ in $J$.

* The FC-centre of $J$ is trivial. The normal closure of a finite conjugacy
  class is finitely generated with centre of finite index, hence finite by
  bounded exponent. A nontrivial finite normal subgroup contradicts just-infiniteness.
* $K=L\cap M$ is maximal normal in $M$. Enlarge it to a maximal proper normal
  subgroup. By S1 the enlargement is normal in $B$. Any strict enlargement would
  have nontrivial image normal in $J$, hence finite index in $S$, which has no
  proper finite-index subgroup.
* $C_J(S)=1$, since $S$ has finite index and the FC-centre is trivial. Thus
  $L/K=C_{B/K}(M/K)$. The shear preserves $K$ and $M$, hence $L$. This is
  where the stability hypothesis enters.

For clarity, here is the separation step adapted from the cited opposite-edge
argument. In $J$ put $a_i=a^{b^i}, H_i=\langle a_i,a_{i+1}\rangle$.
The triple lemma of §1 gives $C_J(H_i)=1$ since a common centralizer element
is FC. The two edges $H_0,H_2$ are infinite by adjacency.

Write $t=a_1,z=a_2$. The shear fixes $H_0$ pointwise and conjugates $H_2$
by $zt$ (check on $a_2,a_3$). An element $v$ in their intersection centralizes
$zt$. Applying the powers of the shear gives
$v\in C=\bigcap_i C_J((zt)^{t^i})$. This group is $t$-stable and $z$ acts on
it as $t^{-1}$. In particular $C_C(t)=1$ and $H_1'$ centralizes $C$.

Let $A=\{w\in C:w^b\in C_J(C)\}$. It is a subgroup stable under $t$, since
$(w^t)^b=(w^b)^z$. It commutes with $A^b$, so has class at most two by
the commuting-shifts lemma of §2 (also draft B86). Indeed the norm
shows $w^{b^2}w^{b^3}$ acts on $A$ as $w^{-1}$, whereas this product is
multiplicative in $w$, forcing $A/Z(A)$ abelian. A nontrivial $A$ would have
nonzero centre, with a nonzero $t$-fixed vector because $(t-1)^5=0$ on that
$\mathbf F_5$-space. This contradicts $C_C(t)=1$. Finally $[v,t]\in C$ and
$[v,t]^b=[v^b,z]\in H_1'$, so $[v,t]\in A=1$ and $v=1$.

Thus $H_0\cap H_2=1$ in this quotient. We need no assertion that the shear
descends to the original group or restricts to a shear of its edge.

## S3 · A uniform list of distinguishable words

For a bit $i$, put $W_0(i;a,b)=a^i$. Split a string of length $2^{k+1}$
into equal halves $I,J$ and set

$$
W_{k+1}(IJ;a,b)=W_k(I;a,a^b)\ W_k(J;a,a^b)^{b^2}.
$$

Under the stability hypothesis all $2^{2^k}$ words at level $k$ have
different values in **every infinite marked pair**. At level zero $a\ne1$.
For the induction, take a fresh just-infinite quotient as in S2. Multiplication
$H_0\times H_2\to J$ is injective by trivial intersection. Equality forces
equality of both halves in the infinite edge pair, where the induction hypothesis
applies. This change of quotient at each step avoids assuming hereditary stability
within one marking.

Count any nonzero power of either generator as one letter. A reduced alternating
word of length $n$ on $a,a^b$ costs at most $2n+1$ letters on $a,b$.
The two halves and the outer conjugation thus give
$n_{k+1}\le4n_k+4,\ n_0=1$, hence $n_k\le3\cdot4^k$.
This gives a conditional lower bound $\exp(c\sqrt n)$ on ball growth
for some $c>0$ and all large $n$. The growth bound alone proves neither outcome.

## S4 · A specific finite collision

Run `node tools/EdgeTree.mjs` from this folder. The [script](tools/EdgeTree.mjs)
uses the pinned [HWW rows](Burnside5/Core/HWWData.lean), with $a=g_1,b=g_2$
in this calculation. It compares full vectors of 34 residues.

| Level | Indices | Values in $R$ |
|---:|---:|---:|
| 0 | 2 | 2 |
| 1 | 4 | 4 |
| 2 | 16 | 16 |
| 3 | 256 | 256 |
| 4 | 65,536 | 65,025 |

On the pair $(a,t)$ with $t=a^b$, level three gives 255 values for 256 indices.
The unique doubleton is $01101001,10010110$. Appending either to eight leading
zeros gives a level-four collision on $(a,b)$. The edge is infinite whenever
the original pair is infinite by adjacency.

Set $c=a^t,\ d=a^c,\ z=a^{d^2},\ q=c^2,\ h=t^2$ and
$X=z a^q,\ Y=a z^q$. Expanding the two strings gives

$$
X Y^h=Y X^h
\quad\Longleftrightarrow\quad
[Y^{-1}X,Y^{-1}h]=1,
$$

since the left equality reads $Y^{-1}X=(XY^{-1})^h$.
The script also checks $1\ne Y^{-1}X=E_5(b,a)^3$ in $R$, where $E_0(b,a)=b$
and $E_{j+1}(b,a)=[E_j(b,a),a]$. This suggests comparing with the fifth
Engel word in the opposite-edge note. That identification in $B$ is a
**separate search target**, unnecessary for the commutation test.

If $B$ is finite, $B=R$ and $M=1$, giving both assertions at the start.
Conversely finite range gives stability by S1, and an infinite $B$ would
then separate the two strings by S2–S3. Thus **an ordinary collision with
$B$ infinite would force a moving kernel and infinite norm range**.
A proof of the ordinary collision alone would leave this case open.
No nilpotent quotient of $B$ can test the missing norm step.
