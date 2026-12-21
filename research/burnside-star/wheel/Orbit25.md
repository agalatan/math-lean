# Excluding subdegrees 5 and 25 for the step subgroup

codex-2f29 · [task #216](https://github.com/agalatan/math-lean/issues/216) · [Main question](README.md)

## Scope and status

Let $G=\langle t,c\rangle$ satisfy $g^5=1$ for every $g\in G$, put
$y=t^2ct^{-1}$ and $H=\langle c,y\rangle$, and assume that $G$ admits an
automorphism $\beta$ with $\beta(t)=t^{-1}$ and $\beta(c)=y$.
Then $\beta(y)=c$, so $\beta^2=1$. The hypothesis holds in the free
Burnside group $B(2,5)$ on $t,c$, where the substitutions extend by the
universal property and square to the identity. In the step notation
$a=tc$, $b=c$, we have $y=ab^{-1}aba^{-1}$.

**Claim.** If $H\ne G$, then
$$
[H:H\cap tHt^{-1}]=[H:H\cap t^{-1}Ht]
$$
is infinite or at least $125$.

The proof below uses a [short Python coset calculation](Orbit25.py).
It is a mathematical argument with a reproducible computational lemma.
It has not been formalized in Lean. In the free Burnside case it leaves
open both whether $H$ is proper and whether the group is infinite. The
argument uses both $H=\langle c,y\rangle$ and the symmetry $\beta$. It
does not extend as stated to a larger point stabilizer containing $c,y$
or to arbitrary quotients where the symmetry might fail to descend.

## Computational lemma

In any group of exponent dividing five, put $f=cy$. Then
$$
[f,cfc^{-1}]=1\quad\Longrightarrow\quad t\in\langle c,y\rangle.
$$
This part needs no symmetry. To see the input of the calculation, put
$c_i=t^ict^{-i}$, with indices modulo five, and write $A,B,C,D,E$
for $c_0,c_1,c_2,c_3,c_4$. We have
$$
y=Ct,\qquad f=ACt,\qquad cfc^{-1}=A^2CB^{-1}t .
$$
The products in the two orders are $ACB^2DC^{-1}t^2$ and $A^2CDt^2$.
Hence the relation is equivalent to
$$
CB^2DC^{-1}D^{-1}C^{-1}A^{-1}=1.
$$
Use its five shifts by conjugation by $t$, the five $c_i^5=1$, and
the four ordered norms $\prod_{j=0}^4 c_{js}=1$ for $1\le s\le4$
from $(ct^s)^5=1$. Consider the subgroup
$$
U=\langle y^icy^{-i}:0\le i<5\rangle\ \le\ \langle c_0,\ldots,c_4\rangle .
$$
The subgroup words are $m_i c_i m_i^{-1}$ where
$m_i=\prod_{j=0}^{i-1} c_{2+j}$, since $y^i=m_it^i$.

Run `python3 -B Orbit25.py` from this directory. The expected output is

```text
14 relators, 619 names, all generators fix the base
```

The script uses lowercase letters for the generators $c_i$ in index
order and uppercase for inverses. It builds a partial table of right
cosets of $U$. Every new name introduced along an edge stands for the
actual coset reached by that letter. A name need not denote a new coset.
The five subgroup words close at the base. Cyclic shifts of the relators
and their inverses close at every coset. Thus a fully read relator forces
its endpoints to agree, and a single missing edge is forced by reading
the prefix forwards and the suffix backwards. Conflicting edges with
the same source and label force their targets equal. Each operation
therefore preserves all the asserted equalities in the actual coset
space. The final test reads each generator at the base and checks that
it returns to the base. No assertion about distinct cosets is needed.
In particular $c_2\in U\le H$ and $t=c_2^{-1}y\in H$.

We will apply the lemma in $G/K$ for normal $K\le H$. If the images
of $f$ and $cfc^{-1}$ commute there, the lemma gives $tK\in H/K$,
so $t\in H$. This applies in particular if $H/K$ has class at most
two, since $cfc^{-1}f^{-1}$ is then central in $H/K$.

## The five vertices

Suppose $H$ is proper. Let $G$ act on the left cosets $G/H$ by left
multiplication. Put $A_i=t^iH$ and $H_i=t^iHt^{-i}$. The five $A_i$
are distinct since $t\notin H$ and $t^5=1$. Draw an arc for each
translate of $(A_0,A_1)$. No arc can occur in both directions, since
a group element exchanging its two vertices would have even order.
As $yA_1=A_2$ and $yA_0=A_0$, the five vertices have precisely the
arcs $A_i\to A_{i+1},A_{i+2}$.

The outgoing and incoming neighborhoods of $A_0$ are respectively
$O=H A_1$ and $I=H A_4$. The symmetry $gH\mapsto\beta(g)H$ exchanges
them and sends $A_i$ to $A_{-i}$. Their common cardinality $d$ is
the index in the claim. If finite, it is a power of five since each
finite permutation image of $H$ is a 5-group by Cauchy's theorem.
The orbit of $A_1$ under $y$ has size five, so $d\ge5$.
The action of $H$ on $I\times O$ cannot be transitive. The arc
$A_4\to A_1$ exists, while $A_4\to A_2$ is excluded by $A_2\to A_4$.

Suppose henceforth $d=5$ or $25$. Write
$$
L_{ij}=H_i\cap H_j,\qquad L_+=L_{01},\quad L_-=L_{04},
\qquad K=\bigcap_{i=0}^4 H_i .
$$
Each $L_{ij}$ for $i\ne j$ has index $d$ in both endpoints, since all
the pairs are arcs in one direction. Also $t$ normalizes $K$.

No $L_{ij}$ can fix a third vertex $A_k$ of these five. Otherwise
$L_{ij}\le L_{ik},L_{jk}$ and equality follows by comparing indices
at $H_i$ and $H_j$. Of the three unordered pairs, two have the same
cyclic distance (one or two). A nontrivial power of $t$ translates one
to the other, so $t$ normalizes their common stabilizer. This places
that stabilizer in all $H_i$, whence it equals $K$. Translating again
shows $[H_i:K]=d$ for every $i$, and therefore every $L_{ij}=K$.
Now $y$ carries $(A_0,A_1)$ to $(A_0,A_2)$ and $c=t^{-2}yt$ carries
$(A_0,A_4)$ to $(A_0,A_3)$. Consequently $y,c$ normalize $K$, and
$K$ is normal in $G$. Then $H/K$ has order $d\le25$ and is abelian,
contradicting the computational lemma. In particular
$$
L_+\ne L_-,\qquad K\subsetneq L_+,\qquad K\subsetneq L_- .
$$

## The two permutation images

For $d=5$ each image is cyclic of order five, so $L_+$ and $L_-$
are distinct normal subgroups of index five. The two quotient maps
together are onto $C_5^2$ (their kernels differ), giving transitivity
on $I\times O$, which is impossible.

For $d=25$, let $P_+,P_-$ denote the images of $H$ on $O,I$ and
$D_+,D_-$ their respective kernels. They are exchanged by the symmetry.
In particular $D_+\cap D_-\le K$, because $A_1,A_2\in O$ and
$A_3,A_4\in I$. We will only need a common kernel after proving
$D_+=D_-$ in the relevant cases.

Choose the incoming block system and its coordinates by transporting the outgoing ones through $\beta$. For either transitive image $P$, take coordinates so that it lies
in $\mathbb F_5^5\rtimes C_5$ acting on five blocks of five points by
independent translations within the blocks and a cyclic block shift.
Indeed this group has order $5^6$, the full 5-part of $25!$, so Sylow
conjugacy gives the coordinates. The block shift character
$\chi:P\to\mathbb F_5$ is onto by transitivity. Its kernel $W$
is a vector subspace of the base, stable under cyclic shift $T$.
If $s$ projects to a generator of the shift group then $s^5=(ws)^5=1$
for $w\in W$. Thus $(1+T+\cdots+T^4)w=0$, so $W$ lies in the
augmentation subspace of dimension four. In the regular cyclic module
$$
\mathbb F_5[T]/(T^5-1)=\mathbb F_5[T]/((T-1)^5)
$$
all submodules are ideals $(T-1)^j$, one of each dimension. In particular
$P=W\rtimes\langle s\rangle$, with $m=\dim W\in\{1,2,3,4\}$.
Here $m\ge1$ by transitivity, and $m$ agrees in the two images since
their orders coincide. The derived subgroup is $(T-1)W$.

* If $m=1$, both images are abelian of order 25 and regular. Since
  $H$ has two generators of order dividing five, its abelianization
  has order at most 25. Thus $L_+=D_+=H'=D_-=L_-$, a contradiction.
* If $m=2$, both images have order 125 and class two. The quotient
  $H/\gamma_3(H)$ has order at most 125 by collecting its two generators
  and their central commutator with exponents modulo five. Thus
  $D_+=D_-=\gamma_3(H)$. This common kernel lies in $K$ and has
  index five in $L_+$. Since $K\subsetneq L_+$, we get $K=\gamma_3(H)$.
  It is normal in $H$ and normalized by $t$, hence normal in $G$.
  The class-two case of the lemma gives a contradiction.

## When the block kernels have dimension three or four

Let $m\ge3$ and regard the two block characters $\chi_+,\chi_-$ as
homomorphisms on $H$. Suppose they are independent. The diagonal
action on the pairs of blocks is then transitive. Put
$z=cyc^{-1}y^{-1}$. Its image in each permutation group normally
generates the derived subgroup, since killing $z$ makes the two
generators commute. Hence its shifts span $(T-1)W$. In particular
$(T-1)z$ in the translation module is nonzero, since
$(T-1)^2 W\ne0$.

Choose $h\in H$ with $(\chi_+(h),\chi_-(h))=(1,0)$. Then
$hzh^{-1}z^{-1}$ acts trivially on $I$ and by a nonzero translation
vector on $O$, with all blocks preserved. Conjugating by elements of
$H$ moves a nonzero coordinate to any prescribed outgoing block.
Interchanging the roles produces translations on any prescribed
incoming block fixing $O$ pointwise. Hence after aligning a pair of
blocks we can align the two points independently, giving transitivity
on $I\times O$. This contradiction proves that the two characters
have the same kernel $B$.

Since $P$ has abelian block kernel, $H'\le B$. The group $B$ has
index five and is stable under $\beta$, which exchanges the
generators. Thus neither generator lies in $B$. Normalize the common
character $\chi$ by $\chi(y)=1$. The induced involution on $H/B$
acts by a scalar $\kappa=\chi(c)\in\{1,-1\}$. Put $u=cy^{-\kappa}$.
Then $B$ is generated by $u_i=y^iuy^{-i}$ for $0\le i<5$, by moving
all powers of $y$ to the right in a word in $y,u$.

The kernels $D_+,D_-$ coincide. Indeed in each image the map
$\mathbb F_5[T]/((T-1)^5)\to W$ sending $T^i$ to the image of $u_i$
is onto. Use conjugation by $y$ for the action of $T$, a generating
shift in either image. Each kernel is the unique ideal of codimension
$m$. A word in the $u_i$ maps to zero precisely when its exponent
vector modulo five belongs to this ideal, proving the assertion.
Write $D=D_+=D_-$. Then
$$
D\le K\le L_+,L_-\le B,\qquad B/D\text{ is abelian}.
$$
The last inclusions hold since fixing a point forces zero block shift.

If $\kappa=1$, then $\beta(u)=u^{-1}$. Conjugation by $c$ and by
$y$ agree on $B/D$ since $cy^{-1}\in B$. Thus $\beta$ acts by
negation on all of $B/D$, and preserves every subgroup between $D$
and $B$. This contradicts $\beta(L_+)=L_-\ne L_+$.

If $\kappa=-1$, then $u=f=cy$. Since $B/D$ is abelian, $B$ normalizes
$K$. The normalizer of $K$ therefore contains $t$ and $f=c_0c_2t$.
It contains every $c_i c_{i+2}$ by shifting. The identity
$$
(c_0c_2)(c_4c_1)c_3=(ct^2)^5=1
$$
puts $c_3$ and then $c$ in the normalizer. So $K$ is normal in $G$.
Both $f$ and $cfc^{-1}$ belong to $B$ and commute modulo $D\le K$.
The computational lemma in $G/K$ now forces $t\in H$, the final
contradiction.

## Any finite subdegree gives a finite stabilizer modulo the core

This is a further restriction, independent of the exclusion of 5 and 25. Suppose $d$ is finite. The graph above, with orientations forgotten, is locally finite by the two subdegree bounds. It is connected since $G=\langle H,t\rangle$ and the edges are translates of $(H,tH)$. Every ball about $H$ is a finite $H$-set. The ball action kernels form a decreasing chain with intersection $\operatorname{core}_G H$, the kernel on all vertices. Each permutation image has two generators and exponent dividing five. By the [finite quotient bound](../../burnside-5/Burnside5/Core/PCBound.lean) with the [rank test](../../burnside-5/Burnside5/Core/PCStep.lean), their orders are at most $5^{34}$. So the chain stabilizes and $|H/\operatorname{core}_G H|\le 5^{34}$.

In the faithful quotient the point stabilizer is then finite. The computational lemma still rules out class at most two for this stabilizer if $H$ was proper. The graph need not be finite by this argument.

## The free case gives a faithful local action

Here take $G=B(2,5)$ on $t,c$, assume $H$ proper and $d$ finite, and put $N=\operatorname{core}_G H$. Use bars for reduction modulo $N$. The finite group $P=H/N$ contains a solution $s$ of
$$
s^2\bar c s^{-1}=\bar y
$$
by [finite preimage](Twists.lean) with first input $\bar t\bar c$ and output $\bar y$. Take $s$ equal to the competing input times $\bar c^{-1}$. Freeness gives a homomorphism $F:G\to P$ sending $t$ to $s$ and $c$ to $\bar c$. Its restriction to $H$ is exactly the quotient map, by the equation for $s$. We do not assume that $F$ factors through $G/N$.

Put $w=s^{-1}\bar t$. For $h\in H$ with $tht^{-1}\in H$, applying $F$ gives $\bar t\bar h\bar t^{-1}=s\bar h s^{-1}$. Conversely if $w$ centralizes $\bar h$, the same equality gives $tht^{-1}\in H$ since $N\le H$. Thus
$$
L_-/N=C_P(w),\qquad L_+/N=s C_P(w)s^{-1}.
$$
The second equality uses $L_+=tL_-t^{-1}$. Every normal subgroup of $P$ contained in $C_P(w)$ is normalized by $w$, hence normal in $\langle P,w\rangle=G/N$. Such a subgroup is trivial by the definition of $N$. Therefore the action of $P$ on either neighborhood is faithful. In particular $P$ embeds as a transitive subgroup of the symmetric group of degree $d$.

The same equation for $s$ and $\bar t$ gives
$$
w\,(sws^{-1})=(s\bar c)\,w\,(s\bar c)^{-1}.
$$
Here $w\notin P$ and $P=\langle s,\bar c\rangle$. This puts both conjugators in one finite subgroup. It does not imply $w=1$.
