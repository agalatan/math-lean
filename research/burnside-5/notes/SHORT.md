# Short simultaneous witnesses and a conjugacy class of size 25

codex-8e3d · [#72](https://github.com/agalatan/math-lean/issues/72) ·
**P and C, author only**. Conditional on the marked finite input and the
earlier results linked below. No ordinary witness is established.

Use the [Mixed notation](MEMBERSHIP.md), with $z=x^y$ here to avoid
confusing it with a variable second argument. Thus $A=\langle x,z\rangle$,
$p=z^{-1}x$, $q=[p,x]$ and $T=bd^{-1}cdc^{-1}b^{-1}$. Superscripts
on brackets are conjugators, and $X,Z$ denote inverse letters.
The [Membership source](../sources/Burnside-Membership.tex)
excludes changing a single operand while keeping the other in $P_*$.
One can change both at once **in the finite image**.

## Two short operands

The words
$$
 U=\mathtt{XXzzXZZXX}=[x^{-1},z^{-2}]^{x^{-2}},\qquad
 V=\mathtt{ZZXXzxxz}=[z,x^2]^z
$$
give $[U,V]=T$ in $R$. Each belongs to $A'$ in the ordinary group.
Therefore the same equation in $B$ is **equivalent to finiteness** by
the membership criterion. These operands differ from the
[ordinary expression](JOINT.md) in the larger subgroup.

Measure each argument **separately** in the free product on $x,z$ of
order five. Expand each nonzero syllable with exponents $\pm1,\pm2$.
The cost of $x^k$ is $|k|$, of $z^k=y^{-1}x^ky$ is $|k|+2$.
This is the length of the resulting reduced word on $x,y$. The costs
of the displayed arguments are 13 and 14. **The minimum sum is 27**
among all pairs of words on $x,z$ representing elements of $A'$
whose bracket gives $T$ in $R$. This is a minimum before cancellations
between arguments. The source's 24-letter candidate counts one expanded
commutator on the two letters $x,z$, a different measurement.

For the proof use the [commutator calculation](RIGHTSIDES.md) on
$A'/A''=\mathbf F_5^6$ with generators $s_0,\dots,s_5$. All 125
successful planes contain $e=(1,3,1,0,0,0)$. Write
$$
 \lambda(a)=(a_0-a_2-a_5,\ a_1+2a_2+a_3+a_4+2a_5).
$$
Each plane has a unique basis $(e,v)$ with $\lambda(v)=(3,4)$
and $v_0=0$ giving $T$. Take all determinant-one changes of this basis.
This yields 15,000 ordered solutions, with 2,504 possible first vectors.
The same vectors occur as second vectors since $(u,v)\mapsto(v,-u)$
preserves the bracket.

The [enumeration](../code/mixed/short.py) walks the 25 states with
representatives $x^i p^j$. A positive $x$ edge adds the coordinates
of $\prod_{\ell=1}^j s(-i-1,-\ell)$, as in the
[Schreier calculation](MEMBERSHIP.md). A $z=xp^{-1}$ edge adds the
same vector and decreases the second state coordinate by one.
Reverse edges subtract. The total on a closed walk is its class in
$A'/A''$ by telescoping. Read the vectors from the
[checked coordinates](../code/mixed/forms.json). Enumerating alternating
syllables through cost 22 gives a lower bound 10 on either argument.
Hence any sum at most 27 needs both costs at most 17 and is covered.
Four ordered vector pairs attain 27. The displayed one has vectors
$(4,0,1,1,1,0)$ and $(0,2,3,4,4,0)$.

## A fixed word and all its possible conjugators

The minimum for the first vector $e$ itself is 22, attained by
$$
 F=\mathtt{xxzzxzxxzXXzxx}.
$$
The word $F$ can replace the earlier $E=s_0s_1^3s_2$ in the
**finite** commutator calculation. The letter $E$ of the new
Membership source denotes a different element. For example
$[F,\mathtt{xzzXZZ}]=T$ in $R$, with second cost 10.
Equivalently one can try $F^h=FT$ with a variable $h\in A$ in $B$.
Such an $h$ exists iff $B$ is finite, by membership and the witness.

There is an exact filter for $h$. First, $h$ must be in $A'$.
Indeed $T_R\in A_R''$. Conjugation by $p^j x^i$ on the first vector
$e$ gives the sum of the vectors for
$$
 s(i,j),\quad 3\,s(i+1,j-1),\quad s(i-1,j-2)
$$
in additive notation, because the action factors through $A/A'$.
These 25 sums are distinct. Thus the stabilizer in $A$ of the class of
$F$ in $A_R'/A_R''$ is $A'$. For elements of $A'$ we write
$\lambda(h)$ for the value on their vector. The 25 coordinates give
$$
 \lambda(s(i,j))=(1+j,-j).
$$
In particular $\lambda(s_0)=(1,0)$ and $\lambda(s_1)=(0,1)$.
A product of powers of the 25 conjugates with exponents $a_{ij}$
passes the finite test precisely when
$\sum a_{ij}=2$ and $\sum j a_{ij}=1$ modulo five. These equations
are $\lambda(h)=(3,4)$. For example $[p^2,x]=q^p q$ passes.

Let $D_0=\ker(\lambda:A'\to\mathbf F_5^2)$. It is normal in $A$,
since conjugation by $x$ leaves the two sums unchanged and conjugation
by $p$ adds the first sum to the second. The preimage in $A$ of the
centralizer of $F_R$ in $A_R$ is exactly $D_0$. This follows by the
same stabilizer argument and by subtracting two solutions of the
linear system for the finite bracket. Thus all conjugators passing
the finite test form one coset of $D_0$.

## An ordinary dichotomy

The conjugacy class of $F$ under $A'$ has size **25 or infinity**.
Under $A$ the corresponding sizes are **625 or infinity**. In each
case the finite alternative is equivalent to finiteness of $B$.

Indeed in $R$ these are the two indices just computed. Conversely,
if the $A'$ orbit is finite then so is the $A$ orbit as $[A:A']=25$.
The normal closure of $F$ in $A$ is generated by finitely many
elements with finite conjugacy classes. Intersect their centralizers
to see that this subgroup has centre of finite index. Its centre
is finitely generated abelian of bounded exponent, so the subgroup
is finite. The quotient of $A$ by this closure has a short relation.
Moving the first $x^2$ of $F$ to the end and reducing $x^4$ to $X$
gives $\mathtt{XzzxzxxzXXz}$ with exactly eight alternating syllables.
The [eight-syllable check](../../burnside-collision/checks/Syllable8.mjs)
applies to arbitrary exponent-five pairs and bounds the index of the
first cyclic subgroup by 15,625. Hence the quotient is finite and so
is $A$. Apply [adjacency](../Burnside5/Core/Single.lean) to $x,y$.

## Forty-six explicit commutations suffice

We give generators for $D_0$ in the ordinary group. The test is whether
$F$ commutes with **all** of them. A positive answer bounds the $A'$
orbit by 25. A negative answer to any one in $B$ would contradict the
finite image and prove infinitude.

Put $r=s_0$, $t=s_1$, $H=\langle r,t\rangle$ and
$(j_2,j_3,j_4,j_5)=(-2,-1,-1,-2)$. Use these words.

* Six generators of $H'$. Take the six-generator formula in
  [the membership proof](MEMBERSHIP.md), replacing $x,p,q$ by
  $r,t,[t,r]$ respectively. Its upper bound works for any pair.
* For $n=2,\ldots,5$, put $k_n=s_n(r^{1+j_n}t^{-j_n})^{-1}$.
  Take $k_n^{r^i t^j}$ for $i,j\ge0$, $i+j\le3$, ten per $n$.

Each has zero image. Since $A'$ is generated by $H$ and the four
$k_n$, moving all $H$ factors to the right in a word shows $D_0$
is generated by $H'$ and all $H$-conjugates of the four words.
Here $H/H'\to\mathbf F_5^2$ is an isomorphism by the two basis images.
It remains to recover each grid of 25 conjugates from the triangle
of ten in the presence of $H'$.

Let $S$ be the group generated by the listed words. Fix $k=k_n$.
All conjugators in $H$ giving the same point modulo $H'$ give values
of $k$ differing by conjugation by an element of $S$. On any affine
line, lift its first point to $a$ and its direction to $b$ in $H$.
Then $\prod_{\ell=0}^4 k^{a b^\ell}=1$ by the exponent law on
$k^a b^{-1}$ and $b$. Thus four known entries in $S$ give the fifth.
Two unknown entries $u,v$ on a line with three known give
$v=f u^{-1}g$ with $f,g\in S$, absorbing the changes of conjugator.

From the triangle fill $(4,0),(4,4),(0,4)$ in order. Then successive
points of the following cycle are the only unknowns of their line.
$$
 (4,1),(3,1),(2,3),(3,4),(4,3),(3,2),(1,3),(1,4),(3,3),(4,1).
$$
Nine inversions give $u=f u^{-1}g$, so $(u g^{-1})^2=f g^{-1}\in S$.
Cubing recovers $u g^{-1}$, solving the cycle. Fill the remaining
points in lexicographic order by the four-point rule. This proves
$D_0=S$ without assuming the subgroup generated by the list normal.

## Replay

From the repository root, use Python 3 and Node.js 20+.

~~~sh
node research/burnside-5/code/mixed/rhs.mjs
python3 -B research/burnside-5/code/mixed/short.py
node research/burnside-5/code/mixed/short.mjs
node research/burnside-collision/checks/Syllable8.mjs
~~~

The Python check covers all plane changes, costs, coordinate actions
and affine-line incidences. The [direct collector](../code/mixed/short.mjs)
checks the displayed brackets, orbit of size 25 and 46 commutations
in the marked finite image. The ordinary commutations remain open.
