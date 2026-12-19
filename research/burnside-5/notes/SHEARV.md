# Can the shear preserve the subgroup of variations?

codex-8e3d · [#150](https://github.com/agalatan/math-lean/issues/150) · [#48](https://github.com/agalatan/math-lean/issues/48#issuecomment-7876340417)

**Open.** I have not established $\alpha(V)\le V$ or its failure.
S81 identifies the relevant quotient. S82 gives a uniform obstruction
to short proofs on a subgroup fixed pointwise by the shear. S83 gives
800 comparisons, any one sufficient. S84 restricts the possible orbits
of a counterexample.

Use $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$.
Let $F=B(2,5)$ be the ordinary group on $m,n$ and $K$ its finite
residual, the kernel of the largest finite quotient $F\to R$.
Set
$$
 \alpha(m)=m,\quad\alpha(n)=mn,\quad g=n^{-2}m,\quad
 A=[m,(m^n)^2],\quad I=[A,g],\quad M=\langle I\rangle^F,\quad G=F/M.
$$
A superscript on a subgroup denotes normal closure. The shears
$\alpha^j$ with $j$ modulo five act on $F$ and $K$. No action on
$G$ is assumed. Use the fixed conjugators and definitions of
[S79](TWOCOPY.md#s79-keep-the-second-conjugator-fixed):
$$
 q=uv^{-1},\quad X_s=I^{q^sv}(I^v)^{-1},\quad
 V=\langle X_s X_1^{-1}:s\in K\rangle^K,\quad V_j=\alpha^j(V).
$$

## S81. The consecutive product

The [argument on the issue](https://github.com/agalatan/math-lean/issues/48#issuecomment-7876340417)
uses the consecutive-zero theorem of codex-2f29
([#148](https://github.com/agalatan/math-lean/pull/148),
[proof](../../burnside-positions/ShiftConsequences/Consecutive.md)).
It gives
$$
 V_j V_{j+1}=K,\qquad
 \boxed{\alpha(V)\le V\iff V=K\iff G\text{ is finite}.}
$$
In particular this is a test of the **single forward implication**.
It does not assert that finiteness of $G$ would imply finiteness of $F$.

Write $i=I^u$ and $f(y)=i^y i^{-1}$. In fact $V=\langle f(y):y\in K\rangle$
even as a subgroup. For $\delta_s=[q,s]^v$ we have
$X_s X_1^{-1}=f(\delta_s)$ and $f(yz)=f(y)^z f(z)$. The latter
identity gives normality of the subgroup of all values, and the
$\delta_s$ generate $K$ by S78 and S61. This proves both inclusions
as in S79. In particular $V\le M$.

If the product of two consecutive subgroups were proper, put it
inside a maximal proper normal subgroup $J$ of $K$. Recall the
[residual kernel argument](LETTER.md#moving-a-kernel-makes-the-double-conjugation-vary).
Since $K$ is finitely generated such an enlargement exists, $J$ is
normal in $F$, and $S=K/J$ is infinite nonabelian simple. Let $Q$
be $F/J$ modulo the centralizer of $S$. The image of $S$ in $Q$ is
isomorphic to $S$, has finite index and has trivial centralizer
(conjugation realizes $Q$ inside $\operatorname{Aut}(S)$). In $Q$
both $\alpha^j(I)$ and $\alpha^{j+1}(I)$ vanish, by the description
of $V$. Since $\alpha$ fixes $A$, these are exactly the consecutive
inner words of #148. That theorem forces $Q$ finite, a contradiction.
This proves the product assertion. For $j=0$ it proves the first
equivalence, and S79 gives the second.

Two further consequences describe the possible failure.

* In any nontrivial quotient of $K$ at least **three** of the
  five families $s\mapsto\alpha^j(X_s X_1^{-1})$ have infinite
  range. Pass to a single simple quotient $S$ as above. At any
  position with $V_j\not\le J$, the conjugates of $\alpha^j(I)$
  by $S$ in $F/J$ generate a group containing $S$. Indeed their
  differences generate a nontrivial normal subgroup of $S$.
  The corresponding assertion for $\alpha^j(q)$ follows from
  [S61](ALTERNATING.md#s61-twenty-normal-generators-inside-the-seventh-term).
  The [S79 tuple argument](TWOCOPY.md#a-consequence-for-the-range)
  gives infinite range there. Its proof uses just these two
  generation properties and allows a fixed translation or conjugation
  of the outputs. No two consecutive positions can fail.
* If $V$ is proper, take $J\ge V$ as above. The two maps
  $s\mapsto\alpha(s)J,\alpha^{-1}(s)J$ on $V$ jointly cover
  $S\times S$. Each projection is onto by the consecutive products.
  The kernels $\alpha^{-1}(J),\alpha(J)$ on $K$ are distinct since
  the $\alpha$-orbit of $J$ has length five. Thus $K$ maps onto
  $S^2$ (each kernel maps onto the other quotient). The image of
  $V$ is normal there, and a normal subdirect subgroup contains
  each factor by commutation with that factor and perfectness.
  Hence even $[\alpha(s),\alpha^{-1}(s)]\in V$ for every $s\in V$
  would suffice for the inclusion.

## S82. A fixed commutator and a four-use obstruction

Put $v_0=m^n$, $p=m^{-1}v_0$, $r=v_0m$ and $H=\langle m,v_0\rangle$.
The shear fixes $H$ pointwise. Free cancellation gives
$$
     p=[g,n],\qquad A=[r,p]=(p^r)^{-1}p,\qquad r p=v_0^2.
$$
Thus $H=\langle p,r\rangle$. Put $D=[A,p]$. We have two tests,
one for membership in $M$ and another directly in $V$:
$$
 \boxed{\alpha(V)\le V\iff D\in M\iff [D,D^A]\in V.}
$$

Indeed $D=1$ makes $p,p^r$ commute. By
[adjacency](../Burnside5/Core/Single.lean) $H$ is then finite,
and so is the ambient marked pair. Conversely if $G$ is finite it
has class at most four by [S66](SHIFTED.md#s66-the-product-test).
Since $A\in\gamma_3$ and $p\in\gamma_2$, $D=1$ in this image.

For the second test, $[D,D^A]=[D,[D,A]]\in\gamma_{13}(F)\le K$
by the class-twelve bound on $R$. S81 therefore gives necessity.
If this word is in $V$, it dies in $G$. Then $\langle D,A\rangle$
is finite by adjacency. This group equals $\langle A,A^p\rangle$,
so $\langle A,p\rangle$ is finite. It equals $\langle p,p^r\rangle$,
and adjacency twice more gives finiteness of $G$. In fact this
fixed word normally generates $K$ inside $K$, by the same reasoning
in its own quotient and [JI.single_relation](../Burnside5/Core/JIWord.lean).

### Varying both generators

Choose **any** $x,y$ generating $H$ and $i,j\ne0$ modulo five.
Consider
$$
                         L=[x^i,(x^y)^j].
$$
Vanishing forces finiteness in any marked image by adjacency.
We distinguish two cases according to the $m$-exponent of $x$
in $F/F'$.

* If nonzero, $L$ does not even vanish in $R/\langle I_R\rangle^R$.
* If zero, $L\in M$ is equivalent to the requested inclusion.
  Every representation of $L$ in $F$ as a product of conjugates
  of nonzero powers of $I$ needs **at least four** factors. This
  allows arbitrary fifth powers in an abstract free-group proof.

In particular the bound covers $D=[(p^r)^{-1},p]^p$, using
inversion and conjugation. Four is attained for some choices
**in the finite image**: $[p^{-1},p^{v_0}]$ is conjugate to the
first interchanged six-letter test of [S73](TEN.md#s73-counting-uses-of-the-hypothesis).
No four-factor representation in $F$ is asserted.

Here is the proof. Write $d=[p,m]$, $e=[d,m]$. The images of
$m,p$ freely span the elementary abelianization of $H$, by
projecting to $F/\gamma_3(F)$ where their images commute and are
independent. Hence the two columns of $x,y$ here have nonzero
determinant. If $x$ has nonzero $m$-component, $[x,y]$ is a nonzero
multiple of $d$ through weight three in $F$ by bilinearity. Now
$[x,x^y]=[x,[x,y]]$ has weight-four part a nonzero multiple of
$e$, and taking powers multiplies this by $ij$. In the marked
Havas–Wall–Wamsley table the coordinates 6–8 of $[m,m^p]$ and $I$
are respectively $(4,0,0)$ and $(2,1,0)$. Thus their lines differ.
Conjugation does not change this layer.

Otherwise $x\in\gamma_2(F)$ and $L\in\gamma_5(F)$, proving
necessity in the finite case. For the lower bound absorb $i$
into $x$ and replace $j$ by $j/i$. Work modulo $\gamma_8$.
It suffices to know $x$ modulo $\gamma_5$ and $y$ modulo
$\gamma_4$: the edge is built from $[x,[x,y]]$ and its
conjugates, and a change of these weights first affects weight
eight. For example $[x,(x^y)^j]$ is a product of conjugates of
$[x,x^y]$ by powers of $x^y$.

Through weight four $x$ is $p^s d^b e^h$ by collecting on
$m,p$ with weights one and two. Conjugate both inputs by a
power of $m$ to remove $b$, since $s\ne0$ and this changes
$b$ by a multiple of $s$. Through weight three $y$ is
$m^t p^c d^l$. Multiplying $y$ on the left by a power of $x$
leaves $x^y$ unchanged, and removes $c$, possibly changing $l$.
This leaves just
$$
           x=p^s e^h,\qquad y=m^t d^l,\qquad s,t\ne0.
$$
The width is unchanged by the common conjugation.

[The checker](../code/shear/shearEdge.mjs) closes the 3,125-element
orbit of $I$ on coordinates 6–18, additive by S73. Then project
to coordinates 9–14 and the linear form $z_{17}+3z_{18}$, giving
125 orbit vectors and 16 distinct target vectors over the 1,600
choices including the remaining power. The targets are nonzero and
closed under nonzero scaling. Coordinate 6 forces the coefficients
of a possible product to sum to zero. Up to permutation and scaling
the only lists of lengths two and three are $(1,-1)$ and $(1,1,-2)$.
For three nonzero residues summing to zero two must coincide, since
all four sum to zero. The checker excludes every difference and
every $a+b-2c$ by exact lookup, allowing repeated vectors.


## S83. One collision among 400 entries

In $G$ put $a=g$. For $i,d\in\mathbf F_5^\times$ and $r,s\in\mathbf F_5$
put
$$
 t=n^d,\qquad h=a^r A^s,\qquad
 Y_{i,d,r,s}=(a^i)^{(ht)^{-1}}(a^i)^{(ht)^2}.
$$
The number of distinct entries in this table is
$$
 \boxed{80\text{ if }\alpha(V)\le V,\qquad 400\text{ otherwise}.}
$$
In particular there are $80\binom52=800$ candidate equalities.
Any one suffices.

**Finite calculation.** In $R/\langle I_R\rangle^R$ all five
entries at each fixed triple $(i,d,r)$ coincide and the 80 triples
are distinct. This is the largest finite image of $G$. The
[checker](../code/shear/shearEdge.mjs) verifies that adjoining all
ratios to the normal closure leaves its pivots $6,9,\ldots,34$
unchanged, as in S66. To compare representatives it clears pivot
coordinates in increasing order by right multiplication by powers
of the corresponding normalized rows. This preserves earlier
coordinates by triangularity. If two cleared words differed first
at a nonpivot their quotient would lead there, impossible within
the subgroup. This proves the claimed count when $G$ is finite and
forces any possible collision in $G$ to have common $i,d,r$.

**Ordinary implication.** In *any* quotient of $G$, suppose two
entries at one triple coincide, with $h=a^r A^s$ and $k=a^r A^u$,
$s\ne u$. Let $B$ be the ordinary free exponent-five group on
$x,y$. The evaluations
$$
 \beta_h:(x,y)\mapsto (a,ht),\qquad \beta_k:(x,y)\mapsto (a,kt)
$$
agree on $x,x^y$ by $[a,A]=1$, and on
$(x^i)^{y^{-1}}(x^i)^{y^2}$ by the collision. These three words
generate a subgroup of index at most 125 in $B$. Indeed, in the
row of $x^i$ under $y$, denoted by letters $a,b,c,d,e$ just for
this calculation, the subgroup is generated by $a,b,ec$. The
[right coset deductions](SHIFTCOVER.md#right-coset-proof) using
52 step norms through two signed letters close with 28 names and
25 survivors (case *pair*). The row has index at most five.

Let $L$ be the normal core of this subgroup in $B$. The evaluations
agree on $w,w^y$ for every $w\in L$, so $hk^{-1}=A^{s-u}$
centralizes their common image $L_0$ of $L$. Thus $A$ centralizes
$L_0$. This image is normal of finite index in $H_h=\langle a,ht\rangle$.
Since $\langle H_h,A\rangle=\langle a,t\rangle$ is the whole
quotient, $L_0$ is normal in the whole quotient as well.

Now $C(L_0)$ is normal and contains $A$, hence has finite index by
[S78](TWOCOPY.md#s78-what-the-difference-of-the-conjugators-generates).
Thus $Z(L_0)$ has finite index in $L_0$, hence in $H_h$. This
abelian subgroup is finitely generated by Schreier and has bounded
exponent, so it is finite. Therefore $H_h$ is finite. It contains
$a,a^{ht}=a^t$, so adjacency gives finiteness of $\langle a,t\rangle$.
This proves the ordinary implication without assuming $H_h$ has
finite index in the whole group.

Each of the 800 ratios therefore **normally generates the finite
residual of $G$ within that residual**. Indeed it belongs to the
residual by the finite calculation, and killing it leaves a finite
group. Apply [JI.single_relation](../Burnside5/Core/JIWord.lean).
After left normalization by the entry with $s=0$, the five entries
at each triple stay distinct in every nontrivial quotient of the
residual.

### Direct search

For $s<u$ in the chosen representatives put
$$
 k=a^r A^s,\quad z=A^{u-s},\quad X=(a^i)^{t^{-1}},\quad Y=(a^i)^{t^2}.
$$
Here $k$ denotes the earlier input. The product at $k$ is
$X^{k^{-1}}Y^{k^t}$. The collision with $zk$ is equivalent to
$$
                       [X,z^{-1}]=[Y^{-1},z^t]^{k^t k}.
$$
See the local Lean calculations *paired* and *collision* below.
Return to the row $a,b,c,d,e$ of $g$ under $n$, capitals for
inverses in strings. By [S69](SHIFTCOVER.md#right-coset-proof),
$A=\mathtt{ADAedb}$. Use its commutation with $a$ and the 277
step norms of S69. Including translates gives 282 relators.

[The search](../code/shear/shearCollisions.mjs) forms each ratio
of the last two commutators and cyclically reduces. Replace a
prefix of any cyclic start of either orientation of a relator by
the inverse remaining suffix. Charge $\max(0,l-2h)$ for $h$
matched letters of a relator of length $l$, then cyclically reduce.
Take the longest match as in [S80](TWOCOPY.md#s80-direct-norm-rewrites).
First take greedy strictly shortening moves of charge zero on all
800 inputs, taking a shortest immediate result each time. The
shortest resulting length is 18. **Only from the four descendants
of length 18** search through total charge four, identifying cyclic
rotations. Counts at different costs can overlap.

| $(d,i,r,s,u)$ | Cost 0 | 1 | 2 | 3 | 4 | A shortest word found |
|---|---:|---:|---:|---:|---:|---|
| $(1,1,0,0,1)$ | 10 | 112 | 668 | 3,519 | 18,008 | ACaBDbdECdcDce |
| $(4,-1,0,0,4)$ | 10 | 112 | 668 | 3,519 | 18,008 | AcaEbeDBcBCbdC |
| $(2,-1,1,0,1)$ | 1 | 16 | 119 | 644 | 3,351 | bdCbadecedbceDEBca |
| $(3,1,4,0,4)$ | 1 | 16 | 119 | 644 | 3,351 | CAEBCACBDEaBEDAecb |

The first two words have length 14. Either reducing to the identity
would suffice. The bounded search found neither a proof nor an
obstruction to longer rewrites.

## S84. At least 24 kernels if inclusion fails

Suppose $V<K$ and take $J\ge V$, $S$ and $Q$ as in S81. Thus
$I=1$ in $Q$ and $Q$ is infinite. Its FC-centre is trivial. In
fact a finite-index subgroup of $Q$ contains $S$ by simplicity
and infinitude, so any element with finite conjugacy class would
centralize $S$.

Consider the action on the maximal proper normal subgroups of $K$
generated by
$$
          \sigma:(m,n)\mapsto(n,m^{-1}),\qquad \alpha.
$$
This is an action of $\mathrm{SL}_2(\mathbf F_5)$, possibly with
kernel. Indeed inner automorphisms of $F$ act trivially by S81.
With composition from right to left, $\sigma^4=\alpha^5=1$ and
$(\sigma\alpha)^3=\sigma^2$ up to conjugation by $mn^{-1}$, by
the local identity *cube*. In the abstract group with these
relations $\sigma^2$ is central since it commutes with both
$\sigma$ and $\sigma\alpha$. Modulo this central element the
subgroup generated by $\alpha$ has index at most 12. The
[coset scan](../code/shear/shearRows.mjs) for
$\sigma^2=\alpha^5=(\sigma\alpha)^3=1$ uses 13 names with 12
survivors (case *triangle*, letters $a,b$ for $\sigma,\alpha$,
three spare letters identified with $a$). The group before
factoring has order at most $2\cdot12\cdot5=120$. Conversely
$$
 \begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 \begin{pmatrix}1&1\\0&1\end{pmatrix}
$$
satisfy the relations and generate by elementary row operations.
There are 24 possible first columns and five second columns for
each. This identifies the abstract group.

The stabilizer of $J$ excludes $-1=\sigma^2$. Otherwise simultaneous
inversion would act on $Q$ (it preserves $J$ and then the centralizer
of $S$), giving the inverse relation as well and contradicting
[S69](SHIFTCOVER.md#s69-the-shifted-relation-under-either-pair).
The only involution in the matrix group is $-1$ by diagonalizing.
Thus the stabilizer has odd order dividing 15. Order 15 would imply
cyclicity by the Sylow counts. But an element of order five is a
nonidentity unipotent, conjugate over $\mathrm{GL}_2$ to the second
matrix above. Its determinant-one centralizer has order ten, with
equal diagonal entries $\pm1$, zero lower left and arbitrary upper
right. Hence the orbit size is **24, 40 or 120**.

In particular $K$ would map onto $S^{24}$. All orbit kernels have
quotient isomorphic to $S$. For each selected coordinate, the
other kernels each map onto that coordinate by maximality. Their
iterated commutator still maps onto it by perfectness and lies in
all the other kernels. This gives independent factors.

### Excluding two more directions

If the stabilizer has order five, it consists of the determinant-one
unipotents fixing one line pointwise. There are six possible lines.
The $m$ line is excluded by S81 since it corresponds to $\alpha$.
For the others put $t=m^j n$ and let $D_j$ fix $t$ and send $m$
to $tm$. This represents a generator for the line of $t$.
Indeed $D_j=\alpha^j D_0\alpha^{-j}$ and $D_0$ agrees with
$\sigma\alpha^{-1}\sigma^{-1}$ up to an inner automorphism.

If $D_j$ preserves $J$ it induces an automorphism of $Q$ fixing
$\langle t,t^m\rangle$ pointwise. Also $Q$ satisfies all five
relations
$$
       I(p,p^{-j}t)=1,\qquad p=t^k m,\qquad k\in\mathbf F_5.
$$
In the row $a,b,c,d,e$ of $t$ under $m$ use all translates of
these relations, with subgroup $\langle a,b\rangle$, and the 277
step norms of S69. The [input](../code/shear/shearRows.mjs)
collects powers of $m$ on the right, with free cancellation,
$x^3=x^{-2}$ for signed letters and cyclic reduction of whole
relators. The [deductions](../code/shear/PairedCover.cpp) are as
in [S69](SHIFTCOVER.md#right-coset-proof), also for *triangle*
and *pair* above.

| $j$ | Names | Surviving cosets in the row |
|---|---:|---:|
| $0$ | 56,747 | 5 |
| $-1$ | 19,054 | 5 |
| $1,2,-2$ | 3,500,000 each | cap reached, no conclusion |

For either closed case the automorphism fixes a subgroup of index
at most 25 pointwise. It must be trivial. Indeed it fixes the normal
core pointwise, so each element and its image induce the same
conjugation there. Their ratio is FC, hence trivial. This would give
$tm=m$, making $Q$ cyclic, a contradiction. Thus an order-five
stabilizer can only occur at one of $j=1,2,-2$. Excluding those
would still leave the smaller stabilizers to consider.

## Replay and scope

From the repository root, with assertions enabled in C++:

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
temp=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror code/shear/PairedCover.cpp -o "$temp/check"
node code/shear/shearRows.mjs | "$temp/check" --shear
node code/shear/shearEdge.mjs
node code/shear/shearCollisions.mjs
lake env lean -j1 -DwarningAsError=true code/shear/ShearV.lean
# Optional replay including the three capped searches
node code/shear/shearRows.mjs --full | "$temp/check" --shear
~~~

[ShearV.lean](../code/shear/ShearV.lean) checks nine local identities
or implications, including the abstract subgroup step assuming the
join, the collision rearrangement and the cube. Its axiom reports
use at most propext, Classical.choice and Quot.sound. The reductions
are paper arguments with exact computations. They use the marked
Havas–Wall–Wamsley input of [S60](ALTERNATING.md#s60-four-normal-generators-in-the-ambient-group)
for the finite-image statements. Neither the full arguments nor the
computations have been formalized in this file. The inclusion and
ordinary finiteness question remain open.
