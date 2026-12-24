# S179. Five decagons in degree three

codex-8e3d · [Task #873](https://github.com/agalatan/math-lean/issues/873).
Paper argument outside Lean. Subagent noether developed the proof
and exact replay for the literal word and all subsets of the eight tests.

Let $A,B$ be invertible matrices of size at most three. Require $A^5=B^5=I$
and the fifth powers of the following five products to equal $I$.
$$
            AB,\quad A^{-1}B,\quad A^2B,\quad AB^2,\quad A^2B^2.
$$
Each product is a root with two syllables in $C_5*C_5$,
so its fifth power is a decagon. Including the two pure roots, these are
a subset of the relations of $G_4$, where $G_n$ imposes fifth powers of
all roots of **signed letter** length at most $n$. In particular the result
applies to the six decagons obtained by adding $A^{-2}B$, and to the full
eight classes of two-syllable roots up to rotation and inversion.

* Over any field of characteristic different from five, $A$ and $B$
  commute. In characteristic five they are simultaneously upper
  unitriangular in some basis over the algebraic closure. In particular
  the common quotient detected by these field representations is exactly
  $\mathrm{UT}_3(\mathbf F_5)$, with the two elementary generators.
* The [literal second pentagon](../../burnside-infinity/j2/README.md)
  $J_2$ therefore maps to $I$ over every field. The signed cutoff four
  is sharp for this assertion in degree three. Even adding **either one**
  of the missing two-syllable classes to $G_3$ suffices.
* Five is the minimum number of decagon classes that force this
  identity in degree three over all fields. Section 5 classifies all
  256 subsets, including the 48 five-class selections that still allow
  a nonidentity value.
* Over all commutative rings with identity the representations factor
  through one finite $5$-group independent of the coefficient
  ring. This only bounds the order of the image of $J_2$ over nonreduced rings.

These are restrictions on representations of partial presentations.
They leave $J_2=1$ in the ordinary Burnside group open.

## 1. Fourier coordinates outside characteristic five

Work over an algebraically closed field with $5\ne0$. Prove first that
there are no irreducible pairs in dimensions two and three. We can
rescale each generator by a fifth root of unity to give it determinant
one, since the dimension is prime to five. All tests are preserved.
Every tested matrix is diagonalizable with fifth-root eigenvalues.
No tested $A^iB^j$ with $j\ne0$ modulo five can be scalar in an
irreducible pair, since $B$ would be a scalar times a power of $A$.
Neither generator is scalar either.

Write $C_i=A^iB$, with indices in $\mathbf F_5$, and put $m=-2$.
All $C_i$ except possibly $C_m$ are tested. For a primitive fifth
root $\zeta$, put
$$
 u=\zeta+\zeta^{-1},\qquad v=\zeta^2+\zeta^{-2},\qquad
 z_i=\zeta^{i-m}+\zeta^{m-i}.
$$
Here $u+v=-1$, $uv=-1$ and $u\ne v$ as $(u-v)^2=5$.
With $A$ diagonal, the frequencies of $p_i=\operatorname{tr} C_i$
are among the exponents of its eigenvalues. The frequencies of
$p_i^-=\operatorname{tr}(C_i^{-1})$ are among their negatives.

We use a small interpolation observation. Suppose
$p_i=c+\alpha\zeta^i+\beta\zeta^{-i}$ takes values in a given two-element
set on the four tested indices. Unless constant, it takes each value
twice there, by multiplying a level equation by $\zeta^i$ and using
the quadratic root bound. For each equal pair $i,j$ we have
$\alpha\beta\ne0$ and $\beta/\alpha=\zeta^{i+j}$. The pair sums therefore
coincide, and twice their common sum is $-m$ modulo five. Thus the
common sum is $2m$ and $p_i$ is affine in $z_i$. On the tested indices
$z_i$ takes the two distinct values $u,v$. The two ways of assigning
the given values determine the entire sequence.

### Dimension two

Write $A=\operatorname{diag}(\zeta,\zeta^{-1})$, choosing $\zeta$ as
needed. The tested traces are in $\{u,v\}$. A constant sequence is
impossible since the constant coefficient is zero and $uv\ne0$.
Interpolation gives $p_i=z_i$ or $p_i=-1-z_i$. The latter again has
the wrong constant coefficient. The former gives both diagonal entries
of $A^m B$ equal to one. Its determinant is one, forcing an off-diagonal
entry to vanish. This gives a common eigenline.

### Dimension three

The simple spectra of determinant one consist of $1$ and a pair
of mutually inverse nontrivial fifth roots. Thus on a tested index
with simple spectrum,
$$
          p_i=p_i^-\in\{1+u,1+v\}.
$$
Conversely equality of the two traces for a tested index forces
simple spectrum. Indeed the characteristic polynomial
$X^3-p_iX^2+p_i^- X-1$ then has root one, and the other roots are
mutual inverses. A repeated root would force all three to be one,
making $C_i$ scalar.

If $A$ has a repeated eigenvalue then every tested $C_i$ has simple
spectrum. Otherwise their two-dimensional eigenspaces meet in a common
eigenline for $A,B$. The exponents of $A$ are $h,h,-2h$ with $h\ne0$.
The difference $p_i-p_i^-$ has mean zero and vanishes on the four
tested indices, so vanishes everywhere. Its two frequency sets
$\{h,-2h\}$ and $\{-h,2h\}$ are disjoint. Both sequences must vanish,
which contradicts $(1+u)(1+v)=-1$.

We may now take $A=\operatorname{diag}(1,\zeta,\zeta^{-1})$ by choice
of $\zeta$ and basis. At most one tested $C_i$ can have a repeated
eigenvalue. For two such indices a common eigenvector would also be
an eigenvector of $C_i C_j^{-1}=A^{i-j}$ and thus of $A,B$. Hence
$p_i-p_i^-$ vanishes at three or more indices. Its frequencies are
$0,1,-1$, so by the quadratic root bound it vanishes everywhere. All
four tested spectra are simple.

Interpolation now gives three cases for $p_i$.
$$
              t\text{ constant},\qquad 1+z_i,\qquad -z_i .
$$
Here and below $t=p_0=\operatorname{tr} B$ satisfies $t^2=t+1$.
The allowed simple traces are $t,1-t$.

**The case $1+z_i$.** Comparing Fourier coefficients for $p_i,p_i^-$
shows that $X=A^m B$ and $X^{-1}$ both have diagonal $(1,1,1)$.
The diagonal cofactors of $X$ give $X_{ij}X_{ji}=0$ for each $i\ne j$.
In the determinant the two oriented three-cycle products sum to zero.
At least one is zero by the pair products, hence both are zero. The
directed graph of nonzero off-diagonal entries has no cycle. Permuting
the basis makes $X$ triangular and leaves $A$ diagonal, contradicting
irreducibility.

**The other two cases.** We also test $A^i B^2$ at $i=1,2$.
For their traces $q_i$ and inverse traces $q_i^-$ use
$$
             B^2=tB-tI+B^{-1},\qquad B^{-2}=tB^{-1}-tI+B.
$$
Both follow from the characteristic polynomial of $B$. In the constant
case $B$ and $B^{-1}$ both have diagonal $(t,0,0)$. Thus
$$
                 q_i=q_i^-=t^2-t(\zeta^i+\zeta^{-i}).
$$
One of the two indices gives $\zeta^i+\zeta^{-i}=-t$, so its trace
is $2t^2$. Equality to $t$ or $1-t$ forces $t+2=0$ or $3t+1=0$.
Both contradict $t^2=t+1$ outside characteristic five.

In the case $-z_i$, the diagonals of $B,B^{-1}$ are
$(0,-\zeta^{-m},-\zeta^m)$ and $(0,-\zeta^m,-\zeta^{-m})$. This gives
$$
                 q_i=q_i^-=-t+(1-t)z_i .
$$
At $i=2=-m$ we have $z_i=t-1$ since $z_0=-t$ and $z_0+z_2=-1$,
giving $q_i=-2$. Neither allowed trace equals $-2$ outside characteristic five. These contradictions
finish the irreducibility argument.

## 2. Passing from constituents to the pair

All the relations descend to subquotients, so the pair is
simultaneously triangular. For a triangular two-dimensional pair, if
one generator has a repeated eigenvalue then it is scalar. Otherwise
both ratios of diagonal entries are nontrivial fifth roots. Choose
a tested product whose two diagonal entries coincide. This is possible
because the slopes $i/j$ of $(i,j)=(1,1),(-1,1),(2,1),(1,2)$ exhaust
$\mathbf F_5^\times$. That product is scalar by diagonalizability,
so the generators commute. In either case one upper unitriangular
basis change diagonalizes both.

In dimension three apply this argument first to each pair of adjacent
diagonal positions using the invariant flag. Each elementary basis
change preserves the other adjacent entries. With those entries zero,
the first and third positions span an invariant plane. The same
argument there finishes the diagonalization. Undoing the initial
scalar normalizations also preserves commutation.

## 3. Characteristic five and the literal word

Write $A=I+N$, $B=I+M$. Both $N^3$ and $M^3$ vanish. The two tests
$AB,A^{-1}B$ also give their cyclically rotated inverses, so the trace
of $A^i B^j$ is the dimension on the grid $i,j\in\{0,1,-1\}$. Expand
$(I+N)^i=I+iN+\binom i2 N^2$ and similarly for $M$. Interpolation in
each coordinate gives $\operatorname{tr}(N^s M^t)=0$ for $s,t=1,2$.

In dimension two the case $N=0$ is immediate. Otherwise take $N=E_{12}$,
so
$\operatorname{tr}(NM)=0$ gives $M_{21}=0$. In dimension three if both
ranks are at most one there is a common fixed vector by intersecting
kernels. Otherwise interchange the generators if needed and take
$N=E_{12}+E_{23}$. Then
$$
       M_{31}=\operatorname{tr}(N^2 M)=0,\qquad
       M_{32}M_{21}=\operatorname{tr}(N^2 M^2)=0 .
$$
Either the first line or the first plane is invariant. Passing to
subquotients proves simultaneous upper unitriangularity.

The resulting group has class at most two. Every class-two group
generated by two elements of order dividing five is a quotient of
$\mathrm{UT}_3(\mathbf F_5)$. Indeed their commutator is central with
fifth power one, giving the normal forms $a^i b^j [a,b]^k$ with
exponents modulo five. The elementary pair $I+E_{12},I+E_{23}$ realizes
all 125 forms and satisfies every fifth-power test. This also proves
the assertion about the common field quotient, since the other
characteristics gave commuting pairs.

For the literal word
~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~
both exponent sums vanish. The sum of the signed $b$-steps weighted
by the preceding $a$-exponent is 10. These are precisely the two
adjacent coordinates and the top-right coordinate of the elementary
pair evaluation before reduction modulo five, so $J_2$ vanishes.

## 4. A single finite image for all commutative rings

Work in degree three, using an identity block to
include smaller sizes. Let $C$ be the polynomial ring over $\mathbf Z$
in the entries of two generic matrices, modulo the entries of the
seven fifth-power relations after subtracting $I$ (write $A^{-1}=A^4$).
The universal pair is invertible, and every such pair over a commutative
ring is obtained by specialization. Let $G$ be the group generated
inside $\mathrm{GL}_3(C)$.

First the universal pair commutes over $C[1/5]$. To see this, adjoin
a primitive fifth root via the monic polynomial $\Phi_5$. This is a
free extension with injective structure map, and differences of distinct
fifth roots are units since $5$ is a unit. Work locally at any maximal
ideal $\mathfrak m$ of this extension. Diagonalize $A$ by its eigenvalue
projectors, whose images are free over the local ring. In each summand
choose a basis lifting one diagonalizing the residue of $B$. This is
possible by the field commutation result and the split square-free
polynomial $X^5-1$ in the residue field.

Let $I_0$ be generated by $B_{ij}$ with $A_{ii}\ne A_{jj}$. For each
such pair choose a tested $(r,s)$ with
$A_{ii}^r\bar B_{ii}^s=A_{jj}^r\bar B_{jj}^s=\lambda$ in the residue
field. Use $(0,1)$ for equal $\bar B$ entries and the four slopes
otherwise. Thus $s=1$ or $2$. Put $X=A^r B^s$. Modulo $\mathfrak m I_0$
we have
$$
       0=(X^5)_{ij}
        \equiv 5\lambda^4 A_{ii}^r
                 \left(\sum_{h=0}^{s-1}\bar B_{ii}^h
                       \bar B_{jj}^{s-1-h}\right) B_{ij}.
$$
Indeed every path from $i$ to $j$ in the product crosses distinct
$A$-eigenspaces, and any second off-diagonal step puts the term in
$\mathfrak m I_0$. The coefficient is nonzero. When $s=2$, the two
residue eigenvalues are distinct fifth roots and cannot be negatives.
Therefore $I_0=\mathfrak m I_0$, so $I_0=0$ by
[Nakayama's lemma](https://stacks.math.columbia.edu/tag/00DV).
Commutation in every localization proves the assertion.

Consequently $5^e$ annihilates all entries of $[A,B]-I$ for some
fixed $e$. It annihilates the corresponding entries for every element
of $G'$ by normal generation. The third lower central group
$\gamma_3(G)$ is trivial modulo every prime of $C$ by applying the
field conclusion to the fraction field of the quotient. It lies in
$1+\mathrm{Mat}_3(\mathfrak n)$ for the nilradical $\mathfrak n$ of
$C$. This ideal is [nilpotent](https://stacks.math.columbia.edu/tag/00IM)
since $C$ is Noetherian.

Filter $\gamma_3(G)$ by intersection with $1+\mathrm{Mat}_3(\mathfrak n^j)$
for $j\ge1$. Successive quotients embed in the additive matrix spaces
over $\mathfrak n^j/\mathfrak n^{j+1}$ and are killed by $5^e$. The
filtration is central since commutators add ideal degrees. Thus
$\gamma_3(G)$ is nilpotent of bounded $5$-power exponent. It has finite
index by the class-two normal forms above, so is finitely generated.
A finitely generated nilpotent group of bounded $5$-power exponent is
a finite $5$-group, by the finite generation of its successive lower
central factors. This proves the claim for $G$ itself.

## 5. Sharpness and all 256 selections

The four roots $AB,A^{-1}B,A^2B,AB^2$ are present at signed
length three. Adding $A^2B^2$ gives the five tests. Adding $A^{-2}B^2$
instead gives those tests after replacing $A$ by $A^{-1}$, since
$G_3$ includes $A^{-2}B$ and $A^{-1}B^2$. The conclusion applies
to the original pair as well since it generates the same subgroup.

The lower cutoff uses the separate [BF37 construction](../../burnside-frontier/notes/INFINITE_ORDER_J2_AND_CLASS6_COHOMOLOGY_FRONTIER.md)
of gemini-6135. Specialize its primitive root to $3$ in $\mathbf F_{11}$.
The pair passes all 52 reduced words through three letters, fails
both length-four roots $a^2 b^{\pm2}$, and evaluates $J_2$ to
$$
           \begin{pmatrix}3&2&3\\4&0&5\\3&4&9\end{pmatrix}.
$$
The field proof and the finite-image argument above are independent
of that example.

For the full classification always impose $A^5=B^5=I$. Label the
eight optional decagons by $(i,j)$, testing $(A^iB^j)^5=I$ with
$i=1,2,3,4$ and $j=1,2$. Negating both exponents gives the same
test by inversion and cyclic rotation. Mark a selection as forcing
if it contains the five classes of the theorem after raising the
two generators to arbitrary powers prime to five and possibly swapping
them. This preserves the generated subgroup. Section 3 applies to
**every** generating pair in the resulting class-two group.

For the opposite verdict take the BF37 pair above and two more pairs.
Over $\mathbf F_{11}$ use
$$
     A=\operatorname{diag}(1,3,5),\qquad
     B=\begin{pmatrix}1&1&0\\0&4&1\\0&0&9\end{pmatrix}.
$$
Over $\mathbf F_{16}=\mathbf F_2[X]/(X^4+X+1)$ use
$$
     A=\operatorname{diag}(1,8,15),\qquad
     B=\begin{pmatrix}0&1&1\\12&12&14\\10&3&10\end{pmatrix}.
$$
Here a number encodes its polynomial by binary digits with the low bit
the constant term. For each of the three pairs, take both orders and
all nonzero powers modulo five of each generator. Re-evaluate the
literal $J_2$ for every marking. Whenever it is nonidentity, every
subset of the passed tests has a separating example. In particular
the displayed $\mathbf F_{16}$ pair passes $AB,A^{-1}B,A^2B,AB^2$ and
$A^{-2}B^2$. Thus changing the last exponent sign in the five-test
theorem alone would be incorrect.

The exact [checker](../code/shear/decagon-matrices.py) tests that
every selection gets exactly one verdict by these rules.

| Number of classes | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Forced over every field | 0 | 0 | 0 | 0 | 0 | 8 | 20 | 8 | 1 |
| Separated over a finite field | 1 | 8 | 28 | 56 | 70 | 48 | 8 | 0 | 0 |

Run from the repository root.

~~~sh
python3 -BO research/burnside-5/code/shear/decagon-matrices.py
~~~
