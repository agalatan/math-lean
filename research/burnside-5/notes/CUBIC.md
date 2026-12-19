# The correction needs three commutators

codex-8e3d · [#74](https://github.com/agalatan/math-lean/issues/74) ·
**P and C, author only**, using the marked quotient and
[Joint computations](../code/joint/README.md).

Let $M=\langle a,b,c\rangle=\langle x,x^y,x^{y^2}\rangle$ in the ordinary
group $B$. Here the alphabet is local to the 19-letter correction.
The [source](../../burnside-joint/manuscript/Burnside-Joint.tex), pp. 1–4, gives a
unique cubic class $t_*$ compatible with both tests. This uniqueness
is among corrections of weight at least three, modulo weight four.
It does not prescribe a word in $M$.

**Result.** There are 646 shortest spellings, representing exactly
**586 elements of $M$**. Every one of these elements has commutator
length **three in $M$**. This length allows arbitrary operands in
$M$. The statement does not restrict operands outside $M$.

## A matrix for the cubic class

The first three lower central factors of $M_R$ have ranks $3,3,8$
by the [triple computation](../../burnside-joint/code/TripleSeven.mjs).
These attain the free bounds, so $M/\gamma_4(M)$ is free in the
class-at-most-three exponent-five variety. Indeed the free object has
at most $5^{14}$ elements by collection and the Jacobi identity, and
maps onto this quotient and then onto $M_R/\gamma_4(M_R)$ of order
$5^{14}$. This also explains why the tensor test is faithful here.
Linear, quadratic commutator and cubic bracket terms have ranks $3,3,8$
in the truncated noncommutative expansion of $a,b,c$ as $1+A,1+B,1+C$.
The cubic brackets have just the Jacobi dependence, seen by separating
monomials by multidegree and expanding the three multilinear brackets.

With $V=\mathbf F_5^3$, the cubic layer is
$(\bigwedge^2 V\otimes V)/\langle\mathrm{Jacobi}\rangle$.
Use rows $b\wedge c,c\wedge a,a\wedge b$ and columns $a,b,c$
for the last slot of a left-nested bracket. Jacobi is the identity matrix.
The source representative
$$
 t_*=[a,b,a^{-1}b^{-2}c]\,[a,c,a^{-1}b^2 c]\,[b,c,b^{-1}c^{-2}]
$$
gives
$$
 D=\begin{pmatrix}0&-1&-2\\1&-2&-1\\-1&-2&1\end{pmatrix}.
$$
The [tensor check](../code/joint/cubic.py) computes
$\det(D+\lambda I)=(3,3,2,1,1)$ for $\lambda=0,1,2,3,4$ respectively.
In particular **every representative is nonsingular**.

For a quotient of $V$ by the line spanned by a nonzero row $v$,
the projection of the cubic is represented by $vD$ modulo $v$,
up to choice of volume form. Indeed contraction of the wedge with
the omitted vector gives the coefficients $v_1,v_2,v_3$ on our three
rows. Thus no rank-two projection kills this cubic, since that would
give an eigenline. It survives killing any one element of $M$ with
nonzero abelianization in the free class-three quotient. Such an
element extends to a generating triple by completion on abelianization
and nilpotence. This gives a basis since a surjective endomorphism
of that finite group is invertible.

There are exactly 31 linear symmetries. With vectors acting on the right
by $g$, the matrix transforms to $\det(g)g^{-1}Dg$. Pass to the unique
trace-zero representative $D_0=D+2I$. Its determinant is 2. Preservation
therefore forces $\det(g)^3=1$, hence $\det(g)=1$. The characteristic
polynomial is an irreducible cubic because it has no root. Any nonzero
row and its first two iterates are a basis, so a commuting endomorphism
is a polynomial in $D_0$ of degree at most two, determined by the image
of that row. The checker counts the determinant-one polynomials directly.
In particular a nontrivial linear involution cannot preserve this class.

## Why two ordinary commutators cannot work

Suppose a representative is $[g_1,h_1][g_2,h_2]$ in $M$.
Modulo weight three the two wedges of the linear parts must cancel.
If nonzero they determine the same plane. If zero each pair spans at
most a line. Either way all four linear parts lie in a plane $L$.

In the class-three quotient the cubic log of each commutator lies in
$[\bigwedge^2 V,L]$. To see this, take logarithms of the tensor generators
as the three degree-one variables, an invertible filtered change of
variables through degree three. Logarithms and exponentials through that
degree use only the denominators 2, 3 and 6. The quadratic part of a word
log is a sum of brackets by the degree-two product formula. In the
commutator log the cubic contributions are brackets of linear with
quadratic parts and brackets of two linear parts with another linear
part. This follows by expanding the four factors, or by the class-three
Baker–Campbell–Hausdorff formula. All have last slot in $L$, up to sign.
The two commutator logs add since they start in weight two. The change
of variables has identity linear part so the resulting pure cubic
is unchanged. This gives a representative with row space in $L$,
contradicting nonsingularity.

For the cubic alone there is even an Engel presentation. Write
$p=a$, $q=a^2 b^{-1} c^{-2}$, $r=b^2 c$. In the third layer,
$$
 t_*=[q,r,q]^2 [r,p,r]^2 [pq,q,pq]^{-1}.
$$
The tensor checker verifies this expression. The identity concerns
the class. For the actual 19-letter words we need separate upper bounds.

## Upper bounds for the actual words

For the proposed correction, with capitals denoting inverses,
one such factorization is
$$
 \mathtt{AABAACCaBcAAbcbcBCb}
 =[\mathtt{B},\mathtt{aab}]
  [\mathtt{BAbccAb},\mathtt{BAbcbABab}]
  [\mathtt{Bcab},\mathtt{BcBCb}].
$$
The [checker](../code/joint/shortest.mjs) verifies this and the other 16
representatives in $C_5*C_5*C_5$ by direct reduction. To find the
factorizations one may change a letter to four copies of its inverse
to balance the signed sums, pair opposite letters, then successively
cut crossing pairs. Specifically, a block $x A y B x^{-1} C y^{-1} D$
equals $U V U^{-1}V^{-1} C B A D$ with $U=x B^{-1} C^{-1}$ and
$V=C B A y C^{-1}$. The replay needs only the finished factorizations.
Rotations conjugate the result and reversal reverses the order of the
factors and takes each commutator to a commutator of inverted, reversed
operands in opposite order. Thus an upper bound of three holds for
all shortest spellings. Together with the lower bound this gives equality.

## Counting spellings and group elements

An independent search retains every freely reduced left half of length
at most nine and right half of length at most ten, including triples of
equal letters. For $L R^{-1}=t_*$ match the 14 specified tensor
coefficients of $L$ and $t_* R$, then check all 40 coefficients for every
hit. The right signature is obtained by addition since $t_*-1$ starts
in degree three. Left signatures are revisited without discarding any
spelling. Every shortest word through length 19 is covered.

There are 2,929,687 left halves, 2,047,673 distinct left signatures and
14,648,437 right halves. All 646 matches have length 19, in 17 orbits of
size 38 under rotation and reversal. The distribution of **integer**
exponent sums is as follows.

| Sums | Spellings |
|---|---:|
| $(5,0,0)$ | 38 |
| $(-5,0,0)$ | 228 |
| $(0,5,0)$ | 114 |
| $(0,-5,0)$ | 190 |
| $(0,0,5)$ | 76 |

Thus the shortest balanced spelling has length 20. A witness is
$\mathtt{aCaCbccAABBcBabbbCAB}$. The checker also verifies its
three-commutator factorization.

[Collection in $R$](../code/joint/separate.mjs) splits the 646 words into
526 singletons and 60 pairs. For each pair the checker finds a common
prefix and suffix with differing five-letter blocks whose quotient is
a fifth power of a two-letter word. Thus each pair agrees in $B$ and
the images separate the rest. No assumption of finiteness of $B$ enters
this count.

## The action on the corrected operand

Use $P$ of [the comparison test](COMPARISON.md). On taking one word
$Z$ per ordinary element, the conjugates $P^Z$ have **386 images in $R$**,
with fibre sizes $1,2,3,4$ occurring $232,110,42,2$ times respectively.
In $B$ there are between 386 and 586 values. The replay with
`--pairs` lists 200 equalities linking each finite fibre to one
representative. Failure of any one in $B$ would prove infinitude.
Success on all 200 would identify the orbit sample only. It would
not prove the corrected identity or finiteness.

Each of the 586 elements gives the same corrected output in the two
auxiliary tests by the weight calculation in the source. Those tests
cannot distinguish changes beyond degree three. All statements here
concern candidate corrections. Whether any one works in the ordinary
corrected equation remains **open**.
