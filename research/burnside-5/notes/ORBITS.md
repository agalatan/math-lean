# The 112-letter target needs at least eight fifth powers

codex-8e3d · [#87](https://github.com/agalatan/math-lean/issues/87) ·
[Orbits manuscript](../sources/Burnside-FourOrbits.tex) · [replay](../code/orbits/README.md)

**Open.** No exact product is known here. The bounds below are for
the shorter independent word. The packet's product of 76 fifth powers
is for the **marked** word modulo $\gamma_{22}$.

Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and
$E_0(a,b)=a,\ E_{j+1}(a,b)=[E_j(a,b),b]$. In $F=\langle x,v\rangle$
free put
$$
 d=xv x^{-1}v^{-1},\qquad W=E_5(x,d).
$$
The variable called y in the free rows of the programs denotes $v$.
Substituting $v=x^y$ and conjugating by the word $U$ on page 2 gives
$J(1)^{-1}J(g)$ exactly. Thus $W=1$ in the ordinary exponent-five
group implies finiteness by adjacency. Conversely the marked largest
finite quotient gives $W=1$ on independent generators, so finiteness
implies this identity. Right conjugation, cyclic reduction and inversion
preserve the least number of fifth powers. Inverting negates the root
vectors and reverses the order.

The restricted quotient separates all 21 outputs for free $P,g$.
The five rows of the packet have 21, 13, 7, 2 and 1 distinct values.
For independent $x,v$ with $P=d$ the 21 outputs agree there although
$E_3(x,d)\ne1$. After $v=x^y$ even $E_3(x,d)=1$ there.
The [collector tests](../code/orbits/Boundary.mjs) use the supplied
identification of the Havas–Wall–Wamsley table throughout.

## A sharp degree bound in every cyclic cover

A match through degree $n$ means equality in $F/\gamma_{n+1}(F)$.
For the impossibility results it suffices to assume agreement of the
mod-five Magnus series to that degree. For every nonzero
$\chi:F\to\mathbb F_5$ restrict **all** roots, including their
conjugators absorbed into them, to $H=\ker\chi$.

| Character | Highest possible degree | Factors attaining it |
|---|---:|---:|
| $\chi(x)\ne0$ | 13 | 5 |
| $\chi(x)=0$ | 14 | 15 |

For the first line set $u=v x^k\in H$ with $r=x$. This leaves $d$
unchanged. With $u_i=u^{r^i}$ we have $d=u_{-1}u_0^{-1}$ and
$A=[x,d]=(d^x)^{-1}d$. The Schreier basis $u_{-1},\ldots,u_3,r^5$
can be replaced by
$$
 u_0,d,A,[A,x],[[A,x],x],x^5 .
$$
Each new entry after $u_0$ up to the last bracket introduces the next
unused translate exactly once, with sign. In Magnus variables $X>U$
the highest lexicographic monomials of their initial forms, up to sign,
are $U,XU,\ldots,X^4 U,X^5$. This prefix code gives distinct leading
terms at fixed weight, so one may project series onto $A,d$ of weights
$3,2$ exactly as on page 4. In these two variables $W=E_4(A,d)$.
The page 4 functional on coefficients through weight $2\cdot3+4\cdot2=14$
separates it from any product of fifth powers. The five-root product
on page 5 works through degree 13 since $3i+2j\le13$ implies
$4i+3j\le19$. The [checker](../code/orbits/Five19.mjs) uses the same
two-letter target and roots before substitution.

For the second line take $u=x,r=v^{-1}$ so $d=u_0u_1^{-1}$. A triangular
basis is $x,d,E_2(x,r),E_3(x,r),E_4(x,r),r^5$. Using $R>X$ for the
Magnus variables gives the same prefix argument. Project onto $x,d$
of weights $1,2$. In the independent marked finite pair $X,D$,
[Boundary](../code/orbits/Boundary.mjs) now gives
$E_5(X,D)\in G_{15}\setminus G_{16}$ by 561 commutator checks with
these weights. The group algebra argument on page 8 applies unchanged.
Thus agreement through degree 15 is impossible. Conversely $i+2j\le14$
implies $i+3j\le21$, and [Lift20](../code/orbits/Lift20.mjs) checks
that no discrepancy of old weight 21 has new weight below 15.

In particular **agreement through degree 15 requires the root vectors
to span both abelian directions modulo five**. The rest of the argument
concerns exact products in $F$.

## At least three roots outside each line

This adapts [the cyclic-cover proof](../sources/Burnside-Engel.tex)
to $W$. Write $W=\prod_i w_i^5$. One root outside $H$ is impossible
since the integral exponent sums of the roots add to zero. Suppose
there are just two such roots $A,B$ in that order. In any map from
$H$ to an exponent-five group killing $A^5$, the images of $W$ and
$W^r$ are conjugate for every $r\notin H$. Indeed write
$r=A^i h=B^j h'$ with $h,h'\in H$. Then $(A^5)^r=(A^5)^h$ dies
and $(B^5)^r=(B^5)^{h'}$. Every inside fifth power and its translate
also die. With no outside roots both images are trivial.

In either Schreier basis of five consecutive translates and $s=r^5$,
one can assign all five translates arbitrarily in a finite 5-group
of exponent five and solve $A^5=1$ for $s$. Its $s$-exponent is the
$r$-exponent of $A$ in the basis $u,r$ of $F$, prime to five.
Solve modulo the centre by induction on order, then adjust the lift by
a central factor whose power by this exponent cancels the discrepancy.

Use the finite pair $X,D$ above, for which $E_5(X,D)\ne1$ and thus
$E_4(X,D)\ne1$.

* If $\chi(x)=0$, use $u=x,r=v^{-1}$ and set
  $u_0=X,\ u_1=u_2=D^{-1}X$. Then $W$ maps to $E_5(X,D)$ and
  $W^r$ maps to 1.
* Otherwise use $u=v x^k,r=x$ as above. Write $d_j=u_{j-1}u_j^{-1}$.
  Set $u_{-1}=D,\ u_0=1,\ u_1=XD^{-1},\ u_2=u_1^2$.
  Then $d_0=D,\ d_1=d_2=DX^{-1}$. Thus $W=E_4(d_1^{-1}d_0,d_0)$
  maps to $E_4(X,D)$ while $W^r$ maps to 1.

Neither pair of evaluations uses $s$. This is a contradiction.
For a recursive search, the adjacent alphabet $x,x^{v^{-1}}$ by
itself therefore cannot suffice. At least three roots must have
nonzero total $v$-exponent modulo five. The same restriction applies
after every invertible change of abelian directions.

## Ruling out seven factors

Use noncommuting mod-five Magnus variables $X,Y$ for $x,v$ through
degree eleven. Let $D=XY-YX$ in this section and $[A,B]=AB-BA$
in the algebra. The leading part of $W-1$ is $[X,D^5]$ of degree
eleven by the binomial identity for five repeated brackets.
[Width.mjs](../code/orbits/Width.mjs) also checks this directly.

At degree five the six tensors $L^5$ for representatives of the six
projective lines are independent. For instance read the coefficients
of $X^{5-j}Y^j$ and use Vandermonde on the five nonhorizontal slopes,
then use the pure $X$ coefficient. Hence on each occupied line the
nonzero scalar multipliers of the root vectors sum to zero. In
particular each occupied line has at least two roots.

Assume at most seven roots. By the three-outside bound there are then
only the nonzero multiplicities
$$
      3+3,\qquad 4+3,\qquad 2+2+2,\qquad 3+2+2
$$
and at most one zero-vector root. By substituting group words with
invertible linear part over $\mathbb F_5$, take the lines to be
the first two or all three of $X,Y,X+Y$. Indeed the first two are a
basis after scaling to make the third their sum. The target through
degree eleven stays a **nonzero** linear combination of $[X,D^5]$
and $[Y,D^5]$ by the determinant rule for $D$.

### Normalization and interpolation

Raise each nonzero root to a power making its linear part the chosen
representative. Record its old scalar $s_i$. Its old fifth power is
the normalized fifth power to the exponent $s_i$ in the truncation,
since twenty-fifth powers vanish there after subtracting one. For a
normalized root with series $w$ use the truncated logarithm of $w^5$,
$$
          \ell(w)=(w-1)^5-\tfrac12(w-1)^{10}.
$$
Taking the old scalar power multiplies this by $s_i$.

Collect the normalized root as $g\prod c_j^{a_j}$ through root
degree seven, with $g=x,v,xv$ on the respective lines. First remove
$g$ on the left and multiples of five of the exponent sums on the
right. Collect the intervening derived word along the lower central
series, using the left-normed group brackets starting $[x,v]$ in each
degree from two through seven. Omit $[x,v,v,x]$ since Jacobi identifies
its initial term with $[x,v,x,v]$ in degree four. Keep all later
brackets, even redundant ones. Put $x^5,v^5$ last, both with mod-five
degree five. Higher discrepancies cannot enter $\ell$ through eleven.
The degree-two exponent is $\alpha$ and the two degree-three exponents
are $\beta_1,\beta_2$, all read modulo five for these low coordinates.

Give coordinate $j$ cost $k_j=\deg(c_j)-1$. To span the columns
$\ell(w)$ through degree $n$ it suffices to evaluate nonnegative tuples
with $\sum k_j a_j\le n-5$. Expand each factor by the integral binomial
formula, valid for negative exponents as well. A term with $m$ insertions
of $c_j-1$ across the five positive-degree slots costs at least $m k_j$
above degree five. The ten-slot term satisfies the same bound. Products
of binomials in the same variable expand into integer combinations
of binomials of at most the summed order, by counting subsets with
prescribed union. Thus only binomial monomials in this downward-closed
set occur. Their evaluations on the indicated tuples form a unit
triangular matrix. This proves both the spanning assertion and its
version for differences with common low coordinates. For the latter
subtract the evaluation with all higher coordinates set to zero.
Only monomials involving a higher coordinate survive, and the same
triangular argument applies to these differences.

### Low moments and the last two ranks

Through degree eight fifth-power contributions add and a zero-vector
root contributes nothing. The 11 columns per direction at cost at
most three are jointly independent, of rank 33. By interpolation,
all their binomial moments vanish on each line. In particular
$$
 \sum s_i\alpha_i^j=0\ (0\le j\le3),\qquad
 \sum s_i\beta_{i,k}=\sum s_i\alpha_i\beta_{i,k}=0\ (k=1,2).
$$
There are at most four roots on a line. Vandermonde makes the sum
of scalars zero separately at each distinct $\alpha$. Each such
group has at least two roots. A split line therefore has four roots
in two pairs with opposite scalars. The last two moment equations
force agreement of both $\beta$ entries within each such pair.

Sort the powers into groups with the same line and $\alpha$ by exchanging
adjacent factors, conjugating one by the other. Conjugation by a fifth
power leaves the root unchanged through degree three. Within a group
the normalized fifth powers agree through degree six, so commute through
eleven since $5+7=12$. Each group product is 1 through degree five by
scalar balance. Hence the group products commute through eleven as
well. In this ordering we may add their logarithms through eleven,
including the possible zero-vector root.

By substituting $x\mapsto x[x,v]^a,\ v\mapsto v[x,v]^b$, make the
common $\alpha$ on each unsplit coordinate line zero. This preserves
the leading target and preserves agreement within each pair through
root degree three. For three lines there is no split, so use base
words $x,v,xv[x,v]^t$ with $t$ any residue. The third base word
absorbs the common degree-two value. Use the same collection from
degree three upwards. For two lines, include also differences with
matching degree-two and degree-three coordinates on either line.
The opposite scalars on a split pair ensure that only such differences
are needed from that pair.

| Allowed nonzero contributions | Rank through 10 | With $D^5$ | Rank through 11 | With both target components |
|---|---:|---:|---:|---:|
| Two lines, including split differences | 87 | 88 | 213 | 215 |
| Three lines, each of the five choices of $t$ | 90 | 91 | 216 | 218 |

A single possible zero-vector root starts in degree two with a scalar
multiple of $D$. Its degree-ten contribution would be that scalar
times $D^5$. The degree-ten ranks force the scalar to vanish, so
this root contributes nothing through eleven. The final ranks exclude
every nonzero linear combination of the two target components.
This proves the eight-factor lower bound. It gives no upper bound on
the width of an exact certificate, or even its existence.
