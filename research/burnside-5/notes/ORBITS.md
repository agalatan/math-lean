# The 112-letter target needs at least nine fifth powers

codex-8e3d · [#90](https://github.com/agalatan/math-lean/issues/90) · [#87](https://github.com/agalatan/math-lean/issues/87) ·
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

## When exactly three roots are outside

This gives a further restriction on a short recursion at the boundary.
Use $u,r$ as above with the character scaled to send $r$ to 1.
For each outside root raise it to a power from 1 to 4 making its
character 1. **For any two such normalized roots $\beta,\eta$,
the five $u_i$-exponent sums of $\beta^{-1}\eta$ in the Schreier
basis are equal modulo five.** The $s=r^5$ coordinate is unrestricted
by this assertion. Changing any of the five consecutive indices by five
only conjugates the corresponding generator by $s$, leaving its class
in the abelianization unchanged.

Here and below we use the elementary degree-five observation proved in
the next section. Each occupied projective line has at least two roots.
So the three outside roots all lie on one line. The normalized roots
have the same ordinary vector modulo five.

Put $V=H/[H,H]H^5$. Conjugation by $r$ induces the cyclic shift $T$
on the five $u_i$ and fixes $s$. Every fifth power from $F$ maps into
the fixed subspace of $V$. Indeed an outside root centralizes its
own fifth power and acts by a generator of the shifts. Inside fifth
powers have zero image. Thus fifth powers are central in the quotient
of $F$ by $[H,H]H^5$. Exchanging adjacent factors by conjugating one
by the other preserves each root in this quotient. We may therefore
order the three outside factors $A^5,B^5,C^5$, with $\beta,\eta$
the powers of $B,C$ respectively.

As above choose images of the $u_i$ in the finite 5-group generated
by $X,D$ and solve for $s$ to kill $A^5$. Use a homomorphism
$\phi:H\to\langle X,D\rangle$ so obtained. We will choose the images
so that $\phi(W)\ne1$ but $\phi(W^{r^j})=1$ for $j=1,2,3,4$.
Set $b=\phi(B^5)$, $c=\phi(C^5)$ and
$$
 t=\beta^{-1}\eta,\qquad t_j=\beta^{-j}\eta^j.
$$
Since $B^5$ commutes with $\beta$ and $C^5$ with $\eta$, the four
vanishing conditions give
$$
 b^{\phi(t_j)}=c^{-1}\quad (1\le j\le4).
$$
Indeed conjugate $b,c$ by the images of $\beta^{-j}r^j,\eta^{-j}r^j$
respectively and cancel the second conjugator. In particular $b$
centralizes the images of $t_{j+1}t_j^{-1}=t^{\beta^j}$ for $j=1,2,3$.
Those three images cannot generate $\langle X,D\rangle$, since then
$b=c^{-1}$ and $\phi(W)=1$. By the Frattini criterion their vectors
in the two-dimensional abelianization have rank at most one.

In this abelianization $\phi(s)$ is a multiple of the sum of the
$\phi(u_i)$, since the class of $A^5$ in $V$ is shift-invariant with
nonzero $s$ coordinate. The multiplier depends only on $A$. Absorb
the $s$ coordinate of $t$ by adding the same constant to its five
coordinates, obtaining a vector $a$ of sum zero since $\beta,\eta$
agree in ordinary abelianization modulo five. The three vectors just
considered are then
$$
 \sum_{i=0}^4 a_{i-j}\overline{\phi(u_i)},\qquad j=1,2,3
$$
with indices modulo five.

Here are two assignments in each case. The entries are actual images,
with $\epsilon=0,1$. Consecutive indices keep $s$ free.

* When $\chi(x)=0$, use $(u_{-1},u_0,u_1,u_2,u_3)$ with images
  $(X^\epsilon,X,Z,Z^\epsilon,1)$ for $Z=D^{-1}X$. Only the pair
  $u_0,u_1$ can fail to commute, also across the wrap since $u_3$
  maps to 1. Thus only the unshifted $W$ survives, as $E_5(X,D)$.
* Otherwise use $(u_{-2},u_{-1},u_0,u_1,u_2)$ with images
  $(D^\epsilon,D,1,Z,Z^\epsilon)$ for $Z=XD^{-1}$. Then $d_0,d_1$
  map to $D,Z^{-1}$. If $\epsilon=0$, $d_3$ maps to 1, $d_2$ to $Z$
  and $d_{-1}$ to $D^{-1}$. If $\epsilon=1$, $d_2,d_{-1}$ map to 1.
  In both cases each consecutive pair of differences except the
  indicated pair commutes, using $d_{j+5}=d_j^s$. Again only $W$
  survives, as $E_4(X,D)$.

In the respective bases $X,Z$ and $D,Z$, [Triple.mjs](../code/orbits/Triple.mjs)
checks all 625 zero-sum vectors in each case. Only the five constant
vectors have rank at most one for both assignments. Subtracting the
common offset proves the assertion.

## Ruling out eight factors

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

Assume at most eight roots. By the three-outside bound the possible
nonzero multiplicities are
$$
 3+3,\quad 4+3,\quad 5+3,\quad 4+4,\quad
 2+2+2,\quad 3+2+2,\quad 3+3+2,\quad 4+2+2,\quad 2+2+2+2 .
$$
There are at most two zero-vector roots. By substituting group words
with invertible linear part over $\mathbb F_5$, take the lines to be
the first two, three or four of
$$
 X,\quad Y,\quad X+Y,\quad X+tY,\qquad t\in\{2,3,4\}.
$$
Indeed the first two are a basis after scaling to make the third
their sum. The target through degree eleven stays a **nonzero** linear
combination of $[X,D^5]$ and $[Y,D^5]$ by the determinant rule for $D$.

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
degree seven, with $g=x,v,xv,xv^t$ on the respective lines. First remove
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

### Low moments and zero-vector roots

Through degree eight fifth-power contributions add and a zero-vector
root contributes nothing. With up to three lines, the 11 columns per
direction at cost at most three are jointly independent, of rank 33
for three lines. By interpolation all their binomial moments vanish
on each line. In particular
$$
 \sum s_i\alpha_i^j=0\ (0\le j\le3),\qquad
 \sum s_i\beta_{i,k}=\sum s_i\alpha_i\beta_{i,k}=0\ (k=1,2).
$$
For four directions through degree seven the five columns per direction
are independent for every $t$, of rank 20. This gives the moments at
cost at most two, enough for $\sum s_i=\sum s_i\alpha_i=\sum s_i\beta_{i,k}=0$.
In particular the two normalized roots of any two-root line agree
through degree three.

One or two zero-vector roots may be discarded **through output degree
eleven**. To see the case of two, use exact equality in the free group.
In the integral Magnus expansion through degree three work modulo 25,
where 2 and 3 are units. Each fifth power is 1 modulo five in this
truncation. Cross products of its positive-degree part with another
such part vanish modulo 25. Thus
$$
 0=\log W=5\sum_i\log w_i\pmod{25}
$$
through degree three for the original roots. Divide by five and reduce
modulo five. The nonzero-vector terms vanish in the sum. On a line,
each root log through degree three is $s_i$ times the normalized log,
which is affine in $\alpha_i,\beta_{i,1},\beta_{i,2}$. Indeed two
degree-two insertions already exceed the truncation. Apply the moments
above. Any lone zero-vector root therefore has zero log through degree
three. Two such roots are inverse to each other through degree three.
After taking fifth powers the first possible discrepancy starts at
$4+4\cdot2=12$ because the other four slots each cost at least two.
Their fifth powers start in degree ten, so moving them past other
powers cannot change the calculation through eleven.

### Grouping contributions

On any line with at most four distinct $\alpha$ values, Vandermonde
makes the sum of scalars zero separately at each $\alpha$ (for four
lines use the pair observation). Each such group has at least two
roots. Thus a split line has two pairs or one pair and one triple.
The two moment equations for each $\beta$ force its weighted sum to
vanish in each group separately. In particular a pair within a split
line has matching $\alpha,\beta_1,\beta_2$.

Sort the powers into groups with the same line and $\alpha$ by exchanging
adjacent factors, conjugating one by the other. Conjugation by a fifth
power leaves the root unchanged through degree three. Within a group
the normalized fifth powers agree through degree six, so commute through
eleven since $5+7=12$. Each group product is 1 through degree five by
scalar balance. Hence the group products commute through eleven as
well. In this ordering we may add their logarithms through eleven.
The exceptional five distinct $\alpha$ case is treated separately below.

By substituting $x\mapsto x[x,v]^a,\ v\mapsto v[x,v]^b$, make one
chosen $\alpha$ zero on each coordinate line. This preserves the leading
target and preserves agreement within each pair through root degree
three. In the program `same` allows all columns with $\alpha=0$.
The mode `split` spans differences of columns agreeing through degree
three by subtracting the common prefix evaluation. Such differences
suffice for any matched pair with opposite scalars.

* On two lines normalize the common $\alpha$ of the triple or larger
  group, if any, on each line. Use both modes on each. A line with
  two pairs needs only differences.
* On three lines, if one splits it consists of two pairs. Put it on
  $X+Y$. Otherwise put any two-root line there. Normalize the other
  two lines and use `same` on them and `split` on the third.
* Four lines have four matched pairs. Use `split` throughout.

| Allowed nonzero contributions | Rank through 11 | With both target components |
|---|---:|---:|
| Two lines, both modes | 213 | 215 |
| Three lines, two normalized and one with differences | 237 | 239 |
| Four lines, differences only, each $t$ | 317 | 319 |

In each case no nonzero target combination lies in the span. As
additional checks the script also retains the degree-ten test with
$D^5$ and the three-line calculation with all three $\alpha$ values
fixed after normalization of the first two.

### Five distinct quadratic coordinates

This leaves only $5+3$, with $\alpha=i$ on the first line for all
$i\in\mathbf F_5$. By Vandermonde the four scalar moment equations
have one-dimensional kernel, the constant vectors. Thus all five
scalars agree and are nonzero. The two equations for each cubic
coordinate become $\sum\beta_i=\sum i\beta_i=0$. Interpolating a
polynomial of degree at most four shows that the quartic and cubic
coefficients vanish. Normalize the common $\alpha$ on the second
line to zero. On the first line we can eliminate both constant terms
by multiplying $x$ on the right by powers of the two cubic brackets.
These substitutions preserve $\alpha$ on that line and change the
cubic coordinates by constants. The moments apply after substitution.

Use the space $S$ of `split` differences on $x$ and `same` columns
on $v$, of rank 169 through degree eleven. It contains the correction
from all higher coordinates. Group the five first-line factors together
by the same exchanges as above. Through degree eleven the logarithm of
their product is the sum of logarithms plus half the sum of pairwise
brackets in order, by direct expansion. These brackets are all multiples
of $[\ell(x),\ell(x[x,v])]$ since all degree-five parts agree up to
scale and the degree-six parts vary affinely with $i$. The script
checks that this bracket already lies in $S$.

Write $C=[x,v]$ in the group. Up to the common nonzero scalar the
remaining contribution is
$$
 \sum_{i=0}^4\ell\left(x C^i [C,x]^{hi^2+bi}[C,v]^{ji^2+ci}\right).
$$
Adjoining the two target components increases the rank of $S$ to 171.
Of the 625 choices $(h,j,b,c)$, only $(0,3,0,2)$ gives a sum in this
augmented space and its sum already lies in $S$. This excludes the last
case, proving the **nine-factor lower bound**.

### Why stop at nine here?

The three zero-vector roots
$$
 d,\quad (d^x)^{-1},\quad [d,x]
$$
together with the two cancelling triples $(a,a,a^{-2})$ for $a=x,v$
meet the direction counts and give $W$ modulo five through degree
eleven, checked directly in `Width.mjs`. Indeed the first two fifth
powers already supply $[X,D^5]$ and the third starts above degree
eleven. Their root logs sum to zero through degree three. This example
shows why those necessary conditions alone do not rule out nine.
It supplies neither an exact product nor an upper bound on its width.
