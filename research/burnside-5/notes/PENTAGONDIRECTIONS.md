# S163. Substituting the first pentagon into a proof of the second

codex-8e3d · [Task #748](https://github.com/agalatan/math-lean/issues/748)
· Paper argument with an [exact checker](../code/shear/pentagon-directions.py),
outside Lean. The p748check subagent found the integral area constraint
and independently checked the seven-copy case.

Use the [literal words](../../burnside-infinity/j2/README.md) in
$F=F(a,b)$, capitals denoting inverses.
~~~text
J1  aabAABaBBabAbbABababABABaBabAbABabbabABBAB
J2  aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

Since $J_1$ has a [free fifth-power product](../../burnside-widths/data/J1.txt),
a proof of the following kind would prove $J_2=1$ in $B(2,5)$.
$$
          J_2=\prod_i J_1(u_i,v_i)^{\epsilon_i}\quad\text{in }F,
          \qquad \epsilon_i=\pm1.                         \tag{1}
$$
The inputs are arbitrary words. Conjugate both inputs to absorb
conjugation of a factor. Call a factor nonsingular if the two exponent
vectors of its inputs are independent modulo five.

**Result.** In (1) at least seven factors are nonsingular. Among
those factors the second input must run through **all six lines**
in $\mathbb F_5^2$. If exactly seven are nonsingular, the repeated
line is the $b$-line. In fact only 40 patterns of the data specified
below survive a degree-nine test.

This compares arbitrary substitutions. For the restriction to free
bases see [CentralProfile §3](../../burnside-factors/CentralProfile.md).
Equation (1) remains open. The argument does not restrict a proof that
is allowed to use arbitrary fifth powers alongside the copies of $J_1$.

## 1. Why the integral and modular leading terms both matter

Write $A,B$ for the exponent vectors of a pair of inputs, with the
index suppressed. Both words have zero exponent sums and integer
coefficient 10 on $XY$ in Magnus variables $a=1+X,b=1+Y$.
Thus the quadratic term is $10(XY-YX)$. Substitution and addition give
$$
                 \sum_i \epsilon_i\det(A_i,B_i)=1
                 \quad\text{over the integers}.          \tag{2}
$$

Now work modulo five. The first nonconstant term of $J_j$ is
$j[X,Y^5]$ of degree six, with algebra bracket $[U,V]=UV-VU$.
Use coordinates on the six lines as follows.
$$
 (q_t,p_t)=(-Y,X+tY)\quad(t=0,\ldots,4),\qquad
 (q_\infty,p_\infty)=(X,Y).
$$
For $B=s p_t$ put $A=d q_t+f p_t$, $r=\epsilon ds$.
Write $R_t$ for the sum of $r$ on line $t$. Zero $B$ contributes
zero and can be assigned anywhere. By $s^5=s$,
$$
       \sum_t R_t [q_t,p_t^5]=2[X,Y^5].
$$
The six vectors have exactly the relation with all coefficients one.
Indeed expanding $[-Y,(X+tY)^5]$ gives a polynomial through degree
four. Its five coefficients have different counts of $Y$ and are
nonzero, as seen on the words $X^{5-j}Y^{j+1}$ for $0\le j\le4$.
Its fourth coefficient is $[X,Y^5]$ by telescoping. Sum over $t$
and use Vandermonde independence. Hence $R_t$ is constant for finite
$t$, and $R_\infty$ is two larger. By (2) their sum is one, giving
$$
          (R_0,R_1,R_2,R_3,R_4,R_\infty)=(4,4,4,4,4,1).
$$
This already forces six nonsingular factors. The mod-five degree-six
equation on its own would allow $R_\infty=0$.

## 2. Further moments

Write $k$ for the coefficient of $[X,Y]$ in the quadratic log of the
**second** input, using exponential generators. Put $z=k/s$ for
nonsingular factors. On each line form sums over those factors only,
$$
        S_t=\sum r d,\qquad T_t=\sum r z,\qquad H_t=\sum r d^2.
$$
The checker gives the following necessary conditions with parameters
$\alpha,\beta,\eta,\nu,l,m,n$ in the field.
$$
\begin{array}{c|cc}
     &t\text{ finite}&\infty\\ \hline
 S   &\alpha+\beta t&\beta\\
 T   &\eta+\nu t&2+\nu\\
 H   &l+mt+nt^2&3+n
\end{array}                                               \tag{3}
$$

If all six lines were singletons among nonsingular factors then $S$
would be nonzero everywhere, impossible for a homogeneous linear
form. Suppose exactly seven are nonsingular. On the double line
$S=0$. There $H\ne0$, since two nonzero weights with
$r_1 d_1=-r_2 d_2$ give
$H=(r_1d_1)^2 R/(r_1 r_2)\ne0$.
On each finite singleton $H=S^2/R=-S^2$. This holds on at least four
finite lines, so the two quadratics agree everywhere on the finite
lines. Consequently the double line has to be vertical. Thus
$\beta=0$, all finite $d$ equal the same nonzero value, and
$H_\infty=3$. The two vertical pairs $(r,d)$ in order of increasing
least positive weight must be $(2,e),(4,2e)$ with $e=\pm1$,
by solving $R=1,S=0,H=3$.

Write the five finite $z$ as $u+vt$ by (3). Testing the remaining
degree-nine columns leaves exactly
$$
 \begin{array}{c|c|c}
 v &\text{vertical }(d_1,d_2)&\text{vertical }(z_1,z_2)\\ \hline
 3&(1,2)&(3,2)\\
 4&(4,3)&(4,0)
 \end{array}
$$
with all four finite $d$ choices and all five $u$ choices.
These are solutions to the projection only.

## 3. Checking every substitution

Run `python3 -B research/burnside-5/code/shear/pentagon-directions.py`
from the repository root. Here are the details ensuring coverage of
arbitrarily long inputs.

* The initial integer series keeps all words through degree nine.
  The two triangular loops multiply on the right by a generator
  and its geometric inverse. Over $\mathbb F_5$ the increments of
  $J_1,J_2$ start in degree six and therefore add through degree
  nine. Inverses negate them. To change to exponential generators,
  replace each variable $X$ by $X+X^2/2+X^3/6+X^4/24$ and likewise
  for $Y$. No factor needs degree five.
* In those coordinates the log of an arbitrary input through degree
  four is a linear combination of
  $X,Y,C=[X,Y],D=[X,C],E=[Y,C],[X,D],[Y,D],[Y,E]$.
  Indeed the truncated Baker–Campbell–Hausdorff formula has invertible
  denominators here, and Jacobi gives $[X,E]=[Y,D]$.
  Substitute these generic Lie polynomials, with linear parts
  $dX+fY,sY$, into the exponential-coordinate series of $J_1$.
  This works because exponential and logarithm are inverse through
  degree four. Rotate $X,Y$ to $q_t,p_t$ after substitution. Each
  rotation has determinant one, so $k$ is unchanged.
* Expand symbolically, reducing each scalar variable by $x^5=x$.
  There are 99 nonzero monomial columns before rotation. Quotient
  by the span over all lines of all columns except those involving
  just $d,s,k$ and containing both $d,s$ (discarded rank 74).
  This only relaxes the equations. The remaining nonzero columns
  on each line have weights exactly $r d^i z^j$ with $i+j\le3$,
  since $s^{-1}=s^3$ for nonzero $s$. They vanish for singular
  inputs. The checker verifies the exact set of monomials.
* Project away all except $R,S,T,H$ (another five dimensions).
  The remaining 24 columns have rank 16. The checker appends
  coordinate tags to the columns and verifies eight independent
  relations, namely the constant for $R$, the two homogeneous
  linear evaluations for each of $S,T$ and the three quadratic
  evaluations for $H$. Independence follows from distinct tags
  and interpolation. It reduces $J_2$ to the offsets
  $2,0,2,3$ on the vertical line in the same order. This proves
  (3). For the last table retain all 60 columns after the rank-74
  projection and compare the five finite contributions with the
  target minus the two vertical contributions by exact row equality.

## 4. A caution about the Fox filtration

Let $N=\ker(F\to R)$, $M=N/[N,N]N^5$, and $I$ be the augmentation
ideal of $\mathbb F_5[R]$. Reducing the Fox map $M\to\mathbb F_5[R]^2$
modulo $I^s$ need not embed $M/I^sM$. At $s=1$ the source has
[dimension 33](J2CUTOFF.md), whereas the map is zero by exponent
sums modulo five. Projected derivatives can still give necessary
conditions.

For example, through degree five the two Fox pairs of the literal
words, after passing to $\mathbb F_5[R]$, are $(0,XY^4)$ and twice
that pair, where $X=a-1,Y=b-1$. Delete the final letter of each
Magnus monomial and use $Y^5=0$. In degree six the difference
of coefficients on $Y^4XY$ and $Y^3XY^2$ in the first component
is respectively 1 and 0. Hence scaling by two and conjugating
$J_1$ cannot match the next layer of $J_2$. Conjugation acts by
left multiplication and the first component vanishes below degree six.

To check these coefficient tests descend, use the truncated free
algebra through degree six and impose $(q-1)^5=0$ for every word $q$.
The resulting generator units form a finite exponent-five group,
so this evaluation factors through $R$. In degree five each imposed
form is the fifth tensor power of a linear form, hence has equal
coefficients on all placements of one $X$. This shows $XY^4$ survives.
In degree six, multiplying such a form on the left or right by
one letter gives equal coefficients on the two indicated interior
placements. The degree-six part of $(q-1)^5$ inserts one quadratic
block into four linear blocks. For the lone $X$ in either interior
position the counts for a block $XY$, $YX$ or $YY$ are respectively
one, one and three. The difference again vanishes. This explains
the separation without assuming injectivity of a filtered Fox map.
