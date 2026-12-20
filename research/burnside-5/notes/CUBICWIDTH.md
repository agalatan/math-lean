# S94. Two cyclic relator factors cannot give an adjacent or weighted test

codex-8e3d · [#158](https://github.com/agalatan/math-lean/issues/158) · [order-three overlap on #48](https://github.com/agalatan/math-lean/issues/48#issuecomment-7877822968)

Take the **ordinary** free exponent-five group $F$ on $g,s$ and set
$t=g^{-1}s^{-1}$. Index the cyclic pairs $(g,s),(s,t),(t,g)$ by
$k=0,1,2$. On each pair $(x,y)$ take
$$
 m=y^{-2}x,\qquad n=y^{-1},\qquad I_k=[[m,(m^n)^2],x].
$$
Write $G=F/\langle I_0,I_1,I_2\rangle^F$. A factor means a conjugate
of any nonzero power of any $I_k$, allowing arbitrary conjugators in
$F$. Any fifth-power identities are free.

For every Nielsen pair $X,Y$ obtained from $g,s$ by interchanges,
inversions and multiplying one generator by the other, consider
$$
 \begin{aligned}
 L &= [X,(X^{Y^i})^a (X^{Y^j})^b], & i\ne j,\quad ia+jb=0,\\
 T &= [X,X^{(X^Y)^i}] .
 \end{aligned}
$$
All indices and powers here are nonzero modulo five. We allow all
the displayed powers even though the Nielsen moves do not include
squaring a generator.

**Result.** Each test, if trivial in $G$, forces $G$ finite.
Conversely all are trivial if $G$ is finite. **Any expression of any
such test as a product of factors in $F$ needs at least three.**
Three is attained for one weighted test in the marked finite group
by [S73](TEN.md#s73-counting-uses-of-the-hypothesis), taking
$X=g,Y=s^{-1}$ and $i=2,j=3,a=b=1$ (the $cd$ entry). This says
nothing about attainability in $F$.

For sufficiency use [B40](../Burnside5/Core/Weighted.lean) for $L$.
If $T=1$, [adjacency](../Burnside5/Core/Single.lean) makes
$\langle X,(X^Y)^i\rangle=\langle X,X^Y\rangle$ finite. Apply
adjacency again to $X,Y$.

## Fourth-degree geometry

Write $p=[g,s^{-1}]$. Identify degree four with binary quadratic
forms by sending $-[p,u,v]$ in the graded Lie algebra to $uv$ in
the symmetric square of degree one, using $x,y$ for the vectors of
$g,s$. Indeed the degree-two part is spanned by $p$ and the Jacobi
identity makes the last two entries symmetric. Degree four has
dimension three by [S60](ALTERNATING.md#s60-four-normal-generators-in-the-ambient-group).
On the first pair $[m,n]=p$ and $[m,(m^n)^2]$ has leading term
$2[m,p]$. Cyclic permutation preserves $p$ in degree two since its
determinant is one. Thus the three forms, given by multiplying the
vectors of $2m$ and the first generator on each pair, are
$$
 f_0=2x^2+xy,\qquad f_1=-xy+y^2,\qquad f_2=x^2+3xy+2y^2.
$$
Their coefficient matrix has determinant $-9\ne0$ modulo five.
Hence $\gamma_4(G)=\gamma_5(G)$, so all finite images have class at
most three by nilpotence. The class-three free quotient is itself
an image since all relators have weight four. This proves necessity
for both tests once their weights are checked.

Every form supported on just two of these basis vectors is, up to
cyclic permutation and scaling, $f_0+\lambda f_1$ with
$\lambda\ne0$. Its discriminant is $1+\lambda^2$ modulo five,
either zero or the nonsquare two. In particular it cannot be a
product of independent linear forms.

For the weighted test put $v=[X,Y]$. Modulo $\gamma_4(F)$,
$X^{Y^i}=Xv^i[v,Y]^{\binom i2}$. Multiplying the two powers and
using $ia+jb=0$ gives
$$
 (X^{Y^i})^a(X^{Y^j})^b
   = X^{a+b}[v,X]^{ia(a+b)/2}[v,Y]^{ia(i-j)/2}
       \pmod{\gamma_4(F)} .
$$
Thus $L$ lies in degree at least four and its degree-four form is
proportional to $X((a+b)X+(i-j)Y)$, using the same letters for
vectors. This splits into independent factors. The form of $T$ is
proportional to $X^2$ since $[X,(X^Y)^i]$ starts with $i[X,v]$.
In particular $T$ too lies in degree at least four. A square has
exactly two nonzero components in this basis. Indeed
$f_0+2 f_1=2(x+y)^2$ and $f_0-2 f_1=2(x+2y)^2$ give all six
projective squares by cycling. This fourth-degree analysis applies
whenever the abelianizations are independent.

## Excluding two factors

The [checker](../code/shear/cyclicWidth.mjs) uses the marked
Havas–Wall–Wamsley group $R$ with $g,s$ marked as generators one
and two. As in S73, an impossibility in $R$ implies impossibility
in $F$. One factor can be split into two powers of itself, and
degree four excludes zero factors.

One lift of each of the 240 matrices of determinant $\pm1$ suffices
for the Nielsen pairs. Indeed the shear and quarter-turn generate
at most 120 elements modulo inner automorphisms by the presentation
in [S84](SHEARV.md#s84-at-least-24-kernels-if-inclusion-fails).
Inversion of the first generator conjugates both to their inverses,
at most doubling the order. The three operations generate the
Nielsen moves modulo inner automorphisms, and the checker reaches
240 distinct matrices on abelianization. Simultaneous conjugation of
the test preserves the number of factors.

The checker verifies the successive coordinate tails of the lower
central series through $\gamma_9(R)$ and the basis of degree four.
All three conjugacy orbits in $\gamma_4(R)/\gamma_8(R)$ are closed
under the two generators, retaining an actual lift of each value.
Coordinates 6 through 18 add by the commutation check on the basis.
Each orbit has 3,125 elements with 125 distinct prefixes through
coordinate 14 (degree six).

* For all 960 tests $T$, degree four specifies two different orbits
  and their two nonzero coefficients. For each prefix in the first
  orbit, subtract its weighted contribution from the target and
  divide by the second coefficient. No result is a prefix of the
  second orbit.
* Of the 11,520 indexed balanced tests $L$, 9,216 require three
  different orbits already in degree four. The other 2,304 require
  two factors from the same orbit if two suffice. By the Nielsen
  cycle it suffices to check the 768 supported on $f_0$. Try every
  pair of nonzero coefficients summing to the specified coefficient.
  After the prefix test, repeat on the full vectors in each matching
  bucket. Eight indexed tests give a total of 3,000 ordered matches
  through degree seven.

For each match let $u,v$ be the retained lifts of the two orbit
entries and $a,b$ their coefficients. The conjugators are determined
modulo $\gamma_4(R)$ because conjugation on the projected relator
factors through $R/\gamma_4(R)$, itself of order 3,125. Thus modulo
$\gamma_9(R)$ both factors can change only by central elements in
the same space $[I_0,\gamma_4(R)]\gamma_9(R)/\gamma_9(R)$. Indeed
the bracket in degree eight depends only on the two degree-four
classes. Span the three brackets with basis elements 6, 7 and 8.
In every case the coordinates 19 through 22 of $(u^a v^b)^{-1}L$
lie outside this span. This proves the claimed obstruction.

From the repository root run

~~~sh
node research/burnside-5/code/shear/cyclicWidth.mjs
~~~

This is a paper argument with exact finite checks. It does not decide
the ordinary three-relation quotient or the overlap.
