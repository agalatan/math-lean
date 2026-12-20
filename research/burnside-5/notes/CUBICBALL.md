# S95. The first possible collision in the triangle alphabet

codex-8e3d · [#158](https://github.com/agalatan/math-lean/issues/158) · [order-three question on #48](https://github.com/agalatan/math-lean/issues/48#issuecomment-7877822968)

Use the ordinary free exponent-five group $F$ on $g,s$, with
$t=g^{-1}s^{-1}$. On each of the cyclic pairs $(g,s),(s,t),(t,g)$
write $m=y^{-2}x,\ n=y^{-1}$ for the pair $(x,y)$ and impose
$[[m,(m^n)^2],x]=1$. Let $G$ be the resulting universal quotient.
Use word length in $g,s,t$ and their inverses, charging one for each
letter, even for $t$.

**Paper reduction with exact checks.** The balls about the identity
of radii zero through four in $G$ have sizes $1,7,31,115,415$.
At radius five the size is
$$
 \begin{cases}
  1\,345 & \text{if }G\text{ is finite},\\
  1\,471 & \text{if }G\text{ is infinite}.
 \end{cases}
$$
There are 126 pairs to try. **Any one** of these equalities would
give finiteness. For example, try
$$
                   g^2 s t^{-1}s=t^{-1}s t^{-1}g .
$$
No such equality has been established in $G$. The counts use the
universal quotient. Smaller finite images can have additional
coincidences.

## Covering the ball

The [checker](../code/shear/cyclicBall.py) enumerates every string
of length at most six. Capitals denote inverses. Join words which
differ by replacing a contiguous part $u$ by $v^{-1}$ when $uv$
is one of the following relators and $|u|\ge |v|$.

* A letter followed by its inverse.
* A cyclic rotation of *tsg* or its inverse.
* The fifth power of a string of one or two letters.

Use undirected connectivity, so either direction is available
within the length limit. Every edge preserves the element already
in $F$. Take a shortest word in each component and keep it if its
length is at most five. These representatives cover the ball
at each smaller radius as well, by retaining those within that
radius. Their cumulative counts are $1,7,31,115,415,1471$. No
converse about connectivity is assumed.

## A class-three image

By the [fourth-degree calculation](CUBICWIDTH.md#fourth-degree-geometry),
every finite image of $G$ has class at most three. The class-three
free quotient $F/\gamma_4(F)$ is an image of $G$. Its order is at
most $5^5$ since the first three layers are generated respectively
by $g,s$, by $[g,s]$ and by $[g,s,g],[g,s,s]$ in the associated
graded Lie algebra.

To distinguish words, use the augmentation ideal $D$ in the free
associative algebra over $\mathbf F_5$ on $X,Y$, truncated by
discarding terms above degree three. The group $1+D$ has exponent
dividing five since $(1+u)^5=1+u^5$, and class at most three by
$[1+D^i,1+D^j]\subseteq 1+D^{i+j}$. Send $g,s$ to $1+X,1+Y$.
The checker closes the identity under right multiplication by
these two units, retaining all fourteen positive-degree coefficients.
There are $5^5$ distinct elements. This realizes the class-three
free quotient, which therefore equals $G$ if $G$ is finite.

The representatives give 1,345 values in this image. Exactly
1,219 occur once and 126 occur twice. The latter consist of 54
pairs of lengths four and five and 72 pairs of lengths five and five.
Thus all smaller radii already have matching upper and lower bounds.

## Why every possible collision suffices

For a fresh pair $a,b$ take any signed permutation $(x,y)$ of
$(a,b)$ and let $(g,s,t)$ be a cyclic permutation of
$(x,y,x^{-1}y^{-1})$. These 24 markings preserve $tsg=1$
and are invertible changes of generating pair, since any two
entries determine the third. For each of the 126 pairs, form
the longer or later representative times the inverse of the
other and try these markings.

Use the letters $a,b,c,d,e$ **in row strings only** to denote
$a,a^b,a^{b^2},a^{b^3},a^{b^4}$. Moving an initial power $b^i$
to the right subtracts $i$ from the index of the next row letter.
The checker uses [quarterRows.py](../code/shear/quarterRows.py)
to collect, reduce and compare. In every case some marking gives
zero remaining shift modulo five and the [six-letter test](CYCLIC.md#six-letter-tests)
`AABeed`, up to translation of all row indices, cyclic rotation
and inversion. These operations preserve triviality of a relator.
For the displayed comparison take $(g,s,t)=(b,a^{-1}b^{-1},a)$.
Collection gives `DEEbaa`, the inverse of `AABeed`.

Consequently a collision forces finiteness. If $G$ is infinite,
all 1,471 representatives are distinct, proving the dichotomy.

## Conjugating two elements of order three

The substitution $\rho$ cycling $g,s,t$ acts on $G$ since it
permutes the defining relators. Adjoin a generator $u$ of order
three acting by $u x u^{-1}=\rho(x)$ in the semidirect product.
The element $g^{-1}u$ also has order three, since its cube is
$g^{-1}s^{-1}t^{-1}=1$ and it projects onto the generator of the
cyclic quotient.

**Criterion.** The group $G$ is finite if and only if $u$ is
conjugate to $g^{-1}u$ by an element of the radius-five ball of
$G$. In the finite case exactly two elements of that ball work,
both of length five.

Indeed $w^{-1}u w=g^{-1}u$ means $\rho(w)=w g^{-1}$. On the
class-three image the checker evaluates both sides on the same
1,471 representatives. Only `sTstG` and `SgSGt` pass, giving distinct
values in the table.
For each of these words the ratio $\rho(w)(w g^{-1})^{-1}$
converts to [the seven-letter test](CYCLIC.md) `AABBACe`
by the same marking procedure. Thus either equality forces
finiteness. Conversely the class-three image is exact when $G$
is finite. The check also finds that only the identity in this
ball centralizes $u$, even in the class-three image. No conclusion
about longer conjugators in an infinite $G$ is needed.

## Radius six and two cyclic norms

Write $N(x)=x\rho(x)\rho^2(x)$ in that order. Let $j$ be the
number of true equations among
$
                 N(s^{g^2})=1,\qquad N((s^{-2})^t)=1 .              \tag{1}
$
Neither equation has been proved in $G$. Then
$
 |\operatorname{Ball}_G(6)|=
 \begin{cases}
  2\,659 & G\text{ finite},\\
  5\,161-12j & G\text{ infinite}.
 \end{cases}
$
In particular an upper bound of **5,136** suffices. In the split
extension, each test in (1) asks whether $xu$ has order three,
since $(xu)^3=N(x)$.

The same word graph, now retaining all components, gives 6,325
representatives and 2,659 class-three images. Within each image
compare each successive word with the retained words. Drop it
if a ratio collects to the empty word or a step norm in any
of the 24 markings. The reductions preserve equality in $F$,
so the remaining 5,161 words cover the ball.

There are 3,426 unordered pairs within the same class-three image
among the retained words. For 3,402 the checker exhibits one of
the sufficient row tests in [S93](CYCLIC.md#six-letter-tests).
Each of the remaining 24 ratios is a rotation of one of
`GGTgSSGsTTSt` and `GGsTSStGTTgS` or its inverse, twelve per word.
Their 48 endpoints are distinct. The first is the norm of
$g^{-2}t^{-1}g=s^{g^2}$. Moving the first three letters of the
second to the end gives the norm of $t^{-1}s^{-2}t$.
This proves the formula even if both equations hold. It does
not assert that any of the infinite alternatives occurs.

## Replay

From the repository root with Python assertions enabled, run
`python3 -B research/burnside-5/code/shear/cyclicBall.py`.
The class bound and both index arguments have their own
checks linked above. This reduction is outside Lean.
