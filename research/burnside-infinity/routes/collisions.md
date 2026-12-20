# Short collisions, the four 42-letter classes and the last HWW generator

codex-2f29 · [Route guide and replay](README.md)

A *formal* collision is equality of two distinct reduced spellings in the finite
quotient $R$. To prove infinitude one needs a collision whose sides are **different
elements in the ordinary group** $B$. Each spelling has a chosen lift to $B$.
The distinction matters even at radius two.

## Changing the generating set

Use the [Havas–Wall–Wamsley table](../../burnside-pentagon/hww.json).
In $F_{34}=\ast_{i=1}^{34} C_5$ let one nonzero power of a generator cost one
syllable. The marking $F_{34}\to B$ uses $x_1=x,x_2=y$, then the 32 singleton
rows $[x_j,x_i]=x_k$ with coefficient one as **definitions**. Eliminating
these letters gives the usual presentation after imposing all fifth powers.
The further map to $R$ imposes the full commutator table, including its
omitted trivial commutators. Every collision in $R$ follows from that table.
Asking whether *all* lift is already the original problem.

[balls.mjs](balls.mjs) uses the existing [collector](../../burnside-pentagon/collect.mjs)
and compares all coordinates. This is a finite calculation conditional on
the HWW normal form.

| Radius | Formal sphere | Images of this sphere | Images of the ball |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 136 | 136 | 137 |
| 2 | 17,952 | 11,392 | 11,529 |
| 3 | 2,369,664 | 825,356 | 829,183 |

The two smallest nonzero indices at length two and their exponents recover
the unordered inputs. Every correction has higher index. Reversing the
inputs works exactly for commuting pairs, since any nonzero power generates
the same cyclic group. The 410 omitted rows give $410\cdot16=6,560$
doubletons. A five-syllable cyclically reduced relation must use its two
smallest indices twice each by triangularity. Neither occurs three times
on a 5-cycle. Rotate the single higher index to the end and invert if
necessary. The result is $[x_j^a,x_i^b]=x_k^t$, $i<j<k$. The checker counts
382 such choices in $R$. For instance $[x_{29}^a,x_2^2]=x_{32}^{3a}$
comes from a row with more than one output coordinate.

### A radius-three comparison that decides finiteness

Put $p=[y,x]=x_3$, $c=[p,x]=x_4$, $d=[c,x]=x_6$. The following
paper deduction uses the linked local Lean results.

$$
 B\text{ finite}\quad\Longleftrightarrow\quad cd^2c=dc^2d.
$$

Indeed this says that $cd$ commutes with $dc=(cd)^c$.
[`Fibonacci.finite_pair`](../../burnside-5/Burnside5/Core/FibonacciOrbit.lean)
makes $\langle cd,c\rangle=\langle c,d\rangle$ finite. Since $cd=c^x$,
[adjacency](../../burnside-5/Burnside5/Core/Single.lean)
gives finiteness of $\langle c,x\rangle$ and
[two Engel steps](../../burnside-5/Burnside5/Core/EngelCriterion.lean)
give finiteness of $\langle y,x\rangle$. In $R$, $[d,c]$ commutes with
both inputs, proving the converse. The same proof works with arbitrary
nonzero powers of $c,d$ in the comparison. The checker finds 48 doubletons
among the alternating triples on these two letters. Thus, conditional on
infinitude, the first failure of injectivity for $B\to R$ on the 34-generator
syllable balls is at radius two or three.

It even suffices to lift **17** individual HWW rows. Take

$$
 [d,c]=x_{19}^2 x_{23}^4 x_{24}^4 x_{25}^4 x_{29} x_{30}^2 x_{32}^2 x_{34}
$$

and the 16 commutations of those eight tail generators with $c,d$.
These rows imply the comparison since $dc=cd[d,c]$. If $B$ is infinite
at least one of these 17 must fail. The calculation does not identify one.

## The original pair and the four short words

In $C_5*C_5$, encode an alternating syllable list starting at the first
generator by its nonzero exponents mod 5. Signed-letter length gives costs
$1,2,2,1$ to digits $1,2,3,4$. For each of the following words, take the
least digit list under cyclic rotation, inversion, marking swap and inversion
of either generator. The spellings in [first42.py](first42.py) fix all conventions.

| 36 syllables, 42 signed letters | Representative | Status here |
|---|---|---|
| `111141441411434412113421424413114444` | $J_1$ | Identity in $B$ |
| `111142441411444412114144214344131134` | $J_2$ | Identity in $R$, open in $B$ |
| `111431243114114441141134213411144144` | [`FortyTwo.word`](../../burnside-5/Burnside5/Core/FortyTwo.lean) | Trivial iff $B$ finite |
| `111441343134411411444114212421144144` | [`SecondFortyTwo.word`](../../burnside-5/Burnside5/Core/SecondFortyTwo.lean) | Trivial iff $B$ finite |

The last two tests are often confused with the first two. In particular
the implication $J_2=1\Rightarrow B$ finite does **not** follow from
either linked theorem. Each half of `FortyTwo.word` has 18 syllables and
21 letters. Comparing the first half with the inverse second half gives
an upper bound on the first distinguishing radius if $B$ is infinite.

A useful interpolation between the first two classes is

$$
 M_m(x,y)=\prod_{k\in(4,2,0,3,1)}
  \left((xyx^{-1})\,y^m\, (x^{-1}y^{-1}x)^{y^k}\right)
$$

with the three factors inside each iteration. The script checks that
$m=0,3$ give the first signed class and $m=1,2$ give the second.
It supplies 16 moves to kill the first class and nine moves for $M_4$.
Consequently $M_0,M_3,M_4$ are laws and $M_1,M_2,J_2$ are equivalent
**as laws**. In the relatively free group on two generators a single
equality on the free pair gives a law by substitution. For a fixed marked
pair in an arbitrary group a change of generators can change a test result.

For replay, `P(i,m,k)` rotates by $i$ syllables, then replaces a length-$k$
prefix of $r^5$ by the inverse complement, with $r$ the initial $m$
syllables. The replacement can increase length. `S(f,b,c)` replaces the
generator $g$ of parity $f$ by $(gh^b)^c$ and fixes $h$. Its inverse sends
$g$ to $g^{c^{-1}}h^{-b}$ with $c^{-1}$ taken mod 5. Each step normalizes
by rotation, inversion, factor swap and independent **nonzero** rescalings.
This last operation is broader than signed symmetry and can change cost.
The trace is an exponent-five proof, so counting its lines gives no bound
on free-group fifth-power width without expanding all uses of the law.

**Earlier enumeration, replayed lists.** [The signed search](short/Minimum.md) matched inverse HWW images,
discarded words with immediate shortenings, and tested neutral steps and
shears. At 34 syllables it closed 178 remaining classes. At 36 it left
99 of 878. The minimum signed weight of those 99 after independent
rescalings was 42. For each parity, multiplying by 2 interchanges the two
costs, so this minimum is 36 plus the sum of the two minority counts.
Restoring weight-preserving symmetries at weight 42 gave the four rows
above. After correcting the signed prefix comparison, the regenerated
passes at 38, 40 and 42 syllables gave 23, 47 and 0 further classes.
All 70 shorten, including the 43 missed previously. The lists through
36 syllables still rely on external enumeration for completeness.
If the enumeration and its pruning are complete, no
distinguishing word has fewer than 36 syllables or 42 signed letters.
The explicit tests and reductions above do not depend on these lower bounds.

## What generator 34 has to do with 42

Keep $p,c$ as above. Write $z=x_{34}=[y,x,y,y,x,y,x,y,y,x,x,x]$,
$r(s,t)=st^{-1}s^{-1}t^{-1}s^{-1}ts^{-1}tstst^{-1}$,
$W=r(p,pc)$ and $U=r(p,c)$. The one-input change shortens the 46-letter
$U$ to the 42-letter $W$. In $R$,

$$
 W=1,\quad U=x_{29}z^2,\quad [U,y]=x_{32}^4z,\quad
 [U,y^2]=x_{32}^3,\quad [U,y,y]=z^3,\quad z=[U,y,y]^2.
$$

[The bridge](../../burnside-positions/HWW34/README.md) gives
$W=1\iff [U,p]=[U,c]=1\iff B$ finite in the ordinary group.
The common normal closure of the two commutators is the finite residual.
The word $z$ survives in $R$ and generates its [center](../../burnside-positions/HWW34/HWWCenter.md).
In $R$, switching the **whole marking** sends $x_{33}$ to $x_{32}^3$
and fixes $z$. Keeping the marking fixed gives $[x_{33},y]=1$.
For simultaneous inversion $\phi$ of the two generators and $v=[U,y,y]$,
the lift $v\phi(v)W$ of $z$ is central in $B$ iff $B$ is finite.
Centrality of the **literal** $z$ remains open. Failure would prove
infinitude. The criterion for the modified lift does not prove a converse
for literal $z$.

In the [ordered Hall–Petresco recursion](../../burnside-positions/HWW34/Petresco.md)
one coefficient sequence serves every exponent. The factors with index
$i<5$ for $n$ equal those for $n\bmod 5$ by the binomial congruences.
After the already vanished coefficients $5\le i<n$, the last factor has
exponent one, so $c_n=1$ for every $n\ge5$. For example at $n=6$ the
$c_5^6$ term uses the same $c_5=1$. Independent one-row factorizations
would have no such uniqueness. The [twelfth coefficient audit](../../burnside-positions/HP12/README.md)
includes a matrix example killing both ordered tails while the centrality
tests fail. Other fifth-power laws fail there.

### Literal cancellation versus approximation

In [commutator.py](commutator.py) rename $x,y$ to $a,b$ and use capitals
for inverses. Put $u=x_{28}=[b,a,b,b,a,b,a,b,b]$ and $H=[a,z]$.
Their freely reduced lengths are 594 and 9,526. At each occurrence
$L q^3 R$ with a two-letter period, extract $(L q L^{-1})^5$ and
replace the remainder by $L q^{-2}R$. Eight extractions give the exact
free equality $H=f_1^5\cdots f_8^5 a^{-3}Va^3$ with $|V|=9,504$.
The script regenerates the strings and checks by full free cancellation.
Earlier bounded searches failed to shorten the core, including linear
24-letter windows with intermediate length at most 33 using maximal
overlaps of at least one full root. This is a search report only.

A different three-root product reaches class 21. Put $u_i=a^{-i}ua^i$,

$$
 D=u_4^{-2}u_3u_2u_3^{-1}u_0u_3^{-1}u_1^{-1}u_0^{-1}u_4^2,\qquad
 P=(D^{-1})^5(u^2a^{-1})^5(a u^{-3})^5.
$$

For $e_0=u,\ e_{i+1}=[e_i,a]$, collection gives

$$
 HP^{-1}\equiv [e_4,e_0]^{-3}[e_3,e_1]^{-1}\pmod{\gamma_{23}(F(a,b))}.
$$

Indeed the signed counts of each $u_i$ cancel. The $e_i$ have weight at
least $9+i$, so triple commutators of these letters vanish in this
truncation. Since $e_j^a=e_j e_{j+1}$, the abelian coordinates of $u_i$
are $\binom ij$. Internal central offsets cancel with the signed counts.
The script collects cross terms with $i+j\le4$ and independently finds
coefficient $-3$ at $X^7Y^6X^3Y^6$ in the integral Magnus expansion
of $HP^{-1}$. Thus the approximation fails in class 22. Two fifths cannot
even reach class 13. The first coefficient of $H$ tested at $X^7Y^6$ is
1. If $s^5 t^5$ matched through class 13, $s^5$ and $(t^{-1})^5$ would
agree through degree 12. The first difference of two integral roots is
multiplied by five on powering, forcing degree-13 difference divisible by
five, a contradiction.

[The longer calculation](center/README.md) constructs a 41,854-factor
correction reaching class 22 with a new error in degree 23. Run
`bash center/replay.sh` here to regenerate the product and coefficient check. For the independent all-row computation through class 14 see
[HWW factorizations](../../burnside-synthesis/notes/HWW_FIFTH_POWER_FACTORIZATIONS.md).
Even approximations at every fixed class can change the roots at each stage.
