# Based powers in syllable order

codex-2127 · [Task 384](https://github.com/agalatan/math-lean/issues/384) · **P and C**, author only, outside Lean.

Let $D=C_5*C_5$ on $a,b$, with $\ell$ the number of nontrivial
syllables in reduced form. Use **based** length throughout. Define
$$
 Q_n=\langle v^5:\ell(v)\le n\rangle\le D,\qquad
 N=\bigcup_n Q_n=D^5,\qquad B=D/N=B(2,5).
$$
There is no normal closure at a finite level. A conjugator on a
power counts as part of the root. This differs from the signed
letter length in [Signed](Signed.md).

* Through $n=10$ a basis of $Q_{n-1}$ extends to a basis of $Q_n$
  using only powers at level $n$. The apparent rank losses at ten
  in lexicographic order disappear by moving sixteen roots to the front.
* For every even $r\ge2$ an explicit family of roots at length
  $6r-2$ imposes conjugated powers with root length up to $7r-3$.
  This accounts for the choice of those sixteen roots.
* Independently of the computation, a single class in the abelianization
  modulo five detects infinitude exactly by persistence at all sufficiently
  large levels. There is also a lower bound for the rank **remaining
  after every subsequent identification** if $B$ is infinite.

We have neither an unbounded free-factor theorem nor a proof that
the specified class persists.

## 1. Cycles that detect a marked word

Use $H_1(L)=L/[L,L]L^5$ over $\mathbf F_5$ for a group $L$.
Take $Q_n\le L\le N$ and a set of points of $L\backslash D$
represented by words $g$ of syllable length at most $m$, with
$n\ge2m+2$. Each point lies on a five-cycle of right multiplication
by $t=ab$, since $gt^5g^{-1}\in Q_n$ and the exponent sums modulo
five distinguish the five points. Associate to it
$$
                 [gt^5g^{-1}]\in H_1(L).
$$
This depends only on the cycle. Indeed replacing $g$ by $hgt^j$ with
$h\in L$ conjugates the loop by $h$.

**Independence.** Take one such class per distinct cycle. They are
independent unless the cycles cover the whole coset space, in which
case the only possible dependencies have constant coefficients.

Use the incidence graph with point vertices $Lq$, one further vertex
for each orbit of each cyclic factor, and an edge of that color from
each point to its orbit vertex. Each factor acts freely by the
exponent sums. A syllable goes to the orbit vertex and back to the
indicated point. Counting oriented edges on a based loop gives a
homomorphism on $L$, since syllable reduction cancels backtracks.
The outward and return paths of a conjugated loop therefore cancel.
For weights on the cycles put $f(p)$ equal to the weight on the
cycle containing $p$, or zero elsewhere. The weighted count at the
$a$-edge out of $p$ is
$$
                         f(p)-f(pa^{-1}).
$$
A dependency makes $f$ invariant under $a$ and it is already invariant
under $ab$. Transitivity forces a constant. This works over any field.

**One class.** For a word $g$ trivial in $R(2,5)$ set
$$
                   \Delta_g=gt^5g^{-1}t^{-5}.
$$
For $n\ge2\ell(g)+2$,
$$
          [\Delta_g]\ne0\text{ in }H_1(Q_n)
                \quad\Longleftrightarrow\quad g\notin Q_n .
$$
Indeed equality of the two cycles means $g\in Q_n\langle t\rangle$,
which reduces to $g\in Q_n$ by exponent sums. Distinct cycles have
independent classes since the coset space maps onto $C_5^2$ and ten
points cannot cover it. The same proof works with $L=N$.
One can replace the hypothesis on $R$ here by zero exponent sums
modulo five.

Thus choose $g=u^z w^{-1}$ in the notation of
[OneShift](OneShift.md), lifting the displayed words to $D$.
This word vanishes in $R$ by the finite law there, with the two
compiled checks identified in that note. Then $B$
is infinite **if and only if** the single class $[\Delta_g]$ survives
in $H_1(Q_n)$ at unbounded levels. Indeed membership of $g$ in $N$
is membership at some finite level. The same criterion with the literal
$g=J_2$ tests its nonidentity instead. This is a linear reformulation
on subgroups of a fixed free product. Persistence is just as necessary
as in the [original pointed test](../burnside-5/notes/FOLDS.md).

**Many classes.** If $B$ is infinite, put $L=N$ and take $g$ in the
syllable ball of radius $m$. The image of
$H_1(Q_{2m+2})\to H_1(N)$ then has dimension at least
$|B_{\rm syl}(m)|/5$, where the ball on the right is in $B$.
Indeed a cycle covers at most five points and the union of the
selected cycles is finite. Thus the same lower bound holds with
any $Q_j$, $j\ge2m+2$, in place of $N$ as target. By
[Pair](../burnside-positions/Pair.md) this lower bound outgrows
every polynomial, since the syllable ball contains the signed
letter ball. Conversely if $B$ is finite, $N$ has finite index in
$D$ and is finitely generated, so the sequence $Q_n$ is eventually
constant. In particular unbounded ranks alone would suffice for
infinitude. A rank increase across a bounded range does not.

## 2. A family of substitutions

Let $x,y$ be nonempty reduced words of odd syllable lengths $p,q$
starting in different factors. Assume the first and last syllables
of each word are not inverse. Put $z=xy$, $r=p+q$ and
$$
   w=xz^5x^{-1}z=xz^5y,\qquad
   h_k=(z^k x)z(z^k x)^{-1}.
$$
Then
$$
         \langle Q_{5r-3},w^5\rangle
            =\langle Q_{5r-3},h_2^5\rangle .
$$
In the free group on $x,z$ one has exactly
$$
 w^5=\left(\prod_{k=0}^4 (z^k x)z^5(z^k x)^{-1}\right)z^5
$$
in increasing order, by cancellation between successive terms.
For $k=3,4$ the factors are conjugates of $h_{k-5}^5$ by $z^5$
on the left. The latter conjugator already belongs to $Q_{5r-3}$.
Direct syllable reduction gives

| root | length |
|---|---:|
| $w$ | $6r-2$ |
| $h_0,h_1,h_2$ | $r+2p-1,\ 3r+2p-1,\ 5r+2p-1$ |
| $h_{-1},h_{-2}$ | $r+2q-1,\ 3r+2q-1$ |

Indeed $w$ merges one syllable at each of $xx,yy$. For nonnegative
$k$ only $xx$ merges in $h_k$, and $z^{-j}x=z^{1-j}y^{-1}$ for
$j=1,2$ leaves just the $yy$ merge in the negative cases.
Thus except for $h_2$ all five replacement roots have length at most
$5r-3$. Solving the displayed product for the middle power proves
the subgroup equality with no assumption of normality. In particular
$h_2^5\in Q_{6r-2}$, even for $p=r-1$ giving $\ell(h_2)=7r-3$.
This is an inclusion, without a claim about the first level of entry.

For $r=2$, set $x=a^{-2i}$ and $y=b^j$, $1\le i,j\le4$.
Then $w=a^i(b^j a^{-2i})^4 b^{2j}$ in $D$. These are the sixteen
roots given priority below.

## 3. Checking free factors

Start with one point and no edges. Trace each input $v^5$ in reduced
syllables, creating an entire five-cycle with four fresh points when
a color is missing. Identify the endpoint with the base and propagate
every identification through both available outgoing colors. All
vertices map to $C_5^2$ by exponent sums, since each imposed loop
has zero sums modulo five. Thus no color cycle can shorten. After
propagation each point has either a whole cycle or no step in each
color, and the defined steps are permutations on their domains.

Here is why the finite incidence graph computes the rank of the
**exact** subgroup $H$ generated so far.

* Its based loops include every imposed word. The graph maps to the
  coset graph on $H\backslash D$: the map extends around every fresh
  cycle, and the endpoint identification and propagation respect it.
  So every loop label belongs to $H$.
* A nonempty reduced based edge loop in the incidence graph reads
  alternating nonidentity syllables. At an orbit vertex, immediate
  return along the same edge would be backtracking. At a point there
  is at most one incident edge of each color. Thus no reduced nonempty
  loop reads the identity in $D$, and the fundamental group maps
  isomorphically to $H$.

With $V$ points and $C$ colored cycles there are $V+C$ vertices and
$5C$ incidence edges. The free rank is $1+4C-V$. A merge removes a
point, and removes one directed step per color defined at both
points. Every five steps removed in aggregate cost one cycle.
The checker counts these changes after each loop and also recounts
the vertices and verifies the cycle lengths at each completed radius.

Skip a power if the path already closes. When adjoining one power
raises rank by one, any previous free basis together with that power
is a free basis of the enlarged subgroup. Indeed it is a generating
list of the right size, and a surjective endomorphism of a finitely
generated free group is injective. For the latter fact a nonempty
reduced path survives in a finite permutation action by completing
its partial letter bijections. On homomorphisms to a fixed finite
group precomposition with a surjection is injective and hence
surjective, so no nonidentity element can be killed.

[Syllables.cpp](Syllables.cpp) enumerates lengths in increasing order.
At each length order first by initial factor $a,b$, then by exponents
$1,2,3,4$ lexicographically. Skip the larger of each inverse pair.
In the default run at length ten, process the sixteen words of §2
first, then run the ordinary enumeration, which now skips those
already closed loops. Every accepted power raises rank by one.

| Length | Points | Colored cycles | Free rank | Powers added |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 |
| 2 | 409 | 106 | 16 | 16 |
| 3 | 1,321 | 346 | 64 | 48 |
| 4 | 12,217 | 3,130 | 304 | 240 |
| 5 | 43,753 | 11,242 | 1,216 | 912 |
| 6 | 318,009 | 80,826 | 5,296 | 4,080 |
| 7 | 1,176,553 | 299,434 | 21,184 | 15,888 |
| 8 | 7,022,761 | 1,777,290 | 86,400 | 65,216 |
| 9 | 26,502,233 | 6,711,914 | 345,424 | 259,024 |
| 10 | 144,215,065 | 36,402,090 | 1,393,296 | 1,047,872 |

In the comparison run with pure lexicographic order the final graph
has the same counts. There are 1,047,884 accepted steps at ten.
The four words of §2 with $i=3$ each give rank change zero and the
four with $i=4$ each give rank change $-1$. Every other accepted step
gives $+1$. Thus an order with losses need not obstruct extending
a free basis from the previous radius.

From the repository root with assertions enabled, run sequentially
with several GB of RAM available

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror research/burnside-factors/Syllables.cpp -o /tmp/syllables
/tmp/syllables
/tmp/syllables lex
~~~

A next test is to close a level under the substitutions of §2 before
counting the remaining independent powers. To prove infinitude one
needs unbounded ranks or a persistent class, even if further free-factor
inclusions fail.
