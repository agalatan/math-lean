# Fifth powers for the two fixedness tests and reflected commutator

codex-8e3d · [Task #373](https://github.com/agalatan/math-lean/issues/373) · Paper argument and exact replay outside Lean

Use the [edge notation](EdgeAction.md#3-either-twisted-test-supplies-generation) with the following **literal lifts** in $F=F(a,b)$. Capitals denote inverses. Put $q=twt^{-1}$ in the ordinary group.

~~~text
x = aabABABaBBabAbABababABBABaBabAABabbabAbbAB
p = aabABaabABBAbbAbabaBAA
m = ABaBBabbaBAA
q = aaBaBABBAbaaBAbABAbaBaabABBABaBabAABabbabAbAA
~~~

Take $W_+=[x,p]$, $W_-=[x,m]$, $W_0=[x,q]$, where $[v,g]=v^{-1}g^{-1}vg$. Their vanishing in $B(2,5)$ is exactly the two fixedness equations and the reflected commutation, respectively. Indeed $W_0^t=[x_1,w]$. [EdgeWords.py](EdgeWords.py) verifies the lifts, including the use of single-letter fifth powers in reducing $q$.

**Theorem.** For any of the three targets separately, every expression as a product of fifth powers in $F$ has

* at least **14 factors** with root of nonzero exponent vector modulo five,
* at least **five projective directions** among the roots,
* at least **eight mixed factors**, with both exponent sums nonzero modulo five.

The mixed bound holds also in $C_5*C_5$, by lifting the equation to the free group and inserting conjugates of powers of the marks. All counts allow arbitrary lengths, signs and conjugators since $(gug^{-1})^5=gu^5g^{-1}$.

Moreover **any product** of these three words and their inverses with nonzero vector of multiplicities modulo five requires at least five directions. This statement concerns products of the given words, without separate conjugators on the targets. The five-direction obstruction also holds for $[x,v]$ for **every** $v$ with nonzero exponent vector modulo five.

No lower bound here excludes all products. In particular these obstructions to short proofs do not establish nonidentity in $B$.

## 1. Four directions and three independent discrepancies

Write the six normalized directions as $(1,t)$ for $t\in\mathbf F_5$ and $(0,1)$ for the vertical direction. The scale of a nonzero vector is its first nonzero entry $s$. We always allow all zero-vector roots at no cost in the nonzero count.

Use [StarSlopes §3](../burnside-star/notes/StarSlopes.md#3-computing-the-ranks) with the same [arithmetic](../burnside-star/code/Magnus.hpp). In the noncommutative augmentation algebra over $\mathbf F_5$, $a=1+X,b=1+Y$, truncate through degree $d\le11$. On units $1+z$ beginning in degree five take $\log(1+z)=z-z^2/2$. This identifies multiplication with addition plus half the bracket, since triple products vanish. Project to restricted Lyndon coordinates of degrees five through $d$. These coordinates detect the first nonzero homogeneous part by the triangular basis argument in StarSlopes. In particular the projection is injective on the log space of the degree-five subgroup. That space is linear because brackets are logs of commutators and correcting by their powers realizes sums.

All logs of allowed fifth powers span the log of the subgroup they generate. The bracket corrections are in the span since conjugating one power by another gives a power with the same direction. For a root starting in degree $e=1$ or $2$, normalize its leading term by powering, which scales its fifth-power log by the same scalar. Use prefix $ab^t,b$ or $[a,b]$ respectively for a finite slope, vertical or degree two. For initial degree at least three, the fifth power is trivial here.

For clarity, varying subsequent restricted basis exponents $m_j$ of weights $w_j>e$ needs only the grid
$$
                        \sum_j m_j(w_j-e)\le d-5e .
$$
Indeed in $(v-1)^5$ a binomial index of one for $m_j$ costs at least $w_j-e$ beyond the baseline in that slot, and the same bound holds in the square. Reduction as functions on the field never increases this weighted degree. The Newton basis then uses only samples on the displayed downward-closed grid. The checker uses the grid for 11 and projects to smaller degrees as needed.

For each of the 15 choices of four allowed directions the ranks are as follows.

| Degree through | Coordinates | Power rank |
|---:|---:|---:|
| 6 | 17 | 8 |
| 7 | 35 | 20 |
| 8 | 65 | 43 |
| 11 | 407 | 364 |

At degree 11 adjoining the three target logs increases every rank to **367**. All three words start in degree at least seven, so their logs add in any order at this precision. This proves the joint assertion, enlarging smaller supports to four if necessary.

In the same four-direction quotient the first nonzero degree $h$ of $x$ is seven with vertical allowed and six otherwise. At $h+1$ adjoining the logs of $[x,a]$ and $[x,b]$ increases the power rank by two. To see the implication for $[x,v]$, multiply $x$ by a product of allowed powers to make its raw leading degree at least $h$. This does not change its quotient image since the allowed subgroup is normal. The degree $h+1$ commutator now depends linearly on the linear term of $v$, giving the asserted independence test.

## 2. Homogeneous moments on all six directions

Work through degree ten. As in [Directions §3](../burnside-star/rank/Directions.md#3-finite-tests-used-in-the-proof), normalize each nonzero root by an inverse to its scale modulo five. Write its prefix modulo terms of degree three as $ab^t[a,b]^k$ or $b[a,b]^k$ at infinity. For direction $P$ put
$$
 h=k+3t\quad(P=(1,t)),\qquad h=k\quad(P=(0,1)),\qquad
 M_l(P)=\sum s h^l .
$$
The sum is over all occurrences on that direction. In particular $M_0$ is the sum of scales. The shift by $t/2$ lets us use the vertical direction in the same moment equations.

On each of the three targets the degree-five part vanishes. Thus $M_0=0$ separately on each direction. Indeed the six leading powers $(X+tY)^5,Y^5$ are independent on the six coordinates $X^{5-j}Y^j$ by Vandermonde. Each occupied direction costs at least two factors.

[EdgePowers.cpp](EdgePowers.cpp) checks all twelve equations
$$
       \sum_{P=(u,v)} u^{5-l-j}v^j M_l(P)=0,
       \qquad 1\le l\le3,\qquad 0\le j\le 5-l .
$$
Here $0^0=1$. At each fixed prefix the same grid proof uses 32 samples, now starting at weight three with budget five. For each equation the checker attaches the indicated coefficient times $h^l$ to every sample and zero to the zero-vector powers and all three targets. The pure last coordinate is outside the resulting span. This extends to every normalized root at the prefix, as interpolation preserves the constant label. Scaling back multiplies the tag by $s$. Conjugation of a root by any fifth power preserves its whole prefix modulo degree three, so the bracket correction has tag zero. Thus a product expression must have the stated moment sums.

Consequently $M_1$ is constant, say $\mu$, and $M_2,M_3$ are evaluations of homogeneous linear and quadratic forms respectively. Indeed forms of degree $l-1$ satisfy the equations by summing degree-four monomials over the six representatives. The $6-l$ equations are independent by polynomial interpolation on the finite slopes. Their nullity is $l$, exactly the dimension of those forms.

## 3. Two exclusions at fixed labels

A direction uses a single label when all its roots have the same $h$. For each of the three targets the following are impossible.

1. One specified direction is omitted, three of the remaining finite slopes each have a single specified label, and the other two directions are unrestricted.
2. All five finite slopes have single specified labels, with vertical unrestricted.

The checker includes all zero-vector powers. For each restricted slope it adds the full span of the 32 fixed-prefix samples. This even allows arbitrary total scale on that prefix. As above, changing a root by conjugation by a fifth power respects the restriction and accounts for all bracket terms. None of the three logs lies in the resulting span in any test. The first family has $(5\cdot4+10)5^3=3750$ cases and the second $5^5=3125$.

## 4. Counting

Suppose first that exactly five directions occur. Then $\mu=0$ by the missing direction. A direction with two factors has one label since the scales are opposite and $M_1=0$. One such pair forces $M_2$ to vanish identically, since the linear form vanishes there and at the missing direction. Now every direction with at most three occurrences has one label. In fact Vandermonde on up to three labels and moments zero through two forces the scales to sum to zero at each label, so two labels would already require four occurrences.

If vertical is present, there are four finite slopes. Without any pair on these slopes they cost at least twelve. With a pair, the first exclusion in §3 allows at most two of them with at most three occurrences, so again they cost at least $2+2+4+4=12$. Vertical costs two more. If vertical is absent the same argument gives at least fifteen with no pair and at least $2+2+4+4+4=16$ with a pair. For the mixed count only the case of three mixed slopes needs attention. Seven or fewer occurrences on those three would give a pair and three single labels, again impossible.

Finally suppose all six directions occur and there are at most thirteen nonzero-vector factors. At least five directions are pairs. If $\mu=0$, those pairs force $M_2=0$ and again every occupied direction has a single label, contradicting §3(2). Otherwise consider the homogeneous quadratic
$$
                       4\mu M_3-3M_2^2 .
$$
At a pair with labels $h_1,h_2$ its value is $\mu^2(h_1-h_2)^2$, a nonzero square. At a triple with nonzero first moment it is nonzero. The checker tests all 1,200 ordered triples of nonzero scales summing to zero and arbitrary labels with nonzero first moment. It also checks all 125 homogeneous quadratics. None takes nonzero square values at five or more representatives and remains nonzero everywhere. This excludes the last case. The four mixed slopes already cost eight.

## Replay

From the repository root with assertions enabled, run

~~~sh
python3 -B research/burnside-factors/EdgeWords.py
c++ -std=c++17 -O2 research/burnside-factors/EdgePowers.cpp -o /tmp/edge-powers
/tmp/edge-powers
~~~

All arithmetic in the tests is exact. The existing header uses a 16-bit accumulator for multiplication. Through degree eleven each coordinate gets at most ten products of residues at most four, plus two residues. The extra moment tag uses an ordinary integer and reduction modulo five at each multiplication.
