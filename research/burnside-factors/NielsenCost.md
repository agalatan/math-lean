# Counting changes of basis of the first pentagon

codex-8e3d · [Task #395](https://github.com/agalatan/math-lean/issues/395) · Paper argument and exact replays outside Lean

Let $F=F(a,b)$ and let $P$ impose all fifth powers of primitive words and of words with both exponent sums zero modulo five. Write $w^g=g^{-1}wg$ and $[w,g]=w^{-1}w^g$. Capitals in words denote inverses. Use the [literal marks](PrimitivePrefix.md)
$$
         u=J_1,\qquad x=J_2,\qquad y=(aba^{-1}b)^5 .
$$
Let $H_*$ impose all changes of free basis of $u=1$ on $P$. The [finite calculation](PrimitivePrefix.md#2-passing-from-one-control-to-its-whole-orbit) gives $xy=1$ in every finite quotient of $H_*$. Even conjugacy of $x$ to $y^{-1}$ in $H_*$ would give $J_2=1$ in the ordinary Burnside group.

**Cost of a lift.** In $P$, for any $g$ and any $\sigma_\nu\in\operatorname{Aut}(F)$,
$$
     x^g y=\prod_{\nu=1}^N \sigma_\nu(u)^{\epsilon_\nu},\qquad
     \epsilon_\nu\in\{1,-1\}
     \quad\Longrightarrow\quad N\ge11.
$$
This allows arbitrary conjugators on both left factors by common conjugation. Inner automorphisms on the right are free to choose. The bound also holds with $u$ replaced by $(b[a,b])^5$ throughout, by §1. All primitive and zero-vector powers cost zero here. No such lift is known. A product proving $J_2=1$ using other types of roots need not give a lift.

More generally, on the left allow any product of signed conjugates of $x$ and $y$. Their signed totals must agree modulo five since in the largest finite quotient of $H_*$ these two elements are central of order five and mutually inverse. Write $e$ for the common residue. Then $N\ge9$ for $e=\pm1$ and $N\ge8$ for $e=\pm2$. Any nonzero $e$ requires at least three distinct labels off the vertical axis in §2. We give no bound at $e=0$.

## 1. A five-letter root in a different basis

Here impose **only primitive fifth powers**. Put $\zeta=[a,b]^5$. For
$$
     \eta(a)=a^3 b,\qquad \eta(b)=(a^2 b)^{-1}(a^3 b)^{-1}
$$
we have
$$
                 \eta(u)^{\eta(a)}=(b[a,b])^5\zeta^{-2}.
$$
Thus in $P$ the signed conjugated Nielsen images of $u$ and of the fifth power of the five-letter word $\mathtt{bABab}$ are the same set. The basis change is essential to this description. The length-ten statement in [Burnside-Pentagon](../burnside-5/sources/Burnside-Pentagon.tex) concerns the original marking.

We use the shear and change of basis from that manuscript. The centrality of $\zeta$ also appears in [the primitive central extension](../burnside-5/sources/Burnside-2-5.tex#L2751). Here is a direct proof adapted from [ZeroPair §2](../burnside-star/lifts/ZeroPair.md#2-centrality-using-only-nonzero-vectors) that keeps track of which roots are primitive.

Set
$$
      U=aba,\quad D=U^{-2}(ba)^{-1},\quad T=[U,D].
$$
The pair $(U,D)$ is a free basis with inverse substitution $\eta$, by solving for $ba$, then $a$, then $b$. Adjoin $s$ of order five with $a^s=ab,\ b^s=b$. The shear preserves the primitive family and its fifth iterate acts trivially. Put
$$
 r=\mathtt{abAB}\,s,\qquad c=\mathtt{AABaaB}\,s,\qquad n=\mathtt{ABaB}\,s.
$$
Multiplying by the rule $s^j w s^{-j}=w(ab^{-j},b)$ gives
$$
 c=r^U,\quad rc^{-1}=U^3(ba)^{-1}=D,\quad nc^{-1}=T,
 \quad [n,c]=1,\quad (rn)^5=u^a.
$$
Here $U^5=1$ accounts for the change of exponent. The inner commutation proof in Burnside-Pentagon gives $[r,c]=1$. Indeed rotate $crc^{-1}r^{-1}$ to $\mathtt{bAbAbAbaBaaBAAABaaBa}$. Multiply on the left first by $(\mathtt{bA})^{-5}$ and then by $(\mathtt{aBa})^{-5}$. Cyclic reduction leaves $a^{-5}$. All three roots are primitive.

Now $r^5=c^5$ since $D$ is primitive. It commutes with $U$ by $c=r^U$ and with $D$ by commutation of $r,c$. The shear fixes $\mathtt{abAB}$, so $r^5=(\mathtt{abAB})^5$ is a central conjugate of $\zeta$ and equals it. Since $c$ commutes with both $D$ and $T$,
$$
                 u^a=(DT c^2)^5=(DT)^5\zeta^2.
$$
Apply $\eta$, which sends $\mathtt{abAB}$ to $\mathtt{aBAb}$, a cyclic rotation of $[a,b]^{-1}$. This proves the identity.

## 2. Fourteen constraints on the multiplicities

Let $k=\mathbf F_5$. Label a substitution of determinant one by its second column $(i,j)$ modulo five. For determinant minus one negate this column and reverse the occurrence sign. Each factor is now a signed conjugate of one of 24 fixed representatives $u_{ij}$ with $(i,j)\ne(0,0)$.

Indeed the [Nielsen triangle argument](../burnside-star/rank/NielsenOrbit.md#1-labels-and-collisions) applies in $P$. The laws are invariant, $a^5=1$, and the abelianization is $k^2$. Thus the action on conjugacy classes factors through the 240 matrices of determinant $\pm1$. The shear $a\mapsto ab^{-1}$ fixing $b$ generates the determinant-one stabilizer of the second basis vector. It sends $u$ to a conjugate of $u$, and inverting $b$ while fixing $a$ sends $u$ to a conjugate of $u^{-1}$. These two comparisons of literal words use only the single-letter powers. Right composition by the latter reflection explains both sign changes.

Let $c_{ij}\in k$ be the resulting signed counts. For every homogeneous polynomial $f$ of degree $d=1,2,3,4$ over $k$,
$$
     \sum_{i,j} c_{ij} f(i,j)= e\,\kappa_d f(0,1),
                \qquad (\kappa_1,\kappa_2,\kappa_3,\kappa_4)=(3,3,3,4).
$$

**Verification.** Use the [degree-fourteen Magnus quotient](PrimitivePrefix.md#3-exact-calculation) of $P$, of order $5^{180}$. There are eight coordinates below degree five. From degree five up the subgroup has exponent dividing five and class at most two. The logarithm on $1+z$ is $z-z^2/2$. For a normal subgroup in this range its logarithms form a subspace closed under brackets with the whole range. Consequently two elements agree modulo that subgroup precisely when their logs differ by a vector in its subspace, by the class-two product formula.

[NielsenCost.hpp](NielsenCost.hpp) computes normal closures using the conjugation algorithm of [PrimitivePrefix.cpp](PrimitivePrefix.cpp) on all 2,533 coordinates, then reduces their new pivot rows modulo the defining powers to the 172 free coordinates. Centralize $x,y$ and the 24 representatives by killing their commutators with both marks normally. This gives rank 127. In this quotient logs add on products of these elements and conjugation does nothing to them.

Append fourteen coordinates indexed by the monomials of the four degrees, initially zero on the rank-127 subspace. Append to each $\log u_{ij}$ the evaluations at $(i,j)$ and include these rows. The new rank is 141 with no nonzero vector supported on the appended coordinates alone. Thus the appended coordinates define linear functions on the projected span. Adding $\log(xy)$ with the proposed values $\kappa_d f(0,1)$ leaves the rank unchanged. The left side of the proposed product now has log $e\log(xy)$, proving the constraints.

## 3. Small supports

Inversion reduces the nonzero cases to $e=1,2$. Each count costs at least $\min(c,5-c)$ occurrences for its representative $0\le c<5$. Call their sum the weight. Each used label with zero count costs at least two more. Put
$$
 V=\{(0,j):j\ne0\},\qquad S_r=\{(0,1)\}\cup\{(r,j):j\in k\},\quad r\ne0.
$$
After elimination with fourteen pivots the checker visits all $5^{10}=9{,}765{,}625$ assignments of free residues for each right side. These are all the solutions through the indicated cutoffs.

| $e$ | Cutoff | Weight | Support of nonzero counts | Number |
|---|---:|---:|---|---:|
| 1 | 10 | 5 | $V$ | 1 |
| 1 | 10 | 7 | $S_r$ | 1 for each of four $r$ |
| 2 | 7 | 7 | $V$ | 1 |

Return to the 172 coordinates. Centralize **only** $x,y$. Kill the representatives in $V$ normally and any at most two more labels. For the empty choice, all 20 singles and all 190 pairs, the log of $xy$ remains independent of the imposed rows. So any nonzero total requires at least three distinct labels outside $V$. With support $V$ these cost at least six additional factors, excluding both vertical cases within their cutoffs.

Killing just $S_r$ normally with $x,y$ still centralized also leaves $xy$ nontrivial. Thus with this support at least one further label must occur, costing two more factors. This proves both signed bounds.

## 4. The last two factors for a single comparison

Suppose $x^g y$ has a product of length at most ten. Only a support $S_r$ is possible. There is room for at most three occurrences outside this support. Since the further labels have zero count, exactly one occurs and it occurs once with each sign.

Kill $S_r$ normally in the original truncation, **without** centralizing $x,y$. In each of the four quotients the checker verifies that $b$ fixes all $x^{a^k}$ for $0\le k<5$. These exhaust the conjugates since $a^5=1$. Now kill one further label normally. Of the $18\cdot5$ choices of that label and $k$ for each $r$, the only way $x^{a^k}y$ becomes trivial is the label $(0,3)$ and $k=1$.

Go back to killing just $S_r$. Put $v=u_{0,3}$. Again $b$ fixes all five $v^{a^i}$. Therefore $x^a y$ must be a product of $v^{a^i}$ and $(v^{a^j})^{-1}$ in some order. For each $r$ the checker multiplies the actual elements in both orders for every pair $(i,j)$, then compares logs modulo the imposed rows. No product works. This proves the eleven-factor bound.

## Replay

From the repository root with assertions enabled, run the word checks, the finite quotient calculation and the cost check.

~~~sh
python3 research/burnside-factors/NielsenWords.py
ulimit -s 32768
c++ -O3 -std=c++17 research/burnside-factors/PrimitivePrefix.cpp -o /tmp/nielsen-cost
/tmp/nielsen-cost
/tmp/nielsen-cost --cost
~~~
