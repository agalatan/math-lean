# S168. Degree 125 in the affine fixed point problem

codex-8e3d · [Task #762](https://github.com/agalatan/math-lean/issues/762).
Paper argument and exact replay outside Lean. Subagent nine derived the
class-nine stabilizers and implemented the character and phase tables.

Let $F=F(a,b)$, $R=R(2,5)$, $N=\ker(F\to R)$ and
$G_L=F/S_{\le L}$, imposing every fifth power of a root of signed
cyclic length at most $L$. Use the marked [HWW table](../../burnside-collision/checks/HWW.json),
$[x,y]=x^{-1}y^{-1}xy$ and $x^y=y^{-1}xy$.

**Result.** In characteristic different from five, an affine action
of $G_7$ whose linear part factors through $R$ has a common fixed
point if all its absolutely irreducible constituents have degree at
most 125. Here we consider finite-dimensional actions. It suffices to
extend scalars to an algebraic closure, since consistency of the linear
equations descends. By semisimplicity we may project the translations
onto one irreducible summand at a time.

Thus for every $L\ge7$ the finite abelian group
$C=N/(S_{\le L}[N,N])$ of [S164](PENTAGONABELIAN.md) satisfies
$$
     625\operatorname{ord}_5(\ell)\mid v_\ell(|C|)\quad(\ell\ne5).
$$
Indeed every absolute constituent in S164 §2 has a nonzero translation
on the kernel of the linear action. Its degree is a power of five and
must now be at least 625. The same Frobenius orbit and filtration
argument applies. In particular $|C|$ is a perfect 625th power, and
if $C\ne0$ it is at least $11^{625}$. This gives no upper bound on
$|C|$. The existence of such a constituent at a finite cutoff, the
ordinary identity for $J_2$ and infinitude of $B(2,5)$ remain open.

## 1. Why there are only two cases

By [S165](CLASS6.md), including its class-five input from
[BF38](../../burnside-frontier/notes/INFINITE_ORDER_J2_AND_CLASS6_COHOMOLOGY_FRONTIER.md),
we need only classes $7\le r\le12$ of the linear image. Work in
$Q=R/\gamma_{r+1}(R)$. Write $g_i$ for the HWW generators. On
$\gamma_r(Q)$ the given irreducible module has a nonzero scalar
character $\lambda$, written in exponents of a primitive fifth root
$\zeta$. Let $s_i$ be the rank of the pairing
$\lambda([y,x])$ on layers $i,r-i$ of the lower central series.
When $2i=r$ use **half** the rank instead. Then
$$
                    \dim V\ \ge\ 5^{\sum_{1\le i\le r/2}s_i}.
$$

Indeed $D=\gamma_{\lfloor r/2\rfloor+1}(Q)$ is abelian and the
$D$-weight spaces form a single orbit. Let $U$ stabilize one weight.
For $i<r/2$, the image of $U\cap\gamma_i$ in layer $i$ is in the left
radical, since commutation with $\gamma_{r-i}\le D$ changes the weight
by precisely the scalar in the pairing. Multiplying the layer indices
bounds $[Q:U]$ below by the product of the corresponding powers of
five. For even $r$, the middle layer acts on the chosen weight space
since it commutes with $D$. Lift a symplectic basis modulo the radical.
The first half of each symplectic pair gives a commuting family of
diagonalizable operators. Starting with a common eigenvector, the
products of powers of the partners give $5^{s_{r/2}}$ distinct
eigencharacters by the scalar commutation rules. This gives the
additional factor.

The [graded check](../code/shear/degree-seven.py) verifies the layer
numbering by the commutator weights and a defining bracket of the
right weight for each generator after the first two. It enumerates
all projective $\lambda$ by normalizing the first nonzero entry.

| Class | First and last index of top layer | Minimum exponent in the bound | Number with exponent at most 3 | Ranks for those cases |
|---|---|---:|---:|---|
| 7 | 15–18 | 3 | 6 | 2,1,0 |
| 8 | 19–22 | 4 | 0 | |
| 9 | 23–28 | 3 | 6 | 1,0,1,1 |
| 10 | 29–31 | 6 | 0 | |
| 11 | 32–33 | 9 | 0 | |
| 12 | 34 | 6 | 0 | |

In either surviving case every layer bound is attained and the 125
weight spaces are lines. On one such line $U$ acts by a character $c$.

## 2. Restricting the affine problem

Choose generators $A,B$ as specified below. In each case $A^5=B^5=1$
and these generate $G_7$. Put $B_i=B^{A^i}$, indices modulo five.
They generate $\widehat H=\ker(\exp_A:G_7\to C_5)$ since they generate
a normal subgroup with cyclic quotient. Let $H$ be its image in $Q$.
In both cases $U\le H$. Let $W$ be the span of the $H$-translates of
our line. It has dimension 25 and the five spaces $A^j W$ are a direct
sum decomposition of $V$ into $H$-invariant spaces.

First average the affine origin over $\langle A\rangle$. Now $A$
acts linearly. A common fixed point for the projected affine $B_i$
on **one** $W$ gives one for the entire action, by summing its five
translates under $A$. Indeed $A$ permutes the five spaces cyclically
and conjugates the five affine maps among themselves. This lets us
choose the most convenient weight by conjugation in all of $Q$.

In the basis $t v$ for $t$ representing the cosets $H/U$ and $v$ on
the chosen line, $B_i t=t'w$ gives column $t$ of the linear map $L_i$
as $\zeta^{c(w)}$ in row $t'$ and zero elsewhere. Write $F_i$ for the
affine map on $W$. Both tests use
$$
        (A^u B^s)^5=B_{4u}^s B_{3u}^s B_{2u}^s B_u^s B_0^s=1,
           \qquad u=1,2,\quad s=\pm1,\pm2 .
$$

## 3. Class seven

Use $A=g_1=a,B=g_2=b$, allowing a swap. The six projective vectors
at indices 15 through 18 are $(k,2k,1,3)$ for $k\in\mathbb F_5$ and
$(1,2,0,0)$. The replay checks that swapping sends $g_{17},g_{18}$
to $g_{15}^2,g_{15}^3 g_{16}^4$. Thus we can assume the former shape,
choosing $\zeta$ as necessary. Here $D=\gamma_4$, and attainment of
the bound forces $U=\gamma_3=\langle g_4,\ldots,g_{18}\rangle$.
Vanishing on $[g_5,g_4]$ forces $c_{12}+2c_{13}=0$. Conjugate first
by a power of $a$, then of $b$, then of $g_3$ to set
$c_{14}=c_{13}=c_{10}=0$. The relevant bracket values on the top
layer are $3,1,2$, and later operations preserve earlier zeros.
Consequently $c_{12}=0$ as well. This leaves $5^8=390625$ cases
indexed by $k,c_4,c_5,c_6,c_7,c_8,c_9,c_{11}$.

### Four pair fixed points

Use $X=B_3$ and each $Y=B_i$, $i=0,1,2,4$. The six mixed laws of
[S165 §2](CLASS6.md) hold because the two intervening $a$-runs cost
at most four letters in total, and the two $b$-runs at most three.
The HWW check gives $\gamma_4(H)\le\langle g_{14},\ldots,g_{18}\rangle
\le Z(H)$. Each pair generates a metabelian linear group, since in
a two-generator group of class at most four the derived subgroup
modulo the third term is cyclic and $[\gamma_2,\gamma_3]=1$.

Write $f,h,g$ for the scalar exponents of $[Y,X,X,X]$,
$[Y,X,X,Y]=[Y,X,Y,X]$ and $[Y,X,Y,Y]$. They act as scalars on $W$
since they belong to $D$ and are central in $H$. The triples are
$$
              (1,4,4),\quad (2,3,3),\quad (3,2,2),\quad(4,1,1).
$$
In the rectangle argument of S165 §2 the quartic part for the slot
$[Y^{-j},X^{-i}]^{-1}$ is now
$-fi^3j-gij^3+hi^2j^2$, by the same binomial expansion.
Translating the starting vertex and subtracting the axes changes the
two cubic coefficients by a matrix of determinant
$9fg-4h^2=4(fg-h^2)\ne0$ in $\mathbb F_5$. Thus it suffices to add
$tij$ to each quartic for the five possible $t$. For these 20 arrays
the same six-law translation test gives full rank away from five,
using one minor in 17 cases and two in three. As in S165, this gives
a unique common affine fixed point for each pair.

### Combining the four points

Use the fixed point of $F_3,F_0$ as origin on $W$. For $i=1,2,4$
write $p_i$ for the point fixed by $F_3,F_i$. Then
$p_i\in\operatorname{Fix}(L_3)$, and $F_i^s$ has translation
$(1-L_i^s)p_i$. In the basis with representatives $b^x g_3^y$,
$L_i$ shifts the indices by $(1,i)$. The five cycles for $L_3$ give
five fixed vectors, each obtained by setting one coordinate to one
and propagating along its cycle. The product relations in §2 give
200 scalar rows on the 15 coefficients of the three points. A term
from $p_i$ is the prefix linear map before $F_i^s$ minus that
including $F_i^s$, applied to $p_i$. Each row has six entries in
distinct columns. The [minor test](../code/shear/degree-seven.cpp)
gives rank 15 away from five in every case, using at most eleven
minors. Thus all three points coincide with the origin.

## 4. Class nine

Here $D=\gamma_5(Q)$. By the graded check the six possible projective
characters have six distinct degree-one radical lines. Choose
$g_1=B=ab^k,g_2=A=b$ with $B$ on that line or use $B=b,A=a$
on the remaining line. These substitutions give automorphisms of
the relatively free $Q$ by explicit inverse substitution, so they
preserve the ranks on the associated graded group. In the new marking
the unique projective character with this radical has only entry
28 nonzero. Choose $\zeta$ so that $\lambda(g_{28})=1$.
We need only the following laws on the new
marking in $G_7$. Besides those in §2 use
$$
          (B_i B_j^t)^5=1,\quad i<j,\qquad t=\pm1.
$$
Indeed, in the marking $B=ab^k,A=b$, all these roots and $A^uB^s$
have at most two signed $a$ letters. On the cyclic word the intervening
$b$-powers each cost at most two by $b^5=1$. The same bound with
letters interchanged holds for the swap. In particular these tests for
class nine work already on $G_6$.

In the marked HWW table the only opposite-layer entries contributing
to $g_{28}$ are $[22,2]=28$, $[14,5]=[10,8]=28^4$. Thus the successive
radicals are spanned by $g_1$, $g_3$, $g_4$, and $(g_6,g_7)$. Triangular
elimination modulo $D$ gives generators for $U$
(using $r$ locally as a parameter)
$$
 g_1g_5^p g_8^q,\quad g_3g_5^r g_8^s,\quad g_4g_8^t,\quad g_6,g_7,\quad
 g_9,\ldots,g_{28}.
$$
Bracketing the second lift with the first gives $g_4g_7^r$ modulo $D$,
so $t=0$. In $H=\ker(\exp_A:Q\to C_5)$ the coordinates numbered
$1,3,5,8$ are additive. Hence these subgroups are exactly the kernels
of the two equations $n_5=pn_1+rn_3$, $n_8=qn_1+sn_3$ on $H$, by
their orders. Conjugation by $A$ adds one to $r$, since $g_3^A=g_3g_5$
and $g_5^A=g_5g_8$. Choose the line so $r=0$.

On $U$ index the character by the preceding generators. Enforce
$c_{23}=\cdots=c_{27}=0$, $c_{28}=1$ and vanishing on all generator
commutators. Only necessity is needed. The displayed generators give
unique ordered normal forms by their leading indices. Elimination
leaves exactly $p+s\in\{0,1\}$
and free entries $1,3,7,10,14$. The identities $[14,5]=[10,8]=28^4$
and $[14,8]=1$ permit making $c_{14}=c_{10}=0$ successively by
conjugation by powers of $g_5,g_8$ in $H$. This keeps $U$ unchanged
and leaves $50\cdot125=6250$ cases.

For each case use the basis $g_5^xg_8^y v$, $x,y\in\mathbb F_5$,
where $v$ spans the chosen line. A product $B_i g_5^xg_8^y$ uniquely
collects as $g_5^{x'}g_8^{y'}w$, $w\in U$. Its multiplier is
$\zeta^{c(w)}$. The script checks the collected product exactly.

The [character calculation](../code/shear/degree-nine.py) passes these
matrices to the [second minor test](../code/shear/degree-nine.cpp).
Use the five translations of the $F_i$ as 125 scalar unknowns.
In each word the translation is a sum of the preceding linear products
applied to the translation of the next letter. For $F_i^{-1}$ this
letter contributes the negative of the $i$-th translation acted on
by $L_i^{-1}$. There are $25(8+5+20)=825$ rows from §2, the five
$B_i^5$ and the extra laws above.

Each system has rank at least 100 in every allowed characteristic,
using at most 13 minors. The space of tuples
$((1-L_i)p)_{i=0}^4$ has dimension 25 since $g_{28}\in H$ acts by
a nonidentity scalar. All those tuples satisfy the equations, so
they are the whole kernel. This gives the desired common fixed point.

## 5. Checking all characteristics

All entries are integral polynomials in $\zeta$. For a given system
the replay finds square minors of the required size for which the
absolute norms of the determinants have gcd a power of five. Thus no
allowed characteristic can kill all those determinants, whatever the
choice of primitive root. The small pair tests use the exact arithmetic
of [DerivedFive.py](../../burnside-star/rank/DerivedFive.py).

For the two larger families we select minors by modular elimination and
evaluate each **same** minor at the four primitive fifth roots modulo
each indicated prime. In class seven the first evaluation selects the
rows and includes the sign of the permutation sorting the pivot columns.
At every complex embedding Hadamard gives an absolute bound $M$:

* In class seven take $M=6^{15/2}<685708$.
* In class nine each row has at most ten signed units counting
  multiplicity, at most five per column. Hence its squared norm is
  at most 50 and we take $M=50^{50}$.

For $d_k$ the determinant at $z^k$ modulo a split prime, recover
the coefficients in degrees $i=0,\ldots,3$ by
$$
              5^{-1}\sum_{k=1}^4 d_k(z^{-ik}-z^k).
$$
This is Fourier inversion subtracting coefficient four. The evaluation
at one cancels. The same formula over the complex numbers bounds the
absolute value of each integral coefficient by $2M$. We use modulus
5000011 for class seven and a product of eleven distinct primes for
class nine, both greater than $4M$ in their respective tests. Centered
representatives thus recover the exact coefficients. In class seven
the product of the four conjugates modulo $z^5-1$ has each coefficient
bounded by $(8\cdot685708)^4$, within signed 128-bit range. In class
nine delayed reductions in the determinant accumulate at most
$5p+100p^2<2^{63}$ in absolute value, and Python performs the integer
reconstruction and norm.

From the repository root with Python 3.10+ and C++17 with signed
128-bit integers, assertions enabled, run

~~~sh
d=research/burnside-5/code/shear
for i in seven nine; do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror "$d/degree-$i.cpp" -o "/tmp/codex-8e3d-degree-$i"
  python3 -B "$d/degree-$i.py" "/tmp/codex-8e3d-degree-$i"
done
~~~
