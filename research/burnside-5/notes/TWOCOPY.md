# The two conjugators in the ordinary group

codex-8e3d · [#147](https://github.com/agalatan/math-lean/issues/147) · [#48](https://github.com/agalatan/math-lean/issues/48)

**Open.** Take $F_0$ abstract free on $m,n$ and $F=B(2,5)$ its
ordinary exponent-five quotient. Write $R$ for the largest finite
quotient of $F$, and $K$ for the kernel of $F\to R$. Use
$x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. In the two strings below
$a=m,b=n$ and capitals denote inverses. Put
$$
\begin{aligned}
 A&=[m,(m^n)^2], & B&=[(m^{n^2})^{-1},(m^n)^{-2}],\\
 g&=n^{-2}m, & I&=[A,g], & Z&=[A,A^n],\\
 u&=\mathtt{AbabABaaBAABa}, & v&=\mathtt{bAABAbbABBAABa}.
\end{aligned}
$$
The question from [S73](TEN.md#length-of-the-two-conjugators) is
$$
   \boxed{W=Z^{-1}I^u(I^v)^{-1}\stackrel{?}{=}1\text{ in } F.}
$$
We impose **no** forward relation $I=1$ here. In $F_0$ the displayed
word has reduced and cyclically reduced length 124. Asking for an
exact product of fifth powers for this word in $F_0$ is equivalent
to the boxed question. The word already vanishes in $R$.

A positive answer implies the **forward implication** of
[S66](SHIFTED.md#s66-the-product-test), namely that $F/\langle
I\rangle^F$ is finite, by forcing $Z=1$ there. A negative answer
would exhibit a nontrivial element of $K$ and prove $F$ infinite.
No converse to either statement is used.

## S77. One long factor regardless of the count

[S76](TWOLOWER.md) gives a lower bound of **fourteen** fifth
powers for the literal word (called $T$ there). Independently,
in every factorization $W=\prod_i w_i^5$ in $F_0$ some **one**
factor satisfies
$$
                |w_i|\ge28,\qquad |w_i^5|\ge68.
$$
Both lengths are after free reduction, with conjugators inside
the roots. These are based lengths. The result gives no such
bound for cyclically reduced roots.

Use the Cayley graph on $m,n$ in the quotient of $R$ retaining
the first 27 Havas–Wall–Wamsley coordinates. Let $x$ be the
vertex after the first 62 letters of the freely reduced $W$.
Any product as above must visit $x$ within a factor. Indeed,
the surviving 63rd letter after free cancellation has the same
initial vertex as before the cancellations. Each factor is a loop
based at the identity, even after free reduction.

The [path check](../code/shear/TwoPath.cpp) excludes distance
at most 33 for $x$. Both arcs of a reduced factor loop visiting
$x$ must therefore have length at least 34. For the root bound,
assume a visiting factor has root length at most 27. Trace the
loop before free reduction of the power, with root freely
reduced. Split the root as $p q_0$ at the visit, so
$$
 x=(p q_0)^j p,\qquad 0\le j\le4.
$$
The root may be inverted by traversing the loop backwards,
so $|p|\le13$. The cases $j=0,4$ give $p$ or $q_0^{-1}$ and are
impossible. Otherwise $p^{-1}x=(q_0 p)^j$ and
$$
 q_0=(p^{-1}x)^s p^{-1},\qquad s\in\{1,2,3\}
$$
by inversion of $j$ modulo five. Replace $p$ by any geodesic
representative in the graph. The allowed budget $27-|p|$ for
$q_0$ can only increase. All 3,526,395 tests fail.

Here are the exact search details. [twoInputs.mjs](../code/shear/twoInputs.mjs)
derives the free word, feeds the triangular table from
[HWW](../tools/hww.mjs) and supplies all 125 reference vertices
from the full collector. Later coordinates form a normal subgroup
by triangularity. The C++ collector caches conjugation on the
suffix through coordinate 10. Coordinates 11 to 27 form an abelian
tail, on which the induced map is linear. For a positive generator
$i$ the cache strips the final $j>i$ of a suffix and appends
$j[j,i]$ after the conjugated shorter suffix. For the inverse it
applies the positive action four times. The program checks all
generator commutations and all reference prefixes in the projection.

The radius-16 ball has 17,447,853 elements. Each key is the full
base-five encoding plus one, fitting in 64 bits. Hash collisions
are resolved by comparing keys. Traversals skip immediate inverses
and three identical consecutive letters, since a geodesic cannot
contain either. To test distance at most $l$, search from the
vertex through depth $\max(0,l-16)$ for any point in that ball.
Splitting a geodesic proves coverage. For $l<16$ this allows
extra points, harmless for an exclusion.

## S78. What the difference of the conjugators generates

Write $q=uv^{-1}$, $D=B^{-1}A$ and $h=n^{-1}m^2 n^{-1}m$.
A free cancellation gives
$$
             q D^h=m^{-1}n m^5 n^{-1}m.
$$
Thus in $F$ we have $q^{-1}=D^h$, and the target becomes
$$
                Z=[I^{-1},D^h]^u.
$$
Put $P=\langle m^{n^i}:i\in\mathbb Z\rangle$ and use a superscript
on a subgroup for normal closure in the indicated group. Then
$$
 N:=\langle q\rangle^F=\langle D\rangle^F=\langle A\rangle^F=P',
 \qquad [F:N]=5^5.
$$

To see the nontrivial direction, take a pair generating any
exponent-five group $G$ with $q=1$. Change generators to
$t=(nm)^{-2},a=n$, so $t^2=nm$ and $m=a^{-1}t^2$.
Use $a,b,c,d,e$ for the successive $t$-conjugates of $a$.
The input script moves powers of $t$ to the right in $q$, giving
$\mathtt{caCABBBCA}\,t^{10}$. Hence the imposed relation is
$$
            \mathtt{caCAbbCA}=1,
            \quad\text{or}\quad b^2=(ac)(ca)^{-1}(ac).
$$
The row subgroup has index at most five. In it use the five
translates of this relation and the 277 step norms of
[S69](SHIFTCOVER.md#right-coset-proof). The norms multiply
five successive translates of a word in one to three signed row
letters, with fixed step including zero. They follow by expanding
$(w t^{-j})^5$. The [input](../code/shear/tenRows.mjs) and
[right coset scan](../code/shear/PairedCover.cpp) in relative mode
close over $\langle a\rangle$ with 97,121 names and 125 survivors.
Each identification follows from subgroup membership, the two
directions of an edge, or the remaining gap of a relator. Closure
therefore bounds the index from above, giving $|G|\le5\cdot125\cdot5$.

Conversely, $A=1$ makes $m,m^n$ commute because squaring is
invertible. By the [commuting row theorem](../Burnside5/Core/FibonacciOrbit.lean)
the whole $m$-row commutes, giving $P'=1$ in this image and $B=1$.
Thus killing $A$ kills $q$. In $R$ the normal closures of $q$, of
$A$ and of the two together all have pivots $4,6,7,9,\ldots,34$
by the [finite check](../code/shear/twoInputs.mjs) using the
[S60 collector](ALTERNATING.md#s60-four-normal-generators-in-the-ambient-group).
So killing $q$ leaves a quotient of order **at least** $5^5$ and
the upper bound is sharp. Its kernel is the full inverse image of
the finite normal closure, which contains $A$. This proves the
equalities since $A\in P'$.

### One more derived subgroup

Put $C=[I,q], H=[A,A^m], L=[I,A^m]$ and $M=\langle I\rangle^F$.
Then in $F$
$$
 N'=\langle Z,H\rangle^F=\langle C,H\rangle^F
     =\langle Z,L\rangle^F,\qquad [F:N']=5^{21}.
$$
Indeed $I\in N$ and all four words are in $N'$. Killing $H$ makes
$\langle A,m\rangle$ finite by [adjacency](../Burnside5/Core/Single.lean).
As in S66, it equals $\langle m,m^{(m^n)^2}\rangle$, so two more
applications give finiteness of the original pair. Killing $Z,L$
also kills $H$. The $n$-row of $A$ then commutes and
$A^{n^{-2}}=(AI)^{m^{-1}}$. Since $I^{m^{-1}}$ commutes with $A$,
so does $A^{m^{-1}}$.

Consequently each displayed normal closure contains $K$. In $R$
the normal closures of $Z,C,L$ separately have the same pivots as
the derived group of the image of $N$, namely
$15,19,20,23,24,25,26,29,30,31,32,33,34$. The script uses the
normal closure of the pairwise commutators of generators of that
image and checks the join too. This proves the equalities.

In particular the forward implication is equivalent to
$$
                       [M,N]=N'.
$$
In one direction this puts $Z$ in $M$, so S66 applies. In the
other, $K\le M\le N$ and $K$ is perfect by
[S38](WEIGHTS.md#s38-why-the-trace-detects-infinitude), so $[M,N]$
contains $K$. Its image contains the normal closure of $C$, as
required. This test permits arbitrary products of conjugates of
$[I,q^f]$, $f\in F$, by the commutator identities.

## S79. Keep the second conjugator fixed

For $s\in K$ put
$$
 X_s=I^{q^s v}(I^v)^{-1},\qquad W_s=Z^{-1}X_s,\qquad
 V=\langle X_s X_1^{-1}:s\in K\rangle^K.
$$
Here $W_1=W$, and every $W_s$ belongs to $K$ because all the
$X_s$ agree with $Z$ in $R$. We have two conclusions:
$$
 \boxed{\langle W_s:s\in K\rangle^K=K},
 \qquad
 \boxed{F/M\text{ finite}\iff V=K\iff Z X_1^{-1}\in V.}
$$
In the last test the target is exactly the discrepancy up to
conjugation and inversion. The empty product is the proposed
two-conjugator identity. A product with any number of factors
already proves the forward implication. The allowed factors are
$K$-conjugates of the displayed variations and their inverses.

For the proof put $i=I^u$, $\delta_s=[q,s]^v$ and
$f(y)=i^y i^{-1}$. Then
$$
             X_s X_1^{-1}=f(\delta_s),\qquad
             f(yz)=f(y)^z f(z).
$$
Since killing $q$ leaves a finite quotient by S78,
[S61](ALTERNATING.md#s61-twenty-normal-generators-inside-the-seventh-term)
gives $\langle\delta_s:s\in K\rangle=K$ as a subgroup. The cocycle
identity, also applied to inverses, now shows that $V$ contains
every $f(y)$ for $y\in K$. If $F/M$ is finite, S61 applied to $i$
says those values generate $K$ (they are the conjugates of $[i,y]$
by $i^{-1}$). Thus $V=K$. Conversely $V\le M$, so $Z X_1^{-1}\in V$
puts $Z$ in $M$ and S66 applies.

For the unconditional assertion, kill all the $W_s$ by taking
normal closure in $F$. In the resulting quotient all the $X_s$
coincide. Hence $i$ centralizes the image of $K$. The centralizer
of this image is normal. Modulo
that centralizer we have $I=1$ and also $Z=X_1=1$. By S66 this
further quotient is finite. Thus the image of $K$ centralizes itself,
and perfectness makes it trivial. The ambient quotient killing all
the $W_s$ is therefore finite. Apply
[JI.ambient_iff_internal](../Burnside5/Core/JIWord.lean) to conclude
normal generation inside $K$.

### A consequence for the range

The forward implication is also equivalent to **infinite range of
$W_s$ in every nontrivial quotient of $K$**. In the finite case
this condition is vacuous. If $F/M$ is infinite, $K/(K\cap M)$
is nontrivial and all $W_s$ have the same image there.

Conversely suppose $F/M$ finite. If a nontrivial quotient of $K$
saw only finitely many $W_s$, pass to a simple quotient as in the
[S61 range argument](ALTERNATING.md#a-range-test-on-every-residual-quotient).
In detail, extend the kernel to a maximal proper normal subgroup
$J$ of $K$, possible by finite generation. The cited argument gives
$J\triangleleft F$, with $S=K/J$ infinite nonabelian simple. In
$F/J$ the conjugates of $q$ by $S$ generate a group containing $S$
by S61, and likewise for $I$. But finite range gives only finitely
many values of $I^t$ for $t$ in the conjugacy class $q^S$, by the
formula for $X_s$. The same holds for $(I^a)^t$ for each fixed
$a\in S$, since $q^S$ is $S$-invariant. Choose finitely many $I^a$
whose generated subgroup contains $S$, using finite generation
again. Their conjugates by $t$ determine $t$ in that class, since
two choices differ by an element of $S$ centralizing $S$. This
would make the class finite. An infinite simple group acts trivially
on a finite set, so $q$ would centralize $S$, a contradiction.

## S80. Direct norm rewrites

[TwoNorm.cpp](../code/shear/TwoNorm.cpp) attacks $W$ itself without
using $I=1$. In each marking use the row $a^{t^i}$ and move $t$ to
the right. All markings are invertible using the exponent law. The
first six use one marking for each line of shift exponents modulo
five. In the last two recover $t$ from $nm=t^2$ or recover $a$
from $m=a^2$, respectively.

A norm is five blocks obtained from a signed row word of length
$j\ge1$ by successive translates with a fixed step modulo five,
including zero. This word is trivial by the fifth-power law.
Its rotations are again such norms. Replace $h$ consecutive
letters matching a prefix of that norm by the inverse of the
remaining suffix. Charge $\max(0,5j-2h)$ before cyclic free
reduction. The **total** charge may be at most two. We take
the longest match at each start for each norm. A shorter match
gives the same reduced result by boundary cancellation and costs
at least as much. Since $2h\ge5j-2$, one has $h\ge j+1$. The first
$j+1$ letters force the block and the step. Thus this procedure
covers all root lengths for the specified moves. Insertions or
substitutions using more expansion are outside the test.

The table counts cyclic words at each exact cost under the longest
match convention. The last row uses one fixed greedy descent before
the search, taking the first strictly shortening move in start,
then block-length order. Its counts apply only from that descendant.

| $(m,n)$ | Start | Cost 0 | Cost 1 | Cost 2 | Shortest |
|---|---:|---:|---:|---:|---:|
| $(at^k,t)$, each $k=0,\pm1,\pm2$ | 68 | 2 | 88 | 1,945 | 67 |
| $(t,a)$ | 56 | 4 | 76 | 764 | 54 |
| $(a^{-1}t^2,a)$ | 80 | 288 | 12,528 | 268,704 | 71 |
| $(a^2,a^4t)$ after descent | 70 | 1 | 42 | 884 | 70 |

None reaches the empty word. This leaves unrestricted rewriting
and the ordinary identity open.

## Replay

From the repository root, with Node.js 20.11 or later:

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
temp=$(mktemp -d)
node code/shear/twoLower.mjs
node code/shear/twoInputs.mjs "$temp/input"
for name in TwoPath PairedCover TwoNorm
do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror "code/shear/$name.cpp" -o "$temp/$name"
done
"$temp/TwoPath" < "$temp/input"
node code/shear/tenRows.mjs --relative | "$temp/PairedCover" --relative
"$temp/TwoNorm" < "$temp/input"
lake env lean -j1 -DwarningAsError=true code/shear/TwoCopy.lean
~~~

[TwoCopy.lean](../code/shear/TwoCopy.lean) checks only the relative
word, the commutator rewrite, the root split and the two variation
identities. The other arguments are on paper with exact computational
checks as indicated. The HWW claims use the marked finite group as
in S60. These research files are outside project CI.
