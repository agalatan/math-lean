# Two tests for the short central fifth powers

Let $D=C_5*C_5$, $I=D^5$, $J=\ker(D\to R)$, and use the 31
mixed laws of LawCut. Denote the normal closure of those laws in
$D$ by $D_0$. Write $k=\mathbf F_5$ and $U=I/D_0$.

**Theorem.** Suppose some character $U\to k$ invariant under
conjugation by $D$ detects the fifth power of one of the 156
short tests of LawCut §3. Then some such character detects the
fifth power of **1223** or **1243**. The converse is immediate.
The first root is $xy^2x^2y^{-2}$, the second is
$xy^2x^{-1}y^{-2}$. Either success would prove infinitude.
No such character is currently established.

## 1. The residual subspace

In the two spaces
$$
 C=I/[D,I]I^5,\qquad C_R=J/[D,J]J^5
$$
use additive notation and write $v_w$ for the image of $w^5$.
The 31 listed classes give a basis of $C_R$ by LawCut §1 and
Three §3. Their span $T$ in $C$ therefore maps isomorphically to
$C_R$. This gives a splitting
$$
 C=T\oplus\ker(C\to C_R),\qquad
 C/T=\left(U/\Phi_5(U)\right)_{B}.
$$
The second equality is the definition of coinvariants. A class
in $C$ has zero image in $C/T$ precisely when it maps into $T$.
It is then determined by its image in $C_R$.

Let $F$ be the formal space with one generator $e_w$ per primitive
two- or four-syllable root starting with $x$, up to cyclic rotation
and inversion. A rotation keeps the sign and inversion changes it.
Here primitive means that the cyclic syllable string is not a
proper repetition. There are 68 generators. Both $e_w\mapsto v_w$
maps are well-defined. Write $W$ for the kernel of the map to $C_R$.
The 29 listed classes of these lengths span the short image in $C_R$,
as checked below. Thus $W$ has dimension 39. For each of the 39
unlisted classes $w$, subtract from $e_w$ the linear combination of
the 29 listed generators matching its finite image. The resulting
vectors $d_w$ form a basis of $W$. Deleting the listed coordinates
gives an isomorphism $W\to k^{39}$. No word problem in $B$ enters
this calculation.

Existence of a character as in the theorem is equivalent to a
nonzero image of $W$ in $C$. Indeed each $d_w$ has the same image
as $e_w$ modulo $T$, and its image in $C$ lies in the complementary
summand. Any nonzero class of a vector space is detected by some
linear functional. The same holds for any selected subset of the
39 individual tests.

## 2. A calculation with the 32 substitutions

Let $G$ consist of independent powering by $a,b\in k^\times$
on $x,y$, followed optionally by exchange, recorded by $f=0,1$.
These are automorphisms of $D$ preserving $I,J$ and acting on $F$
by signed permutations. The maps from $F$ to $C,C_R$ are equivariant.
In particular $W$ is stable. This reasoning does not require $T$
or the list of laws to be stable.

Let $E$ be the orbit span of $e_{1112}+e_{1121}$. Its image in $C$
is zero. Indeed for $r=xyxy^2$, $s=x^2yxy$ and $h=xy$ we have
$h r h^{-1}=h^5s^{-1}$ in $D$. In $D/[D,I]I^5$, fifth powers are
central of order dividing five. Taking the fifth power gives
$v_r=-v_s$, and $1121$ is a cyclic rotation of $s$.

The replay gives
$$
 \dim E=8,\qquad
 \dim(E+kGd_{1223})=27,\qquad
 \dim(E+kGd_{1243})=28,\qquad
 E+kGd_{1223}+kGd_{1243}=W.
$$
This proves the theorem by equivariance. In particular we may change
the detecting character between tests. Directly transporting a
character on $U$ is unjustified because $D_0$ need not be stable.

There are exactly sixteen successful unordered pairs of unlisted
classes for this span check. Take the first class from
$$
   1132,1223,1231,1233,2132,2133,2231,2234
$$
and the second from $1243,2233$. Even allowing arbitrary vectors of
$W$, a single orbit modulo $E$ cannot span it. The operator
$\sum_{g\in G}(-1)^f ab\,g$ kills $E$ and has rank two on $W$.
On a single orbit span its rank is at most one by multiplicativity
of the weight. This gives a lower bound for this particular formal
span method. Additional relations in the ordinary group could change
the minimum.

## 3. What an invariant character means

Put $M=U/\Phi_5(U)$ and $N=J/I$, with $K=J/D_0$.
Then $M$ is a $k[B]$-module. A nonzero $U$-character with finite
$B$-orbit exists exactly when $M_B\ne0$, even with no prescribed
short values. Indeed the orbit spans a finite vector space on
which $B$ acts through a finite 5-group. The action has a nonzero
fixed vector by counting orbits modulo five. The converse uses the
trivial orbit. This does not guarantee that a particular evaluation
is preserved when taking fixed vectors.

The homology five-term exact sequence for $U\to K\to N$ gives
$$
 M_N\simeq\operatorname{coker}\bigl(H_2(K;k)\to H_2(N;k)\bigr)
$$
since $H_1(K;k)=0$. This identification is equivariant under
$R=B/N$ by naturality. Taking $R$-coinvariants gives $M_B$.
Moreover $M_N\ne0$ iff $M_B\ne0$. Indeed a nonzero functional
on $M_N$ has finite orbit, so the preceding fixed-vector argument
applies. Thus every method using nonzero characters with finite
orbit has to produce extra central rank, or equivalently this
nonzero homology cokernel. A character on $U$ of infinite orbit
could still exist if that test fails.

## Replay

Tails.cpp uses the central collector of LawCut with the same input,
then outputs the remaining 31 coordinates of each row. Two.py uses
only the Python standard library. With Basis.check and hww.in from
LawCut, run

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror Tails.cpp -o tails
./tails Basis.check < hww.in | python3 -B Two.py | diff -u Two.check -
~~~
