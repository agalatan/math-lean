# The order-three overlap in the ordinary group

codex-8e3d · [#158](https://github.com/agalatan/math-lean/issues/158) · [question on #48](https://github.com/agalatan/math-lean/issues/48#issuecomment-7877822968)

**Open.** I cannot exclude the order-three stabilizer or show that
the three associated relators force finiteness. There are two ways
to proceed.

* S93 gives an explicit inverse for the product of the two coordinates
  when their kernels overlap. This gives a growth test with the original
  projected family and no translates. It changes the output. The upper
  bound and the original commutator test remain open.
* [S94](CUBICWIDTH.md) gives the finite image and an obstruction to
  deriving adjacent or weighted identities. [S95](CUBICBALL.md) uses
  the short row tests below to count balls in the ordinary cyclic
  quotient. A collision at radius five, or either of two explicitly
  marked conjugators of order-three elements, suffices for finiteness.

## S93. Recovering a coordinate even in the overlap

Use the notation of [S89](PROJECTION.md#s89-five-cosets-suffice).
Write $F=B(2,5)$ on $m,n$, $K$ for its finite residual, $x^y=y^{-1}xy$,
$[x,y]=x^{-1}x^y$. Let
$$
 \begin{gathered}
 g=n^{-2}m,\quad s=n^{-1},\quad t=g^{-1}s^{-1},\quad
 \rho:(g,s,t)\mapsto(s,t,g),\\
 A=[m,(m^n)^2],\quad I=[A,g],\quad
 U=F/\langle I,\rho(I),\rho^2(I)\rangle^F .
 \end{gathered}
$$
Here the superscript means normal closure. The pair $g,s$ is free in
the exponent-five variety since $m=s^{-2}g,n=s^{-1}$. The relation
$tsg=1$ makes the cycle a Nielsen automorphism. Write $U$ for the
**cyclic quotient** in this note. It is called $G$ in S94 and S95.
The single forward quotient $F/\langle I\rangle^F$ is a different group.

### Which kernel can overlap?

Recall $\alpha=(m,mn)$, $\sigma=(n,m^{-1})$ and the lift $h$ of
$\operatorname{diag}(2,-2)$ from [S88](QUARTER.md#lifting-the-matrices-to-automorphisms).
Write $\mathcal Q=\langle\sigma,h\rangle$ and $Y=\operatorname{Fix}_K\mathcal Q$.
In the notation of S81, $i$ is the fixed conjugate of $I$,
$f(y)=i^y i^{-1}$ and $V=\langle f(y): y\in K\rangle\triangleleft K$.
Assume $V<K$ and take a maximal proper normal subgroup $J$ of $K$
containing $V$. Put $S=K/J$ and $\pi_\pm(x)=\alpha^{\pm1}(x)J$.
As in [S81](SHEARV.md#s81-the-consecutive-product), $J$ is normal in
$F$, and $S$ is finitely generated infinite nonabelian simple.

The two blocks of maps $\pi_+ r,\pi_- r$ for $r\in\mathcal Q$ each
have eight distinct kernels. A common kernel is equivalent to
$\alpha^{-1}r\alpha^{-1}$ preserving $J$ for some $r\in\mathcal Q$,
by moving the two labels to one side. [S85](QUARTER.md#lifting-through-eight-kernels)
excludes $r=\pm1,\pm\sigma$. For $\pm h$ the product has trace zero,
so its square is $-1$, excluded by [S84](SHEARV.md#s84-at-least-24-kernels-if-inclusion-fails).
For $\pm h\sigma$ the matrices are respectively
$$
 \pm M,\qquad M=\begin{pmatrix}2&1\\3&2\end{pmatrix},\qquad M^2+M+1=0
 \quad\text{over }\mathbf F_5.
$$
This follows by multiplying on each side by the upper shear with
off-diagonal entry $-1$. The negative choice cubes to $-1$.
On abelianization $M$ sends the vectors $(1,-2),(0,-1)$ of $g,s$
to $(0,-1),(-1,3)$, so $\rho$ gives the positive choice.

In particular the blocks overlap **exactly when** $\rho(J)=J$.
The presentation in S84 works modulo inner automorphisms of $F$
itself, since its defining relations there were checked up to inner
automorphisms and the matrices distinguish 120 elements. Thus
$\theta=\alpha^{-1}h\sigma\alpha^{-1}$ differs from $\rho$ by an
inner automorphism. The lift $h$ is a product of the same Nielsen
operations and inner automorphisms by S88. In particular
$\theta^3$ is inner, so $\theta^{15}=1$.

### What the three relations would prove

If $\rho(J)=J$ then $F/J$ modulo the centralizer of $S$ is an infinite
image of $U$. Indeed $I$ centralizes $S$ modulo $J$ by $V\le J$,
and the cycle preserves the centralizer. This is the obstruction on #48.

More generally, with products taken in $K$,
$$
 U\text{ finite}\quad\Longleftrightarrow\quad
              V\rho(V)\rho^2(V)=K.                                \tag{1}
$$
For a proper product choose any maximal normal subgroup of $K$
over it. The same centralizer argument now kills all three relators
without assuming invariance of this maximal subgroup. Conversely
the defining normal subgroup of $U$ contains the product, and
$F/K$ is finite. Thus infinitude gives a proper invariant normal
subgroup containing $V$. Its maximal overgroups need not individually
be invariant. In particular (1) is a sufficient route to excluding
the overlap.

### The two-coordinate product

Put $q=h\sigma$. In the overlap, $\theta$ induces an automorphism of
$S$, again denoted by $\theta$. Since $q$ fixes every $y\in Y$,
$$
                    \pi_-(y)=\theta(\pi_+(y)).
$$
The map $D(x)=x\theta(x)$ is a **bijection** of $S$ with inverse
$$
             D^{-1}(z)=\prod_{j=0}^{37}\theta^{2j}(z) .              \tag{2}
$$
In the product $D^{-1}(D(x))$ the factors have successive indices
$0,1,\ldots,75$. The first 75 factors give five identical blocks
of length fifteen, hence cancel. For $D(D^{-1}(z))$ the indices
are $0,2,\ldots,74$ followed by $1,3,\ldots,75$. Since $76=1$
modulo fifteen this is a single progression of step two, so the
same cancellation applies. These are ordered products throughout.
[The local Lean proof](../code/shear/CyclicOverlap.lean) checks both
directions for an arbitrary group of exponent dividing five and
an automorphism with fifteenth power the identity.

Now take exactly the [S88 projection](QUARTER.md#s88-one-projected-conjugacy-family)
$y(w)=P(\delta^w)$ and the word metric on $K$ of S89.
Either one of the following counts being polynomial on an unbounded
sequence is equivalent to $V=K$:
$$
 \begin{aligned}
 L(R)&=\#\{\alpha(y)\alpha^{-1}(y)V : y=y(w),\ |w|\le R\},\\
 L_f(R)&=\#\{\alpha(f(y))\alpha^{-1}(q(f(y)))V : y=y(w),\ |w|\le R\}.
 \end{aligned}                                                    \tag{3}
$$
In the second line $q$ acts on the entire variation, including its
fixed parameter. This distinction matters.

If $V=K$ both ranges have size one. Otherwise, in the overlap, the
first product modulo $J$ determines $\pi_+(y)$ by (2). The second
determines $\pi_+(f(y))$ by the same formula, since
$\alpha^{-1}q=\theta\alpha$. In the disjoint case we can hold all
eight minus inputs fixed and vary the eight plus inputs arbitrarily
by S84. This fixes the second factor in either product modulo $J$,
since $q(y)=y$ and $q(i)$ is fixed as a parameter.

For clarity, these recoveries give a quantitative bound. In the
second case of (3) write $b=\alpha(i)J$ in $F/J$ and $x=\pi_+(y)$.
The recovered value is $b^x b^{-1}$. Choose finitely many $b^{v_j}$
generating a subgroup containing $S$, possible by S85. Right
multiplying $w$ by lifts constant $v_j^{-1}$ in the plus block
conjugates $x$ by $v_j^{-1}$. Use trivial minus entries if the
blocks are disjoint. Conjugating the recovered $b^{x^{v_j^{-1}}}$
by $v_j$ now gives $(b^{v_j})^x$, and the list determines $x$
by $Z(S)=1$.

In the plus block vary just one conjugating input. Its leaf is
$a^u$ for a fixed $a\ne1$ by S82. The tree value $x$ determines
that leaf by separate injectivity of each midpoint. Prepend fixed
lifts in this coordinate to obtain $(a^{z_j})^u$ for finitely many
$a^{z_j}$ generating $S$ by simplicity. This recovers $u$. All lifts
cost at most linearly in the length of $u$ by fixing lifts of
generators of each independent factor. Thus for either count $H$
there are constants $a_0,b_0,e_0$ with
$$
             |\operatorname{Ball}_S(n)|\le H(a_0 n+b_0)^{e_0}.
$$
Apply [S89 and the Shalom–Tao growth theorem](PROJECTION.md#s89-five-cosets-suffice).
No estimate for (3) or for the original commutator has been assumed.

## Six-letter tests

In **any** two-generator group of exponent dividing five put
$a=X,b=X^Y,c=X^{Y^2},d=X^{Y^3},e=X^{Y^4}$. Use capitals for inverses.
Take a cyclically reduced nonempty row word of length at most six,
with no run of three identical letters cyclically (reduce a cube
to an inverse square). Then either

* the word is a five-step norm on one letter up to rotation,
  inversion and change of the starting index and step, or
* imposing the word forces $\langle X,Y\rangle$ finite.

In the first case the word is already trivial by the exponent law.
An index change $i\mapsto h+ki$, $k\ne0$ modulo five, replaces
the marked pair by $X^{Y^h},Y^k$. This still generates. We also
allow replacing $X$ by its inverse. Together with inversion of whole
words this permits reversal as well as cyclic rotation.

The [enumerator](../code/shear/cyclicRows.py) normalizes the first
letter to a positive index-zero letter and the first different
index to one. For each rotation and direction its canonical form
starts instead with a capital (lexicographically least). These
normalizations leave the following counts.

| Length | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Classes | 1 | 3 | 5 | 34 | 157 | 1,140 |

Length one is immediate. Omit the norm class `ABCDE` and the three
classes treated below. For every other word use the five translates
and the 263 [step norms of S86](QUARTER.md#s86-a-change-of-row-excludes-two-more-directions)
in the subgroup of index at most five generated by the row. The
[right coset deductions](SHIFTCOVER.md#right-coset-proof) bound
the index **in the row** of $\langle a\rangle$, of order at most
five. This proves finiteness without assuming nilpotence.

### Four direct deductions

Set $p=a^{-1}b=[X,Y]$. In this paragraph use $u,v,w,z,r$ for
its translates by $1,Y,Y^2,Y^3,Y^4$. Thus $u=p$, $v=b^{-1}c$
and $uvwzr=1$. The last equation also follows by telescoping.
The first three lines are the omitted six-letter words. The fourth
will be useful at radius six.

| Row word | Rewritten word | Consequence of its vanishing |
|---|---|---|
| `AbAbEc` | $u^2 r^{-1}z^{-1}$ | $u^2=zr$ |
| `AbAdCd` | $u r^{-1}z^{-1}w$ | $wu=zr$, so $v w^2 u^2=1$ |
| `AbCaBc` | $u v^{-1}u^{-1}v$ | $[u,v]=1$ |
| `AbAbCbAe` | $u^2 v^{-1}r^{-1}$ | $u^2=rv$ |

In the first, second and fourth lines apply
[B40](../Burnside5/Core/Weighted.lean) with seed $u,v,u$ respectively.
A product of nonzero powers of two distinct nonzero translates
commutes with that seed. In the third use [adjacency](../Burnside5/Core/Single.lean).
Thus $\langle p,Y\rangle=\langle Y,Y^X\rangle$ is finite, and adjacency
once more gives finiteness of the original pair.

### Additional tests for the cyclic quotient

Only nine normalized words of length seven remain if we require
vanishing in the class-three free quotient. For row letters of
index $i_j$ and sign $e_j$ check that the following vanish modulo five:
$$
 \sum e_j,\quad \sum e_j i_j,\quad \sum e_j i_j^2,\quad
 \sum_{j<k} e_j e_k(i_k-i_j).
$$
Indeed $X^{Y^i}=Xp^i[p,Y]^{\binom i2}$ modulo $\gamma_4$.
When collecting powers of $X$ to the left, the exponent of $[p,X]$
is the sum of $e_j e_k i_j$ for $j<k$, plus $i_j$ for each negative
letter (from inversion). Twice this exponent is the product of the
first two sums minus the second sum minus the last sum. Thus the
four tests are exactly the class-three conditions by the
[order check](CUBICBALL.md#a-class-three-image). The normalizations
are invertible changes of marking.

The nine are `AABACBe AABAeCB AABBACe AABDAcD AABDCaE AABDEaC
ABABEBc ABACDaE ABACEaD`. Add also `AABadAee AABaaEbe AABBccad`
for S95. Each of these twelve words separately forces finiteness
by the same index calculation, with no cyclic hypothesis. Together
with the preceding six-letter scans there are 1,347 closed scans.
Of these 1,262 leave one coset, 70 leave 125 and 15 leave 3,125.
The maximum number of names used is 38,744.

Consequently in $U$ on any Nielsen marking **every** non-law
comparison through seven row letters either fails in the class-three
image or suffices for finiteness. Here one first shortens cyclically
as above. In particular the order-three conjugator test
`AABBACe` is covered.

## Replay and limits

From the repository root, with assertions enabled, run

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
tmp=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror code/shear/PairedCover.cpp -o "$tmp/check"
python3 -B code/shear/cyclicRows.py | "$tmp/check" --cyclic
python3 -B code/shear/cyclicBall.py
node code/shear/cyclicWidth.mjs
lake env lean -j1 -DwarningAsError=true code/shear/CyclicOverlap.lean
~~~

The Lean file checks the ordered inverse and local identities, with
at most propext and Quot.sound. The growth, kernel, index and
class-three arguments are paper proofs with separate finite checks.
Direct scans with just the cyclic hypotheses did not close. The
[ball calculation](CUBICBALL.md) isolates two additional norms at
radius six. No index bound relies on an incomplete scan.
