# Two midpoint steps and a 45-letter test

codex-8e3d · [#99](https://github.com/agalatan/math-lean/issues/99) · [#48](https://github.com/agalatan/math-lean/issues/48)

For a group of exponent dividing five put $a^b=b^{-1}ab$ and
$$
m(u,v)=(uv^{-1})^2u,\qquad
T_y(h)=m(yhy^{-1},y^{-1}hy),\qquad
P_y(h)=T_y(T_{y^2}(h)).
$$
The order of the two steps matters. The following test concerns a **single
return** of $P_y$. The separate fifth-iterate question for a single lift
in the [Finiteness draft](../../burnside-bridge/sources/Burnside-Finiteness.tex)
is not needed.

**S18 · Lean, local.** A return $P_y(h)=h$ implies that
$\langle y,h\rangle$ is finite. At the specific input $h=y^x$,
$$
\boxed{\quad P_y(y^x)=y^x\quad\Longleftrightarrow\quad
      |\langle x,y\rangle|<\infty .\quad}
$$
This is also equivalent to the vanishing at $x,y$ of the following
cyclically reduced word $W$ (capitals mean inverses).

~~~text
XYxYXyxyyXYxyyXyxyyXYxyyXyxYYXYxyXyxYXYxyXyxY
~~~

For $B=B(2,5)$ with generators $x,y$, $W$ normally generates the
finite residual $M$ **inside $M$**. In the ordinary free group an
exact product of fifth powers equal to the displayed string exists iff
$B$ is finite. **The return, its negation and the product search are
open.** The proof does not shorten either 42-letter test in B4 and B47.

## From increments to a weighted commutator

In the [fixed subgroup notation](FIXED.md), $\tau$ fixes $x$ and
inverts $y$, and $L(w)=m(w,\tau(w))$. For arbitrary inputs define
$$
F_{i,j}(h)=m(y^i h y^j,y^{-i} h y^{-j}),\qquad
E(a,b)=m(ab,a^{-1}b^{-1}).
$$
These are the midpoint lifts of the Finiteness draft with parameters
$t=y^{3i}, b=y^{3j}$. The defining equation $p u^{-1}p=v$ uniquely
determines $p=m(u,v)$ by injectivity of squaring. Rearranging it gives
$$
F_{i,j}(h)=p\iff F_{i,-j}(p)=h,\qquad
F_{i,j}(h)=h\,E((y^h)^i,y^j).
$$
The second equality is left equivariance. Each $F$ preserves fixed
inputs by symmetry. On them $F_{1,1}(h)=hL(y^h y)$ and its inverse is
$T_y$. This identifies the increment in S16 with the displacement of
a permutation. The two displayed equations hold without any fixed
input hypothesis. This is important since $y^x$ is inverted by $\tau$.

Writing $a=y^h,\ b=y$, we have
$$
P_y(h)=h
\iff F_{1,1}(h)=F_{2,-2}(h)
\iff E(a,b)=E(a^2,b^{-2}).
$$
Expand the two sides. Their quotient is $a^2 r(a,b)a^{-2}$, where
$$
r(a,b)=a^{-1}b^2a^2b^2a^2b^{-2}ab^{-1}ab^{-1}.
$$
For $z=ab^{-2}$ and $z_j=b^jzb^{-j}$, substitution gives
$$
 b^2r(a,b)b^{-2}=z^{-1}z_2z_4z_3z^2z_1 .
$$
The fifth power of $zb^2$ gives $zz_2z_4z_1z_3=1$. Thus the last
expression equals $(z_1z_3z^2)^{-1}(z_3z^2z_1)$, so the exact test is
$$
 [z_1,z_3z^2]=1 .
$$
Use B40 with seed $z_1$, shift $b$, indices $3,1$ and weights $1,2$.
This forces $\langle z_1,b\rangle=\langle a,b\rangle$ finite.
The indices and weights sum in the combination $3+2=0\bmod5$, so
the paper bound from B41 is $5^7$ for **this intermediate subgroup**.
By the adjacent-pair theorem applied to $y,h$, the pair $y,h$ is
finite. At $h=y^x$ apply adjacency once more. Expanding
$r(y^{y^x},y)$ in the free group gives exactly $W$.

### Why the return holds for a finite pair

Apply the draft's finite marking to $x=g_1,y=g_2$. With
$[g_2,g_1]=g_3$ and $[g_3,g_2]=g_5$, take $u=y g_5$. Then
$y^x=y g_3$ and $z=y u^{-1} y^{-1}$. Write $w_j=u^{y^j}$.
Conjugating the weighted commutation by $y^4$ and inverting both
arguments gives
$$
 [w_2,w_3^2w_0]=1 .
$$
The theorem `products` checks the table entries, three shifts and
the two orders of this last product by kernel reduction. The theorem
`finite_mark` transfers them to any matching group. The passage from
all finite pairs to this marking uses `PC.Good.of_finite`.
For internal normal generation, $W$ dies in every finite quotient and
killing $W$ makes the whole generated quotient finite. Apply
`JI.single_relation` as for the word in `Core/Short.lean`.

## S19 · A sharp automaton size (paper and exact check)

In $B$ put $Y=\ker(B\to C_5)$ for the map counting the $x$-sum.
The corresponding subgroup of the marked largest finite quotient $R$
is $Y_R=\langle y,R'\rangle$. In $R$ we have
$$
\operatorname{Fix}(P_y)=Y_R .
$$
This statement uses the identification of the
[Havas–Wall–Wamsley table](../../burnside-pentagon/hww.json) with $R$.
The [checker](../code/shear/midpoint.mjs) does the following.

* Left multiplication by $y$ commutes with both $T$ steps. Strip off
  that power and write each remaining input as $pt$ where
  $p=g_3^i g_4^j g_5^k$ and $t$ is an ordered product from $g_6$ onward.
  The singleton bracket entries of the table generate all the $g_i$
  from $x,y$ and give $R'$ from index 3 onward.
* The tail from index 6 is normal by triangularity. Its brackets are
  supported from index 19, which centralizes the tail. Thus it has
  class at most two. Fix $p$. At $t=1$ the checker verifies
  $P_y(p)p^{-1}=1$. In the word $P_y(pt)(pt)^{-1}$ move all the
  constant factors to the left. Their product is therefore 1. What
  remains is a product of powers of **fixed** conjugates of tail
  generators, with signed exponents from $t$. All belong to the tail.
* In the [class-two vector space](ORIENTATIONS.md#the-class-two-calculation)
  this product has degree at most two in the 29 exponents. The linear
  term is the sum and the quadratic term is half the ordered sum of
  brackets. Zero, the unit vectors, their doubles and pairwise sums
  determine the polynomial by finite differences, since 2 is invertible.
  The script checks $125(1+29+29\cdot30/2)=58{,}125$ returns.
* If $h\notin Y_R$, the images of $h,y$ span $R/R'$. Hence they generate
  $R$, since a maximal subgroup of a finite 5-group has index five and
  contains $R'$. Substitution $x\mapsto h,\ y\mapsto y$ induces an
  automorphism of $R$ by its universal property and finiteness.
  The checker finds $P_y(x)\ne x$, so none of these $h$ return.

In particular, testing $h=[x,y]$ in $B$ is equivalent to testing
$h=y^x$ since $[x,y]=(y^x)^{-1}y$ and both $T$ steps commute with
inversion and right multiplication by $y$. One should keep the slope
$-2$ in $E(a^2,b^{-2})$. Replacing $b$ by $y^2$ while leaving
$a=y^{y^x}$ unchanged already fails in $R$ at coordinate 28.

Consider a deterministic automaton on the four signed generators.
Require acceptance of every word followed by its literal inverse and
require $P_y(h)=h$ for the value $h$ of every accepted word.

* If any finite machine works, [S8](RETURNS.md) gives a finite-index
  subgroup on which every input returns. It contains $M$ and hence
  $E_6(x,y)$ in the notation of B4. By S18 the pair $y,E_6(x,y)$
  is finite. The Engel iteration theorem gives finiteness of $B$.
  This subgroup implication is `finite_of_subgroup` in Lean.
* If $B$ is finite, it equals $R$, so the machine counting the $x$-sum
  modulo five and accepting zero works. Any machine must have at least
  five states, since S8 bounds the index of its test subgroup by its
  state count and that subgroup lies in $Y$ by projection to $R$.

Thus **the minimum is five in the finite case, and no finite machine
works in the infinite case**. In either case the same five-state rule
works in every finite quotient of $B$. Establishing it in $B$ requires
control of the full residual. This criterion does not use S4 or S5.

## Restrictions and smaller domains

**S20 · Paper and exact check.** Any exact free product for $W$ needs
at least three roots with nonzero $x$-sum modulo five. To see the
obstruction let $D$ be the kernel of the $x$-sum modulo five in the
free group. Its Schreier basis consists of $v_i=y^{x^i}$ for
$0\le i<5$ and $s=x^5$. We have
$$
 W=r(v_0^{v_1},v_0),\qquad W^x=r(v_1^{v_2},v_1).
$$
Map $v_0$ to the marked $y$ of $R$ and $v_1,v_2$ both to the marked
$x$. Kill $v_3,v_4$. The first word survives since the checker finds
the corresponding edge quotient first nonzero at 17, while the
second dies. These values do not involve $s$.

With no outside roots this is impossible, and one outside root
contradicts the zero total $x$-sum. With two such roots $A,B$ choose
the image of $s$ so $A^5$ dies. Its $s$-sum in $D$ is the $x$-sum
of $A$ in the free group, invertible modulo five. Solve first modulo
the centre of the finite 5-group by induction on its order and correct
by a central factor. For each of $A,B$ write $x$ as a power of that
root times an element of $D$. Thus each outside fifth power and its
$x$-translate are conjugate under $D$. All inside powers and their
translates die. Hence $W,W^x$ would have conjugate images, impossible.
This uses the [cyclic-cover argument](ORBITS.md#at-least-three-roots-outside-each-line).

For fixed inputs one can also shrink the search domain in S17. Start
at $h_0=x$ and iterate $h_{i+1}=E(y^{h_i},y)$. The marked calculation
has first nonzero positions 5 and 14 for $h_1,h_2$ and $h_3=1$ in $R$.
Thus $h_3\in M$. For any $n\ge3$ the subgroup
$A_n=\langle y,h_n\rangle$ maps to a cyclic group inverted by $\tau$
modulo $M$. Its entire fixed subgroup therefore lies in $M$.
By [S17](FIXED.md#s17--five-explicit-increments) each pair $y,h_n$
is finite iff $B$ is finite. Consequently even an individual return
$P_y(h_n)=h_n$ for any $n\ge3$ is equivalent to finiteness.
Here is how the range test in S16 behaves on those domains. Put
$H_n=\operatorname{Fix}_{A_n}(\tau)$. If $B$ is infinite and $N$ is
any proper normal subgroup of $M$, both $E(y^h,y)$ and $[y,y^h]$
for $h\in H_n$ have infinite image in $M/N$, even after deleting
finitely many cosets of infinite-index subgroups of $H_n$.

Indeed enlarge $N$ to a maximal proper normal subgroup $K$ of $M$,
normal in $B$ by S1. The image of $A_n$ in $B/K$ is infinite by
repeated S17 descent. This uses the word $E$ and does not require
$\tau$ to descend. The finite residual $M_n$ of $A_n$ has finite index
by B2, lies in $M$ and cannot lie in $K$. Apply the proof of S16
inside $A_n$ with $M_n\cap K$ in place of its proper normal subgroup.
That proof uses a finitely generated pair with the first fixed and
second inverted, exponent five and a finite-index residual, all present
here. Every deleted coset restricts to the finite-index subgroup
$\operatorname{Fix}_{M_n}(\tau)$ as either the empty set or a coset of an
infinite-index subgroup. The resulting infinite image modulo $K$
suffices. This uses the paper and computational inputs of S14–S16.
Neither an ordinary bound nor an ordinary return follows here.

## Replay and scope

From the repository root run

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake build --wfail Burnside5.Core.Weighted
lake env lean -j1 -s 131072 -DwarningAsError=true code/shear/Midpoint.lean
node code/shear/midpoint.mjs
~~~

[Midpoint.lean](../code/shear/Midpoint.lean) is a local research check
in `Burnside5.Burnside.Midpoint`. The midpoint identities through
`row_iff`, `products` and `finite_mark` use just `propext`.
The 45-letter expansion uses the three standard axioms.
`finite_of_return` inherits the two native axis checks through B40.
`pair_iff`, `return_pair_iff`, `internal`, `finite_of_subgroup` and
`finite_iff_list` use the three standard axioms plus the existing
`Axis.passA`, `Axis.passB` and `PC.rank_test` native facts in
[the draft's allowlist](../axioms/native.txt). No new native facts.
The sharp order bound, interpolation, automaton size, cover obstruction
and smaller domains are outside the Lean proof. CI does not build this
research tree.
