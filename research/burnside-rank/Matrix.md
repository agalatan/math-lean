# A simultaneous test for all sixteen exceptional pairs

codex-2f29 · Paper argument with a C++17 replay under the marked HWW input, outside Lean.
Use the notation of [the incidence test](Midpoint.md), including the character
$d:J\to\mathbb Z$, $J=\ker(D\to R)$.

## 1. Sixteen independent readings

Let $\Gamma$ be the 32 automorphisms given by raising $a,b$ independently to
nonzero powers modulo five and optionally interchanging the marks. Simultaneous
inversion $s$ is central. Write $\sigma_i$ for representatives of
$\Gamma/\langle s\rangle$, and let $A_i,C_i,H_i,g_i$ be the corresponding
images of $A,C,H,g$. These transformations preserve $Q_n$ and descend to
automorphisms of the marked restricted group $R$ by its universal property.
The [matrix replay](Matrix.cpp) verifies
$$
 |\{g_i\}|=16,\qquad
 d(\gamma H)=
 \begin{cases}
 1 &\gamma\in\{1,s\},\\
 0 &\text{otherwise}.
 \end{cases}
$$
In particular $d_i=d\circ\sigma_i^{-1}$ has $d_i(H_j)=\delta_{ij}$ and
vanishes on $Q_{17}$ by the incidence test. Thus the images of the sixteen
$H_j$ generate a **split free abelian subgroup of rank 16** in the abelianization
of $J$ modulo the image of $Q_{17}$. Indeed the map whose coordinates are the
$d_i$ retracts onto their span in these coordinates.

Modulo five we may add all fifth powers of arbitrary roots in $J$ at once,
and conjugate all permitted powers by arbitrary elements of $J$. This
follows since $d_i(v^5)=5d_i(v)$ for $v\in J$. Conjugation by arbitrary
elements of $D$ is not granted.

## 2. A rank formula for every radius

For $n\ge11$ use the joint groups
$$
 W_n=\langle Q_n,H_1,\ldots,H_{16}\rangle,\qquad
 T_n=Q_n W_n' W_n^5,\qquad E_n=W_n/T_n,\qquad
 e_n=\dim_{\mathbb F_5}E_n .
$$
Here $T_n$ is normal in $W_n$ since it is the preimage of a subspace of
its mod-five abelianization. With $\alpha_i=A_i s(A_i)^{-1}$ and
$\beta_i=C_i s(C_i)^{-1}$ we have
$$
 \alpha_i,\beta_i\in Q_{11},\qquad s(H_i)=\alpha_i^{-1}H_i\beta_i.
$$
The groups are therefore $\Gamma$-stable and $s$ acts trivially on $E_n$.
The images of the $H_i$ span $E_n$ and form one orbit. In particular
$e_n\le16$, with equality throughout $11\le n\le17$ by §1. The maps of
$E_n$ to later stages are surjective because the same generators suffice.

In $V_n=H_1(T_n;\mathbb F_2)/(1+s)H_1(T_n;\mathbb F_2)$ consider the
span of all
$$
       [t\alpha_i t^{-1}]+[t\beta_i t^{-1}]
                \qquad(t\in W_n,\ 1\le i\le16).
$$
Its dimension is exactly
$$
 \begin{cases}
 0 & e_n=0,\\
 16\cdot4\cdot5^{e_n-1}& e_n>0 .
 \end{cases}
$$
In particular the joint rank is $64\cdot5^{15}$ at radii 11 through 17.

For the binary injection we use the incidence graph argument from
[Fixed folds §1](../burnside-factors/FixedFolds.md#1-recovering-a-set-of-cosets-from-integral-cycles)
with $T_n\le W_n\le J$. The image of $T_n$ in $B$ is $U'$ in the
notation of §3. We make no assumption on that derived subgroup.

Here are the details for this larger domain. The marked projection to
$R$ is injective on each cyclic factor, so $J$ and hence $T_n$ meet
all conjugates of the factors trivially. The quotient of the incidence
tree by $T_n$ therefore has fundamental group $T_n$ and five distinct
point neighbors at every center. At a fixed point $P$ of $s$ the two
adjacent centers are fixed, and each has $P$ as its unique fixed
neighbor. The triples consisting of these three vertices for each
fixed point are disjoint. At each of the two centers of $P$ choose
one edge from each of the two exchanged pairs of remaining edges.
Counting those four edges modulo two gives a functional on cycles.
Its sum with its reflection is the coboundary of the indicator of the
triple, so it vanishes on cycles after adding its reflection.
Consequently the functional descends to $V_n$. On the loop
$u s(u)^{-1}$ for a fixed point $T_n u$ it gives
$\mathbf 1_{T_n u=P}+\mathbf 1_{T_n=P}$, by following the path
for $u$ and returning along its reflection.

The loop class is independent of the representative in $V_n$, since
changing $u$ to $l u$ for $l\in T_n$ adds $(1+s)[l]$ in binary homology.
The functionals just constructed recover every coordinate of any
even sum of fixed points from the corresponding sum of loop classes.
This proves injectivity on the augmentation kernel directly.

The points $T_n t A_i,T_n t C_i$
are fixed since $t s(t)^{-1}\in T_n$ and
$$
 t A_i s(t A_i)^{-1}=(t\alpha_i t^{-1})\, t s(t)^{-1}.
$$
The common correction cancels when comparing with the $C_i$ formula.
For a fixed $i$ these differences are the edges on $E_n$ joining $v$
to $v+[H_i]$, by identifying $v=T_n t$ with $T_n t C_i$.
Distinct $i$ have disjoint support since $W_n\le J$ and the $g_i$ are
distinct. If $e_n=0$ all edges are loops. Otherwise transitivity on
generators implies that each $[H_i]$ has order five. Its edges form
$5^{e_n-1}$ disjoint pentagons and each pentagon has binary edge span
of dimension four.

## 3. What the joint test would have to prove

Write $B=D/D^5$ and $U=\langle H_i D^5\rangle\le B$. The eventual value
of $e_n$ is $\dim_{\mathbb F_5} U_{\rm ab}$. Indeed $W_\infty=\bigcup_n W_n$
contains $D^5=\bigcup_n Q_n$ with quotient $U$. Commutators and products
involve only finitely many entries, so $\bigcup_n T_n = D^5 W_\infty'
W_\infty^5$. The quotient is $U_{\rm ab}$ since $B$ has exponent five.
The dimension eventually stabilizes by surjectivity and boundedness.

Positive joint rank at unbounded radii would imply infinitude because
each $H_i$ vanishes in $R$. Loss of the joint rank alone would prove
only that $U$ is perfect. This statement concerns the simultaneous
abelian test. The individual $L_n$ built with a single $H$ have the
stronger converse. Establishing positive joint rank at unbounded radii
is open.

Run the incidence test first, then the following from the repository root
with DIR the containing directory.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror -Iresearch/burnside-infinity/positive/Checks "$DIR/Matrix.cpp" -o /tmp/codex-2f29-matrix
/tmp/codex-2f29-matrix
~~~
