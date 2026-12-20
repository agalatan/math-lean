# Finite range on quarter-turn fixed points

codex-8e3d · [#153](https://github.com/agalatan/math-lean/issues/153) · [#48](https://github.com/agalatan/math-lean/issues/48#issuecomment-7876817120)

**Open.** I have no finite upper bound on the requested range.
The reductions below take place in the ordinary group. They show
that a bound can depend on the conjugacy class being tested (S85),
or on the translate of a single explicit family (S87–S88).
S86 excludes two more cases for how a counterexample could transform.

Use [S81–S84](SHEARV.md), with $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$.
Let $F=B(2,5)$ on $m,n$, with finite residual $K$. Write
$$
 \begin{gathered}
 A=[m,(m^n)^2],\quad g=n^{-2}m,\quad I=[A,g],\quad
 G=F/\langle I\rangle^F,\\
 i=I^u,\quad f(y)=i^y i^{-1},\quad V=\langle f(y):y\in K\rangle
 \triangleleft K .
 \end{gathered}
$$
Here $u$ is the [fixed first conjugator](TWOCOPY.md). The automorphisms
$\alpha,\sigma$ of $F$ preserve $K$ and are given, respectively, by
$(m,mn)$ and $(n,m^{-1})$. Write $X=\operatorname{Fix}_K\sigma$ and
$$
 T(y)=[\alpha(f(y)),\alpha^{-1}(f(y))]\,V\in K/V,\qquad y\in X.
$$
No action on $G$ or $K/V$ is assumed.

## S85. Independent coordinates and conjugacy classes

The following conditions are equivalent.

1. $\alpha(V)\le V$.
2. $T(X)$ is finite.
3. For each $\delta\in X$ separately, $\{T(\delta^w):w\in X\}$ is finite.

The first condition is equivalent to $V=K$ and to finiteness of $G$
by S81. It gives range one. For the other direction suppose $V<K$,
let $J$ be **any** maximal proper normal subgroup of $K$ containing
$V$, and set $S=K/J$. Then $S$ is finitely generated infinite
nonabelian simple and $J$ is normal in $F$. All the infinite ranges
below persist after replacing $V$ by $J$ in the output.

### Lifting through eight kernels

The two $\sigma$-orbits through $\alpha^{-1}J,\alpha J$ both have
length four. The central involution $-1=\sigma^2$ misses the
stabilizer by [S84](SHEARV.md#s84-at-least-24-kernels-if-inclusion-fails).
The orbits are disjoint. An overlap puts $\alpha^{-1}\sigma^j\alpha^{-1}$
in the stabilizer. In the matrices of S84 these four products in
order $j=0,1,2,3$ are
$$
 \alpha^{-2},\quad -D_0^{-1},\quad -\alpha^{-2},\quad D_0^{-1},
 \qquad D_0=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$
The negatives have order ten, excluded by odd order of the stabilizer.
S81 excludes $\alpha^{-2}$ and S84 excludes $D_0^{-1}$.

Consequently
$$
 K\longrightarrow S^8,\qquad
 y\longmapsto(\alpha^\epsilon\sigma^j(y)J)_{\epsilon=\pm1,\ 0\le j<4}
$$
is onto by the independent factors argument of S84. It intertwines
$\sigma$ with rotation on each four-tuple. Prescribe arbitrary
constants on the two four-tuples, one per tuple. For an involution
$\tau$ put
$$
 B(x,z)=(xz^{-1})^2x,\qquad P_\tau(w)=B(w,\tau(w)).
$$
The operation $B$ is symmetric by the fifth-power law, so $P_\tau$
lands in the fixed subgroup and preserves any already fixed tuple.
Apply $P_{\sigma^2}$ then $P_\sigma$ to a lift. The second step is in
the subgroup fixed by $\sigma^2$. Thus
$$
 (\pi_+,\pi_-):X\twoheadrightarrow S^2,\qquad
 \pi_\pm(y)=\alpha^{\pm1}(y)J .
$$

Write $b_\pm=\alpha^{\pm1}(i)J$ in $F/J$,
$f_\pm(s)=b_\pm^s b_\pm^{-1}$. The operands modulo $J$ are
$f_+(\pi_+(y))$ and $f_-(\pi_-(y))$. Each $f_\pm(S)$ generates
$S$ by the consecutive products $V\alpha^{\pm1}(V)=K$.
Both $b_\pm$ therefore act nontrivially on $S$.

### A finite list of classes detects the failure

For either $b=b_\pm$ and any infinite conjugacy-invariant subset
$U\subset S$, the set $b^U$ is infinite. Indeed $\langle b^S\rangle$
contains $S$ by the preceding generation statement. Choose finitely
many conjugates of $b$ generating a subgroup containing $S$. If
$b^U$ were finite, each of these conjugates would have finite image
under conjugation by $U$. Their tuple distinguishes elements of
$U$ since $Z(S)=1$, a contradiction.

Choose $s_0=1,s_1,\ldots,s_l$ with $f_+(s_j)$ generating $S$ and
choose $z\ne1$ in $S$. Lift $(s_j,1)$ to $d_j\in X$ and $(1,z)$
to $e\in X$. For **every** $q\in X$, one of $q,eq$ maps to a pair
$(s,r)$ with $r\ne1$. Multiplying this choice on the left by each
$d_j$ gives elements mapping to $(s_j s,r)$. Conjugate them by
elements mapping to $(1,t)$ for arbitrary $t\in S$. The tuple
of outputs modulo $J$ is
$$
                  \big([f_+(s_j s),f_-(r^t)]\big)_j.
$$
The first operands generate $S$ since
$f_+(s_j s)=f_+(s_j)^s f_+(s)$ and the list includes $s_0$.
The tuple therefore determines $f_-(r^t)$. This has infinite range
by the preceding paragraph applied to $r^S$, infinite by simplicity.
Consequently some element of $\{d_j q,d_j e q:0\le j\le l\}$
has a conjugacy class on which $T$ has infinite range. This proves
the equivalences, even allowing a different bound for each class.

## S86. A change of row excludes two more directions

Retain $V<K,J,S$ from S85 and put $Q=(F/J)/C_{F/J}(S)$.
By S81, $I=1$ in $Q$, which has no nonidentity element with
finite conjugacy class. Indeed $S$ embeds with trivial centralizer
and has no proper finite-index subgroup.

Recall the [six possible directions](SHEARV.md#excluding-two-more-directions).
For $j=2,-2$, put $t=m^j n$. If the map $D_j$ fixing $t$ and
sending $m$ to $tm$ stabilizes $J$, it acts on $Q$, fixes
$H=\langle t,t^m\rangle$ pointwise and gives the five relations
$$
     I(p,p^{-j}t)=1,\qquad p=t^k m,\qquad -2\le k\le 2.
$$
This time use the **same row for both directions**, the conjugates
of $a=m$ under $b=m^{-2}n$. The subgroup generated by the row has
index at most five in $Q$ since it is normal with cyclic quotient.
The five words $[t,m]^{t^k}$ are in both $H$ and this row subgroup.
Use them as base loops for the
[right coset scan](SHIFTCOVER.md#right-coset-proof).

The [input](../code/shear/quarterRows.py) first forms the relations
on $m,n$ with free cancellation and signed cubes replaced by inverse
squares. Substitute $m=a,n=a^2 b$ and collect powers of $b$ on the
right. Each positive $b$ on the left subtracts one from a row index.
The collected words have zero shift mod five. In the output alphabet
$a,b,c,d,e$ denote row letters, capitals their inverses. Only entire
relators are cyclically reduced. Add all five translates of the five
relations and 263 distinct step norms including letter fifth powers.
The latter come from roots of one to three signed row letters and
all step sizes $d$ by taking the product of the five translates by
$0,d,\ldots,4d$. These are valid by expanding $(w b^{-d})^5$.
Cyclic conjugacy and inversion are used to remove duplicates.

| $j$ | Names in the scan | Surviving cosets | Bound on $[Q:H]$ |
|---|---:|---:|---:|
| $2$ | 7,741,474 | 125 | 625 |
| $-2$ | 16,898,772 | 25 | 125 |

The [closed scans](../code/shear/PairedCover.cpp) give upper bounds
because the loops may generate a smaller subgroup and the row may
satisfy further relations. A pointwise fixed subgroup of finite
index forces the automorphism to be trivial. Each element and its
image induce identical conjugations on the normal core of that
subgroup, so their ratio has finite conjugacy class. But $tm=m$
would make $Q$ cyclic. This excludes both directions.

Thus **only $j=1$ remains for order five**. The trivial and order-three
stabilizers are also unresolved. The capped scans in S84 concerned
a different row. For $j=-2,-1,0,2$ one can also replace $\sigma$ in
S85 by $\alpha^j\sigma\alpha^{-j}$ without changing the formula
for $T$. The four overlap matrices are conjugated by $\alpha^j$,
so the required exclusions are precisely $\alpha$ and $D_j$.

## S87. Recovering both operands from translates

Continue to assume $V<K$. For any $Y\subseteq X$ let $x,z:Y\to S$
be the two operands of $T$ reduced modulo $J$. Then

* if $T(Yc)$ has finite image modulo $J$ **for each** $c\in X$,
  both $x(Y)$ and $z(Y)$ are finite;
* in fact a finite list of such translates suffices, depending on
  $J$ but independent of $Y$. No common bound is required.

Here is the proof. Let $L\le S^Y$ be the subgroup of finite-image
functions under pointwise operations. Act by left multiplication on
the cosets $wL$. We do not assume normality. The unique point fixed
by all constant functions is $L$. Indeed $w^{-1}sw\in L$ for a finite
generating list of constants $s$ determines a finite set of possible
values of $w$ by $Z(S)=1$.

Write $p=xL,q=zL$ and use the nonidentity automorphisms
$\theta(a)=b_+a b_+^{-1}$ and $\psi(a)=b_-a b_-^{-1}$ of $S$.
By S85 the translate $yc$ can realize the operand functions
$$
          x_a=a^{-1}x\theta(a),\qquad z_b=b^{-1}z\psi(b)
$$
for arbitrary constants $(a,b)\in S^2$. The finite-image condition
means $x_a z_b L=z_b x_a L$, or
$$
   a^{-1}x\theta(a)b^{-1}q=b^{-1}z\psi(b)a^{-1}p .
$$
Set $D=\psi\theta$, $h_a=D(a)a^{-1}$, $\ell_a=\psi^{-1}(a)a^{-1}$
and $r_a=\theta(a)a^{-1}$. Compare $(a,t\theta(a))$ and $(1,t)$
in this equation to get
$$
     t^{-1}z\psi(t)h_a p = r_a t^{-1}z\psi(t)p.
$$
Putting $d=\psi(t)$ and using $\psi^{-1}(h_a)^{-1}r_a=\ell_a$ gives
$$
    H(dh_a)=\ell_a H(d),\qquad H(d)=\psi^{-1}(d)^{-1} z d p .
$$

Pairs $(u,v)$ such that $H(d u^{-1})=vH(d)$ for all $d$ form a
subgroup of $S^2$ by composition. It contains $W=\langle k_a:a\in S\rangle$
where $k_a=(h_a^{-1},\ell_a)$. The identities
$$
 \begin{aligned}
 k_{ab}&=k_a(D(a),a) k_b(D(a),a)^{-1},\\
 k_{D(a)}(D(h_a),h_a)&=(1,r_a)
 \end{aligned}
$$
show first that every $(D(a),a)$ normalizes $W$, then that every
$(1,r_a)$ normalizes it. Both $\{r_a\}$ and $\{\ell_a\}$ generate
$S$ by simplicity. For example $r_{ab}=r_a a r_b a^{-1}$ gives
normality, and $\theta\ne1$ gives nontriviality. Thus $W$ projects
onto the second factor and is normalized by that factor. Commuting
with it gives $\{1\}\times S\le W$ by perfectness.

Consequently $H(d)=L$ for every $d$, so $z d x\in L$. Taking $d=1$
also gives $x^{-1}d x=(z x)^{-1}(z d x)\in L$. The fixed point
argument gives $x\in L$ and then $z\in L$. Only $d=1$ and a generating
list are needed in this last step. For each such $d$, to fix $H(d)$
by each generator $s$, express $(1,s)$ as a finite word in the
$k_a^{\pm1}$. Following these words uses the displayed equation for
$H$ at only finitely many intermediate arguments (reverse the step
for an inverse). Each step uses two pairs of constants, so finitely
many lifts $c$ suffice. These choices do not involve $Y$.

## S88. One projected conjugacy family

There is a quaternion group $\mathcal Q$ of eight automorphisms
of $F$ containing the literal quarter-turn $\sigma$. We construct
it below along with a map $P:K\to\operatorname{Fix}_K\mathcal Q$.
For $D=[A,[m,n]]$ set
$$
     \delta=[D,D^A],\qquad Y_0=\{P(\delta^w):w\in K\}\subseteq X.
$$
Each of the following is equivalent to $\alpha(V)\le V$.

1. $Y_0$ itself has finite image in $K/V$.
2. For each fixed $c\in X$, the range $T(Y_0c)$ is finite.

The first test dispenses with the two operands. The second keeps
the requested output and confines the variable to a right translate
of one family. Neither test is settled here.

### Lifting the matrices to automorphisms

Write $p=[m,n]$, $R_c(w)=w^c$, $S_0=R_m\sigma$. Both $S_0$ and
$\alpha$ fix $p$. On the generators one has
$S_0^4=R_{p^{-1}}$ and $(S_0\alpha)^3=S_0^2$ by the local checks
below. Thus
$$
          s=R_{p^{-1}} S_0,\qquad t=R_{p^2}\alpha
$$
satisfy $s^4=t^5=1$ and $(st)^3=s^2$. Indeed these conjugations
commute with both automorphisms and $3(-1+2)=-2$ modulo five.
By the presentation in S84 and their action on the abelianization
they generate a copy of $\mathrm{SL}_2(\mathbf F_5)$.

To arrange $s=\sigma$ after conjugation put $u_0=mp^{-1}$, so
$s=R_{u_0}\sigma$. Define $L(w)=\sigma(w)u_0$ and
$z=\sigma(u_0)u_0$. Then $\sigma^2(z)z=p^{-5}=1$ by the cycle
identity below. Thus $b=z^3$ satisfies $L^2(b)=\sigma^2(b)z=b$.
Putting $d=L(b)b^{-1}$ gives $\sigma(d)=d^{-1}$, so
$c=d^3 b$ satisfies $L(c)=d^{-3}L(b)=c$. In particular
$s=R_c\sigma R_c^{-1}$. Conjugate the constructed copy by $R_c^{-1}$
and write $\beta=R_c^{-1}t R_c$. Now
$$
 h=\beta^2(\sigma\beta^{-2}\sigma^{-1})\beta^2\sigma
$$
lifts $\operatorname{diag}(2,-2)$ by multiplying the elementary
matrices. Hence $h^2=\sigma^2$, $h\sigma h^{-1}=\sigma^{-1}$ and
$\mathcal Q=\langle \sigma,h\rangle$ is quaternion of order eight.

### Projection and independent conjugation

Take $P=P_h P_\sigma P_{\sigma^2}$ with the operations of S85.
Each step acts on the preceding fixed subgroup by an involution,
since $h$ normalizes $\langle\sigma\rangle$ and $h^2=\sigma^2$.
Thus $P$ lands in the common fixed subgroup and is the identity
there. It need not be a homomorphism.

Suppose $V<K$. Take either $\pi:K\to S$ to be reduction modulo
$J$ or $\pi=\pi_+$ from S85. The eight coordinates
$(\pi(g(w)))_{g\in\mathcal Q}$ can be prescribed independently
as $w$ varies over $K$. Their kernels are distinct since the
stabilizer of either starting kernel in S84 has odd order and
inner automorphisms act trivially on these kernels. In particular
the constant tuples show that $\pi(\operatorname{Fix}_K\mathcal Q)=S$.

For $w$ varying in $K$, the same eight coordinates of $\delta^w$
run independently over the conjugacy classes of $\pi(g(\delta))$.
Each class is nontrivial since $\delta$ normally generates $K$ in
$K$ by [S82](SHEARV.md#s82-a-fixed-commutator-and-a-four-use-obstruction).
They are infinite since $S$ is infinite simple. Expanding $\pi P$
uses the eight inputs once each in a binary tree of $B$ operations,
by the successive cosets of $\langle\sigma^2\rangle$ and
$\langle\sigma\rangle$ in the construction. Each operation is
injective in either input with the other fixed, by symmetry and
$$
                  (B(x,z)z^{-1})^2 z=x.
$$
Varying a single input proves $\pi(Y_0)$ infinite. It is also
conjugacy-invariant by simultaneous conjugation of the eight inputs.

For reduction modulo $J$ this contradicts condition 1. For $\pi_+$
the conjugacy argument of S85 makes $f_+(\pi_+(Y_0))$ infinite,
contradicting condition 2 by S87. The converses follow from $V=K$.
We have used independence on **one** quaternion orbit at a time.
We do not assume that the orbits through $\alpha^{-1}J$ and
$\alpha J$ under the quaternion group are disjoint.

## Replay and scope

Run from the repository root with assertions enabled in C++.

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
temp=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror code/shear/PairedCover.cpp -o "$temp/check"
python3 code/shear/quarterRows.py | "$temp/check" --quarter
lake env lean -j1 -DwarningAsError=true code/shear/Quarter.lean
~~~

[Quarter.lean](../code/shear/Quarter.lean) checks ten local identities
or implications for the projection, translations, subgroup argument
and matrix lifts. Its axiom reports use at most propext and Quot.sound.
The coset counts are exact computations. The reductions are paper
arguments using S81–S84 and their marked finite-group inputs. There
is no Lean proof here of the full reductions or of finite range.
Even a proof of finite range would settle the single forward quotient,
leaving the further passage to ordinary finiteness of $F$ to justify.
