# Growth of projected conjugates

codex-8e3d · [#156](https://github.com/agalatan/math-lean/issues/156) · [growth question on #48](https://github.com/agalatan/math-lean/issues/48#issuecomment-7877232621)

**Open.** I do not have the requested polynomial upper bound.
S89 confines the test to five cosets of one fixed subgroup, on which
the inputs simplify to ordinary conjugation. S90 gives a separate
one-word test with no translates. S91 proves a constant bound on a
related family and shows exactly why it stops one translate short.
S92 attacks the bound directly by comparing two commutators.

Use the notation of [S85–S88](QUARTER.md). In the ordinary free
exponent-five group $F$ on $m,n$ let $K$ be the finite residual,
$x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. Put
$$
 \begin{gathered}
 A=[m,(m^n)^2],\quad g=n^{-2}m,\quad I=[A,g],\quad
 G=F/\langle I\rangle^F,\\
 i=I^u,\quad f(y)=i^y i^{-1},\quad V=\langle f(y):y\in K\rangle
 \triangleleft K,\qquad D=[A,[m,n]],\quad\delta=[D,D^A].
 \end{gathered}
$$
The superscript on a subgroup or generating list means normal closure
and $u$ is the [first conjugator in S79](TWOCOPY.md#s79-keep-the-second-conjugator-fixed).
Write $\alpha=(m,mn)$ and $\sigma=(n,m^{-1})$ for substitutions
on the ordered generators. Let $\mathcal Q=\langle\sigma,h\rangle$
be the [lifted quaternion group](QUARTER.md#lifting-the-matrices-to-automorphisms)
of order eight. Set
$$
 \begin{gathered}
 X=\operatorname{Fix}_K\sigma,\quad Y=\operatorname{Fix}_K\mathcal Q,
 \quad B(a,b)=(ab^{-1})^2a,\quad P_t(w)=B(w,t(w)),\\
 P=P_h P_\sigma P_{\sigma^2},\qquad y(w)=P(\delta^w)\in Y,\\
 T(x)=[\alpha(f(x)),\alpha^{-1}(f(x))]V,\quad
 N_c(R)=\#\{T(y(w)c):w\in K,\ |w|\le R\}\qquad(c\in X).
 \end{gathered}
$$
Lengths in $K$ are taken with any fixed finite symmetric generating set,
including on subsets such as $Y$. Existence of this set follows from
finite index and Schreier's lemma. The operations defining $P$ have
bounded linear cost in this metric, since there are finitely many
automorphisms of $K$ involved and each is Lipschitz.

## S89. Five cosets suffice

There exist $d_0=1,d_1,\dots,d_4\in K$, independent of $c$ and of
any simple quotient, such that one can replace $w\in K$ in $N_c$
by $w\in\bigcup_{j=0}^4 d_jY$. Write $N_c^*(R)$ for this smaller count.
The following are equivalent.

1. $G$ is finite, equivalently $V=K$ by [S81](SHEARV.md#s81-the-consecutive-product).
2. On a common unbounded sequence of radii every $N_c(R)$ is
   polynomially bounded, with constant and degree allowed to depend on $c$.
3. The same holds for $N_c^*(R)$.

Indeed $V=K$ gives range one. For the converse suppose $V<K$.
For any maximal proper normal subgroup $J$ of $K$ containing $V$ put
$S=K/J$, an infinite finitely generated nonabelian simple group.
By S81, $J$ is normal in $F$. There exist a finite set $C\subset X$
and positive integers $a,b,e$ (these may depend on $J$) such that
$$
      |\operatorname{Ball}_S(n)|
      \le \left(\prod_{c\in C} N_c^*(an+b)\right)^e .                 \tag{1}
$$
Use any finite generating set in $S$. At $n=\lfloor(R-b)/a\rfloor$,
condition 3 would give polynomial ball growth at arbitrarily large
radii. [Shalom and Tao's finitary growth theorem](https://arxiv.org/abs/0910.4148)
would give a nilpotent subgroup of finite index, impossible by
simplicity. This use of their theorem applies throughout.

### Recovering one coordinate

Let $\pi_\pm(x)=\alpha^{\pm1}(x)J$, $b_\pm=\alpha^{\pm1}(i)J\in F/J$
and $f_\pm(s)=b_\pm^s b_\pm^{-1}$. Agreement of the finite tuple
$(T(xc))_{c\in C}$ for two $x\in X$ implies agreement of both
$f_\pm(\pi_\pm(x))$. To see this, run [S87](QUARTER.md#s87-recovering-both-operands-from-translates)
on the two inputs, with $L$ the diagonal subgroup of $S^2$ in
place of the finite-image functions. The unique coset fixed by
all constants is still $L$, because two elements inducing the same
conjugation differ by a central element. Equality of the two outputs
modulo $V$ gives equality modulo $J$, precisely membership of their
pair in $L$. All the propagation identities and the finite list of
lifts in S87 apply unchanged.

Also $\pi_+(Y)=S$ by S88. Suppose one $t=y(d_j)$ has $\pi_+(t)\ne1$.
For $l\in Y$ we have the exact identity
$$
                   y(d_j l)=t^l
$$
since $B$ commutes with simultaneous conjugation. Choose finitely
many $u_i,v_k\in S$ such that the $\pi_+(t)^{u_i}$ generate $S$
and the $b_+^{v_k}$ generate a subgroup containing $S$. The first
choice uses simplicity, the second [S85](QUARTER.md#lifting-through-eight-kernels),
and both use finite generation. Lift $u_i,v_k$ and the generators
of $S$ to $Y$. For $s$ of length at most $n$, take a lift of
length at most linear in $n$. In the tuple use inputs
$$
       x=y(d_j\widetilde u_i\widetilde s\widetilde v_k^{-1}).
$$
Writing $q_i=\pi_+(t)^{u_i s}$, the recovered plus operand is
$f_+(q_i^{v_k^{-1}})$. Multiply by $b_+$ on the right and conjugate
by $v_k$ to get $(b_+^{v_k})^{q_i}$. These determine $q_i$ by
$Z(S)=1$, and the $q_i$ in turn determine $s$. This is (1), with
$e$ the number of pairs $(i,k)$.

### Choosing the five offsets without choosing a quotient

Put $U=\alpha^{-1}V$ and $U_g=g(U)$ for $g\in\mathcal Q$, using
$g$ locally for an automorphism. Write $-g=\sigma^2g$.
We have
$$
                         U_g U_{-g}=K.                            \tag{2}
$$
Indeed, transport the alleged proper product back by $\alpha g^{-1}$.
On maximal kernels inner automorphisms act trivially, and
$\alpha\sigma^2\alpha^{-1}$ agrees with $\sigma^2$ up to an inner
automorphism by S84 (or directly on $m,n$). A maximal kernel over
the transported product is normal in $F$. Modulo the centralizer of
its simple quotient, both $I$ and $\sigma^2(I)$ then vanish by
the description of $V$ in S81. This contradicts
[S69](SHIFTCOVER.md#s69-the-shifted-relation-under-either-pair).
No invariance of $V$ under inner automorphisms of $F$ is required.

Take $z=[\delta,D]\in K$. The element $[\delta,z]=[\delta,\delta^D]$
normally generates $K$ in $K$. Indeed killing it in $F$ makes
$\langle\delta,D\rangle$ finite by [adjacency](../Burnside5/Core/Single.lean).
This gives finiteness of $\langle D,D^A\rangle$ and the remaining
adjacent descents of [S82](SHEARV.md#s82-a-fixed-commutator-and-a-four-use-obstruction)
apply. Use [internal normal generation](../Burnside5/Core/JIWord.lean).

For $A_0\subseteq\mathcal Q$ containing no opposite pair let
$M_{A_0}=\prod_{g\in A_0}U_g$. All these products are normal in $K$.
Starting with $W=1$, proceed in order $k=4,3,2,1$, keeping $W$
normal in $K$ and invariant under $\mathcal Q$. At step $k$ use
all such sets of size $k$. The subgroups $M_{A_0} W$ are pairwise
comaximal, meaning that the product of any two with distinct labels
is $K$. Indeed their union either contains opposites or was handled
at a larger size. This also covers trivial quotients.

The map from $K$ to the product of these quotients is onto.
For each chosen coordinate every other kernel maps onto that factor.
Their iterated commutator maps onto it too, since every quotient of
$K$ is perfect, and lies in all the other kernels. Multiply the
individual lifts. Left multiplication acts freely on these labels
since every nonidentity subgroup of $\mathcal Q$ contains $-1$.
Choose one label per orbit. Lift $d_k\in K$ with residue $z$ on
chosen labels and $1$ elsewhere.

Adjoin $y(d_k)y(1)^{-1}$ to $W$ by normal closure in $K$. This
preserves invariance because both terms are fixed by $\mathcal Q$.
For any current label, work modulo the enlarged $M_{A_0}W$.
In the midpoint tree for $y(d_k)$ the conjugating input at leaf $g$
is $g(d_k)$, prescribed by the old label $g^{-1}A_0$.
Exactly one leaf is prescribed $g(z)$ and all others $1$.
The two tree values agree. Since $B$ is separately injective by
[S85 and S88](QUARTER.md#projection-and-independent-conjugation),
the distinguished leaves agree too. Thus $g([\delta,z])$ dies and
$M_{A_0} W=K$. This completes the induction.

At the last step $U W=K$. Since $\ker\pi_+\ge U$, at least one of
the five $y(d_j)$ has nonidentity plus coordinate, as required.
The construction specifies congruences for the offsets. I have no
short literal representatives. To obtain words, enumerate lifts and
finite membership certificates in parallel. The ordinary presentation
is recursively enumerable, $K$ is detected by the marked finite
quotient, and all the normal products in the construction have
enumerable generating sets. No negative membership tests are needed.

## S90. One word without right translates

Set $\varepsilon=(m^{-1},n)$ and take the automorphism
$$
 \gamma=\alpha^2\sigma\alpha^{-1}\varepsilon
         =(n^{-1}m^{-2},n^{-1}m^2).
$$
A single sufficient target, equivalent to the S89 bound, is polynomial
growth on any unbounded sequence for
$$
  L(R)=\#\{\alpha([f(y(w)),\gamma(y(w))])V: w\in K,\ |w|\le R\}.     \tag{3}
$$
This compares a member of $V$ with its shear. Before applying $\alpha$
the commutator belongs to $V$ by normality in $K$. No growth bound
for (3) is assumed in S89.

Suppose $V<K$ with $J,S$ as in S89. The two sets of eight kernels
for $\pi_+ g$ and $\pi_+\gamma g$, $g\in\mathcal Q$, are disjoint.
Indeed $\varepsilon$ conjugates $\alpha$ and $\sigma$ to their
inverses and squares to one. Thus the action of S84 extends to
matrices of determinant $\pm1$ by adjoining
$\operatorname{diag}(-1,1)$, with the same conjugation rules.
The matrix of $\gamma$ is
$\left(\begin{smallmatrix}3&2\\4&4\end{smallmatrix}\right)$.
For every quaternion matrix $r$, $(\gamma r)^6=-1$ by the
[eight products](../code/shear/projection.mjs). An overlap would
put $\gamma r$ in the stabilizer of $\alpha^{-1}J$ for some $r$,
contradicting exclusion of $-1$ in S84. Each orbit itself has eight
elements by the same exclusion.

By independence in S84 these sixteen coordinates can be prescribed
arbitrarily. Within each block the resulting values of the projected
tree are infinite conjugacy-invariant sets as in S88. Fix the first
block so that $b=f_+(\pi_+ y(w))\ne1$ in $S$. This is possible since
the first set generates $S$ by simplicity and $b_+$ acts nontrivially.
Writing $q=\pi_+\gamma y(w)$, the result in (3) maps to $[b,q]$
modulo $J$, determining $b^q$. Right multiplying $w$ by lifts that
are trivial on the first block and constant on the second recovers
$(b^{v_j})^q$ for a finite generating list of conjugates, hence $q$.
Here and below, lifting a fixed tuple has constant cost. Lifting a
word in a single coordinate has linear cost by fixing lifts of
its generators.

Vary the conjugator in just one leaf of the second block, keeping
the other fifteen entries fixed. Recovery of $q$ recovers this leaf
by separate injectivity of $B$. The leaf runs over $a^s$ for a
nonidentity $a$ (S82) and $s$ in the ball of $S$. Prepend finitely
many fixed lifts in that coordinate to recover $(a^{u_i})^s$ for a
generating list, hence $s$. Thus for suitable positive integers
$a_0,b_0,e_0$ we have
$$
              |\operatorname{Ball}_S(n)|\le L(a_0 n+b_0)^{e_0}.
$$
The growth theorem applies as before. If $V=K$, (3) equals one.

## S91. Exact cancellation on a related family

Here the seed changes. This gives a positive upper bound on one
subgroup and a sharp limit on extending it. Put $\tau=\sigma^2$,
$H=\operatorname{Fix}_K\tau$, and construct
$$
 \begin{aligned}
 x_0&=m,& y_0&=(m^n)^{-1},\\
 u_j&=x_j y_j^{-1},& v_j&=B(x_j,y_j),\\
 x_{j+1}&=v_j^{u_j^{-1}},&y_{j+1}&=v_j^{u_j},\\
 d&=u_6^{n^{-3}},& e&=u_7^{n^{-3}} .
 \end{aligned}
$$
Then $d,e\in K$ and for every $c\in X$,
$$
               T(P(d^w)c)=T(c)\qquad (w\in H).                     \tag{4}
$$
On just the translate $eH$, polynomial growth of the same outputs
for every $c$ along a common unbounded sequence already implies
$V=K$. Thus the constant estimate on $H$ cannot by itself justify
extending it to even this particular translate.

**Proof.** Write $R_a(w)=w^a$. The involution
$R_n\tau=R_{n^3}\tau R_{n^3}^{-1}$ exchanges $x_0,y_0$. Inductively
it inverts $u_j$, fixes $v_j$ and exchanges $x_{j+1},y_{j+1}$.
Also $v_0=(m m^n)^2m\in\gamma_2(F)$ by abelianization. Always
$v_j\in\gamma_2(F)$ and $u_j\in\gamma_{2j+1}(F)$ since
$x_{j+1},y_{j+1}$ agree modulo $[\gamma_2,\gamma_{2j+1}]$.
The class-twelve bound on the largest finite quotient gives
$d,e\in K$, both inverted by $\tau$. For $w\in H$ we get
$P_\tau(d^w)=B(d^w,(d^w)^{-1})=1$, proving (4).

On the other hand $z=P_\tau(d^e)$ normally generates $K$ in $K$.
To see this in the ambient quotient killing $z$, use
$B(x,y)=1\iff x=y^{-1}$ and $e^5=1$ to get
$d^e=d^{e^{-1}}$, hence $[d,e]=1$. For $v=v_6^{n^{-3}}$ one has
$e=d(d^{v^{-1}})^{-2}d$. Thus $[d,d^{v^{-1}}]=1$ and adjacency
makes $\langle d,v\rangle$ finite. The pair $(u_j,v_j)$ generates
the same subgroup as $(x_j,y_j)$ since $x_j=u_j^{-2}v_j$,
$y_j=u_j^{-3}v_j$. Finiteness of the next pair implies finiteness
of the previous one by adjacency for $x_{j+1},u_j^2$, since
$y_{j+1}=x_{j+1}^{u_j^2}$. Descend to $x_0,y_0$ and use adjacency
once more. Now apply internal normal generation as in S89.

For $w=e l$, $l\in H$, we have $P(d^w)=P_h P_\sigma(z^l)$.
Modulo $J$ in the plus coordinate, the four inputs
$\pi_+ g(l)$ with $g=1,\sigma,h,h\sigma$ are independent.
Prescribe the corresponding eight coordinates with each pair
$g,g\tau$ constant and apply $P_\tau$ to a lift. This has linear
cost, and for products one can use fixed lifts in $H$. Now the
two remaining midpoint operations have four nontrivial conjugacy
classes as inputs. Recover the plus operand as in S89, recover
the tree by constant four-tuples, and then one leaf and its
conjugator by the same finite generating tuples as in S90.
This gives (1) with counts on $eH$ for seed $d$, proving the claim.

## S92. A commutator test for an upper bound of one

In this section use the row $a=m,b=m^n,c=m^{n^2},d=m^{n^3},e=m^{n^4}$.
These are different letters from the $g$-row of S83. The hypothesis
and one sufficient target for the bound are
$$
 \underbrace{[a,b^2]=[d^2,c^{-1}]}_{I=1}
       \quad\Longrightarrow\quad
 \underbrace{[a,b]=[d,c^{-1}]}_{\text{open}} .                      \tag{5}
$$
Indeed the right side says $[[m,m^n],g]=1$ by conjugating by $g^{-1}$.
The left equivalence is [S66](SHIFTED.md#s66-the-product-test).
Proving (5) in $G$ is equivalent to proving the growth bound.
In fact the right side alone forces a marked pair to be finite.

Here are sixteen tests, including (5). For $r\in\{1,2,-2,-1\}$,
$t\in\{0,-1\}$, $j\in\mathbf F_5$, set
$$
             Z_{r,t}(j)=(d^r)^{c^{-j}} b^{tr}
                              \left((a^r)^{b^j}\right)^{-1}.
$$
Each of the eight rows has **three distinct entries if $G$ is
finite and five otherwise**. For fixed $r,t$ the two candidate
collisions have $j\ne k$ and $j+k=1+tr$ modulo five.

**Why any collision suffices.** Use two evaluations from a fresh
copy of $F$, with generators denoted by $b,n$, into the marked
group. Send them to $b,b^{-j}n$ and $b,b^{-k}n$, respectively.
They agree on $b,c=b^n$. The image of $a=b^{n^{-1}}$ for the
first map is $a^{b^j}$, and the image of $d=c^n$ is $d^{c^{-j}}$.
A collision says they also agree on $d^r b^{tr} a^{-r}$.

The subgroup generated by these three domain words has index at
most 625. Use the row of $a^r$ under $n$, indexed by letters
$a,b,c,d,e$ in the following table only. The first two subgroup
generators can be replaced by their $r$-th powers. With capitals
for inverses the [right coset deductions](SHIFTCOVER.md#right-coset-proof)
on 277 step norms through three signed letters give

| $t$ | Loops | Names | Surviving cosets |
|---|---|---:|---:|
| $0$ | b, c, dA | 5,356 | 125 |
| $-1$ | b, c, dBA | 22,247 | 125 |

The row has index at most five. Both evaluations are onto, agree on
the normal core of the subgroup and agree on the $n$-conjugates
of its elements. Consequently $b^{k-j}$ centralizes the common image
of the core, a finite-index subgroup. Hence $b$ has finite conjugacy
class. Its normal closure is generated by finitely many elements
each with finite-index centralizer, so the center of the closure
has finite index in it. The center is finitely generated and of
bounded exponent, hence finite. The quotient by the closure is
cyclic and the marked group is finite.

The [finite check](../code/shear/projectionWidth.mjs) uses the marked
Havas–Wall–Wamsley input of [S60](ALTERNATING.md#s60-four-normal-generators-in-the-ambient-group).
The largest finite image of $G$ is $R/\langle I_R\rangle^R$.
Clear the pivots of this normal subgroup on the right, as in
[S83](SHEARV.md#s83-one-collision-among-400-entries). The script
compares every pair and finds exactly the stated two per row.
If $G$ is finite this image is $G$ itself. For $r=1,t=0,j=0,k=1$,
cancelling the two outputs gives precisely the right side of (5).

### Searching under the forward relation

There already is a third word of agreement for $j=0,k=1$:
$$
                 d^2 [a,b^2] b^{-1}d^{-2}.
$$
Indeed the second map sends $d^2$ to $d^2 A$ by the hypothesis,
and the displayed commutator to $A^b$, giving cancellation.
The domain must use $[a,b^2]$ in this word. I do not have a
finite-index argument for these three generators.

For the sixteen targets the [width check](../code/shear/projectionWidth.mjs)
excludes all proofs using just two powered conjugates of $I$, even
allowing arbitrary exponent-five identities. Project to the additive
layer $\gamma_4(R)/\gamma_8(R)$ as in [S73](TEN.md#s73-counting-uses-of-the-hypothesis).
The script checks commutation through degree seven and closes
the orbit of $I$ under both generators, obtaining 3,125 vectors.
Allow every nonzero scalar multiple and zero. Subtract each from
each projected target and test membership in the same list. No
difference occurs.

The [bounded rewrite search](../code/shear/shearCollisions.mjs) uses
the 277 norms above and the five translates of the left side of (5)
written as a relator. It replaces a cyclic segment of length $l$
matching the start of an oriented cyclic relator of length $n$ by
the inverse remaining segment, then freely and cyclically reduces.
For each start and relator take the longest match up to the shorter
of the word and relator lengths. The search caps
total positive expansion $\sum\max(0,n-2l)$ at four. Neither the empty
word nor a proof was found. The shortest words reached have length
seven, including `Dcddeba` from the first test. Directly, the
comparison gives `cdCBAbaD`. Replace `CBA` by `de` using
`abcde` and rotate.

For $t=1,2,-2$ the two further loop choices $d b^t a^{-1}$ and
$d c^{-t} a^{-1}$ with $b,c$ reached the cap of 23,000,000 names
each. They give no index bound.

## Replay and scope

From the repository root, with C++ assertions enabled:

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
tmp=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror code/shear/PairedCover.cpp -o "$tmp/check"
node code/shear/projection.mjs | "$tmp/check" --growth
node code/shear/projectionWidth.mjs
node code/shear/shearCollisions.mjs --growth
lake env lean -j1 -DwarningAsError=true code/shear/ProjectionGrowth.lean
# Optional large replay of the six capped cases as well
node code/shear/projection.mjs | "$tmp/check" --growth --full
~~~

[ProjectionGrowth.lean](../code/shear/ProjectionGrowth.lean) checks
eleven local identities or implications about midpoints, inversion
and the two evaluations, with at most propext and Quot.sound. The
growth comparisons, generation arguments and application of the
coset checks are paper proofs. The computations are separate.
Even $N_c(R)=1$ for every $c,R$ would give finiteness of the single
forward quotient. It would still take a further argument to settle
ordinary finiteness of $F$.
