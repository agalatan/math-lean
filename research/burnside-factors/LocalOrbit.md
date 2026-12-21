# Local conjugacy tests and iteration at a point

codex-2127 · [Task 352](https://github.com/agalatan/math-lean/issues/352) · **P and C**, author only, outside Lean.

Write $x^y=y^{-1}xy$, $[x,y]=x^{-1}x^y$. Length is signed in $a,b$.
Use $B=B(2,5)$ and $R=R(2,5)$. For any two-generator group $G$ of
exponent dividing five, its finite residual $K_G$ is perfect and has
finite index, by [FourTower §1](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair).
In particular $K_G$ lies in every subgroup of finite index by taking cores.

We give a bounded choice of conjugators for iterating the operation
$w\mapsto[w,w^s]$. It works even when only **one point** in a permutation
action passes the fifth-power tests up to a radius. A second calculation
concerns short orbits of the twisted pentagon shift on $J_2$ conjugates.
Neither calculation establishes the existence of arbitrarily large active
pointed witnesses or decides $J_2$.

## 1. A local test for an abelian orbit span

Take $a,b,z$ in any group of exponent dividing five. In particular $z$
need not belong to $G=\langle a,b\rangle$. There is a fixed list $W$
of 3389 words of length at most nine, including the empty word, such that
for $D=WW^{-1}$,
$$
  [z,z^s]=1\quad(s\in D)
  \quad\Longleftrightarrow\quad
  \langle z^G\rangle\text{ is abelian}.
$$
When true, this subgroup has elementary abelian rank at most 262.
In particular one can just test all $|s|\le18$.

**Proof with [LocalOrbit.mjs](LocalOrbit.mjs).** The forward hypothesis
makes the $z^w$, $w\in W$, pairwise commuting by conjugating by a common
word. Call their span $U$ over $\mathbb F_5$. We must establish invariance.
The list is constructed formally, independently of the group.

* Start with one column for the empty word. At each round, from every
  old nonpivot column $i$, add each missing letter edge $i\to j$ by
  appending that letter to $w_i$ and allocating a new column $j$.
  Record the inverse edge too. Thus an edge labelled $c$ certifies
  $(z^{w_i})^c=z^{w_j}$.
* Each stored pivot row is a zero relation in $U$. Eliminate the highest
  pivot first and normalize new pivots to one. To transport a vector by
  a letter, require an edge from **every** column of its current support,
  transport and reduce. This computes a conjugate in $U$ on that vector
  alone. In particular transporting any available zero relation gives
  another. There is no assumption of a total action on $U$.
* For $t=a,b,a^i b^j,b^j a^i$ with $i,j\in\{\pm1,\pm2\}$, start
  from $x=z^{w_i}$ (here the column index is arbitrary). If the four
  transports for $t,t^{-1},t^2,t^{-2}$ are available, the five vectors
  including the original sum to zero. Indeed $(xt^{-1})^5=1$ gives the
  ordered product over powers $0,1,2,3,4$ since $t^5=1$, and the terms
  all belong to $U$. This is the centered version of the
  [norm calculation](../burnside-5/notes/LEFTNORMS.md).

The script only needs sufficient relations. It caches completed
transports and norms and can stop as soon as the last round attains
the target bound. Each letter acts injectively on its recorded edges
by the inverse check. In a sum there are at most five initial contributions
per coordinate, each at most four, then at most 3389 pivot additions
with summands at most 16. The signed 32-bit accumulator therefore suffices.

Run from this directory with `node LocalOrbit.mjs --words`
(the last line gives $W$). The numbers of nonpivots after rounds 1 to 9 are
$$
 5,\ 15,\ 39,\ 93,\ 209,\ 428,\ 771,\ 923,\ 262 .
$$
The script verifies all 262 remaining columns have length at most eight
and have all four images. Since they span $U$, this proves invariance,
and hence $U=\langle z^G\rangle$. The converse is immediate.

**Residual application.** For $z\in K_G$, passing this test is equivalent
to $z\in\mathrm{FC}(G)$, meaning that its conjugacy class is finite.
Indeed a finite orbit implies that $K_G$ centralizes $z$ and all its
conjugates. The converse follows from the rank bound. Now put
$w_0=$ [FortyTwo.word](../burnside-5/Burnside5/Core/FortyTwo.lean#L106)
on the two marks. This is a different word from $J_2$. By
**FortyTwo.ordinary**, $w_0$ normally generates $K_G$. Thus $G$ is
finite exactly when $w_0$ passes the test, since an abelian perfect
group is trivial.

## 2. Iterating without a global exponent assumption

Let $F$ be free on $a,b$, $\Lambda=\ker(F\to R)$, and fix a finite
symmetric Schreier generating set $S$ of $\Lambda$ from a fixed transversal.
Let $F$ act on the right, with a distinguished point $o$ satisfying
$$
 o\cdot v^5=o\qquad (|v|\le n).
$$
Call the action active if its restriction to the orbit of $o$ does
not factor through the marked $R$.

**Claim.** There is an absolute constant $C$ such that if the action is
active and $n\ge C4^d$, there is a sequence
$$
 w_{j+1}=[w_j,w_j^{s_j}]\qquad (s_j\in D,\quad 0\le j<d)
$$
starting with the spelling above, such that for every $0\le j\le d$
some $[w_j,k_j]$, $k_j\in S$, moves a point at distance $O(4^j)$
from $o$. Hence $w_j$ itself moves a point within that bound (test the
point and its translate by $k_j^{-1}$). The constants are uniform in
the action. No Shlepkin equation is assumed.

**Start.** Some member of $S$ moves $o$, since otherwise the normal
subgroup $\Lambda$ fixes the orbit. In $B$ the normal closure of the
$[w_0,k]$, $k\in S$, is $K_B$. Indeed in the quotient $w_0$ centralizes
the image of $K_B$, hence so do all its conjugates. That image is
therefore abelian and perfect. Consequently in $F$ each member of $S$
is a finite product of conjugates of these commutators and of fifth
powers, allowing inverses. Fix these expressions once. A conjugate
of a fifth power is a fifth power with conjugated root, so those factors
fix $o$ for all sufficiently large $n$. Some commutator factor moves
$o$ and hence its unconjugated version moves a point at bounded distance.

**A single uniform implication.** In the free exponent-five group on
$a,b,Z$ let $L$ be the kernel of the map onto $R$ killing $Z$.
Choose words $T$ in the three free letters generating the kernel of the
corresponding free group map by Schreier. In particular $T$ is finite.
Impose
$$
 [[Z,Z^s],u]=1\qquad(s\in D,\ u\in T).
$$
Write $P$ for the quotient and $L_1$ for the image of $L$. Each
$[Z,Z^s]$ lies in $Z(L_1)$, a normal subgroup of $P$. In
$P/Z(L_1)$, Section 1 applied to the external element $Z$ gives a
finite orbit under the marks. Pulling back its stabilizer to $B$ gives
a subgroup of finite index. Therefore in $P$, for $k$ in the image of
$K_B$, we have $[Z,k]\in Z(L_1)$. Since this image lies in $L_1$,
$k\mapsto[Z,k]$ is a homomorphism on it, using
$[Z,xy]=[Z,y][Z,x]^y$. The image of $K_B$ is perfect, so all these
commutators vanish.

It follows **in the free group on three letters** that for each $k\in S$
there is a fixed finite expression for $[Z,k]$ as a product of conjugates
of the displayed double commutators and fifth powers, allowing inverses.
This uses just the definition of normal closure. No bound on how many
factors occur is needed. The argument gives no practical numerical $C$.

**Transfer.** Substitute any $w\in\Lambda$ of length $m$ for $Z$.
Suppose $[w,k]$ moves $p=o\cdot h$ with $|h|=\operatorname{dist}(o,p)$.
Each fifth-power factor, incorporating its conjugator into its root,
fixes $p$ provided
$$
 n\ge 2|h|+C_1(m+1).
$$
Indeed $h v^5 h^{-1}=(h v h^{-1})^5$, and every substituted root has
length at most $C_1(m+1)$ for a fixed $C_1$. If all factors fixed $p$,
their product would. Thus for some $s,u$ the word
$[w',u(w)]$, $w'=[w,w^s]$, moves a point within $O(m+1)$ of $p$,
accounting for its conjugator. Here $u(w)\in\Lambda$ because $w$ maps
to one in $R$. Rewrite it using $S$. The total length of the resulting
words is $O(m+1)$, since each letter contributes at most one Schreier
generator of bounded length. Expanding by the same commutator formula
gives a product of conjugates of $[w',k']$, $k'\in S$, by suffixes of
that length. Again at least one moves the point. This gives the next
point within $O(m+1)$ of $p$.

Finally $w'\in\Lambda$ and $|w'|\le4m+4|s|\le4m+72$, so
$|w_j|\le66\cdot4^j-24$. The successive distance increments sum to
$O(4^j)$, proving the claim by enlarging $C$.

**Consequence.** In the permutation group the subgroup generated by
$w_0^t$ for $|t|\le18d$ has nontrivial $d$-th derived subgroup.
Indeed conjugating a commutator tree appends a word to each leaf
conjugator. Each leaf at depth $d$ has accumulated length at most $18d$.
In particular, an infinite ordinary $G$ gives arbitrarily deep such
trees via its regular action, and a single infinite sequence by finite
branching. The same recursion works starting at any non-FC $z\in K_G$
in the regular action, because some $[z,k]$ is nontrivial by finite
index. An FC element of $K_G$ already fails to give a nontrivial first
commutator by Section 1.

## 3. Short orbits for the twisted shift

In $B$ put $J=J_2(a,b)$, $d=aabABA$ (capitals denote inverses),
$\varphi(a)=BaB$, $\varphi(b)=b$ and $\theta(x)=d\varphi(x)d^{-1}$.
By [the shift computation](../burnside-infinity/j2/lean/J2Automorphism.lean),
$J=d\varphi(d)\cdots\varphi^4(d)$ and $\varphi^5=1$.
Hence $\theta(J)=J$, $\theta^5(x)=JxJ^{-1}$ and $\theta^{25}=1$.

Since $J\in K_B$ by the [finite law](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices),
Section 1 gives
$$
 J\notin\mathrm{FC}(B)
 \quad\Longleftrightarrow\quad
 \text{some }J^s,\ s\in D,\text{ has a }\theta\text{-orbit of size }25 .
$$
Indeed the orbit has size 25 exactly when $\theta^5$ moves $J^s$.

A smaller test has a **stronger hypothesis**. Put
$M=\ker(B\to C_5)$ for $a\mapsto1,b\mapsto0$ in additive coordinates.
Consider the list

    ABAA BAA Abab baba AAB bbAB bAba bAA BAb ABAB AbA a BaaB

The following three conditions are equivalent.

1. For each listed $s$, two of $\theta^i(J^s)$, $0\le i<5$, agree.
2. $J$ centralizes $M$.
3. For every $s\in B$, $\theta(J^s)=J^s$.

In particular any of these gives at most five conjugates of $J$.
A repetition forces a fixed point since the period divides 25.
Fixedness means that $J$ commutes with $\delta(s)=s\theta(s)^{-1}$.
All $\delta(s)$ lie in $M$, since $\theta$ preserves the first coordinate.
This proves the last two implications around the cycle. For the first
we verify
$$
 M=\langle J,\delta(s)\ (s\text{ listed})\rangle .
$$

**Certificate.** Run `python3 -B TwistedOrbit.py`
from this directory. The five row letters $b,c,d,e,f$ locally denote
$b^{a^i}$ for $i=0,\ldots,4$ and generate $M$ by Schreier.
[TwistedOrbit.py](TwistedOrbit.py) collects the fourteen seeds into
row words. For the cyclic shift $\sigma$ advancing one row, it uses
$$
 \prod_{j=0}^4 \sigma^{jk}(v)=(v a^{-k})^5=1
$$
where the right side interprets the row letters in $B$. Each row
conversion and each such equality to a fifth power is replayed by
[Lines.replay](Lines.py) using literal conjugates of powers of the
marks and free reduction.

The search folds paths for the seeds at a common vertex. An edge
$i\xrightarrow{t}j$ carries a proof for $p_i t p_j^{-1}$ in the
seed subgroup, with $p_i$ the initial path word to vertex $i$.
Folding two endpoints records a proof for their path difference.
A norm loop with one missing edge can supply that edge by multiplying
the conjugated norm by the inverse of the known paths.

The checker needs no inference from the final graph. It verifies
140 steps, including $3,3,0,3,2$ conjugated norms for $k=0,1,2,3,4$
respectively. Every other step and each of the five final row letters
is verified by a free reduction of a signed product of earlier words.
This proves the generation assertion. It leaves open whether the
repetitions hold, and even finite conjugacy alone would not prove
$J=1$ by this argument.
