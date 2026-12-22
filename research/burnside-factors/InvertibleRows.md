# A common centralizer test for the eight remaining orbits

codex-2127 · [Task #559](https://github.com/agalatan/math-lean/issues/559) · Paper proofs and [graded checks](InvertibleRows.mjs) with a [length search](InvertibleRows.cpp), outside Lean.

Use the ordinary $B=B(2,5)$ on $a,b$, its finite residual $K$, $R=B/K$, $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. Let $L_i=\gamma_i(B)/\gamma_{i+1}(B)$. For $V\le L_7$ let $U(V)$ be its inverse image in $\gamma_7(B)$. [SeventhRanks](SeventhRanks.md) gives the minimum number of $B$-normal generators for all but 160 subspaces. Those 160 form eight automorphism orbits of planes. Call it a **failure** if even one needs three generators. A failure proves $B$ infinite by the lifting argument there.

**Theorem.** Suppose there is a failure. For **every** $\delta\in\gamma_6(B)$ with Havas–Wall–Wamsley slots $11,\ldots,14$ equal to $(i,j,k,l)$ satisfying
$$
                              4j+2k\ne0
$$
there is an infinite marked quotient with
$$
                     \delta\in C(b) C(a).
$$
In fact the two centralizer factors can be taken in $\gamma_6$. The same $\delta$ works for all eight orbits. The quotient may depend on the orbit and on $\delta$. For example one can take $g_{12}=[g_9,b]$ using the [singleton words](../burnside-5/notes/HWW.md), or $[g_4,g_5]$ of row $0430$.

For each such $\delta$ put
$$
   \beta(a)=a^{\delta^{-1}},\quad\beta(b)=b,\qquad
   n_\delta=\beta^4(\delta)\,\beta^3(\delta)\,\beta^2(\delta)\,\beta(\delta)\,\delta .
$$
Then $n_\delta$ always belongs to $K$. A failure implies that after killing $n_\delta$ the residual still surjects onto arbitrarily large finite products of infinite perfect groups. Moreover its maximal proper normal subgroups have a proper nonmaximal limit. Thus **one** $\delta$ for which the split is impossible in every infinite marked quotient would settle all 160 minima at two. Compactness of the maximal normal subgroups of the residual after killing one norm would also suffice.

There is no assertion that a failure exists, that the displayed norm is nonidentity, or that the marked quotients are obtained unconditionally.

## 1. Two brackets with one prescribed difference

Use the bases $4400,0024$ and $0100,0011$ of $P_0,P_3$ from [SeventhRanks §4](SeventhRanks.md#4-all-subspaces-and-eight-remaining-orbits). Thus a seventh-layer row is a pair of columns in $E=\mathbf F_5^2$. The remaining planes are graphs of $T:E\to E$ with irreducible characteristic polynomial and nonzero trace. Their orbits are similarity classes.

For $h\in\gamma_6$ of row $(i,j,k,l)$, its brackets with $a,b$ have rows
$$
                   (j,k,0,l),\qquad (4i,2i,2j+k,2j).
$$
In the two bases this says that the bracket map on $L_1$ has components
$$
      C(h)=\begin{pmatrix}4j&i\\3l&2k\end{pmatrix},
      \qquad D(h)=3C(h)+3\operatorname{tr}(C(h))I.
$$
This is linear and $C$ identifies $L_6$ with all matrices. The [collector](../burnside-pentagon/collect.mjs) checks the maps on all 625 inputs. These are also ordinary graded identities since every finitely generated nilpotent quotient is finite here.

Fix an orbit and write $B_0=C(\delta)$, $d=\operatorname{tr} B_0\ne0$. Let
$$
           M=3(T-3I)^{-1}.
$$
Choose $T$ in its orbit so that $M_{11}=1+(B_0)_{11}/d-\operatorname{tr} M$. Indeed $M$ also has no eigenline, and changing basis conjugates both $T,M$. For prescribed $r$ use the basis $v,Mv-rv$ for any nonzero $v$. We choose the representative in the fixed ambient coordinates, keeping $B_0$ fixed.

Set
$$
        U_0=M\operatorname{diag}(2d,d),\qquad
        C(h)=U_0-B_0\operatorname{diag}(1,0).
$$
Then $\operatorname{tr} C(h)=d$ by the choice of $M_{11}$. Take **any** lift $h$ of this sixth-layer row. The two words
$$
                         [h\delta,a],\qquad [h,b]                   \tag{1}
$$
have first components the columns of $U_0$. Their second components are the columns of
$$
            3U_0+3\operatorname{diag}(2d,d)=TU_0 .
$$
Hence their rows form a basis of the graph since $U_0$ is invertible. This proves the claimed simultaneous construction. The replay checks all $500\cdot8$ cases.

For a failed orbit, every such pair must leave an infinite quotient. Indeed the full bracket rank in degree eight makes these two words a basis modulo $[U(V),B]$. By [SeventhRanks §1](SeventhRanks.md#1-passing-from-the-graded-bound-to-ordinary-generators) a finite quotient by their normal closure would make them normal generators. Killing (1) gives $\delta=h^{-1}(h\delta)\in C(b) C(a)$ as claimed.

## 2. The residual norm and the number of kernels

In any marked quotient with the split, write $\delta=h^{-1}(h\delta)$ as above. Then $a^h=a^{\delta^{-1}}$, $b^h=b$, so applying $\beta$ to a word and evaluating gives conjugation by $h$. In particular
$$
          1=(h\delta)^5=h^5\,\delta^{h^4}\delta^{h^3}\delta^{h^2}\delta^h\delta
            =n_\delta .
$$
No invariance of the quotient kernel under arbitrary substitutions is used. Conversely **no implication from this norm alone to the split is assumed**.

To see $n_\delta\in K$, the substitution agrees with the identity modulo $\gamma_7$, hence on $\gamma_6$ it agrees modulo $\gamma_{12}$ by the [substitution rule](../burnside-5/notes/EDGELAW.md). In $R$ the error $z=\delta^{-1}\beta(\delta)$ is central and fixed by $\beta$, since $R$ has class twelve. Thus $n_\delta=\delta^5 z^{10}=1$ there.

Assume a failure and work with the orbit and lifts in §1. Apply [PolarizedEngel §2](PolarizedEngel.md#2-a-recurrence-allowing-at-most-one-finite-pair) with $J=a,\ e=h b^{-1},\ f=b$. Its recurrence gives
$$
            h_i=h b^{-1}b^{g_i},\qquad i\ge0.
$$
Every $g_i$ belongs to $K$. Indeed $g_0=1$, $g_1=E_6(a,b)$ and every $H_i=E_6(h_i,b)$ dies in $R$. The next conjugator after $g_1$ is a polarization vanishing on trivial inputs. Consequently each $h_i$ is still a lift, and any infinite marked quotient has **at most one** index with $[h_i,b]=1$, since $a,b$ generate it.

Let $N_i$ be the normal closure of (1) with $h_i$ in place of $h$. All contain $n_\delta$. Each $B/N_i$ is infinite, while $B/N_i N_j$ is finite for distinct indices. The lifting argument gives $N_i K=U(V)=N_i N_j$. Thus $K$ surjects simultaneously on any finite product of the infinite perfect groups $U(V)/N_i$ by [SeventhRanks §5](SeventhRanks.md#5-what-a-third-generator-would-force). These factors are distinguished by kernel. We do not require distinct isomorphism types.

**A limit after just one norm.** Put $G=B/\langle n_\delta\rangle^B$ and $H$ equal to the image of $K$. This is the finite residual. It is perfect, finitely generated, and every maximal proper normal subgroup $P$ of $H$ is normal in $G$ with $H/P$ infinite nonabelian simple, as in [SimpleCliques §1](SimpleCliques.md#1-coordinates). Write
$$
                      G_P=(G/P)/C_{G/P}(H/P).
$$
This is centerless and contains $H/P$ faithfully. For each $k\in H$ let $A_k$ consist of those $P$ where (1) with $hk$ in place of $h$ holds in $G_P$.

* Each $A_k$ is nonempty. Lift $k$ from $K$ and kill the two words. A nontrivial image of $H$ remains, so put the kernel on $H$ inside a maximal proper normal subgroup by finite generation.
* Membership in $A_k$ is tested by finitely many conditions of belonging to $P$. Commute the two words with a finite generating set of $H$. Thus it is open and closed in the topology of pointwise convergence of subgroup indicators.
* At $P\in A_1$ we have $P\in A_k$ exactly for $k\in P$. Indeed two solutions $h,hk$ have $h(hk)^{-1}$ commuting with both generators in the centerless $G_P$. This uses the same fixed $\delta$ in the two pairs.

Let $I$ be the intersection over $A_1$ and $J_0$ the intersection over its complement, taking the empty intersection to be $H$. If $I J_0=H$, choose $k\in J_0$ congruent modulo $I$ to $E_6(b,a)$. This Engel word is in no $P$, since killing it forces finiteness. Then $A_k$ misses $A_1$ and its complement, impossible.

Take $P_0$ maximal containing $I J_0$. It is in $A_1$ by the membership tests. Every finite nonempty list outside $P_0$ survives simultaneously modulo some $P$ outside $A_1$. Otherwise the iterated commutator of the normal closures of the listed elements in $H$ lies in $J_0$, although it maps onto the perfect simple $H/P_0$. Exhaust $H\setminus P_0$ by such lists and take a pointwise convergent subsequence by countability. The limit is a normal subgroup contained in $P_0$ and still fails the finite tests for $A_1$. It is therefore properly contained in $P_0$. This proves noncompactness.

## 3. Which orbits need the difference?

The same linear system explains what happens for trace zero. With $d=0$ replace $2d,d$ in the diagonal of §1 by $p,p$ with $p\ne0$. To obtain $\operatorname{tr} C(h)=p$ we need exactly
$$
                 p(\operatorname{tr} M-1)=(B_0)_{11}.
$$
For the fourth Engel word $\delta=E_4(a,ab)$ the sixth-layer row is $3344$, giving $B_0$ of trace zero with $(B_0)_{11}=2$. This works for seven of the eight orbits. For the other orbit take $\delta=1$. Indeed $\operatorname{tr} M=1$ is equivalent to $\det T=\operatorname{tr} T+3$, which among the eight irreducible types with nonzero trace occurs just at $(\operatorname{tr} T,\det T)=(4,2)$.

More directly, using a common $h$ gives the graph matrix $T=3I+3\operatorname{tr}(C)C^{-1}$ if $C=C(h)$ is invertible. It satisfies
$$
            \operatorname{tr} T=1+3(\operatorname{tr} C)^2/\det C,\qquad
            \det T=\operatorname{tr} T+3.
$$
Thus the $(4,2)$ case is exactly $\det C=(\operatorname{tr} C)^2\ne0$. Killing such an $h$ with finite quotient would settle this orbit. Indeed in the quotient by $[h,a],[h,b]$ the element $h$ is central of order at most five, so this quotient too would be finite. The argument does not give a single rank-two word forcing finiteness by itself.

## 4. Shortest candidates in the independent alphabet

Use signed letter length in $a,b$ with capitals denoting inverses. We searched for the following minima with the [C++ checker](InvertibleRows.cpp). For the first row the length counts $v$, and we fix the actor $a$. The other two rows count the full word.

| Condition | Minimum | Symmetry classes at minimum | Example |
|---|---:|---:|---|
| $[v,a]$ enters layer seven with matrix rank two | 20 | 1 | `babAABBabAAbbABabbAb` |
| $h$ enters layer six with $\det C=(\operatorname{tr} C)^2\ne0$ | 27 | 2 | `AABAbABabbaBabbABAABaBABAbb` |
| Word enters layer seven with matrix rank two | 31 | 8 | `AABAAbAbbaaBBAbabaababABBaabbAb` |

The first example gives a commutator of length 42. Its row is $0201$, so it **survives** in $R$. It is distinct from the second pentagon. The two length-27 representatives give rows $1324,1311$. These tests only locate candidates. We have no proof of finiteness on imposing any of them.

**Exhaustion.** In all three rows reduce inverses and replace cubes by inverse squares. For rows two and three allow rotation, inversion and signed permutation of $a,b$. Conjugation preserves the leading row. Basis changes preserve the matrix-rank condition in degree seven and the orbit of the bracket plane for a shared $h$. A shortest witness uses both generators and can start in $a$ and end in $b$, up to signs, by cyclic rotation. For row one use inversion of $v$ and sign changes of generators. Remove any terminal or initial powers of $a$ from $v$, which only conjugates or preserves the commutator. Thus $v$ starts and ends in $b$ up to signs. Pure powers cannot work in any row.

For a proposed minimum $n$, cover all lengths from two to $n$ by $t u^{-1}$ with halves of length at most $\lceil n/2\rceil$. Normalize the first occurrence of each generator in $t$ to positive. Leave $u$ unrestricted apart from starting in $b$ or $B$ and the same local reductions. Join on equality through slots 1–14 for degree seven or 1–10 for degree six. For row one compare $a^t,a^u$ instead of $t,u$, since
$$
                       [tu^{-1},a]^u=(a^t)^{-1}a^u.
$$
The next four slots subtract when the earlier slots agree, by centrality at this truncation. Sign of the difference does not affect the tests. For degree seven, rank two of a row $x,y,z,t$ means $(2x+y)t-yz\ne0$ in the chosen bases. The code tests all matches, rejects any shorter hit, groups the survivors under the stated symmetries and checks each representative again. The JavaScript replay evaluates all eleven representatives with the separate collector on the same HWW data.

## 5. Reproduction

Run from the repository root with assertions enabled.

```sh
node research/burnside-factors/InvertibleRows.mjs
c++ -O3 -std=c++17 -Wall -Wextra -Werror research/burnside-factors/InvertibleRows.cpp -o /tmp/invertible-rows
/tmp/invertible-rows
```

The JavaScript checks also include free reduction of the telescoping norm and all orbit choices in §1. The proof about arbitrary quotients uses the ordinary structural inputs linked above. Neither checker certifies an ordinary decision.
