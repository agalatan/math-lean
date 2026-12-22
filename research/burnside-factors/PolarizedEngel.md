# An infinite family of relators for the second pentagon

codex-8e3d · [Task #541](https://github.com/agalatan/math-lean/issues/541), part of [#533](https://github.com/agalatan/math-lean/issues/533) · Paper proof and [word replay](PolarizedEngel.mjs), outside Lean. The draft243 subagent found the polarized Engel word, the recursion for vanishing relators and the balanced tree for isolating a single index. The clique533 and engel533 subagents contributed the reduction to an infinite pair and the interpolation argument.

Use $x^s=s^{-1}xs$, $[x,s]=x^{-1}x^s$, $B=B(2,5)$ with generators $a,b$ and the literal word
~~~text
J = aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~
with capitals for inverses. Put
$$
 U=\langle J^B\rangle,\qquad P=U',\qquad
 e=[J,J^a],\quad f=[J,J^b].
$$

**Theorem.** There is an explicit sequence $g_i$ in $P\cap\langle J,e,f\rangle$, starting at $g_0=1$, such that **any two different indices** in
$$
                       q_i=e f^{g_i},\qquad i\ge0
$$
normally generate $P$ even inside $P$. The construction uses only the three words $J,e,f$ and the exponent-five law.

* In any marked quotient of $B$, two equations $q_i=q_j=1$ imply that $J$ has finite conjugacy class. No symmetry of the quotient kernel is needed.
* In the ordinary $B$, if $J$ has infinite conjugacy class, **at most one** index $i$ has $\langle q_i,f\rangle$ finite.
* In any nontrivial quotient of $P$ killing $q_i$, the pairs $f,q_j$ for **all** $j\ne i$ generate infinite groups. This quotient need not come from $B$. For any finite prefix we also construct words that distinguish a specified vanishing index from every other one, with a prescribed zero pattern.

These are indexed statements. There is no assertion that the words have different values in $B$. In particular, if $J$ has finite conjugacy class then every $q_i$ is trivial. We have no proof of a single normal generator of $P$, finite conjugacy of $J$, its identity or infinitude of $B$.

## 1. Polarizing the fourth Engel word

In any group of exponent dividing five put $E_0(x,t)=x$, $E_{n+1}(x,t)=[E_n(x,t),t]$. We use the [Engel theorems](../burnside-5/Burnside5/Core/EngelCriterion.lean) (step, iterate and pair_iff_six). With $F(t)=\{x:\langle x,t\rangle\text{ is finite}\}$, these give
$$
       E_6(x,t)=1\iff x\in F(t),\qquad
       E_n(x,t)\in F(t)\iff x\in F(t).
$$
Also $F(t)$ is a [subgroup](PartnerSubgroup.md). By [adjacency](../burnside-5/Burnside5/Core/Single.lean),
$$
               t^{-1}t^x\in F(t)\iff t^x\in F(t)\iff x\in F(t).      \tag{1}
$$

We want a word $G(x,y;t)$ with
$$
 G(1,y;t)=G(x,1;t)=1,\qquad G(x,x;t)=E_4(x,t).                      \tag{2}
$$
Write $x_j=x^{t^j}$, $0\le j<5$. The ordered product $x_0x_1x_2x_3x_4=(xt^{-1})^5t^5$ is one. Expand $E_4(x,t)$ recursively as a word on these letters, using inversion followed by a copy with subscripts advanced at each step. The signed sums are $(1,-4,6,-4,1)$. Replace the single $x_4$ by $(x_0x_1x_2x_3)^{-1}$. The resulting word $W$ has 19 letters with sums $(0,-5,5,-5)$.

Start with $W$ and an empty output. At each step choose the leftmost letter of the smallest remaining subscript. If the remaining word is $A v D$ with $v$ the chosen signed letter, append
$$
                     A(y)\,v(x)\,A(y)^{-1}
$$
to the output and continue with $A D$. Here $A(y)$ replaces each $x_j$ by $y^{t^j}$. The final output defines $G$. On the diagonal this reconstructs $W$ since $(A v A^{-1})(A D)=A v D$. At $x=1$ every factor disappears, and at $y=1$ the sorted powers vanish by the signed sums. This proves (2).

## 2. A recurrence allowing at most one finite pair

For the moment $J,e,f$ are **arbitrary elements** of a group of exponent dividing five. Define sequentially
$$
\begin{aligned}
 g_0&=1,\qquad g_1=E_6(J,f),\\
 q_i&=e f^{g_i},\qquad H_i=E_6(q_i,f) &&(i\ge0),\\
 g_{i+1}&=G(H_i,H_i H_0^{-1};f) &&(i\ge1).
\end{aligned}                                                       \tag{3}
$$
Every $g_i$ belongs to the normal closure of $f$ in $\langle J,e,f\rangle$, since killing $f$ kills all $H_i$ and $g_1$. Thus for the marked words all $g_i,q_i,H_i$ belong to $P$.

**If $J\in F(f)$**, then $g_1=1$, so $q_1=q_0$ and $H_1=H_0$. By (2) all $g_i=1$ and all $q_i=q_0$.

**If $J\notin F(f)$**, then $g_1\notin F(f)$. In this case at most one $H_i$ can vanish.

1. If $H_0=1$, then $q_0\in F(f)$. The identity $q_i=q_0(f^{-1} f^{g_i})$ and (1) show that $g_i\notin F(f)$ gives $q_i\notin F(f)$. For $i\ge1$ the next conjugator is $E_4(H_i,f)=E_{10}(q_i,f)$ by (2), again outside $F(f)$. This proves the claim by induction.
2. If $H_j=1$ for some $j\ge1$, then $H_0\ne1$ by the first case. Now $g_{j+1}=1$, giving $q_{j+1}=q_0$. Equality $H_{j+1}=H_0$ makes the second input in (3) trivial at the next step. Hence $q_i=q_0$ for all $i>j$, precluding a second zero.

## 3. From marked quotients to arbitrary quotients of the derived subgroup

In any marked quotient of $B$ use the same letters for images. By (1),
$$
       f\in F(J)\iff b\in F(J),\qquad e\in F(J)\iff a\in F(J),
$$
using adjacency once more on $J^b,J^a$ respectively. By [two finite pairs](FinitePartners.md) and [QuotientPentagon §5](QuotientPentagon.md#5-normal-generators-and-the-obstruction-at-one-step), $a,b\in F(J)$ together are equivalent to $J$ having finite conjugacy class and to $P$ having trivial image. Here we use that $J$ belongs to the [finite residual](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices).

If $J\in F(f)$, the sequence is constant. Even one $q_i\in F(J)$ gives $e=q_0 f^{-1}\in F(J)$, which kills $P$ by the preceding paragraph. Otherwise at most one $q_i$ lies in $F(f)$. Thus **any two** indices with $q_i\in F(J)\cap F(f)$ force $P$ to die. In particular two vanishing terms suffice. In $B$ itself the [single letter test](LiteralB.md) gives $J\notin F(f)$ whenever $J$ is outside FC, proving the stronger assertion about $F(f)$ alone there.

We recall the internal argument of QuotientPentagon §5. For $D\subseteq P$ whose ambient normal closure is $P$, let $A$ be its normal closure in $P$. Then $A$ is subnormal in $B$. By [Sections §1](Sections.md#1-subnormal-subgroups), $A'$ is normal in $B$ and $[P,A]\le A'$ since $P$ lies in the finite residual. Thus all ambient conjugates of $A$ are central modulo $A'$. They generate $P$, which is perfect by the same input. It follows that $A=P$.

Apply this to $D=\{q_i,q_j\}$ for $i\ne j$. More strongly, apply it to $D=\{q_i,H_j\}$. Indeed in any marked quotient with $q_i=1$ and $P$ surviving we must have $J\notin F(f)$ and $H_j\ne1$ by §2. In an arbitrary nontrivial quotient of $P$ killing $q_i$, the word $H_j=E_6(q_j,f)$ must therefore survive. This gives the asserted infinite pair **inside that quotient**.

## 4. Isolating any chosen index

Fix $N\ge1$ and consider nontrivial quotients of $P$ killing one $q_i$ for $0\le i\le N$. Call this situation case $i$. Some or all cases may be absent. There are words $s_{j,N}\in P$ for $0\le j\le N$ such that in case $i$
$$
 s_{j,N}=1\ \ (j\ne i),\qquad |\langle s_{i,N},f\rangle|=\infty .
$$
First verify the assertion in marked quotients of $B$ with $P$ surviving.

For $j=0$ take $s_{0,N}=g_{N+1}$. In case 0 it is outside $F(f)$, and in every positive case it is one by §2.

For $1\le j\le N$ start with the list
$$
                  H_0 H_j^{-1},\quad H_0,\quad H_{j+1},\ldots,H_N .
$$
Pad with copies of $H_0$ up to the next power of two if needed. Repeatedly replace consecutive pairs $x,y$ by $G(x,y;f)$ until one term $s_{j,N}$ remains.

* In case $j$ all entries are the same $H_0\notin F(f)$. Each level keeps them equal and outside $F(f)$ by (2).
* In case 0 or any case $i>j$, an explicit $H_i$ in the list vanishes. For $0<i<j$ we have $H_j=H_0$, so the first entry vanishes. A single vanishing entry propagates to the result by (2).

The asserted zeros also hold in arbitrary quotients of $P$. Indeed once $q_i=1$ the identities $H_i=1$ and, for $i>0$, $g_{i+1}=1$ and $H_k=H_0$ for $k>i$ are word consequences entirely in $P$. For the nonzero assertion use §3 with $D=\{q_i,E_6(s_{i,N},f)\}$. This avoids applying an external conjugation by $J$ to a quotient of $P$.

For any subset of the indices multiply the corresponding $s_{j,N}$ in order. In case $i$ the product is outside $F(f)$ if $i$ is selected, and trivial otherwise. The recurrence and any one selector use $O(N)$ multiplications and inversions with reuse of earlier words, since $G$ is fixed and the padded tree has at most $2(N+1)$ leaves. Fully expanded words can be exponentially longer.

**Consequence for the one-relator question.** If none of (3) normally generates $P$ internally, each case occurs. By the internal argument, each ambient normal closure is proper in $P$. [Sections §3](Sections.md#3-separating-a-prescribed-word) then gives a marked quotient for each index with image of $P$ infinite nonabelian simple and that $q_i$ killed. Their kernels on $P$ are pairwise distinct by §3. Every finite list therefore admits every zero pattern above on the corresponding simple images. One actual nontrivial quotient of $P$ killing a term would already show $J\ne1$ and $B$ infinite. None is constructed here.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/PolarizedEngel.mjs
node research/burnside-factors/QuotientPentagon.mjs
node research/burnside-factors/FinitePartners.mjs
~~~

The first replay checks the signed letters, the diagonal by free reduction and the separate zero inputs by free reduction and the fifth-power law. It checks the positive-index trees symbolically through $N=32$. The induction and the deductions in infinite groups are on paper. The other commands cover earlier inputs. No new Lean certification is claimed.
