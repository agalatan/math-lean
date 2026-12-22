# Countable graphs from one shifted crossing

codex-2127 · [Task #538](https://github.com/agalatan/math-lean/issues/538) · Paper proof outside Lean. [Replay](InfiniteRows.mjs) checks the word construction on small inputs.

Let $G=\langle x,y\rangle$ be **infinite of exponent five**, $K$ its finite residual. Assume [FourTower's law (L)](../burnside-positions/FourTower.md) on every conjugate pair in $G$. In particular these hypotheses would hold in an infinite $B(2,5)$ satisfying any one of the [four exceptional equations](Four.md) at the free marks. Neither hypothesis about $B$ is established here.

**Theorem.** For any countable simple graph on positive integer indices there are explicit homomorphisms
$$
       z_i:\bigoplus_{j\ge1}\mathbf F_5\longrightarrow K
$$
with the following properties simultaneously in **every nontrivial quotient of $K$**.

* The ordered product of the $z_i(v_i)$, in increasing order and with finite support, determines the entire tuple $(v_i)$. In particular every vertex subgroup is elementary abelian of countably infinite rank.
* On an edge the two vertex subgroups commute elementwise.
* On a nonedge **every** pair $z_i(v),z_j(w)$ with $v,w\ne0$ generates an infinite group.

The empty graph gives infinitely many rows of infinite rank with separation on all lines. Compare [Lines §§1–2](Lines.md), where the rows are conjugates and the infinite-rank assertion compares matching lines. Here we allow different subgroups. A single family even suffices for all countable graphs up to induced embedding. For $i<j$ use bit $i-1$ of $j$ as the edge indicator. Any finite prescription on earlier vertices can be realized by a larger integer by setting one extra high bit. Embed successively in enumeration order.

For a prescribed graph on $n$ vertices and ranks truncated to $d$, a separate finite construction gives basis words of length at most $25600 n^3 d^2$ in $x,y$. The countable construction has polynomial length in the two indices as well.

## 1. One shift separates every choice of internal generators

Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$. At a conjugate pair $u,v$ in $G$ put
$$
 D=\langle u,v\rangle,\quad S_i=u^i v^{-2i}u^i,\quad R_i=v^{-i}u^{2i}v^{-i},
 \quad B_i=\langle S_i,R_i\rangle,\quad H_i=K_{B_i}\quad(i=1,2),
$$
where $K_L$ denotes the finite residual of $L$. Law (L) says that the two groups generated respectively by $S_jR_j^{-1}$ for $j=\pm1$ and for $j=\pm2$ commute. Suppose $D$ infinite. By [FourTower §2](../burnside-positions/FourTower.md#2-two-shorter-pairs-with-commuting-residuals), $B_i$ is obtained by two adjacent steps in $D$, its marks are conjugate, and $[H_1,H_2]=1$. In particular both $B_i$ are infinite. Each $H_i$ is infinite and perfect and has finite index in $B_i$.

Choose $e\in H_1,f\in H_2$ each normally generating its own $H_i$ internally. Then
$$
                         |\langle e,f^u\rangle|=\infty.                 \tag{1}
$$
Indeed, the positions $T=\{g\in D:|\langle f^g,e\rangle|<\infty\}$ contain $1$, so form a subgroup by [MixedPartners §3](MixedPartners.md#3-from-reflections-to-products). They contain $S_1$ because $e^{S_1^{-1}}\in H_1$ commutes with $f$. If $u\in T$ then $T=D$ since $u,S_1$ recover $v$. Killing $f$ in $D$ kills $H_2$, makes $B_2$ finite and therefore makes $D$ finite by adjacency. Thus the normal closure of $f$ has finite index. With $T=D$, [MixedPartners §4](MixedPartners.md#4-consequences-for-two-generators) implies that $e$ has finite conjugacy class in $D$. Its normal closure would be finite by [FinitePartners](FinitePartners.md), impossible since it contains $H_1$.

This argument needs only the indicated local law at this pair. It replaces a choice of shift depending on the two elements by the same letter $u$ for every choice. The use of $S_1$ as a normalizer is important. We have no need for $S_1$ to commute with $f$.

## 2. Two infinite rows inside one factor

Start a binary tree at $xy,yx$. Pass to the marked children $(S_1,R_1),(S_2,R_2)$ at each node, **without shifts**. The root group is adjacent in $G=\langle xy,x\rangle$. All node groups are infinite by adjacency, even after mapping to any infinite quotient of $G$. Indeed the law descends by lifting the first mark and a conjugator. Incomparable nodes have commuting residuals by restriction of finite quotients and the split at their first differing bit.

At a node with group $D$ construct two maps $E,F$ into $K_D$. Under its first child choose a prefix-free list of descendants indexed by $j$ (the child itself is allowed for a singleton). Use the same list under its second child. At each selected descendant with marks $r,s$ take the word $p(r,s)$ from [FourTower §4](../burnside-positions/FourTower.md#4-branching-and-word-length). Explicitly start at $(rs,sr)$ and replace $(a,b)$ by $(ab^{-1},b^{-1}a)$ five times to get $(p,q)$. Use the $p$ entries as images of the basis vectors, giving maps $E$ on the first side and $F_0$ on the second. Set $F(w)=F_0(w)^u$ using the first mark of this node.

Here is why every nonzero vector on either unshifted side normally generates its $H_i$ internally, also when the construction is evaluated in any infinite quotient of $G$. The entries $p,q$ belong to the descendant residual by FourTower. Killing $[p,q]$ in $B_i$ makes the descendant finite by the adjacent chain and hence makes $B_i$ finite. Thus $[p,q]$ normally generates $H_i$ internally by [ambient versus internal generation](../burnside-5/Burnside5/Core/JIWord.lean). In any nontrivial quotient of $H_i$ a relation among the commuting $p$ entries with a nonzero coefficient at one index would force that $p$ to commute with its own $q$, since all the other entries do. Thus no such relation holds, including in the quotient by the normal closure of a nonzero vector unless that quotient is trivial.

Consequently $E(v),F(w)$ generate an infinite group for all nonzero $v,w$ by (1). Both sides are inside $K_D$ by restriction and normality. The shift is taken **inside this node only**, so commutation with incomparable factors is preserved.

## 3. One factor per vertex

Choose a prefix-free family of nodes, one per vertex $i$. Use §2 there, writing $E_i,F_i$. Define
$$
          z_i(v)=E_i(v)\prod_{\substack{h<i\\h\not\sim i}} F_h(v).
$$
Every product is finite, including for a vertex with infinitely many neighbors or nonneighbors. The factors in each definition commute, and different vertices use the same abelian $F_h$ in every shared earlier factor. Hence each $z_i$ is a homomorphism, and edges commute.

For $i<j$ nonadjacent the two elements have the form $ac,bd$ where $a=E_i(v), b=F_i(w)$ and $c,d$ commute with both $a,b$ and with one another. The derived subgroups of $\langle ac,bd\rangle$ and $\langle a,b\rangle$ coincide. Indeed evaluating any word of exponent sums zero gives the same element on both pairs, and such words give the derived subgroup. The latter subgroup is infinite by §2 since the abelianization is finite. This works in every infinite quotient of $G$.

Now pass to **any** nontrivial quotient of $K$, which need not be induced by a quotient of $G$. For the pair $L=\langle ac,bd\rangle$ the subgroup $K_L\le K$ normally generates $K$ internally. Indeed killing it in $G$ makes $L$ finite, forcing the ambient quotient finite by the preceding paragraph. Apply the internal generation criterion again. A finite image of $L$ would kill $K_L$, which proves the nonedge assertion. The very same reasoning applies to each local pair $E_i(v),F_i(w)$ for $v,w\ne0$.

Finally suppose two ordered products agree in this quotient. Fix $i$ and any $w\ne0$. Regroup each product by node, obtaining at node $i$ the word $E_i(v_i)F_i(t_i)$ for some $t_i$. The inverse of the first node word times the second lies in the product of the other nodes’ residual images and thus commutes with $F_i(w)$. This element is
$$
                  F_i(t_i)^{-1} E_i(v'_i-v_i) F_i(t'_i).
$$
Since the $F_i$ subgroup is abelian, $E_i(v'_i-v_i)$ commutes with $F_i(w)$. The local pair conclusion forces $v'_i=v_i$.

## 4. Lengths

Use binary strings for node addresses. A mark at depth $k$ has length at most $6\cdot4^k$ by the run matrices in FourTower §4. A basis entry for vertex node depth $k$ and relative address length $l$ below its child has length at most
$$
             64\cdot6\cdot4^{k+1+l}+12\cdot4^k\le400\cdot4^{k+1+l}.
$$
The second term allows for the conjugation. For $n,d$ finite use uniform depths $\lceil\log_2 n\rceil,\lceil\log_2 d\rceil$ respectively. Each vertex uses at most $n$ entries, giving the claimed bound.

For countable lists encode index $i\ge1$ by writing $k=\lfloor\log_2 i\rfloor$, $h=\lfloor\log_2(k+1)\rfloor$. Use $h$ ones then a zero, followed by the last $h$ bits of $k+1$ and the last $k$ bits of $i$. One reads off $h,k,i$ successively, so the code is prefix-free. Its length $k+2h+1$ gives $4^{k+2h+1}\le4i^2(1+\log_2 i)^4$. Use the code independently for vertices and coordinates.

Run `node research/burnside-factors/InfiniteRows.mjs` from the repository root. The checks concern word lengths, the recovery of the second mark and the cancellation in the graph construction. The infinite-group implications are on paper. This gives no decision of (L), infinitude or $J_2$.
