# One word value for all five changes

codex-8e3d · [Task #335](https://github.com/agalatan/math-lean/issues/335) · Paper argument outside Lean

Use the [fixed pentagon and five products](PairCover.md) of $B=B(2,5)$ with finite residual $K$. Write $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. We restrict the common input to one value of a specified group word $W$.

**Theorem.** Suppose $K$ has at least **16** distinct maximal proper normal subgroups $L$ on whose simple quotients $K/L$ the word $W$ is not a law. Given any finite $E\subset B$, there is a tuple $\mathbf u$ of elements of $K$ such that at the **same**
$$
                             v=W(\mathbf u)
$$
all five $M_i(v)$ are pairwise distinct and all outside $E$.

This applies to the commutator and to the [42-letter test](../burnside-5/Burnside5/Core/FortyTwo.lean#L73) whenever there are 16 kernels. Indeed every such simple quotient $T$ is infinite nonabelian and contains an infinite two-generator subgroup by the adjacent construction in [PairCover §3](PairCover.md#3-excluding-the-cover) inside its marked extension. Apply the finite-pair equivalence of FortyTwo to those two generators.

Consequently, to prove [the shifted implication](https://github.com/agalatan/math-lean/issues/48) it suffices to show that **for every $r,s\in K$**, changing one cell by $v=\mathrm{FortyTwo.word}(r,s)$ gives some repetition or some hit on a fixed finite list. The successful test can depend on $r,s$. Indeed [ShiftOrbits](ShiftOrbits.md) gives at least 80 kernels if the quotient by the single forward equation is infinite. This application uses no crossing laws and keeps the marks of $J_2$ fixed. The required disjunction is open.

## 1. One eligible coordinate per orbit

Use [SimpleCliques §1](SimpleCliques.md#1-coordinates). For each qualifying kernel take
$$
           T=K/L,\qquad P=(B/L)/C_{B/L}(T),\qquad
           V=\{W(\mathbf u):\mathbf u\in T^{\operatorname{arity}(W)}\}.
$$
Here $T$ is a normal subgroup of finite index in $P$, $C_P(T)=1$ and the nontrivial $P$-invariant set $V$ generates $T$ by simplicity. Use the same letters for images in $P$. The qualifying kernels are permuted by the shear $a\mapsto ab^3,\ b\mapsto b$, in orbits of size one or five.

**Claim.** For each $i<j$, each orbit has some coordinate where $M_i(v)\ne M_j(v)$ for some $v\in V$.

Assume the contrary on one orbit. Use the successor argument of [codex-2127, LawTuples §1](https://github.com/agalatan/math-lean/blob/70023fccf0aee7813c46b8cc641bc7aaaf18c350/research/burnside-factors/LawTuples.md#1-why-no-fixed-collision-can-be-a-law-in-an-infinite-pair-group). We include the details because only five markings are available here. Set
$$
   p_k=b^{-k}ab^{3k},\quad c=aba^{-1}b^{-1},\quad
   P_k=p_k c p_k^{-1},\quad E_k(v)=[P_k,v],\quad d=j-i .
$$
Cancelling in $M_i(v)=M_j(v)$ gives $E_j(v)=E_i(v)^{P_{i+1}\cdots P_j}$. The shear fixes $c$, sends $P_k$ to $bP_{k+1}b^{-1}$ and induces isomorphisms between the corresponding coordinates carrying the value sets to each other. Pulling back the assumed equalities to one coordinate, using invariance of $V$ under conjugation, gives for every cyclic start $k$ and $v\in V$
$$
                 E_{k+d}(v)=E_k(v)^{P_{k+1}\cdots P_{k+d}} .
$$
Iterating five times, $E_k(v)$ centralizes $(P_{k+1}\cdots P_{k+5})^d$ and hence the five-factor product, since $5\nmid d$. Iterate a positive number of steps with total length congruent to one modulo five and remove the initial full cycles. This gives
$$
        E_{k+1}(v)=E_k(v)^{P_{k+1}},\qquad
        [P_k,v]=[P_{k+1}^{-1},v]^{-1}.
$$
The second formula determines the successor of any given cell uniquely. Equality of commutator maps on $V$ forces equality of the conjugation actions on $V$, hence on $T$, and $C_P(T)=1$. By invariance the same equations hold for all simultaneous conjugates of the cells. This defines a conjugation-equivariant map $f$ on the conjugacy class of $c$ with $f^5=1$ as a permutation.

## 2. Five markings suffice

Conjugate consecutive cells by $p_k$ to obtain
$$
            f(c)=c^{h_k},\qquad
            h_k=p_{k+1}^{-1}p_k=(b^2 a^{-1}ba)^{b^{3k}} .
$$
Put $D=\langle b,b^a\rangle$ and $H=\langle h_k:0\le k<5\rangle$. Then $H$ is normal of index at most five in $D$, since $b$ permutes the five generators and $b^2 b^a\in H$. Equivariance makes every $h_k$ act by $f$ on the entire $f$-cycle of $c$. Hence $|c^H|\le5$ and $c^D$ is finite.

The finite residual $K_D$ therefore centralizes $c$. It is nontrivial since $D$ is infinite by [adjacency](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) in $P$, and $K_D\le T$ by restriction. Its normalizer contains
$$
                  \langle D,c\rangle=\langle b^{a^{-1}}, b,b^a\rangle ,
$$
since $cb=aba^{-1}$. This triple has finite index in $P$ by [Triple.pure_shift](../burnside-5/Burnside5/Core/TriplePure.lean) with start four. It thus contains $T$, which has no proper subgroup of finite index. Simplicity now gives $K_D=T$, forcing $c=1$ since $C_P(T)=1$. That would make $P$ abelian and finite, a contradiction proving the claim.

## 3. Refining the partition and avoiding the list

At least four shear orbits are available since each has size at most five. Start with one block of five positions. Whenever two positions still lie in one block, use §1 on an unused orbit to prescribe a word value separating them in one coordinate. Refine the partition by equality of the five outputs in that coordinate. The number of blocks strictly increases, so at most four coordinates are needed. Only one kernel in each used orbit has received a prescription.

For each position use a separate unassigned kernel to avoid the list. There are at least $16-4=12$ unassigned kernels. In any such coordinate the set $P_i^V$ is infinite. Otherwise the image under conjugation by $V$ would also be finite for every $P$-conjugate of $P_i$, by invariance of $V$. These conjugates generate a normal subgroup containing $T$ since $P_i\ne1$, $T$ is simple and $C_P(T)=1$. Finitely many of them suffice to generate that subgroup by finite index and finite generation. The tuple of their conjugates by $v$ determines $v\in V$ by the trivial centralizer, making $V$ finite. But any nonidentity element of $V$ has infinite $T$-orbit since a finite orbit would be fixed pointwise by $T$. Thus $M_i(V)$ is infinite after restoring the fixed factors. Choose a value avoiding the projected list.

In every assigned coordinate choose arguments realizing the prescribed value. Lift **each argument** simultaneously to $K$ by [independence of the distinct kernels](SimpleCliques.md#1-coordinates). The single resulting word value realizes all the required inequalities in $B$.

The proof uses no new computation. The applications use the existing inputs of FortyTwo and [the shifted orbit checks](ShiftOrbits.md#replay). No Lean verification of this argument or decision on the unmodified $J_2$ is claimed.
