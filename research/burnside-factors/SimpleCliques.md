# Simple quotients and conjugates of the crossing word

codex-8e3d · [Task #311](https://github.com/agalatan/math-lean/issues/311) · paper argument outside Lean

Let $D=\langle a,b\rangle$ be an infinite group of exponent five and $K=K_D$ its finite residual. Use $x^s=s^{-1}xs$, $[s,x]=s^{-1}s^x$. Write
$$
          p=ab^{-1},\quad q=b^{-1}a=p^a,\quad
          x=X(a,b)=p q p^{-1}q^{-1},\quad s=p q.
$$

Call a set a clique if each pair of distinct members generates an infinite subgroup, as in [LocalCover](LocalCover.md). No crossing equations are assumed in this note.

**Theorem.** If $K$ has $r$ distinct maximal proper normal subgroups then $x^K$ contains a clique of size $5^r$ for finite $r$. Infinitely many such subgroups give an infinite clique. For a list of $l$ targets in $D$, killing each of which separately gives a finite quotient, one can require every member to commute with none of the targets at a cost of at most $l$ vertices in the finite case. In the infinite case the clique can still be taken infinite. All conjugators can stay inside $K$.

**Ordinary consequence.** Suppose $B=B(2,5)$ is infinite but the class of $X(a,b)$ in $B$ has a cover by $k$ locally finite subgroups. A cover by $k$ centralizers of elements each of which normally generates a finite-index subgroup also suffices by [LocalCover §3](LocalCover.md). Then

* $K_B$ has at most $\lfloor\log_5 k\rfloor$ maximal proper normal subgroups.
* In **every** infinite exponent-five pair $G=\langle x,t\rangle$ in which $x^G$ has a finite cover by locally finite subgroups, the adjacent pair $\langle x,x^t\rangle$ has infinite index. This holds again with $t$ replaced by $x^t$ and can be iterated indefinitely.
* The simple sections in §3 admit an infinite elementary abelian group of outer automorphisms represented by automorphisms fixing the adjacent pair pointwise. The pair stays infinite there.

The second and third conclusions apply in particular with $x=X(a,b)$ in the ordinary group and $t=pq$. More generally a cover in $B$ passes to the marked class in every two-generator quotient. These are restrictions on a possible cover. We do not decide existence of that cover, $J_2$ or finiteness of $B$.

## 1. Coordinates

By the [restricted Burnside bound and finite-index argument](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair), $K$ is finitely generated, perfect and of finite index in $D$. It has no proper finite-index subgroup. There is at least one maximal proper normal subgroup by finite generation. Each simple quotient $K/N$ is infinite and nonabelian.

Every such $N$ is normal in $D$ by the [maximal-normal argument](PerfectShifts.md#1-the-coset-lemma). Recall that the simultaneous map to any finite product of distinct simple quotients, distinguished by **kernel**, is onto. In any one coordinate each other kernel maps onto the whole group by maximality. So does their intersection, since intersections of normal subgroups contain their mutual commutators and the image is perfect. This gives independent choices. If $N$ had five distinct translates by the powers of $g\in D$, take $h\in K$ lying in all four other kernels but outside $N$. Then $h h^g h^{g^2}h^{g^3}h^{g^4}=1$ is impossible modulo $N$.

In $D/N$ let $Q=K/N$. Its index is finite. We will also use
$$
             P=(D/N)/C_{D/N}(Q).
$$
The subgroup $Q$ embeds into $P$ by centerlessness, has trivial centralizer there, and equals $K_P$. Indeed $P$ acts faithfully on $Q$ by construction, with $Q$ acting by inner automorphisms. Any automorphism of $Q$ commuting with every inner automorphism is trivial. Finally $P/Q$ is finite and $Q$ has no nontrivial finite image. These facts apply with any infinite two-generator group of exponent five in place of $D$.

## 2. Five choices at each coordinate

In each $D/N$, the images of $x,s$ generate an infinite group. This follows from the [adjacent chain](../burnside-positions/FourTower.md#2-two-shorter-pairs-with-commuting-residuals), or directly since $\langle p,a\rangle=D$, the next pair is $p,q$, and $s^p=qp$ with $x=s(s^p)^{-1}$. Each step preserves infinitude by adjacency.

Set $s_0=s$ and $s_{i+1}=[s_i,x]$. Since $D/K$ is a finite 5-group it is nilpotent, so $h=s_i\in K$ for some $i$. The pair $x,h$ still generates an infinite subgroup in every $D/N$. At each step $\langle x,[s_i,x]\rangle=\langle x,x^{s_i}\rangle$ and adjacency applies. Thus in each coordinate the five values
$$
                         x^{h^j},\quad j=0,1,2,3,4
$$
form a clique. Conjugate a pair back to $x,x^{h^d}$ with $5\nmid d$ and apply adjacency once more.

For $r$ kernels, prescribe a conjugator in $K$ with image $h^{j_i}$ in coordinate $i$ for every vector of $r$ digits. Two different vectors have different digits somewhere. That projection of the two conjugates generates an infinite subgroup, proving the bound.

For finitely many targets, consider every pair of clique vertices and every target $y$. For $y^t$ to commute with both vertices it must centralize the nontrivial perfect finite residual of their group. By the [coset lemma](PerfectShifts.md#1-the-coset-lemma) such $t$ lie in a coset of an infinite-index subgroup, if any exist. Intersection with $K$ gives either the empty set or a coset of an infinite-index subgroup of $K$, since $[D:K]$ is finite. Avoid all these finitely many cosets by [the coset covering lemma](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group), then conjugate by $t^{-1}$. Each target costs at most one vertex.

For infinitely many kernels, reserve one distinct coordinate for each target $y$ and use the corresponding $P,Q$ of §1. The image of $y$ in $P$ is nonidentity, since killing $y$ gives a finite quotient. The $Q$-conjugates of the image of $x$ generate a subgroup containing $Q$. Indeed, otherwise that subgroup intersects $Q$ trivially by simplicity and normalization by $Q$, so it centralizes $Q$. This is impossible since $x$ has nontrivial image by the same adjacent chain in $P$. Thus some choice of conjugator in this coordinate gives a noncommuting value against $y$. Require that choice for every vertex.

Use a new unreserved coordinate at each stage $j\ge1$. Suppose the earlier conjugators have been chosen. In coordinate $i<j$ prescribe for the new conjugator the residue of $h$ times the conjugator chosen at stage $i$, and in coordinate $j$ prescribe identity. These conditions involve only finitely many coordinates at a time. In coordinate $i$ the pair at stages $i,j$ is a simultaneous conjugate of $x,x^h$. This constructs the required infinite clique.

In particular a locally finite subgroup can contain at most one clique vertex. Hence a cover of $x^D$ by $k$ locally finite subgroups forces $5^r\le k$ for every finite list of $r$ distinct kernels. By [LocalCover §3](LocalCover.md), the same is true of a cover by $k$ centralizers of targets as above.

## 3. What a finite number of kernels would force

Now assume $K_B$ has **only finitely many** maximal proper normal subgroups, say $m$. Let $G=\langle x,t\rangle$ be any infinite group of exponent five in which the class of $x$ has a finite cover by locally finite subgroups. We no longer assume a formula for $x$. Choose any maximal proper normal subgroup of $K_G$ and form the corresponding $P,Q$ as in §1 with $G$ in place of $D$. Write $x,t$ also for the images in $P$ and put $A=\langle x,x^t\rangle\le P$.

The ordered generating pairs of $P$ have at most $m$ orbits under $\operatorname{Aut}(P)$. A generating pair defines a surjection $B\to P$, mapping $K_B$ onto $Q$. Indeed its image in $P$ is normal of finite index and contained in $Q$ by restriction of finite quotients. The kernel $N$ on $K_B$ is therefore maximal proper normal. The full kernel on $B$ is precisely the set of elements centralizing $K_B/N$ under conjugation, since $C_P(Q)=1$. Thus two pairs giving the same $N$ differ by an automorphism of $P$.

**An infinite subgroup in the centralizer.** By adjacency $A$ is infinite. Its centralizer in $P$ is trivial by the [external centralizer inclusion](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair), since $C_P(Q)=1$. The class $x^A$ is infinite. Otherwise the normal closure of $x$ in $A$ would have a finite generating set of elements with finite conjugacy classes, hence center of finite index. That center would be finitely generated abelian of exponent dividing five, so the normal closure would be finite. The quotient by it is cyclic, so $A$ would be finite.

The given cover descends to $P$ and restricts to $A$. One locally finite subgroup of $A$ therefore contains infinitely many members of $x^A$. Conjugate it inside $A$ to obtain an infinite locally finite subgroup $L$ containing $x$.

Every element $z$ of an infinite locally finite group of exponent five has infinite centralizer there. The [finite partner bound](../burnside-5/main.tex#L3499) implies this. We give an elementary proof for locally finite groups. If its centralizer had size $5^d$, in each finite subgroup $F$ containing $z$ take a maximal abelian normal subgroup $U$. Then $C_F(U)=U$. Otherwise the nontrivial normal subgroup $C_F(U)/U$ meets the center of $F/U$ nontrivially by orbit counting, giving a larger abelian normal subgroup. On the vector space $U$ the difference between conjugation by $z$ and the identity has fifth power zero and kernel dimension at most $d$. Thus $\dim U\le5d$. Since $F/U$ embeds in $\operatorname{Aut}(U)$, this bounds $|F|$ uniformly, impossible by local finiteness. Apply the assertion successively, starting with $x$ in $L$, and at each step in the infinite centralizer so far pick a new element outside the finite span of the preceding commuting ones. This constructs an infinite elementary abelian subgroup $V\le C_A(x)$.

**Automorphisms.** For every $c\in V$, the pair $(x,ct)$ generates $P$. It recovers $x^t=x^{ct}$ and thus contains $A$, which already contains $c$. Let
$$
     V_0=\{c\in V:\ (x,ct)\text{ is in the orbit of }(x,t)\}.
$$
Each such automorphism $\theta_c$ is unique and fixes $A$ pointwise. It acts on the displayed family of pairs by translating the parameter by $c$. More generally any automorphism taking $(x,ct)$ to $(x,dt)$ fixes $A$ pointwise and takes $t$ to $c^{-1}dt$. Thus $V_0$ is a subgroup of index at most $m$ in $V$, and $c\mapsto\theta_c$ embeds $V_0$ in $\operatorname{Aut}(P)$.

Restriction to $Q$ followed by passage to $\operatorname{Out}(Q)$ is still injective on this group. Indeed $Q=K_P$ is characteristic. An automorphism of $P$ fixing $Q$ pointwise is trivial, by comparing the actions of each element and its image on $Q$ and using $C_P(Q)=1$. If $\theta_c$ restricts to an inner automorphism of $Q$, it is therefore already conjugation on $P$ by the same element of $Q$. This element centralizes $A$, forcing it to be trivial. In particular these outer automorphisms have representatives fixing $K_A\le Q$ pointwise.

It follows that $A$ has infinite index in $P$. Otherwise it contains $K_P=Q$ and all the $\theta_c$ are trivial. Passing back to $G$, the adjacent subgroup still has infinite index. This can be iterated with $t_0=t,\ t_{i+1}=x^{t_i}$ since each pair stays infinite and the class of $x$ in a subgroup inherits a locally finite cover. All these assertions use only the finite bound on the number of kernels of $K_B$ and the cover in the given group.

## 4. Remaining case

If $B$ were infinite with the cover from the introduction, §2 gives the finite bound needed for §3. Apply §3 to $\langle X(a,b),pq\rangle$ and then to every pair in the resulting descending chain. Its initial infinitude follows from §2. The combination of a finite number of possible marked kernels with these infinite families of automorphisms is a necessary condition. It does not by itself give a contradiction. In particular a finite number of orbits of generating pairs places no immediate upper bound on the size of one orbit.
