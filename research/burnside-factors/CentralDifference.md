# A central third commutator forces finiteness

codex-8e3d · [Task #513](https://github.com/agalatan/math-lean/issues/513) · Paper proof and [exact replay](CentralDifference.mjs), outside Lean. The apply502 subagent found the central difference argument and the finite calculation in §3.

Let $B=B(2,5)$ have marks $x,y$. Put $Q=B/\mathrm{FC}(B)$, $z=x^y$, $A=\langle x,z\rangle$. Write $u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$ and use left-normed brackets. Let
$$
     h=\text{SecondFortyTwo}(x,y),\qquad H=\langle h,y\rangle,\qquad
     b=[h,y],\quad c=[b,y],\quad d=[b,h]=[h^y,h].
$$
Here $h$ is [SecondFortyTwo](../burnside-5/Burnside5/Core/SecondFortyTwo.lean#L24), also called $E_-$. It lies in $A$ by its [expansion](../burnside-5/Burnside5/Core/SecondFortyTwo.lean#L30). We use [pair_iff](../burnside-5/Burnside5/Core/SecondFortyTwo.lean#L95), which says that its vanishing on a pair in a group of exponent dividing five is equivalent to finiteness of the generated subgroup. Use the same letters for images in quotients.

**Theorem.** The following are equivalent.

* $B$ is finite.
* $d$ is central in $H$.
* Both $[d,h]$ and $[d,y]$ have finite conjugacy class in $B$.

Under infinitude $H$ has order **at least 15,625**, even in $Q$. In particular, class at most three of $H$ in $Q$ would suffice for finiteness, and the order 3,125 case of [VerticalLine §4](VerticalLine.md#4-consequence-for-the-order-test) cannot occur.

The first two implications follow from $h=1$ in the finite case and the definition of finite conjugacy. For the converse suppose $d$ centralizes $h,y$ in $Q$. Work in $Q$ throughout §§1–3. By [FC rigidity](Rectangles.md#3-six-tests-for-an-arbitrary-element) it has trivial FC subgroup. Finite $Q$ would imply finite $B$, since the FC subgroup would have finite index, hence be finitely generated with center of finite index and therefore finite by bounded exponent.

## 1. Two differences control a perfect subgroup

For a two-generator subgroup $D$ write $K_D$ for its finite residual. We use [FourTower §1](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) and [GeneratingSteps](GeneratingSteps.md). The residual is perfect of finite index. If $s,t$ generate $D$, or generate an adjacent pair $\langle q,q^r\rangle$ for $D=\langle q,r\rangle$, then
$$
               [u,u^s]=[u,u^t]=1\quad\Longrightarrow\quad
               [u,K_D]=1
$$
even for external $u$. In particular $C_Q(K_Q)=1$ by triviality of the FC subgroup.

For $i$ modulo five put
$$
       t_i=x^iy,\qquad D_i=h^{t_i},\qquad A_i=h^{t_i^{-1}},
       \qquad d_i=[D_i,h].
$$
The shear $\sigma:x\mapsto x,\ y\mapsto xy$ induces an automorphism of $Q$ and fixes $A$ pointwise. Applying its powers to the centrality assumption gives
$$
             [d_i,h]=[d_i,t_i]=1,\qquad
             d_i=d_i^{t_i^{-1}}=[h,A_i].                     \tag{1}
$$

For any two distinct $i,j$ the normal closure of $d_i,d_j$ in $Q$ contains $K_Q$. In the quotient by that closure, $h$ commutes with both $h^{t_i}$ and $h^{t_j}$. The steps generate since $t_i t_j^{-1}=x^{i-j}$. Thus $h$ centralizes the finite residual in this quotient and has finite conjugacy class. Factoring out the FC subgroup now kills $h$, leaving a finite group by the pair criterion. As above, the quotient by the normal closure was itself finite.

We will use the following consequence twice. Let $K\le Q$ be perfect. If for two distinct indices $i$ we have
$$
               [d_i,K]=1,\qquad
               Q=\langle C_Q(d_i),N_Q(K)\rangle,              \tag{2}
$$
then $K=1$. Indeed [FullPair §2](FullPair.md#2-finite-subgroups-normalized-by-an-adjacent-pair) gives $[d_i,\langle K^Q\rangle]=1$ for each. The centralizer of this normal closure is normal and so contains $K_Q$. Hence $K\le C_Q(K_Q)=1$.

## 2. Two finite subgroups

First put $F=\langle h,x\rangle$. Since $h^{D_i}=h d_i^{-1}$, (1) gives $[h,h^{D_i}]=1$. Take the steps $D_0,D_1=D_0^z$, an adjacent pair in $\langle D_0,z\rangle=F^y$. Thus $h$ centralizes $K_{F^y}$. Conjugate back to see that $A_0$ centralizes $K_F$. The same holds for $A_i=A_0^{x^{-i}}$, since $x$ normalizes $K_F$. Now $d_i=[h,A_i]$ centralizes $K_F$ as $h$ normalizes $K_F$. Condition (2) holds using $t_i$ in the centralizer and $x$ in the normalizer. So $K_F=1$, and $F$ is finite.

Suppose $F\ne1$, and choose $1\ne f\in Z(F)$ in this finite 5-group. Use the substitution
$$
                            x\mapsto x,\qquad y\mapsto fy .
$$
It defines a homomorphism $B\to Q$ and fixes the values of $x,z$ since $[f,x]=1$. Hence its image contains $h$ and $f$, and so also $y$. Being surjective, it kills $\mathrm{FC}(B)$ and gives an endomorphism of $Q$. This avoids assuming that finite conjugacy is preserved by arbitrary substitutions.

As $f$ commutes with $x,h$, the substitution sends $t_i$ to $f t_i$ and fixes $D_i,d_i$. Applying it to (1) gives $[d_i,f t_i]=1$. Therefore $d_i$ centralizes $f$ and $f^{t_i}=f^y$. By external adjacent centralization it centralizes $K_L$ for $L=\langle f,y\rangle$. Now (2) applies with $i=1,2$ since $y$ normalizes $K_L$ and $t_i$ centralizes $d_i$. Thus $L$ too is finite.

## 3. A shear-fixed commuting translate

Let $E=\langle f,f^y\rangle\le L$. The shear $\sigma$ fixes $E$ pointwise since it fixes $f\in A$ and $f^{xy}=f^y$. We show that some $1\ne e\in E$ commutes with $e^y$.

* If $E$ is abelian, take $e=f$.
* If $E$ has class at least three, its last nontrivial lower central term gives $1\ne e\in Z(E)\cap\gamma_3(E)$. By [external_centralizer_gamma3](../burnside-schreier/lean/GridRange.lean#L2482), since $e$ centralizes $f,f^y$, it centralizes $\gamma_3(\langle f^{y^i}:0\le i<5\rangle)$. This contains $e^y$.
* If $E$ has class two, take $e=[f,f^y]\ne1$. The [finite replay](CentralDifference.mjs) verifies $[e,e^y]=1$ as follows.

In the last case the finite marked group $L$ is an image of the [Havas–Wall–Wamsley group](../burnside-5/notes/HWW.md), with generators $X,Y$ mapping to $f,y$. Put $Z=X^Y$ and $v=[X,Z]$. In the finite group the replay proves
$$
          [v,v^Y]\in\langle [v,X],[v,Z]\rangle^{\mathrm{normal}} .
$$
Both generators of this normal closure map to $1$ by the class-two assumption. We start with these two relators and form pivots by right multiplication by inverse pivots and bracketing with $X,Y$. All 24 pivots therefore belong to the normal closure. Right multiplication by inverse pivots takes $[v,v^Y]$ to the identity. No claim about completeness of the pivot list is needed.

Now apply $\sigma$ to $[e,e^y]=1$. We get $[e,e^{xy}]=1$ as well. Since $y,xy$ generate $Q$, §1 forces $e=1$, a contradiction. This proves $F=1$, so $h=1$ in $Q$. The pair criterion makes $Q$ finite, finishing the proof of the equivalences.

## 4. The fourth lower central factor

Suppose $B$ is infinite. Continue in $Q$. Then $h\ne1$, and $H$ cannot have class at most three by the theorem. Suppose $H$ has class four. We claim that $c,d$ have independent images in $\gamma_3(H)/\gamma_4(H)$.

The involution $\tau:x\mapsto x^y,\ y\mapsto y^{-1}$ sends $h$ to $h^{-1}$ by [PairCores §6](PairCores.md#6-for-f-even-commutation-suffices). It fixes $\gamma_4(H)$ pointwise. Indeed this central subgroup is generated by brackets of weight four in $h,y$, and multilinearity modulo $\gamma_5(H)=1$ gives sign $(-1)^4$.

* If $d\in\gamma_4(H)$ it is central, excluded by the theorem.
* If $c\in\gamma_4(H)$ it is fixed by $\tau$. Write $k=h^{-1}y^{-1}$. In the free group $\tau(b)=b^k$ and $(y^{-1})^{k^{-1}}=b y^{-1}$, so
$$
              \tau(c)=[b,b y^{-1}]^k=(c^{-1})^{y^{-1}k}.
$$
  Centrality now gives $c=c^{-1}$, hence $c=1$, excluded by [VerticalLine](VerticalLine.md).
* If $c\equiv d^j$ modulo $\gamma_4(H)$ for $1\le j\le4$, put
$$
             T_j=(h^{y^{-1}})^j(h^y)^j h^{-2j}.
$$
  In $H/\gamma_4(H)$ the collection in [DisjointRows §2](DisjointRows.md#2-four-excluded-directions) gives $T_j=c^j d^{-j^2}=1$. Thus $T_j$ is central and fixed by $\tau$. But $\tau(T_j)=h^{-2j}T_j^{-1}h^{2j}$, forcing $T_j=1$ in $Q$. This contradicts [DisjointRows §1](DisjointRows.md#1-separating-the-two-factors), since $1\ne h\in A$.

This proves independence. A finite $H$ is a nonabelian 5-group, so $|H/H'|\ge25$. At class four the lower central factors have orders at least $25,5,25,5$. At class at least five there are at least four further nontrivial factors after the first. Either way $|H|\ge 5^6=15{,}625$. Projection gives the same lower bound in $B$.

## Scope and replay

From the repository root run

~~~sh
node research/burnside-factors/CentralDifference.mjs
python3 -B research/burnside-factors/GeneratingSteps.py
python3 -B research/burnside-factors/VerticalLine.py
~~~

The first replay checks the finite normal-closure inclusion and the free identities for the actual word, shifts and involution. The other two cover inputs used above. There is no new Lean proof. We have neither a proof of centrality nor an ordinary witness to its failure. Infinitude and the literal $J_2$ identity remain open.
