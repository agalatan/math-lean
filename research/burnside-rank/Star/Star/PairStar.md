# An exact finiteness test in the common Star intersection

Paper result for the ordinary exponent-five group, using the external adjacent theorem from research/burnside-factors/FinitePartners.md, the partner subgroup theorem, the row identities in research/burnside-bridge/Burnside-Bridge.tex and the HWW table. No identity in the ordinary group is asserted without the stated hypothesis.

Write $u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$. Use Common.md with Star marks $z,p,q,r,s$ and $a=zp$, $m=pz=a^z$. In particular both $a,m$ belong to $K_c\cap K_n$ by the two pentagons. Let $J=\ker(H\to H_R)$ and $M=\ker(B\to R)$.

**Theorem.** The following are equivalent.

1. $B=B(2,5)$ is finite.
2. One pair of distinct Star marks generates a finite subgroup.
3. $\langle a,m\rangle$ is finite.
4. The single word $u=[[a,m],m]$ is trivial.
5. The pair $u,m$ generates a finite subgroup.

Thus infinitude would put a nontrivial finitely generated perfect subgroup inside $J\cap K_c\cap K_n$, namely the finite residual of $\langle a,m\rangle$. In particular the disappearance of all six first-order splits does not dispose of this intersection. The theorem does not prove that the two triples are proper or normal.

## 1. Two tests in arbitrary marked quotients

First take **any** exponent-five group $G=\langle Z,P\rangle$. Put
$$
 Z_i=Z^{P^i},\quad w=Z_1 Z_2 Z_1,\quad w_j=w^{Z_1^j}\qquad (i,j\bmod 5).
$$
We claim that if $Z$ is a finite partner of $w_j,w_k$ for even **two distinct** indices then $G$ is finite. Here finite partners are elements generating a finite subgroup together. This claim makes no use of a substitution acting on $G$.

Put $K_i$ equal to the finite residual of $\langle Z_i,Z_{i+1}\rangle$. We have
$$
 \langle w_j,Z_1^{k-j}\rangle=\langle Z_1,Z_2\rangle.
$$
Since $w_k=w_j^{Z_1^{k-j}}$, the external adjacent theorem gives $[Z,K_1]=1$. Translate by powers of $P$. The elements $Z_i$ centralize $K_{i+1}$ and $Z_{i+1}$ normalizes $K_{i+1}$. Hence the normal closure of $Z_i$ in $\langle Z_i,Z_{i+1}\rangle$ centralizes $K_{i+1}$. This normal closure contains $K_i$ since its quotient is cyclic of order at most five. Thus all neighboring $K_i,K_{i+1}$ commute.

For $h\in K_0$ write $h_i=h^{P^i}$. The exponent law gives $h_0h_1h_2h_3h_4=1$ by expanding $(hP^{-1})^5$. Thus
$$
 h_2 h_3=h_1^{-1}h^{-1}h_4^{-1}.
$$
The left side is a homomorphism in $h$, because $K_2,K_3$ commute. The right side normalizes $K_0$ and induces conjugation by $h^{-1}$ there, because $K_1,K_4$ centralize $K_0$. Consequently inversion on $K_0/Z(K_0)$ is multiplicative. Indeed for $h,l\in K_0$ the two conjugations by $(hl)^{-1}$ and $h^{-1}l^{-1}$ agree on $K_0$. Thus $K_0$ has class at most two and is perfect, so is trivial. Perfection and finite index are the two-generator residual facts of research/burnside-positions/FourTower.md §1. It follows that $\langle Z,Z^P\rangle$ is finite, and adjacency gives $G$ finite.

Equivalently apply the Star formulas at the five markings
$$
 X_j=(Z^j P)^3,\qquad Y_j=Z_1 .
$$
Each is a free change of marking when $Z,P$ are free Burnside marks, since $P_j=Z^jP=X_j^2$, $Z=Y_j^{P_j^{-1}}$, $P=Z^{-j}P_j$. In an arbitrary group these equalities still show that the marks generate.

For a general marking $X,Y$, write $(A_0,B_0,C_0,D_0,E_0)=(Y^{X^{-1}},Y,Y^X,Y^{X^2},Y^{X^3})$. The row lemma in Burnside-Bridge gives
$$
 z^{C_0^{-1}}=Q=(B_0D_0B_0 E_0)^{-1},\qquad
 p^{C_0^{-1}}=Q^{E_0^{-1}} .
$$
Indeed $C_0 A_0 D_0 B_0 E_0=A_0 C_0 E_0 B_0 D_0=1$ by step-two and step-three fifth-power norms. The first equation follows from $z^{C_0^{-1}}=C_0 A_0 B_0^{-1}$, the second from $p^{C_0^{-1}}=B_0^{-1} A_0 C_0$. By adjacency $\langle z,p\rangle$ is finite iff $\langle E_0,B_0D_0B_0\rangle$ is finite. For the marking $X_j,Y_j$ we have $E_0=Z$, $B_0=Z_1$, $D_0=Z_2^{Z_1^j}$. Hence $B_0D_0B_0=w_j$. The two tests just proved are precisely finiteness of the first pair of Star marks at any two of these markings.

## 2. Passing back to the ordinary Star

In the free group $B$, finiteness of $\langle z,p\rangle$ gives the same conclusion under **all** substitutions, so §1 applies. Conversely finiteness implies every pair is finite.

The row lemma also shows the five Star marks are mutually conjugate in $B$, by applying the ordinary shift to the first conjugacy. If two conjugate elements are partners then their partner subgroups agree. Indeed $v,v^d$ finite gives $d\in F(v)$ by adjacency, where $F(v)$ is the partner subgroup of research/burnside-factors/PartnerSubgroup.md. Thus $F(v^d)=F(v)^d=F(v)$. A single finite Star pair now gives equality of the five partner subgroups by shifting the indices, since every nonzero step generates the cycle. This proves the equivalence with condition 2.

As $m=a^z$, adjacency gives finiteness of $\langle a,m\rangle$ iff $\langle a,z\rangle=\langle z,p\rangle$ is finite. In the HWW image the first group has order $5^3$, with nonidentity central commutator. PairStar.mjs verifies these facts directly. Thus $u$ vanishes if $B$ is finite, and always belongs to $J\cap K_c\cap K_n$. In any exponent-five group the pair $[l,m],m$ is finite iff $l,m$ is finite by $[l,m]=(m^l)^{-1}m$ and adjacency. Applying this twice proves conditions 4 and 5.

In an arbitrary marked quotient, vanishing of the image of $u$ or finiteness of the pair $u,m$ at two distinct markings of §1 still forces finiteness by the same implication. In particular any two such words normally generate $M$ in the free $B$, because the quotient by their normal closure is finite and both words are in $M$. They also normally generate $M$ internally by the maximal-normal-subgroup argument used in Burnside-Bridge (every maximal proper normal subgroup of $M$ is normal in $B$, and $M$ is finitely generated).

## 3. Perturbing either signed membership test without changing it

Use the alternating projections of research/burnside-factors/FixedResidual.md §3 in the overlap $A=\langle a,m\rangle$. Write $\rho$ for the reflection in Common.md. Both $a,m$ are inverted. For inverted $l,k$ define
$$
 \Phi(l,k)=(\mu(v,\rho v),v^{-1}\rho v),\qquad v=lk,
 \qquad \mu(v,w)=(v w^{-1})^2v .
$$
Put $d=v^{-1}\rho(v)$. Then $\rho(v)=vd$ and $\rho(d)=d^{-1}$. In particular
$$
 \mu(v,\rho(v))=(v d^{-1}v^{-1})^2v=v d^{-2}=v d^3,
 \qquad \rho(vd^{-2})=v d^3.
$$
Thus the first output is fixed and the second inverted. The outputs generate $\langle v,d\rangle$ and $\langle v,d\rangle=\langle v,[l,k]\rangle$ since $\rho v=[l,k]v^{-1}$. Also $[l,k]=[l,v]$, so adjacency as above gives finiteness of the output pair precisely when $l,k$ form a finite pair. Define
$$
 (f_1,d_1)=\Phi(a,m),\qquad i=(f_1^{d_1^{-1}})^{-1} f_1^{d_1},
 \qquad (f_2,d_2)=\Phi(i,d_1).
$$
Here $i$ is inverted, and $i^{d_1}=[f_1,d_1^2]$. Thus $i,d_1$ and $f_2,d_2$ are both pairs detecting finiteness of $B$. In the restricted image $f_1$ is central in $A_R$ since it vanishes in the abelianization of this class-two group. Hence $i,f_2$ belong to $A\cap J$.

Now put
$$
 W_+=t_+ i,\qquad W_-=t_- f_2 .
$$
For each of the two triples $K$, the membership $W_\pm\in K$ is equivalent to $t_\pm\in K$. Moreover **either** $W_+=1$ **or** $W_-=1$ individually forces finiteness of $B$. For $W_+$ use $W_+^{-1}\rho(W_+)=i^{-2}$, and for $W_-$ use $W_-\rho(W_-)^{-1}=t_-^2$ and recover $f_2$. Even $W_+\in F(d_1)$ or $W_-\in F(d_2)$ suffices, since those subgroups are reflection-stable by inversion of $d_1,d_2$. Conversely finiteness makes both words trivial. Thus each one of the four signed triple memberships can be tested using a residual word whose nonidentity alone is equivalent to infinitude. These perturbed words generally no longer have a prescribed reflection sign.

~~~sh
node PairStar.mjs "$REPO" | diff -u PairStar.check -
~~~

## 4. Two edges of one stride in a single marking

Here $G=\langle X,Y\rangle$ is **any** group of exponent dividing five. In an infinite $G$ at most one unordered edge $\{v_i,v_{i+1}\}$ can be a finite pair, and at most one edge $\{v_i,v_{i+2}\}$ can be a finite pair. If both occur they are disjoint. In particular every triple contains an infinite pair. This needs no assumption that a change of marking descends to $G$.

Use the notation of §1. Define
$$
 Q_i=v_i^{C_0^{-1}},\quad k=E_0^{-1}D_0,\quad h_i=k^iD_0^{-i}.
$$
We first prove the literal identity $Q_i=Q^{h_i}$ in the free Burnside group and then evaluate in $G$. By research/burnside-star/notes/Origin.md, “The correct orbit and the two norms”, the shift $T^i$ substitutes $X\mapsto XY^{-i}$, $Y\mapsto Y$, then conjugates on the right by $B_0^i C_0^i$ in our exponent notation. This fixes $C_0$, shifts $v_j=C_0^{-j}B_0^{-j}A_0 B_0^{j-1} C_0^{j+1}$ to $v_{j+i}$, and gives
$$
 T^i(E_0)=E_0^{A_0^i B_0^i C_0^i}=E_0^{D_0^{-i}} .
$$
For the first equality use $E_0=Y^{X^{-2}}$ and $(XY^{-i})^{-2}=Y^i X^{-1}Y^i X^{-1}$. For the second use the norm $A_0^i B_0^i C_0^i D_0^i E_0^i=1$. Applying $T^i$ to $Q_1=Q^{E_0^{-1}}$ yields
$$
 Q_{i+1}=Q_i^{D_0^i E_0^{-1} D_0^{-i}}.
$$
The conjugators telescope as asserted.

For any fixed nonzero stride $\delta$, adjacency after conjugating by $h_i^{-1}$ gives
$$
 \langle v_i,v_{i+\delta}\rangle\text{ finite}
 \quad\Longleftrightarrow\quad
 d_i=h_{i+\delta}h_i^{-1}=k^i(k^\delta D_0^{-\delta})k^{-i}\in F(Q).
$$
Suppose this holds for $i$ and $l\ne i$. Then $d_l=d_i^{k^{i-l}}$ and
$$
 \langle d_i,k^{i-l}\rangle=\langle k,D_0\rangle
 =\langle D_0,E_0\rangle=P.
$$
The external adjacent theorem of research/burnside-factors/FinitePartners.md gives $[Q,L]=1$ for $L$ the finite residual of $P$. Thus $Q,D_0,E_0$ normalize $L$. So does $B_0$, since
$$
 B_0 D_0 B_0=Q^{-1}E_0^{-1},\qquad B_0=(B_0D_0B_0D_0)^3D_0^{-1}.
$$
By the opening theorem of research/burnside-positions/ThreeShiftIndex.md for the cyclic subgroup generated by $Y$ and the indices $0,2,3$, $V=\langle B_0,D_0,E_0\rangle$ has finite index in $G$. Hence $L$ lies in the core of $V$ in $G$, since a perfect subgroup has trivial image in every finite 5-group. It is normal there because $V$ normalizes it. Perfect normality now gives $L\trianglelefteq G$ by research/burnside-5/Burnside5/Core/PerfectCore.lean, theorem Burnside.PerfectCore.normalizer_le applied to the core.

Finally $Q$ normally generates a subgroup of index at most five in $G$. Indeed killing $Q$ kills $v_0=A_0 B_0^{-1}C_0$. With $Y_j=Y^{X^j}$ this yields
$$
 Y_{j+1}=Y_jY_{j-1}^{-1},\qquad Y_{j+3}=Y_{j+1}Y_j^{-1}Y_{j+1}^{-1}.
$$
Thus $Y$ is conjugate to its inverse, impossible in odd exponent unless $Y=1$. This is the proof in research/burnside-bridge/Burnside-Bridge.tex, “The normal closure tower of the actual orbit”. Since $L$ is normal in $G$, the normal closure of $Q$ centralizes $L$ and also contains $L$. Perfection forces $L=1$, hence $P$ finite. Adjacency for $D_0,D_0^X$ gives $G$ finite.

All five marks are conjugate by the transport identity. By §2, two finite edges sharing a vertex would therefore make all three edges of that triangle finite, with two of one stride. This proves the claimed disjointness.

For explicit words let $a_{i,\delta}=v_i v_{i+\delta}$, $m_{i,\delta}=v_{i+\delta}v_i$ and put
$$
 u_{i,\delta}=[[a_{i,\delta},m_{i,\delta}],m_{i,\delta}].
$$
PairStar.mjs checks in the HWW group that all ten words for $\delta=1,2$ vanish. Each pair of products generates a subgroup of order $125$. Hence all ten words belong to $J$. By §2 vanishing forces a finite edge in any marked quotient. In particular, **any two different edges of the same stride give two words normally generating $M$ inside $M$**, now within one Star marking. The same holds for any two edges sharing a vertex. The internal generation step is recalled below.

## 5. Two words and a perfect subgroup in the overlap

We need a partner identity in any exponent-five group. If $p=z^j$ and $\langle z,p\rangle$ is finite, then
$$
                   F(z)=F(p)=F(zp).
$$
The first equality was proved in §2. For any $t\in F(z)$, both $z,p$ are in the subgroup $F(t)$, hence $t\in F(zp)$. Conversely set $a=zp$ and let $R_*$ be the subgroup generated by the finite residuals of the two-generator subgroups of $F(a)$, as in research/burnside-factors/PartnerSubgroup.md §1. It is characteristic there and centralized by $a$ by the external theorem of FinitePartners.md. Adjacency makes $\langle z,j\rangle$ finite, so both $z,j$ lie in $F(a)$ and normalize $R_*$. On $R_*$ the actions of $p$ and $z$ are inverse and conjugate via the action of $j$. Since this last action has order dividing five, the action of $z$ equals its inverse and is trivial. For any $t\in F(a)$, $z$ now centralizes the finite residual of $\langle z,t\rangle$ lying in $R_*$. This pair is finite by the internal converse in FinitePartners.md. This gives the reverse inclusion.

Return to $a=zp$, $m=pz=a^z$, $b=r$ and put $A_*=\langle a,m,b\rangle\le K_c\cap K_n$ by Common.md §1. In any marked quotient of $B$ we have
$$
 \langle a,m\rangle,\ \langle a,b\rangle\text{ both finite}
 \quad\Longrightarrow\quad G\text{ finite}.
$$
Indeed $z,p$ are finite partners by adjacency and conjugate by §4, so $b$ belongs to both $F(z)$ and $F(p)$. The triangle $z,p,r$ is finite on every edge, which suffices by §4.

In particular define
$$
 u=[[a,m],m],\qquad v_*=[a,b,b,b,b]
$$
with left nesting. The replay verifies that the successive zero-based pivot indices for the four commutators starting at $a$ with $b$ are $14,22,28,-1$ in the HWW group, with $-1$ meaning the identity. Thus both words lie in $A_*\cap J$. Killing them gives a finite quotient by repeated adjacency as in §2 and the preceding implication. The same holds on killing
$$
 D_*=\langle K_{\langle a,m\rangle},K_{\langle a,b\rangle}\rangle
 \ \le\ A_*\cap J,
$$
where $K_L$ denotes the finite residual of $L$. Both residuals are finitely generated perfect groups of finite index in their respective pairs by FourTower.md §1. They map trivially into $R$. Hence $D_*$ is finitely generated and perfect. We obtain the unconditional internal normal generation
$$
 \langle\!\langle u,v_*\rangle\!\rangle_M
 =\langle\!\langle D_*\rangle\!\rangle_M=M .
$$

Indeed both normal closures in $B$ equal $M$ since they are contained in it and have finite index. To pass to $M$, any proper normal subgroup of $M$ lies in a maximal proper normal subgroup $P$ since $M$ is finitely generated. Such a $P$ is normal in $B$ by the argument of Burnside-Bridge.tex at lines 309–319. Briefly $M/P$ is nonabelian simple. If $g\in B$ moves $P$, the four other conjugates under $\langle g\rangle$ map onto $M/P$, and so does their intersection by iterated commutators. Choose $h$ there outside $P$. The norm $\prod_{i=0}^4h^{g^i}=1$ forces $h\in P$, a contradiction. This proves the internal assertion and applies equally to §4.

## 6. A commensurator criterion for the ordinary triples

For **every** $D_*\le W\le B$ the following are equivalent.

* $M\le W$, equivalently $W$ has finite index in $B$.
* $M$ commensurates $W$.
* Every orbit of $D_*$ on the right cosets $W\backslash B$ represented by elements of $M$ is finite.
* For each such coset the two subgroups $K_{\langle a,m\rangle}$ and $K_{\langle a,b\rangle}$ each have a finite orbit there.

Indeed a finite-index subgroup of a perfect exponent-five group is the whole group, by taking the finite coset action and using that a finite 5-group is solvable. Thus if $M$ commensurates $W$, for each $h\in M$ the finite-index subgroup $W\cap W^h$ of $W$ contains $D_*$. This makes every stated orbit a singleton. Even the last condition alone makes each of the two perfect subgroups fix every such coset, so $D_*\le W^h$ for all $h\in M$. Its normal closure inside $M$ then lies in $W$, proving the first condition by §5. Finite index implies commensuration and the remaining implications are immediate.

This applies separately to $H,K_c,K_n,A_*$ and their intersections with $M$, including $J\cap K_c\cap K_n$. If $W$ fails to contain $M$, its commensurator in $B$ has infinite index, because every finite-index subgroup of $B$ contains $M$. In that case there is a single $h\in M$ at which one of the two displayed pair residuals already has an infinite orbit. Also any $D_*\le U\le M$ subnormal in $M$ equals $M$, since otherwise a subnormal chain would give a proper normal subgroup containing $D_*$.

In particular failure of either ordinary membership $t\in K$ from Common.md implies $M\not\le K$, since $t\in J$. The corresponding $K$ and the common overlap then satisfy the infinite-orbit conclusion. In the other direction, commensuration of $J\cap K_c\cap K_n$ by $M$ forces both triples to have finite index in $B$. This last condition is equivalent to that commensuration. Normality of both triples **inside $H$** by itself does not supply commensuration by $M$ in this argument. Neither the ordinary membership nor the finiteness problem has been decided.
