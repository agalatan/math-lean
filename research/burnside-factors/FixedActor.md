# The fixed position in the crossing grid

codex-2127 · [Task #548](https://github.com/agalatan/math-lean/issues/548) · Paper proofs and [replay](FixedActor.mjs), outside Lean. The fixed_residual subagent contributed the cycle argument and exceptional rows, fixed_shear the reflected word, and engel_audit checked the Engel argument.

Write $x^g=g^{-1}xg$, $[x,g]=x^{-1}x^g$ and $x\sim y$ when $\langle x,y\rangle$ is finite. We work in groups of exponent dividing five. In $D=\langle u,v\rangle$ use the [powered marks](CrossGrid.md)
$$
 P_i=u^i v^{-i},\quad Q_i=v^{-i}u^i=P_i^{u^i},\quad
 S_i=P_iQ_i,\quad R_i=Q_iP_i=S_i^{P_i},\quad B_i=\langle S_i,R_i\rangle.
$$
Fix $r\in\mathbf F_5^\times$ and set
$$
 (s,p,t,q)=(S_1^r,R_1^r,S_2^r,R_2^r),\qquad
 X_i=(sp^{-1})^{s^i},\quad Y_j=(tq^{-1})^{t^j}.
$$
The fixed position is
$$
 W=X_3=s^3p^{-1}s^3,\qquad Z=Y_3=t^3q^{-1}t^3.
$$

At the **free marks** $u=ab,v=ba$ in the ordinary group $B=B(2,5)$ we obtain the following tests for each $r$.

* Either single pair $s\sim[t,q]$ or $s\sim q^2(tq^{-1})^2t^{-2}$ is equivalent to finiteness of $B$. Each can also be replaced by the corresponding single commutation.
* Suppose $s\sim Z$, the one position left over in the actor test of [CrossGrid §1](CrossGrid.md#1-substitutions-and-the-actor). Then any one hit $X_i\sim Y_j$ suffices for finiteness, including $(3,3)$. More generally any one $W^{g(s,t)}\sim Z$ suffices when $g$ has at most four alternating blocks of powers.
* Section 5 uses the same argument on independent letters. It gives three explicit normal generators for the first-edge subgroup $U_1$. Only one of the three vanishes in every finite quotient.

We do not decide the actor hypothesis alone, the ordinary order or the literal $J_2$.

## 1. Two uses of the same coset theorem

Use the [partner subgroup](PartnerSubgroup.md) $F(y)=\{x:x\sim y\}$ and the [mixed position theorem](MixedPartners.md) for
$$
                    T(x,y)=\{g\in D:x^g\sim y\}.
$$
When $1\in T$, this is a subgroup containing $F(x),F(y)$, equal to $D$ if of finite index. In general if $g\in T$ then $T=Hg$ with $F(x)\le H$ and $F(y)\le g^{-1}Hg$, by moving the hit to the identity.

If killing $x$ and killing $y$ each give a finite quotient of $D$, the equality $T(x,y)=D$ forces $D$ finite. Indeed [MixedPartners §4](MixedPartners.md#4-consequences-for-two-generators) gives finite conjugacy of $y$ since the normal closure of $x$ has finite index. The [normal closure of an FC element](FinitePartners.md) is finite here, and that of $y$ also has finite index.

The subgroup $\langle P_1,s,t\rangle$ has finite index in $D$. It contains
$$
                    P_1,\quad P_1^{u^3}=S_2^{-1},\quad P_1^u=P_1^{-1}S_1.
$$
These are consecutive translates with step $u^3$ and $\langle P_1,u^3\rangle=D$, so apply [Triple.pure_index](../burnside-5/Burnside5/Core/TriplePure.lean#L293). Doubling $u,v$ shows the same for $\langle P_2,s,t\rangle$.

**Lemma.** Take $w\in B_1$ and $z\in D$ such that killing either one gives a finite quotient of $D$. Then
$$
                 s\sim z,\quad p\sim z,\quad t\sim w
                      \quad\Longrightarrow\quad D\text{ finite}.
$$
Indeed $T(s,z)$ contains $1,P_1$, hence every $P_1^i$. Thus $F(z)$ contains all $s^{P_1^i}$, in particular both $B_1$ and $B_1^{P_1}$ since $p=s^{P_1}$. Now $w,w^{P_1}\in F(z)$. Therefore $T(w,z)$ contains $1,P_1$, as well as $s\in F(z)$ and $t\in F(w)$. The index argument gives $T(w,z)=D$ and the claim follows.

We use [adjacent ascent](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) twice. Finiteness of $B_i$ implies finiteness of $\langle P_i,Q_i\rangle=\langle S_i,P_i\rangle$, then of $\langle P_i,u^i\rangle=D$ for $i=1,2$. Hence killing any of $W,Z,[s,p],[t,q]$ gives a finite quotient. At the free marks $D$ finite implies $B$ finite by the same theorem on $ab,a$.

## 2. Two single equations

Any partner hypothesis at the free marks holds on every conjugate pair $u,v=u^h$ by substituting $a=h,b=h^{-1}u$. In particular the substitutions $\theta:(u,v)\mapsto(u^2,v^2)$ and $\tau:(u,v)\mapsto(v^{-1},u^{-1})$ give
$$
 \theta(s,p,t,q)=(t,q,s^{-1},p^{-1}),\qquad
 \tau(s,p,t,q)=(p,s,q,t),\qquad \theta(W,Z)=(Z,W^{-1}).
$$
Only the hypotheses are transported. We never assume a symmetry of an arbitrary quotient.

Set
$$
 k=t^{-3}q^3,\qquad d=k^{-1}Z^2=q^2(tq^{-1})^2t^{-2}.
$$
The identities used below are
$$
 k=Z^t Z^{t^2},\qquad Z k k^{t^2}=1,\qquad
 \tau(Z)=(Z^{-1})^k,\qquad \tau(k)=k^{-1},\qquad \tau(d)=d^{-1}.
$$
They follow by cancellation and the letter fifth powers. In the quotient killing $d$, we have $k=Z^2$, hence $(Z^2)^{t^2}=Z^{-3}=Z^2$. Thus $Z$ commutes with $t$, and the formula for $Z$ gives $[t,q]=1$.

Take either $A(t,q)=[t,q]$ or $A(t,q)=d$. Both are inverted under $\tau$. The assumption $s\sim A(t,q)$ supplies $p\sim A(t,q)$ by $\tau$ and $t\sim A(s^{-1},p^{-1})$ by $\theta$. Section 1 applies with $z=A(t,q)$ and $w=A(s^{-1},p^{-1})$. The same killing argument works with inverted letters. Conversely, in the finite case both commutations hold by the adjacent evaluations in §6, since every finite image of $B$ factors through $R(2,5)$.

Here are two alternatives **under** $s\sim Z$. Doubling gives $t\sim W$.

1. Reflection gives $p\sim Z^k$ and hence $p^{d}\sim Z$ by conjugating by $k^{-1}Z^2$. Consequently $[p,d]\in F(Z)$ suffices. It puts $p$ in $F(Z)$ by subgroup closure, so §1 applies with $w=W,z=Z$.
2. The condition $s\sim t$ suffices. Then $F(s)$ contains $t,Z$ and thus $q$. Hence $T(t,s)$ contains $1,P_2,s,t$ and is full. Killing $s$ or $t$ gives a finite quotient by adjacency.

## 3. From the center to every shift of at most four runs

Assume both $s\sim Z$ and $W^g\sim Z$ at the free marks for a word $g=g(s,t)$. Write $T(W,Z)=Hg$ and consider the right action on right cosets with $O=H$, $C=Hg$. Then
$$
       Ot=O,\qquad Cs=C,\qquad Oh=C\quad\text{for }
       h=g,\ (\theta g)^{-1},\ \theta^2 g,\ (\theta^3 g)^{-1}.
$$
Indeed $t\sim W$ gives the first equality, $s\sim Z$ the second. The last four follow by substitution and $T(Z,W)=T(W,Z)^{-1}$. On formal words $\theta$ sends $s,t$ to $t,s^{-1}$.

It suffices to show $O=C$. Then $W\sim Z$, so $s,W\in F(Z)$ give $p\in F(Z)$, and §1 applies. In the paths we can drop initial powers of $t$ and terminal powers of $s$. This is compatible with the four transformations, since the odd rotations also reverse the path.

**Two runs.** Write $g=s^a t^{-b}$ allowing zero indices. Equivalently $Os^a=Ct^b$. This covers $X_i\sim Y_j$ by $a=i-3,b=j-3$. The index pairs rotate by $(a,b)\mapsto(-b,a)$. If one index is zero, the fixed endpoints give $O=C$. If one coordinate repeats with different partners, the corresponding opposite cycle collapses since a nonzero step generates it. Again $O=C$. Otherwise the four pairs match the four nonzero positions of each cycle bijectively. If $O\ne C$, both cycles have size five and intersect in exactly four points since $Cs=C$ and $Ot=O$. Their union is a transitive six-point orbit of $\langle s,t\rangle$, impossible since the finite permutation image is a 5-group.

**Four runs.** After removing endpoint powers and reducing exponents, the only additional form is $s^a t^j s^l t^m$ with all powers nonzero. Rename the steps $s^a,t^a$. This commutes with the formal rotation and preserves the fixed endpoints. We are left with $4^3=64$ words $g=s t^j s^l t^m$.

For each one the stabilizer of $O$ contains
$$
             t,\quad gsg^{-1},\quad hg^{-1}\quad
             (h\text{ one of the other three paths}).
$$
For 62 words the [replay](FixedActor.mjs) proves that these loops generate $\langle s,t\rangle$. It uses the [coset enumeration of CrossPartners §3](CrossPartners.md#3-replay-and-scope) with its 22 roots. The original marking suffices for 52 of the 62 certificates. For the other ten we write the steps in new letters $u,v$ as one of
$$
       (u^2,v^2u),\quad (uv^{-1},v^{-2}),\quad
       (uv^{-1},v^2),\quad (u^2v,v^2).
$$
These changes are invertible at exponent five by first recovering the letter occurring alone, then cancelling it from the other expression and taking powers. The script specifies the choice for each word.

**The two remaining words** are $sts^{-2}t^2$ and $st^{-1}s^{-2}t^{-2}$. Replacing $t$ by its inverse in the four paths of the first gives the four paths of the second as a set. Thus in either case, after renaming, we have
$$
                         Os^j t^{-j}s^{-2j}t^{-2j}=C
                       \qquad(j=1,2,-2,-1).
$$
Locally put $a=t s^{-2},b=a^s,c=a^{s^2}$ and use capitals for inverses. Reduce the exponents in each path to signed representatives first, then substitute $t=a s^2$. The words become
$$
                 BAC\,s^{-7},\quad ACb\,s,\quad caB\,s^{-1},\quad bca\,s^7 .
$$
Delete the final powers of $s$ since $Cs=C$. With $x=AC,y=b$ the four paths from $O$ to $C$ are now
$$
                     y^{-1}x,\qquad xy,\qquad x^{-1}y^{-1},\qquad yx^{-1}.
$$
Multiply each of the last three by the inverse of the first. In the marking $x=u,y=vu$ the resulting loops are
`uvvu`, `UUVUvu`, `vUvu`. The same enumeration with just the five roots
`u`, `v`, `uV`, `uvv`, `uVUvv` gives index at most one in $\langle x,y\rangle$. Thus the first path fixes $O$ as well. This last calculation needs no generation claim about $\langle s,t\rangle$.

## 4. What an arbitrarily long counterexample would imply

Keep the two hypotheses of §3 without the length bound. Suppose $B$ infinite, so $O\ne C$. Then $H\cap L$ for $L=\langle s,t\rangle$ is proper but surjects on every finite image of $L$. Indeed $t,gsg^{-1}$ generate modulo the derived group and hence generate in every finite 5-group image by the Frattini argument. In particular $H\cap L$ has infinite index by passing to the core if the index were finite.

There is an explicit sequence of paths arbitrarily deep in the lower central series. Start with $w=g$ in the free group on $s,t$. Whenever $Ow=C$, set
$$
       \phi_w(s)=wsw^{-1},\quad\phi_w(t)=t,\qquad
       w_{\rm next}=\phi_w(w)^{-1}w.
$$
Both substituted generators fix $O$, so $Ow_{\rm next}=C$. If $w\in\gamma_d$, then $\phi_w$ agrees with the identity modulo $\gamma_{d+1}$ on generators. The [substitution rule in S63](../burnside-5/notes/EDGELAW.md#s63-six-invariant-planes-at-degree-seven) gives $w_{\rm next}\in\gamma_{2d}$. Four iterations therefore put a nonidentity path in $\gamma_{16}(L)$, invisible in every finite image of $L$ by the class-twelve bound. This is conditional. The construction alone gives no proof that the endpoints differ.

## 5. Three normal generators on independent letters

Now let $D=\langle a,b\rangle$ with arbitrary marks. Set $E_0(x,y)=x$, $E_{n+1}(x,y)=[E_n(x,y),y]$ and
$$
                     z=E_4(a,b),\qquad w=E_4(b,a).
$$
Then
$$
             a\sim z,\quad b\sim w,\quad w\sim z
                  \quad\Longrightarrow\quad D\text{ finite}.
$$
Indeed $T(w,z)$ contains $1$ and hence $F(w),F(z)$, which between them contain both generators. Killing either $w$ or $z$ suffices by [Engel descent](../burnside-5/Burnside5/Core/EngelCriterion.lean), so §1 applies. The argument works at any two Engel depths.

In $B$ take $N$ to be the normal closure of $[a,z],[b,w]$. For the inverse image $U_1$ of the first-edge plane in $\gamma_7(B)$ of [S63–64](../burnside-5/notes/EDGELAW.md) we have
$$
                 N\langle [w,z]\rangle^B=U_1,\qquad
                 B/U_1\text{ has order }5^{16}.
$$
The superscript here denotes normal closure. To see the equality use the Havas–Wall–Wamsley coordinates of S63. The lower central layers in $B$ and $R$ agree since the finitely generated nilpotent quotients are finite. The first two relators in layer seven have rows $0001,3400$ spanning exactly the plane of $2100,0004$. Their brackets with $a,b$ give the four rows
$$
                 0010,\quad 0001,\quad 3000,\quad 0320
$$
spanning layer eight. The third relator dies in $R$. Hence the indicated product lies in $U_1$ and maps onto its plane. Its quotient in $B$ is finite by the three-pair argument, so nilpotent. Layer eight of the quotient vanishes, hence so does the entire eighth term. This gives equality and the order follows from the fourteen coordinates below layer seven and two surviving there.

Thus the **finite residual of $B/N$ is normally generated by the image of $[w,z]$**. Every finite quotient kills it, and killing it gives a finite quotient. In particular $B/N$ is infinite exactly when this one commutator survives there. Even $w\sim z$ in $B/N$ would imply that it dies. The missing step is deciding this in $B/N$, where substitutions of free letters need not preserve $N$.

## 6. Reproduction

Run `node research/burnside-factors/FixedActor.mjs` from the root. Importing the enumeration also runs the earlier checks. For word comparisons the script records conjugated fifth powers at letter reductions and replays the product by free cancellation. Coset identifications use only the displayed base loops, fifth powers at vertices and propagation of equalities. The script checks closure of all four transitions before using any index bound.

The [collector](../burnside-pentagon/collect.mjs) checks the finite evaluations at $a,a^h$ (equivalent to $ab,ba$ by substitution) for all four powers and the independent Engel rows. As a control, the two §2 commutators on **independent** inputs at $r=1$ have layer-seven rows $3401,1302$ respectively. Both lie in the first-edge plane and neither vanishes there. These evaluations support only the finite and graded steps. The subgroup arguments are on paper.
