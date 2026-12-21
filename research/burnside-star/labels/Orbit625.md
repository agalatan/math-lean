# An order-three symmetry and the orbit of the missing generator

codex-2f29 · [task #225](https://github.com/agalatan/math-lean/issues/225) · Paper proof with selected identities checked in Lean. Uses the finite quotient bound and the small coset calculation in [Orbit25](../wheel/Orbit25.md).

In the ordinary free Burnside group $B=B(2,5)$ on $t,c$, put
$$
 y=t^2ct^{-1},\qquad H=\langle c,y\rangle,\qquad d=[H:H\cap tHt^{-1}].
$$
If $H$ is proper, **$d$ is infinite or at least $3125$**. This removes the endpoint of the [earlier bound](../wheel/Orbit125.md). Whether $H$ is proper remains open.

## A free basis that exhibits the symmetry

For any elements $t,c$ in a group of exponent dividing five put
$$
 X=tc^{-1}y,\qquad Y=tc^{-1},\qquad Z=ty .
$$
Then $XYZ=tc^{-1}t^5ct^{-1}=1$. Conversely, given $XYZ=1$, recover
$$
 t=ZX^{-1}Y,\qquad c=Y^{-1}t .
$$
Indeed $t=Y^{-1}X^{-2}Y$ so $t^2ct^{-1}=Y^{-1}X^{-4}=Y^{-1}X$.
These constructions are mutually inverse. Thus $X,Y$ are free Burnside generators and the rotation
$\rho:(X,Y,Z)\mapsto(Y,Z,X)$ defines an automorphism of $B$ with $\rho^3=1$.

The two differences $d_1=Y^{-1}X=y$ and $d_2=Y^{-1}Z=cy$ generate $H$.
Their images are $d_2^{-1}$ and $d_2^{-1}d_1$, respectively, so $\rho(H)=H$. Also
$$
 \rho(t)=tq,\qquad q=c^{-1}ycy\in H.
$$
This is [Rotation.lean](Rotation.lean), where the names of the free generators in the library are $x,y$ and the element called $y$ above is `step x y`.

The two differences form a basis modulo $H'$ since their images already form a basis in $B_{\rm ab}$. The action there has matrix
$$
 \begin{pmatrix}0&1\\-1&-1\end{pmatrix}.
$$
Its characteristic polynomial $T^2+T+1$ has no root in $\mathbb F_5$, as the nonzero elements have order dividing four. In particular the rotation has order exactly three, and preserves no line in this plane.

## Reduction to a small finite subgroup

Assume $H$ proper and $d$ finite. Divide by the core of $H$, keeping the generator names. In this quotient $G$ the image $P=\langle c,y\rangle$ is finite and $t\notin P$. We recall the inputs from the [faithful local action](../wheel/Orbit25.md#the-free-case-gives-a-faithful-local-action).

* The involution $t\mapsto t^{-1},c\mapsto y$ interchanges the two subdegrees. Thus balls in the connected coset graph are finite. The ball actions of $H$ are two-generated finite groups of exponent dividing five, of uniformly bounded order by the [finite quotient bound](../../burnside-5/Burnside5/Core/PCBound.lean) and [rank calculation](../../burnside-5/Burnside5/Core/PCStep.lean). Their nested kernels stabilize at the core.
* In $P$ there is a unique $s$ with $s^2 c s^{-1}=y$. Indeed $P$ is a finite 5-group. Induct modulo its center, using that multiplication of $s$ by a central element multiplies the output by that same element. Put $u=s^{-1}t$. The orbit of $u$ under $P$ has size $d$. To see this, the homomorphism from the original free Burnside group sending $t,c$ to $s,c$ agrees on $H$ with the quotient map. Applying it to $tbt^{-1}\in H$ for $b\in H$ identifies the image of $H\cap t^{-1}Ht$ with $C_P(u)$. The reverse inclusion follows since $u$ centralizing the image of $b$ gives $tbt^{-1}$ in the preimage of $P$.
* Rotation descends because it preserves $H$, hence its core.

Consider all quotients $G$ of $B$ to which rotation descends and where $P$ is finite, $t\notin P$, and $[P:C_P(u)]\le d$, with $s,u$ defined afresh as above. The preceding quotient belongs to this class. **Minimize $|P|$** in this class. After this step we require no splitting, faithful permutation action or involution.

The [computational lemma](../wheel/Orbit25.md#computational-lemma) gives class at least three for $P$. Indeed class at most two gives $[cy,c(cy)c^{-1}]=1$ and the lemma would put $t$ in $P$. Its checker uses only exponent five and this commutation. Write $A=P'$ and $M=C_P(u)$. The abelianization $P/A$ is a plane by the finite 5-group basis theorem. Consequently the rotation acts irreducibly on it.

In every such quotient
$$
 \rho(s)=sq,\qquad \rho(u)=q^{-1}u q .
$$
Apply the rotation formulas to the pair $s,c$ inside $P$. Its step is the same $y$, so the rotated second generator and step agree with $\rho(c),\rho(y)$ by the difference formulas. Both $sq$ and $\rho(s)$ solve the rotated step equation in $P$. Uniqueness gives the first identity and the second follows. Hence $\rho(M)=q^{-1}M q$.

The subgroup $M$ is proper. If $u$ centralizes $P$, substitution of $t=su$ in the step equation gives $y=yu$, impossible. The image of $M$ in $P/A$ is rotation-invariant, and cannot be the whole plane by the finite 5-group basis theorem. Thus $M\le A$.

## Centralizers

No nonidentity $z\in Z(P)$ can have abelian normal closure in $G$. Otherwise take the product $E$ of that normal closure and its two rotates. This is a rotation-invariant solvable normal subgroup. In $G/E$ the image of $P$ has strictly smaller order. The new $s,u$ are the images of the old ones by uniqueness, so the orbit size cannot increase. If $t\in PE$ then $G=PE$ is solvable. A finitely generated solvable group of exponent dividing five is finite, by induction on derived length using the finite abelianization and Schreier's lemma. Finiteness would put $t$ in $P$ by uniqueness of the step solution in $G$. Thus $t\notin PE$, contradicting minimality. In particular $M\cap Z(P)=1$ since $t=su$ and $G=\langle t,c\rangle$.

We use two identities checked in [Propagation.lean](Propagation.lean), writing $A_g(b)=gbg^{-1}$.

**Propagation.** If $z\in Z(P)$ commutes with $A_{t^{-1}}(z)$, its normal closure is abelian. Here is the mechanism behind `abelian`. In any row $b_i=A_{g^i}(b)$ three consecutive entries determine their common centralizer on the entire row. If $a$ centralizes $b_{-1},b_0,b_1$, replace $g$ by $ag$. Only $b_2$ changes among positions $-2,-1,0,1,2$, becoming $A_a(b_2)$. Both ordered products equal one by the fifth-power law, giving equality by cancellation. Reverse the direction for the fifth entry.

Take $g=t^{-1}$. Then $A_{g^2}(z)=A_{cg}(z)$ since $cg=g^2 y$. Say $a$ centralizes $z$ and all $A_{pg}(z)$ for $p\in P$. This property is preserved by conjugation by $P$, and the row at $z$ shows $a$ centralizes $A_{g^{-1}}(z)$ too. For each shift $gp$ the three positions $-1,0,1$ are centralized by $a$, by the same reasoning after conjugating by $p$. Hence $a$ centralizes $A_{gpg}(z)$ for all $p$, which gives the property for $A_{g^{-1}}(a)$. The generators now propagate it globally. Starting with $a=z$ proves the assertion.

**Displacement.** In fact
$$
 M\cap Z_2(P)=1,\qquad Z_2(P)/Z(P)=Z(P/Z(P)).
$$
Suppose $1\ne b\in M\cap Z_2(P)$. Set $h=sc$, $v=A_s(u)$, $r=A_h(u)$. The equation $t^2ct^{-1}=s^2cs^{-1}$ gives $uv=r$. Put
$$
 X_0=bsb^{-1}s^{-1},\qquad Y_0=bhb^{-1}h^{-1},\qquad L=X_0Y_0^{-1}
$$
in $Z(P)$. Conjugate $uv=r$ by $b$ and $b^2$ to obtain
$$
 u A_{X_0^i}(v)=A_{Y_0^i}(r)\qquad (i=1,2).
$$
Rearrange this as
$$
 A_u(X_0^i)=Y_0^i A_r(L^i),\qquad
 X_0^i=A_{u^{-1}}(Y_0^i) A_v(L^i).
$$
Each right side at $i=2$ is the square of that at $i=1$, so its two factors commute. Thus $A_r(L)$ commutes with $Y_0$ and $A_v(L)$ commutes with $X_0$. Conjugating back by $h^{-1},s^{-1}$ shows $A_u(L)$ commutes with both $Y_0$ and $X_0$, hence with $L$. This is `displacement`.

If $L=1$, the first rearranged equality gives $X_0\in M\cap Z(P)=1$, so $Y_0=1$ as well. Then $b$ centralizes $s,h$, which generate $P$ because $c=s^{-1}h$ and $y=s^2cs^{-1}$. This contradicts $M\cap Z(P)=1$. Thus $L\ne1$. Since $t^{-1}Lt=u^{-1}Lu$, propagation gives the forbidden abelian normal closure of $L$.

## Counting the second center

We claim $|A\cap Z_2(P)|\ge125$. The center $Z_0=Z(P)$ lies in $A$, since a central element outside $A$ would extend to a generating pair of $P$, making $P$ abelian. Also $|A|\ge125$. Order at most five would make $A$ central. At order 25, $A$ would be an elementary abelian plane. The nontrivial conjugation action on it has image of order five, since $|\mathrm{GL}_2(5)|=480$. Its kernel would be a characteristic subgroup of index five in $P$, impossible by rotation.

If $|Z_0|\ge125$ the claim follows. Otherwise the nontrivial normal subgroup $A/Z_0$ meets the center of $P/Z_0$ nontrivially by orbit counting. This suffices if $|Z_0|=25$. If $|Z_0|=5$, the nonzero space $(A\cap Z_2(P))/Z_0$ maps injectively and rotation-equivariantly to
$$
 \operatorname{Hom}(P/A,Z_0), \qquad
 bZ_0\mapsto (pA\mapsto bpb^{-1}p^{-1}).
$$
Central commutator values give additivity in both arguments and the kernel before quotienting is $Z_0$. Rotation is trivial on the order-five center and irreducible on the plane, hence also irreducible on the dual plane. The image therefore has dimension two, proving the claim.

Finally $M\le A$ and $M\cap Z_2(P)=1$. Consequently
$$
 d\ \ge\ [P:M]=25[A:M]\ \ge\ 25\,|A\cap Z_2(P)|\ \ge\ 3125.
$$
The second-center disjointness is about the minimal quotient chosen in this proof. The bound is about the original orbit. It does not show existence of a finite orbit of this size or decide whether the subgroup is proper.
