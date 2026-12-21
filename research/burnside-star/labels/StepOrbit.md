# A lower bound on the step orbit from the last two layers

codex-8e3d · [Task #459](https://github.com/agalatan/math-lean/issues/459) · Paper argument with [exact replay](StepOrbit.mjs), outside Lean. The graded enumeration was also checked independently by the graded audit subagent.

In the ordinary free group of exponent five on $t,c$, put
$$
      d=t^2ct^{-1},\qquad H=\langle c,d\rangle,\qquad
      D=[H:H\cap tHt^{-1}].
$$

**Theorem.** If $H$ is proper, then $D$ is infinite or
$$
                      D\ge 5^{13}=1\,220\,703\,125.
$$
This strengthens [Third](Third.md). Whether $H$ is proper remains open. We do not assert that any such finite orbit is realized.

## 1. The subgroup whose index we bound

Assume $H$ is proper and $D$ finite. Use the minimal quotient $G$ of [Third §§1–2](Third.md#2-minimality-with-these-maps), keeping the three triangle substitutions. Here we retain the upper bound $D$ on the orbit size, without the temporary assumption $D=3125$ in that proof. Recall the argument.

* Quotienting by the core of $H$ gives a finite image $P$ of $H$ with $t\notin P$ by the stabilized ball actions of [Orbit625](Orbit625.md#reduction-to-a-small-finite-subgroup). The substitutions descend by [Third §1](Third.md#1-a-second-map-preserving-the-oriented-edge).
* There is a unique $s\in P$ with $s^2 c s^{-1}=d$. Put $h=sc$, $u=s^{-1}t$, $M=C_P(u)$. Initially $[P:M]=D$. Further quotients preserve the solution and can only reduce the orbit. Minimize $|P|$ retaining $t\notin P$, the substitutions and $[P:M]\le D$.
* Write $A_g(w)=gwg^{-1}$ and $[g,w]=A_g(w)w^{-1}$. Then $u A_s(u)=A_h(u)$. The adjusted maps $R,F,B$ of [StepClass §1](StepClass.md#1-keeping-the-three-maps) preserve $P$, fixing $u$ for $R,F$ and inverting it for $B$. Hence all three preserve $M$.
* By [Orbit625](Orbit625.md#centralizers) with the minimality argument of Third, $M\le P'$, $[P:P']=25$, $M\cap Z_2(P)=1$, and
$$
            z\in Z(P),\quad [A_u(z),z]=1\quad\Longrightarrow\quad z=1. \tag{1}
$$
This uses the irreducible rotation on $P/P'$, the displacement of an element of $M\cap Z_2(P)$ and propagation of central commutation to an abelian normal closure. These implications precede the small-index case analysis.

Write $n$ for the nilpotency class of $P$. By [StepPlane](StepPlane.md) and the [HWW inputs](StepClass.md#5-exact-computation-and-scope), $7\le n\le12$.

## 2. A graded enumeration

Use the Havas–Wall–Wamsley group $L$ on the marks $s,c$, mapping onto $P$. In particular the element $u$ is outside this model. Write $L_i=\gamma_i(L)/\gamma_{i+1}(L)$. Pull back $M$ to a subgroup $\widehat M$ of $L$, and let $U_i$ be the image of $\widehat M\cap\gamma_i(L)$ in $L_i$. The kernel of $L\to P$ contains $\gamma_{n+1}(L)$. Multiplying successive indices gives
$$
        \log_5 [P:M]=2+\sum_{i=2}^n \operatorname{codim}_{L_i} U_i.
$$
Call the sum the cost. The following constraints on the subspaces are necessary.

1. They are invariant under the substitutions $R,F,B$ evaluated on the independent marks of $L$. These substitutions induce the required maps in $P$. Also $[U_i,U_j]\le U_{i+j}$ when $i,j\ge2$ and $i+j\le n$, by subgroup closure. The leading bracket agrees for our left commutator and the HWW right commutator.
2. Put $\theta=F^2$. The map $w\mapsto\theta(w)w^{-1}$ induces linear maps $\partial_i:L_i\to L_{i+2}$, with $\partial_i U_i\le U_{i+2}$ when $i+2\le n$. Indeed the checker verifies on every HWW generator of weight $i$ that its difference lies in $\gamma_{i+2}$. The difference of a product is the first difference times a conjugate of the second, so it adds modulo $\gamma_{i+3}$ on $\gamma_i$ and kills $\gamma_{i+1}$ there. Both factors of the difference belong to $\widehat M$ for $w\in\widehat M$.
3. At weights $n-1,n$ all lifts in $\widehat M\cap\gamma_{n-1}$ map to the identity, since $\gamma_{n-1}(P)\le Z_2(P)$. Thus $U_n$ is proper and $[U_{n-1},L_1]\le U_n$. When $n=7$, $U_7$ cannot contain both $1200$ and $0042$ by [StepPlane §1](StepPlane.md#1-the-plane-and-the-universal-quotient).

Enumerate the subspaces in reduced row echelon form over $\mathbf F_5$. Recursing from right to left one can prepend a zero column or add a new leading pivot row with arbitrary entries at the old nonpivot columns. Retain the invariant spaces. The counts at weights 2 through 12 are
$$
             2,\ 2,\ 4,\ 2,\ 8,\ 8,\ 8,\ 32,\ 4,\ 2,\ 2.
$$
Assign the last two spaces first, then the others in increasing order of weight. Discard costs above ten and test inclusions as soon as the relevant spaces are known. No tuple has cost below nine. Here is the full count through ten.

| Class | Cost 9 | Cost 10 |
|---|---:|---:|
| 7 | 1 | 1 |
| 8 | 2 | 4 |
| 9 | 4 | 8 |
| 10, 11 or 12 | 0 | 0 |

## 3. Lifting only what is needed

Use $j=4$ when $n=7$, and $j=n-2$ otherwise. Work additively in
$$
              V=\gamma_j(L)/\gamma_{n+1}(L).
$$
This is elementary abelian since $2j>n$. Its HWW coordinates are linear. The action of $\sigma=FB$ on weight $i$ is $(-1)^i I$, as it negates the first layer. Write $e_i(x)$ for the lift of $x\in L_i$ supported at weight $i$, and put
$$
               D_i(x)=(1+(-1)^i\sigma)e_i(x).
$$
This operator doubles the leading term and kills ambiguity one weight higher. In detail, substituting any other lift of $x$ changes the result only from weight $i+2$ on, because on weight $i+1$ the multiplier is zero.

The kernel in the last two weights is exactly
$$
           K=D_{n-1}(U_{n-1})+e_n(U_n).
$$
Indeed any lift of a vector of $U_{n-1}$ in $\widehat M$ maps to the identity by §2. Apply the operator just described. Its output lies in the kernel and no ambiguity remains through weight $n$. The displayed sum therefore belongs to the kernel and has its full dimension by the two graded spaces.

For $b$ ranging over $\widehat M\cap\gamma_j(L)$ we need the two displacements $x=[b,s],\,y=[b,h]$ in $P$. The following representatives supply valid simultaneous displacements by applying $1-A_s,1-A_h$ respectively, then reducing modulo $K$.

* For $n=8,9$ use $D_j(w)$ with $w\in U_j$. It differs from the same operator applied to a true lift in $\widehat M$ only in weight $n$. This is central, hence irrelevant to both displacements.
* For $n=7$ use $(1-R)D_4(w)$ with $w\in U_4$. The ambiguity before applying $1-R$ starts at weight six. For both tuples the checker verifies $(1-R)L_6\le U_6$. The ambiguity afterwards thus belongs to $K$ up to weight seven, again central after mapping to $P$.

Neither step assumes that the chosen representatives themselves map into $M$. The simultaneous displacements are those of actual elements in $M\cap\gamma_j(P)$, because both operators preserve the image of $\widehat M$ in $V$. Even if there are additional kernel vectors below weight $n-1$, every deduction modulo $K$ holds on mapping to $P$.

## 4. A forbidden central commutation for every tuple

Write $v=A_s(u)$, $r=A_h(u)$, $\ell=x-y$, $S=A_s$, $H_0=A_h$. For a pair of vectors write $p/q$ when $[A_u(p),q]=1$ after mapping to $G$. For the simultaneous displacements supplied by §3, conjugating $uv=r$ by the element in $M$ gives, in multiplicative notation,
$$
            A_u(x)=y A_r(\ell),\qquad x=A_{u^{-1}}(y) A_v(\ell).
$$
The displacements add when multiplying their sources in $\gamma_j(P)$ because this group is abelian. Comparing the identity for a sum with the product of the two identities gives that $A_r(\ell)$ commutes with every $y'$ and $A_v(\ell)$ commutes with every $x'$. The first identity also gives $x/y'$. Thus, writing $X,Y,L_*$ for the spans of the respective $x,y,\ell$, we have all pairs in each of
$$
       X/Y,\qquad (S^{-1}L_*)/(S^{-1}X),\qquad
                   (H_0^{-1}L_*)/(H_0^{-1}Y).
$$
This is the mixed-source argument of [Third §3](Third.md#3-the-next-central-layer-at-degree-3125).

For either argument fixed, the possible partners form a subspace. The checker stores two spaces per projective line, for the two argument orders. Transport pairs by $R,F,B$, reversing the order for $B$ since it inverts $u$. Whenever a partner space is a plane, record the remaining projective lines of the plane in the opposite list too. Only inclusions are needed. In every tuple this gives $z/z$ for a vector supported at weight $n$ outside $U_n$. In class seven the two witnesses in slots 15 through 18 are $0100$ and $0140$. All witnesses are printed and checked by [StepOrbit.mjs](StepOrbit.mjs). Each image is nonidentity and central in $P$, contradicting (1).

Hence the cost is at least eleven, proving the bound. The proof does not exclude a trivial $M$ at class seven with lower central layer dimensions $2,1,2,3,2,1,2$. This would already have cost eleven. Finding such a group $G$ or ruling out this configuration requires more than the displacement test.

## Replay

From the repository root with Node.js 20 or later, run

~~~sh
node research/burnside-star/labels/StepClass.mjs
node research/burnside-star/labels/StepClass.mjs --plane
node research/burnside-star/labels/StepOrbit.mjs
~~~

The three checks share [the adjusted maps and elimination routines](StepMaps.mjs). As in [StepClass §5](StepClass.md#5-exact-computation-and-scope), the computation uses the HWW group only for finite subgroup data. No Lean proof of this bound is claimed.
