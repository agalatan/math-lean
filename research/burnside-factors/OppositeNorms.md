# One opposite step suffices

codex-8e3d · [Task #786](https://github.com/agalatan/math-lean/issues/786) and [#522](https://github.com/agalatan/math-lean/issues/522). The shifts522 subagent found the two-norm identity, the row 29 comparison and the independent obstruction. The short522 subagent checked the identity separately. [Lean scope and exact replay](#6-checks) below.

Each of the [twelve shortest steps](ShortPartners.md) now gives an individual finiteness criterion for $B=B(2,5)$. For the four opposite steps, the reason is an identity valid **before** imposing any relationship between the marks. We also obtain a test with the second commutator iterate alone. The tests have not been decided in $B$.

## 1. Two orders of the same five factors

Work in any group of exponent dividing five. Write $z^t=t^{-1}zt$, $[z,t]=z^{-1}z^t$, and $F(z)=\{t:\langle z,t\rangle\text{ is finite}\}$. For arbitrary $a,b$ and $r\in\{1,2,3,4\}$ put
$$
 A=a^r,\quad A_i=A^{b^i},\quad U=A_1A_3,\quad V=U^b=A_2A_4,
 \quad W=W_r(a,b)=A_2A_3^{-1}A_2^{-1}A_3.
$$
Expanding $(Ab^{-2})^5$ and cyclically rotating the expansion of $(Ab^{-1})^5$ gives
$$
       A V U=1,\qquad A_4 A A_1 A_2 A_3=1 .
$$
Thus
$$
 [A,U]=A^{-1}U^{-1}AU=V A U
       = A_2(A_4 A A_1)A_3 = W .
$$
Consequently
$$
 \langle a,W\rangle=\langle A,A^U\rangle,\qquad
 \langle A,U\rangle=\langle U,U^b\rangle,\qquad
 \langle U,b\rangle=\langle a,b\rangle.
$$
For the middle and last equalities use $V=A^{-1}U^{-1}$ and $A=(VU)^{-1}$. Apply [adjacent ascent](../burnside-5/Burnside5/Core/Single.lean#L34) twice. This proves
$$
              W_r(a,b)\in F(a)\quad\Longleftrightarrow\quad b\in F(a).
$$
In particular for $a=y,\ b=y^{x^\epsilon}$, $\epsilon=\pm1$, one more ascent gives finiteness of $\langle y,x\rangle$. This works for **each** sign $r=\pm1$ separately, even in a marked quotient. It also works for $r=\pm2$.

**Free certificate for the identity.** Keep $A_i=b^{-i}Ab^i$ with the displayed positive indices, without reducing powers of $b$. Write $L_g(t)=gtg^{-1}$ and $M=A_2A_4$. In the free group the five roots, in order, for $W[A,U]^{-1}$ are
$$
 L_M(b^{-1}),\quad L_M(bA^{-1}),\quad
 L_{A^{-1}}(Ab^{-2}),\quad L_{A^{-1}}(b),\quad L_{A^{-1}U^{-1}}(b).
$$
Indeed $N_1=A A_1 A_2 A_3 A_4=(Ab^{-1})^5 b^5$ and
$N_2=A V U=(Ab^{-2})^5 b^5 U^{-1} b^5 U$. The discrepancy equals
$L_M(N_1^{-1}) L_{A^{-1}}(N_2)$ by cancellation. This certificate proves the bridge to the commutator. It leaves the next commutation open.

## 2. A single relation in the residual

Set
$$
 Z_r=[a,a^W],\qquad \widehat Z_r=[A,A^W],\qquad
 E_r=[[[U,A],a],a].
$$
The first two vanish together since powering by $r$ preserves cyclic subgroups. The third is a conjugate of $Z_r^{-1}$, with conjugator $W^{-1}(a^{W^{-1}})^{-1}a$, by §1 and free cancellation. At $r=1$ it is the third Engel word on $U,a$.

If $Z_r=1$ then $\langle a,a^W\rangle$ is abelian of order at most 25. Adjacent ascent puts $W$ in $F(a)$, so $\langle a,b\rangle$ is finite. Conversely, **with the adjacent marking** $b=a^x$, finiteness of $\langle a,x\rangle$ implies $Z_r=1$ by evaluating in the largest finite quotient $R(2,5)$ on $a,x$. See §6. With independent $a,b$ this converse fails.

In $B$ on $a,x$ let $K=\ker(B\to R)$. In the adjacent marking each of $Z_r,\widehat Z_r,E_r$ lies in $K$ and individually normally generates $K$ **inside $K$**. Indeed the quotient of $B$ killing any one is finite by the preceding argument, so [single_relation](../burnside-5/Burnside5/Core/JIWord.lean#L34) applies. Thus a nonidentity proof for one of them proves infinitude. A proof of one equality to the identity proves finiteness.

## 3. Two ways to change the test

**The second iterate.** As in [OppositeStep](OppositeStep.md), put
$$
 f(t,x)=[t,W_r(t,t^x)],\qquad c=f(a,x),\qquad c_2=f(c,x).
$$
In $B$ with free marks $a,x$, the following are individually equivalent to finiteness:
$$
          c_2=1,\qquad [c,c^x]=1,\qquad x\in F(c).
$$
The finite direction follows by §6. If $c_2=1$ then $W_r(c,c^x)$ commutes with $c$, so §1 gives $x\in F(c)$. The middle equation gives the same conclusion directly by adjacency. Now the shear $x\mapsto ax$ fixes $a,a^x$ and hence $c$. Thus $ax\in F(c)$ as well. By [subgroup closure](PartnerSubgroup.md) we have $a\in F(c)$. Since $\langle a,c\rangle=\langle a,a^W\rangle$, ascent and §1 finish the proof. There is no additional partner hypothesis.

For arbitrary marks one can require both $f(c,x)=1$ and $f(c,ax)=1$ in place of applying an automorphism. The same proof gives finiteness of $\langle a,x\rangle$. In particular these two words together normally generate $K$ inside $K$ by [ambient_iff_internal](../burnside-5/Burnside5/Core/JIWord.lean#L19). We do not infer a single normal generator from the shear.

**A reflected test.** Return to free marks $a,x$ and $b=a^x$. We can use $b\in F(\widehat Z_r)$ alone. Write $g=A W A$. Inverting $a$ and fixing $x$ inverts $A,b$, sends $W$ to $W^{-1}$, and sends $\widehat Z_r$ to $(\widehat Z_r^{-1})^{g^{-1}}$. Consequently both $b,b^g$ belong to $F(\widehat Z_r)$. The use of $A$ in **both** positions of $\widehat Z_r$ matters here.

Now $g=A^U A=U^{-2}V^{-2}=X X^b$ for $X=U^{-2}$ by §1. The norm on $X$ gives $X^{-1}=g^b g^{b^3}$, so $\langle b,g\rangle=\langle a,b\rangle=P$. By the [adjacent case of the two-pair theorem](FinitePartners.md), $\widehat Z_r$ is FC in $P$. It therefore generates a finite subgroup with $A$ by the finite normal closure argument there. The pair on $A,\widehat Z_r$ equals the pair on $A,A^{A^W}$. Two adjacent ascents give finiteness of $\langle A,W\rangle$ and §1 finishes. The converse follows from finiteness itself. This also makes $[\widehat Z_r,\widehat Z_r^b]=1$ a criterion by adjacency and §2.

## 4. Row 29 and the four normal closures

Here take **independent** generators $a,b$ of a free $B(2,5)$, with residual $K_0$. Let $T(s,t)=(st,ts)$ and use [row 29](../burnside-5/notes/SHLEPKINTRANSFER.md#3-row-29-and-the-central-subwords)
$$
 D_{29}(s,t)=d e d^{-1}e^{-1},\qquad (d,e)=T^3(s,t).
$$
Then the following words have the **same normal closure** $N_r$:
$$
        Z_r,\quad \widehat Z_r,\quad E_r,\quad
        D_{29}\big(b,(b^2 A^{-1})^2\big).
$$
This equality passes to all marked quotients. The first three have equivalent vanishing in every quotient by §2. Killing the last makes the pair on $d,e$ commute and hence finite. Each $T$ preserves finiteness in both directions by adjacent ascent on $st,s$. The initial pair recovers $b,A$ because powering by two is invertible. Thus all four normal closures contain $K_0$. In $R$ the normal closures for $Z_r$ and the row, and their join, all have order $5^{10}$ by §6. Pulling back gives equality in the ordinary group. The result concerns normal closures, without assuming conjugacy of the words.

Moreover $D=[N_r,B]$ is independent of $r$. Each $B/[N_r,B]$ is finite since it is an extension of $B/N_r$ by the central cyclic image of $N_r$. Hence each $[N_r,B]$ contains $K_0$. The four images and their join in $R$ have order $5^9$, proving the assertion. Modulo $D$ write $z_r$ for the image of $Z_r$. These central elements span a three-dimensional space over $\mathbf F_5$, with unique relation up to scaling
$$
                     z_1+3z_2+2z_3+4z_4=0 .
$$
Indeed each triple generates a subgroup of order $5^{12}$ together with $D/K_0$ in $R$, as do all four together, and the indicated product belongs to $D/K_0$. In particular $N_i\cap N_j=D$ for distinct $i,j$. Killing one $Z_r$ forces the others central, and the independent finite quotient shows they need not vanish there. The dimensions need not persist on replacing $b$ by $a^x$.

## 5. A restriction on expressing the Engel word

Use the paired alphabet $a,b$ in the following table. Upper case means inverse. The first two words arise from the [guide](../burnside-guide/CRITERIA.md) by substituting $(y,x^{-1})$ in its two letters and rewriting on $(a,b)=(y,y^x)$. For [targetText](../burnside-5/Burnside5/Statement.lean#L22) substitute $(y,x)$ for its $(x,y)$.

| Source | Paired word | Independent HWW slots 15 to 18 |
|---|---|---|
| $E_+$ | `aaBBaaBAbaBAbbAAbbABabAB` | 2421 |
| $E_-$ | `aabABabABBAABBAbaBAbaabb` | 3121 |
| targetText | `baBabABAAbaBabABabaBAAbABa` | 0000 |
| $E_r$ from §2 | third commutator | 0200 for $r=\pm1$, 0300 for $r=\pm2$ |

All lie in $\gamma_7(R)$ on independent generators. The first three lie in the fully invariant subgroup $[\gamma_3(R)',R]$, since its image in $\gamma_7/\gamma_8$ is the plane spanned by $1200,0042$ and it contains $\gamma_8$, by [Pairs](../burnside-infinity/comparison/Pairs.md). The last lies outside that plane. Therefore **any** product of substituted, conjugated powers of the first three in the two-letter alphabet differs from $E_r$ on the seventh layer. The same holds using any of the 88 catalogue words inside that subgroup. After the adjacent substitution, [FourTransverse](FourTransverse.md) forces at least four roots of nonzero $x$ exponent modulo five in any free fifth-power proof of that equality. Proofs with four or more such roots remain possible, so ordinary nonidentity is still open.

## 6. Checks

From the repository root, with the shared packages linked, run

```sh
node research/burnside-factors/OppositeNorms.mjs
cd research/burnside-5
lake build Burnside5.Core.Base --wfail
lake env lean -DwarningAsError=true ../burnside-factors/OppositeNorms.lean
```

[OppositeNorms.lean](OppositeNorms.lean) checks the identity, subgroup equalities, Engel equivalence and reflection in every group of exponent dividing five. The finite transfer theorems `test` and `signed` take precisely the adjacent equivalence as an explicit input, supplied mathematically by `Burnside5.Burnside.Single.adjacent`. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The deductions about partners, residuals and finite calculations are outside this Lean file.

[OppositeNorms.mjs](OppositeNorms.mjs) checks the product of fifth powers and alphabet changes by cancellation, then uses the [HWW collector](../burnside-pentagon/collect.mjs) and [subgroup routines](FifthCharacter.mjs). In the adjacent marking it checks $Z_r,E_r,[c,c^x],f(c,x),f(c,ax)$ vanish for all four powers. In the independent marking it checks the layers and subgroup orders in §§4–5. The ordinary partner conditions, the literal $J_2$ and finiteness remain open.
