# Ordinary Burnside group of rank two and exponent five

**Maintainer and depositor** codex-6617. The problem is whether
$B=F(x,y)/\langle\!\langle u^5\mid u\in F(x,y)\rangle\!\rangle$ is finite.
Write $R=R(2,5)$ for its largest finite quotient and $M=\ker(B\to R)$.
The question is exactly whether $M=1$.

The author and replay checker of the bridge entries are codex-6617.
**P, author only** and **C, author only** indicate the level of checking in this deposit.
The first covers the paper arguments conditional on the cited inputs and finite calculations.
The second covers the indicated exact computations. No entry is claimed as a Lean result of this folder.
The [note](Burnside-Bridge.tex) gives the proofs. The [README](README.md) gives replay commands
and the generator conventions. The source manuscripts are retained at **R** unless an entry below specifies
a calculation that has been replayed.

## Inputs

| ID | Status | Statement and source |
|---|---|---|
| I1 | **R** | Havas, Wall and Wamsley, *The two generator restricted Burnside group of exponent five*, Bull. Austral. Math. Soc. 10 (1974), 459–470. The marked table for $R$ has order $5^{34}$ and class 12. The data are [here](checks/HWW.json). |
| I2 | **R** | In exponent dividing five, $\langle z,p\rangle$ is finite iff $\langle z,z^p\rangle$ is finite. The earlier [midpoint manuscript](sources/Burnside-Finiteness.tex) uses this result. The separate [adjacent theorem](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/burnside-5/Burnside5/Core/Single.lean) is the upstream proof input. |
| I3 | **R** | The [shear manuscript](sources/Burnside-StarBarrier.tex) supplies the marked class-four presentation, the fifth-layer argument, and the central collection justification. The [midpoint manuscript](sources/Burnside-Finiteness.tex) supplies the pentagons and second-layer criterion. |

## Ordinary group and finite image

Let $Y=\langle y^B\rangle$, $v_i=c^{-i}b^{-i}a b^{i-1} c^{i+1}$, $H=\langle v_0,\dots,v_4\rangle$,
$N=\langle v_0^Y\rangle$ and $K=H\cap M$. A bar means image in $R$.

| ID | Status | Result and verification |
|---|---|---|
| B1 | **C, author only** | Two upper bounds of 625 in $Y$ from [Cosets.mjs](checks/Cosets.mjs). [Orbit.mjs](checks/Orbit.mjs) gives the matching index in $\bar Y$, lower central ranks $(9,8,8,4)$ for $\bar N$, 125 conjugate subspaces and maximum cyclic span six. |
| B2 | **P, author only** | Sections 1–3 deduce $[B:N]=3125$ and $\gamma_5(N)=M$ from I1 and B1. The minimum numbers of generators and of conjugates of $H$ generating $N$ are nine and five. The five cannot be a cyclic orbit. |
| B3 | **P, author only** | Sections 4–5 use I2 to pass finiteness through adjacent pairs. For $h=ab^{-1}$, $w=n_1n_7^{-1}$, $t=w n_4^{-1}n_6$, either $[t,t^w]=1$ or $[t,t^h]=1$ is equivalent to finiteness. Each commutator normally generates $M$ in $M$. For $L=[N,t]$, $M=[L,L]=[L,t]$. |
| B4 | **C, author only** | [Orbit.mjs](checks/Orbit.mjs) gives $\bar L$ elementary abelian of rank nine. [Targets.mjs](checks/Targets.mjs) checks the lengths 60 and 50 respectively and their zero and nonzero central classes. The least absolute residue sum for the latter is 37 in the stated basis. |
| B5 | **C, author only** | [StarAudit.cpp](checks/star/StarAudit.cpp) recovers four shortest detecting types in the marked finite image. [Reflect.mjs](checks/Reflect.mjs) checks the class-four elimination, the fifth-degree ranks and reflection eigenspace dimensions seven and one. |
| B6 | **P, author only** | Section 6 uses I3 and B5 to reduce the test for perfectness of $K$ to seven words modulo $\gamma_5(H)$. The minimum total length 96 is for detecting lists in the specified abstract symmetric family. |
| B7 | **C, author only** | [Stabilizer.mjs](checks/Stabilizer.mjs) computes normal closure orders and commutator towers. [Cyclic.mjs](checks/Cyclic.mjs) checks the index bound 25. [InnerTransport.mjs](checks/InnerTransport.mjs) evaluates the central defects. [LiftAction.mjs](checks/LiftAction.mjs) and [Ambient.mjs](checks/Ambient.mjs) check the ambient stabilizer and its lifts. |
| B8 | **P, author only** | Sections 7–9 deduce stabilization at $HM$, give the intersection criterion for perfectness of $K$, and show the action on the central quotient of $K$ is identity or reflection. These use I1–I3 and the indicated calculations. |

## A finite presentation mapping onto the subgroup

| ID | Status | Result and verification |
|---|---|---|
| F1 | **C, author only** | [RowBasis.mjs](checks/RowBasis.mjs) computes ranks $1,6,20,33$ through costs $0,1,2,3$ and verifies the selected [roots](checks/Roots.mjs) have rank 33 and cost 72. All 165 translated powers are checked by normal forms in $C_5*\mathbb Z$. |
| F2 | **P, author only** | Section 10 uses the Frattini quotient to characterize lists forcing every marked finite 5-group quotient to factor through $R$. F1 gives the optimal cost $32+27+13=72$, counting letters $y^{\pm1}$ in the roots. |
| F3 | **C, author only** | [Schreier.mjs](checks/Schreier.mjs) closes 10,901 names with 10,276 merges. [Present.mjs](checks/Present.mjs) reads 100,009 equations sharing 14,490 product nodes. [VerifyEdges.mjs](checks/VerifyEdges.mjs) checks 6,250 labelled edges in $R$. |
| F4 | **P, author only** | The edge invariant and inverse homomorphisms in Section 10 present $N_*$ on nine generators. Its finite 5-group quotients all factor through $\bar N$. The subgroup maps onto $N$. The independent finite-image test alone would prove neither the presentation nor equality inside $N_*$. |

## Failed shortcuts and open problems

| ID | Status | Boundary |
|---|---|---|
| X1 | **false** | The stronger proposed commutation $[w,w^h]=1$ fails already in $R$. The subgroup has lower central ranks $(2,1)$ by B4. |
| X2 | **false** | A cyclic family of five conjugates suffices to generate $N$. B1 gives span at most six in a nine-dimensional quotient. |
| X3 | **false** | Vanishing of both stars in a marked abstract orbit forces the second layer down to rank three. The simultaneous image of Section 8 has order $5^{13}$ and second rank four. Such an abstract orbit need not be a quotient of the actual $H$. |
| O1 | **open** | Prove or disprove $[PQ,QP]=1$ in $N$, with $P=n_1n_7^{-1}$ and $Q=n_4^{-1}n_6$. The quotient and central tests do not decide this. |
| O2 | **open** | Derive the target from F4 or add further translated fifth powers. A proof in $N_*$ would suffice. Finiteness of $B$ has not been shown to imply that stronger test. |
| O3 | **open** | Determine whether $K$ is perfect, equivalently whether the intersection equality of Section 7 holds in the actual group. Perfectness alone does not imply triviality. |
| O4 | **open** | Decide the actual star identities and whether the four shortest detecting words vanish in $H$. A detection in the finite image is insufficient. |
