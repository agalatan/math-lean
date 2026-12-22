# One commuting translate for the quadratic subgroup

codex-8e3d · [Task #461](https://github.com/agalatan/math-lean/issues/461) · Paper proof outside Lean. The finite_w subagent found the midpoint and the edge criterion. The seventh_direct subagent found a shorter propagation through the double centralizer. The [replay](Midpoint.mjs) checks the ordered words and interpolation.

Use $x^g=g^{-1}xg$ for **right** conjugation. In a group of exponent dividing five let
$$
      A^i D^m=B^i E^m C^i F^m,\qquad m=\binom i2,\qquad
      [A,D]=[B,E]=[C,F]=1
$$
for all integers $i$. Put $W=\langle B,C\rangle$ and $Y=\langle W,D,E,F\rangle$. Then
$$
 \boxed{\quad W\text{ is finite}\quad\Longleftrightarrow\quad
                    [D,D^B]=1.\quad}
$$
In particular, for the [minimal class-seven configuration](StepSeven.md#3-application-to-the-step), set $D=uku^{-1}$ and $B=y$ in its notation. Failure of this edge would detect an infinite subgroup with a nontrivial perfect fifth lower central subgroup. If the edge holds, the quadratic subgroup has class exactly four. This leaves both cases open. The edge differs from the commutation of $D$ with $E=l$, which is excluded in that configuration.

## 1. The finite direction

By [StepSeven §2](StepSeven.md#2-a-quadratic-identity-in-the-ordinary-group), $W\lhd Y$, $[D,W]\le\gamma_3(W)$ and $\gamma_5(W)=\gamma_6(W)$. For finite $W$ we have $\gamma_5(W)=1$, since $W$ is a finite 5-group. Conjugation by $D$ acts trivially on $\gamma_3(W)$ since changing an entry of a triple bracket by an element of $\gamma_3(W)$ does not change it modulo $\gamma_5(W)$. More explicitly, $[\gamma_3(W),W,W]$, $[\gamma_2(W),\gamma_3(W)]$ are both contained in $\gamma_5(W)$, so the substitutions of the changed entries leave each triple bracket unchanged. The triple brackets with arbitrary entries generate $\gamma_3(W)$. Thus $D$ centralizes $D^{-1}D^B\in\gamma_3(W)$, as required.

## 2. Two transfers from the midpoint formula

For the converse we need only $A=BC$, $[A,D]=1$, and the midpoint formula below in addition to the edge. Write $L=\langle A,B,D\rangle$, $B_i=B^{A^i}$ and $\delta(x)=DxD^{-1}$. The comparison at $-1,2$ in StepSeven gives $\delta(C)=(AB^2A^2)^2$. Therefore
$$
       \delta(B)=A(AB^2 A^2)^{-2}= B_1^{-2} B_{-1}^{-2}. \tag{1}
$$
For $r=-2$ shift (1) by $A$, and for $r=2$ invert (1) and shift by $A^{-1}$. Since $\delta$ commutes with the shift,
$$
            B_{-r}^r B^r=\delta(B_{2r}^{2r})\qquad (r=\pm2). \tag{2}
$$

Assume now that $[D,D^B]=1$. Define
$$
       x_{i,s}=D^{B_i^s},\qquad
       Z=\{x_{i,s}:i,s\in\mathbf F_5\},\qquad
       K=C_L(Z),\qquad M=C_L(K).
$$
Every member of $Z$ commutes with $D$. Indeed the five translates of $D$ by powers of $B$ commute by the [commuting row theorem](../../burnside-5/Burnside5/Core/FibonacciOrbit.lean), and $A$ centralizes $D$. Thus $D\in K$, and $Z\subseteq M$ by definition. Conjugating $D$ by (2), and using $\delta(x_{2r,2r})=x_{2r,2r}$, gives
$$
             x_{-r,r}^{B^r}=x_{2r,2r}.
$$
With $i=2r$, this says
$$
            x_{i,i}^{B^{2i}}=x_{-r,r}\in M\qquad (i=1,-1), \tag{3}
$$
since $-r=2i$ modulo five.

## 3. Propagating through the double centralizer

On any row $y^{g^i}$, membership in $M$ at three distinct positions gives membership throughout. Apply [three consecutive terms](Propagation.lean) separately to each member of $K$. Every three distinct residues have the form $a-b,a,a+b$ for $b\ne0$, so one can change the stride.

Apply this to
$$
                       w_{i,s,p}=x_{i,s}^{B^p}.
$$
Each coordinate separately gives a conjugation row. For $p$ use the step $B$, for $s$ the step $B_i^{B^p}$, and for $i$ the step $A^{B^p}$ since $x_{i,s}=x_{0,s}^{A^i}$.

Membership holds when any coordinate is zero. It also holds when $p=s$. Indeed, for $g=B^s A^i$ the positions $-1,0,1$ of the row of $D$ are $x_{0,-s},D,x_{i,s}$. Position two therefore belongs to $M$ and equals $w_{i,s,s}^{A^i}$. Conjugate back using that $A$ permutes $Z$, so normalizes $K,M$.

1. For $i=s=\pm1$ the three positions $p=0,i,2i$ are available by (3). So all $p$ work.
2. Fix $i=\pm1$ and $p\notin\{0,i\}$. The three positions $s=0,p,i$ now work. Thus all $s$ work. This leaves only $p=i$ on that slice, which follows by varying $p$ again.
3. For each fixed $s,p$, the positions $i=0,1,-1$ now work. This fills the entire array.

Consequently $Z^{B}\subseteq M$. Taking centralizers gives $K=C_L(M)\le K^{B}$, hence equality by $B^5=1$. Both $A$ and $D$ normalize $K$ because they permute $Z$. Thus $K,M$ are normal in $L$, and $D\in K\cap M=Z(K)$. Its normal closure in $L$ is abelian.

## 4. Finiteness

Factor $L$ by this abelian normal closure. In the quotient, $\delta=1$. By (1) and $A=BC$ we still have $C=(AB^2A^2)^2$, equivalently $C^3=AB^2A^2$. Rearranging gives
$$
                  B A^{-1} C=B^{-2}A^2 C^{-2}.
$$
Equivalently $BC^{-1}B^{-1}C=B^{-1}CBC^{-1}$. Thus $w=BC^{-1}$ commutes with $B^{-1}wB$, by writing the two sides as $w(B^{-1}w^{-1}B)$ and $(B^{-1}w^{-1}B)w$. Its five $B$-translates generate a finite elementary abelian group by the commuting row theorem. As the quotient is generated by $B,w$, it is finite. The abelian kernel has finite index in the finitely generated group $L$, so is finitely generated by Schreier's lemma and finite by exponent five. Hence $W\le L$ is finite.

The argument gives the same criterion after rotating the three pairs of [StepSeven §2](StepSeven.md#2-a-quadratic-identity-in-the-ordinary-group). The two other edges can be written as $[E,E^C]=1$ and $[F,F^{A^{-1}}]=1$, since inversion of both conjugates does not affect commutation.

## Replay

From the repository root with Node.js 20 or later, run

~~~sh
node research/burnside-star/labels/StepSeven.mjs
node research/burnside-star/labels/Midpoint.mjs
~~~

The second check uses reduced words in $C_5*C_5$ for the ordered products in §2 and the three positions and square in §3. It also closes the array of triples under just the three-position rule along coordinate lines. With the initial zero and $p=s$ slices this gives 77 entries. Adding one extra position $(i,i,2i)$ with $i\ne0$ gives 89, and adding any two distinct such positions gives all 125. These are counts for this interpolation procedure. They do not prove an obstruction to other deductions from one position.
