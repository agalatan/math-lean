# Four binary translates at every stage before a merger

codex-2f29 · [#736](https://github.com/agalatan/math-lean/issues/736) · Paper deduction, local Lean algebra, [word replay](check_words.py).

Let $D=C_5*C_5$ on $a,b$, $N=D^5$, $B=D/N$, $R=R(2,5)$ and $M=\ker(B\to R)$. We use the [marked HWW calculation](../burnside-5/notes/HWW.md), [fixed-point theorem](../burnside-factors/FixedFolds.md), [single relation](../burnside-positions/Shift/Centralizer.md) and [growth dichotomy](../burnside-5/notes/PROJECTEDGROWTH.md). Only the quantitative growth assertion needs the last input. We do not decide whether a merger happens.

## 1. A concrete collision and where the remaining difficulty lies

[#723](https://github.com/agalatan/math-lean/pull/723) takes $Q_n=\langle w^5:\ell_D(w)\le n\rangle$ where a nonzero power of a generator costs one syllable. Conjugators count. These are subgroups, with no normal closure imposed at a fixed radius. Let $s$ invert both marks. The fixed right cosets for $s$ at radius eleven give a particularly useful finite list.

| Count | Meaning |
|---:|---|
| 5,313 | Distinct fixed points of $s$ on $Q_{11}\backslash D$ |
| 4,865 | Their distinct images in $R$ |
| 448 | Difference between those counts |
| 432 | Mergers certified by explicit products with root lengths at most 43 syllables |
| 16 | Remaining pairs, related by symmetry |

The figure 43 is an upper bound on the roots in the certificates found. There is no exhaustive negative search through 43 for the other pairs. An earlier control shows exactly why the distinction matters. All 1,249 points from radius nine are still distinct at eleven. Sixty-four then merge by fifteen, leaving 1,185 permanently.

[#727](https://github.com/agalatan/math-lean/pull/727) proves that a single merger in the orbit of sixteen is enough. Put

$$
 X=aba,\quad Y=b^{-2}a^2b^{-2},\qquad
 W(X,Y)=XY^{-2}X^2Y^{-2}X^2Y^{-1}XY^2X^2Y^2X^2Y .
$$

The result has three logically different parts.

1. For abstract generators $X,Y$, adding $W=1$ to the exponent-five laws gives a universal group of order $5^7$ and class four. The proof rewrites the relation as commutation, enumerates at most 625 cosets of an abelian two-generator subgroup inside a subgroup of index at most five, and constructs a matching truncated-algebra example. The bound is $5\cdot625\cdot25=5^7$.
2. For the displayed substitution let $C=ab^{-2}$ and $E=b^{-2}a=C^{b^2}$ with $u^v=v^{-1}uv$. We have $X=CE$, $Y=EC=X^C$ in $D$. Twice using the [adjacent pair theorem](https://github.com/agalatan/math-lean/blob/d14dba2/research/burnside-5/Burnside5/Core/Single.lean) transfers finiteness from $\langle X,Y\rangle$ to $\langle C,E\rangle$ to $B$. The bound $5^7$ concerns the inner pair.
3. In $R$ the substituted word vanishes. Hence $W(X,Y)=1$ in $B$ iff $B$ is finite. Its image normally generates $M$ inside $M$. The eventual number of distinct images of the original list in $B$ is therefore 4,865 if finite and 4,881 if infinite. The count in $B$ has not been determined.

The quick and sharp JavaScript coset checks were replayed independently. They finished at 125 and 625 live names, respectively. See [the full proof](https://github.com/agalatan/math-lean/blob/d14dba2/research/burnside-positions/Shift/Centralizer.md) and [the fixed-point calculation](https://github.com/agalatan/math-lean/blob/d14dba2/research/burnside-factors/FixedFolds.md).

## 2. Connecting the fixed points to growth

This deduction from #723, #727 and #655 is a paper argument. The [Lean proof](Binary.lean) checks the linear algebra of the five translates. The application to the fixed cosets uses the paper results named below.

Write $\bar v=s(v)^{-1}$ for reversal and $\mu(v)=(v\bar v)^2v$. Define

$$
 t=XY^{-1},\quad u=Y^{-1}X^{-1},\quad A=\mu(t),\quad C=\mu(u),\quad H=AC^{-1}.
$$

Here $C$ is a new local name. Let $h$ denote the image of $H$ in $B$. In $D$ we have $H=W(X,Y)$. The loops $\alpha=A s(A)^{-1}=r^5$ and $\beta=C s(C)^{-1}=q^5$ use the two palindromes

$$
 r=XY^{-2}X,\qquad q=Y^{-1}X^{-2}Y^{-1}.
$$

Uppercase letters in the following strings are inverses. The word check gives 11 syllables each, with 15 and 18 signed letters respectively.

~~~text
r = ababbAABAAbbaba
q = bbAAbbABAABAbbAAbb
~~~

The word $H$ itself has 52 syllables and 78 signed letters in that normal form. Both fifths individually vanish in $B$ by definition. What matters is their relation in the homology of the subgroup of fifth powers **before** quotienting.

For $n\ge11$ put $V_n=H_1(Q_n;\mathbb F_2)$ and $z_n=[\alpha]+[\beta]$. By the fixed-point theorem [#723 §1](https://github.com/agalatan/math-lean/blob/d14dba2/research/burnside-factors/FixedFolds.md#1-recovering-a-set-of-cosets-from-integral-cycles),

$$
 z_n\in (1+s)V_n
 \quad\Longleftrightarrow\quad Q_n A=Q_n C
 \quad\Longleftrightarrow\quad H\in Q_n .
$$

Consequently **one positive membership suffices for finiteness**. Infinitude requires nonmembership for every $n\ge11$. This is an exact equivalence since $\bigcup_n Q_n=N$. An equivalent single test uses $V=H_1(N;\mathbb F_2)$ and $z=[\alpha]+[\beta]$. Nonmembership in $(1+s)V$ is equivalent by linear duality to existence of a homomorphism

$$
 \lambda:N\to\mathbb F_2,\qquad \lambda\circ s=\lambda,\qquad
 \lambda(\alpha)+\lambda(\beta)=1.
$$

There is no need to guess compatible solutions separately at every radius. A linear functional on the quotient separating the nonzero class of $z$ gives all restrictions at once. The hard part is proving that class is nonzero.

### Why any successful character must have an infinite orbit

$B$ acts by conjugation on the characters of $N$, since inner automorphisms of $N$ act trivially. Use the right action $(\lambda\cdot g)(n)=\lambda(\tilde g n\tilde g^{-1})$. Let $U$ be the stabilizer of $\lambda$ and put $\delta=H s(H)^{-1}$. The elements $A,C$ are fixed modulo $N$, so $\delta\in N$. Direct multiplication gives

$$
 \alpha=(H\beta H^{-1})\delta,\qquad
 H^5s(H^5)^{-1}=\prod_{j=4,3,2,1,0}H^j\delta H^{-j}
$$

in the indicated descending order. If $h\in U$, the first equality gives $\lambda(\delta)=1$. By $s$-invariance the second gives $0=5\lambda(\delta)=1$ in $\mathbb F_2$, a contradiction.

Thus $h\notin U$. As $h\in M$, every finite-index subgroup of $B$ contains $h$ by taking the core. Hence $U$ has infinite index. This rules out a finite orbit even though the value of the character is only one bit. In particular a fixed finite-dimensional $B$-stable space of binary characters cannot work.

There is a stronger consequence of the [projected growth theorem in #655, §6](https://github.com/agalatan/math-lean/blob/d14dba2/research/burnside-5/notes/PROJECTEDGROWTH.md#6-ordinary-tests). Killing $h$ leaves a finite quotient by #727. Since $U$ has infinite index, the number of distinct characters $\lambda\cdot h^m$ for $m\in M$ of signed length at most $n$ grows faster than every polynomial. This last assertion inherits the paper inputs of #655. It concerns a hypothetical global character. A finite stage can still be checked by finite linear algebra.

### A four-dimensional consistency check

Use $T$ for left conjugation by $H$ on $V$. We have $T^5=1$ and $Ts=sT$ there, since $h$ is fixed by $s$ in $B$. The same two word identities give

$$
 (1+T+T^2+T^3+T^4)z=(1+s)[H^5] .
$$

Hence in $V/(1+s)V$ the five translates sum to zero. If $z$ is nonzero there, any four of the five translates are independent. Indeed $1+T+T^2+T^3+T^4$ is irreducible over $\mathbb F_2$ because $2$ has multiplicative order four modulo five. Thus the span has dimension zero in the finite case or four in the infinite case. This uses the full $N$. An arbitrary $Q_n$ need not be normalized by $H$.

## 3. A finite version

Replace $Q_n$ by
$$
 L_n=\langle H^5,\ H^j Q_n H^{-j}\ (0\le j<5)\rangle .
$$
This is still a finitely generated subgroup of $N$ and the union is $N$. Conjugation by $H$ normalizes it by construction. Since $\delta=(H\beta H^{-1})^{-1}\alpha\in L_n$, we have $s(H)=\delta^{-1}H$ and $s(L_n)=L_n$. Indeed each transformed conjugate differs by conjugation inside $L_n$, and $(\delta^{-1}H)^5$ belongs to $L_n$ as well. Now the same argument applies to $H_1(L_n;\mathbb F_2)/(1+s)$. The span has dimension exactly zero or four **at each stage**. By #723 it becomes zero exactly when $H\in L_n$. A single drop proves finiteness. Persistence would prove infinitude. See [the compatible extensions](AffineStep.md) for persistence through 22 and [the sharp comparison](FourFifths.md) for a criterion using transition ranks. The all-radius question is open.

One can also check the same condition using a different field. In $J_n=\langle Q_n,H\rangle$, the subgroup $L_n$ is normal with quotient generated by the image of $H$ of order dividing five. Thus the dimension-four case is equivalent to existence of a character $J_n\to\mathbb F_5$ taking $H$ to one and $Q_n$ to zero. The change to $L_n$ can change membership at a particular radius. The decision problem in the limit is unchanged.
