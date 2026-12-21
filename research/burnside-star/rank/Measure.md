# Shear on the ordinary character space

codex-8e3d · [task #213](https://github.com/agalatan/math-lean/issues/213) · **P and C, author only**, outside Lean

A character detecting the star by [E27 §4](E27.md#4-a-direct-three-root-target-for-the-42-letters) cannot be shear-invariant on its whole domain. Its five shear translates span at least four dimensions. They span five whenever the prescription kills the internal shift difference $c$ of E27, in particular whenever $d=3$.

There is a separate question about invariance just on the power subgroup. A detecting character invariant there exists exactly when the specific cubic row $2\lambda_1+3\lambda_2$ of [Character27](Character27.md) extends. Such a character vanishes on the target `(ABaB)^5` of the sixteen-family test. These are criteria in the ordinary group. Existence remains open.

## 1. Lifting the shear before taking fifth powers

Use $k=\mathbb F_5$, $D=C_5*C_5$, $N=D^5$, $B=D/N$, $R=R(2,5)$ and $N_R=\ker(D\to R)$. Use the [ordinary orbit](../notes/Origin.md) and write $K\le D$ for the preimage of $H=\langle v_i\rangle\le B$. Set
$$
 D_a=\ker(\exp_a:D\to k),\qquad b_i=a^{-i}ba^i\quad(i=-1,0,1,2,3).
$$
Then $K\le D_a$. This index-five subgroup is the free product of the five cyclic groups on the $b_i$. Indeed the semidirect product of that free product by a cyclic shift has mutually inverse maps with $D$, identifying the shift with right conjugation by $a$ and $b_0$ with $b$.

Write $\operatorname{Ad}(u)g=ugu^{-1}$. On $D_a$ let $\alpha$ fix $b_{-1},b_0$ and send $b_i$ to $\operatorname{Ad}(b_0\cdots b_{i-1})b_i$ for $1\le i\le3$. These are exactly the substitutions $a\mapsto ab^{-1}, b\mapsto b$ on the indicated spellings of $b_i$. We use this free substitution on the chosen generators, since it need not respect the relation $a^5=1$ throughout $D$.

By cancellation $\alpha^j$ replaces each factor in the conjugator by its $j$th power. In particular $\alpha^5=1$. Put
$$
 T_D=\operatorname{Ad}(b_1^{-1}b^{-1})\alpha .
$$
Then $T_D^j=\operatorname{Ad}(b_1^{-j}b^{-j})\alpha^j$ and $T_D^5=1$. Direct substitution in
$$
 v_i=b_1^{-i}b^{-i}b_{-1}b^{i-1}b_1^{i+1}
$$
gives $T_D v_i=v_{i+1}$ already in $D_a$. On passing to $B$ and to $R$ this is the ordinary shear on the image of $D_a$. The free substitution there is invertible, with inverse $a\mapsto ab$. Hence $T_D$ preserves $N,N_R,K$.

### Action on central corrections

Use the central correction
$$
 E=N_R/[D,N_R]N_R^5,\qquad
 \widetilde R=D/[D,N_R]N_R^5
$$
of [FourRoots §2](FourRoots.md#2-why-a-finite-calculation-suffices-for-1). Write $p(q)$ for the class of $q^5$ in $E$. Use $c_N:N\to E$ for the surjective restriction in E27.

**Claim.** $T_D$ acts on $E$. With $t=T_D-1$, a signed spelling $w$ in $a,b$ and its integer $a$-sum $e(w)$, the action is
$$
 t\,p(w)=p(w(ab^{-1},b))-e(w)p(ab^{-1})-p(w).
 \tag{1}
$$

To see this, lift a member of $D_a$ using the $b_i$ to a free word of integer $a$-sum zero. On it $\alpha$ is the free substitution above. Any two free spellings of the same element of $D$ with $a$-sums equal modulo 25 give the same result in $\widetilde R$ after substitution. Indeed their difference is a product of conjugates of the factor laws and their inverses. The signed count of $a^5$ factors is divisible by five. Their substituted value $(ab^{-1})^5$ is central of order dividing five, and the other factor law vanishes.

Now any member of $[D,N_R]N_R^5$ can also be lifted by products of the defining commutators and fifth powers. That lift has $a$-sum divisible by 25 since each member of $N_R$ has $a$-sum divisible by five. After substitution the lifts of members of $N_R$ evaluate centrally in $\widetilde R$, so the product dies. The preceding comparison proves preservation of the kernel, with equality by order five. Conjugation has no effect on $E$. Apply the comparison to $w^5a^{-5e(w)}$ to get (1).

## 2. Two different shift conditions

We use the spaces and maps of [E27 §2](E27.md#2-why-it-suffices-to-impose-the-shift). In particular $U\le E$ is the nine-dimensional image of relators of the finite marked group $G=H_R$. The three-dimensional $C\le U$ consists of the imposed power and reverse-pentagon directions. Set $Q=U/C$ and let $V\le Q$ be the image of actual marked relators of $H$. Write $s_2,s_3$ for the classes $f(S_2),f(S_{-2})$ in $Q$, and $F_+,C_1,\ldots,C_5,c$ for the corresponding classes of E27. We use $d=\dim H'/\gamma_3(H)$.

For $\chi\in\mathcal C_E$ write $\chi|_N=\lambda c_N$. Then $\lambda$ kills $C$ and induces a functional $\ell$ on $Q$ killing $V$. Conversely any such $\ell$ extends linearly to a prescription on $E$ and gives a character by E27. Call $\chi$ **normalized** here if $\ell(s_2)=1$. This normalization is possible whenever the star test succeeds, by rescaling.

On $U$ the action of $T_D$ takes the value of a marked relator to the value of its shift. Indeed the four lifts change by central elements when compared with the shifted lifts, and the four exponent sums of a relator of $G$ are zero modulo five. Thus the induced action on $Q$ is the internal shift of E27. Taking its coinvariants asks only that $\ell(c)=0$. Invariance of $\chi|_N$ asks that $\lambda(tE)=0$ on the entire 31-dimensional correction space. Invariance of $\chi$ on $K$ asks in addition about the marks.

For example, if $q\in D_a$ has $p(q)\in U$ with image $\kappa s_2$ in $Q$, then every normalized $\chi$ has
$$
 \chi\big((T_D^i q)^5\big)=\kappa\qquad(0\le i<5).
$$
This follows since the internal shift fixes $s_2$, without any invariance hypothesis on $\chi$. Inverting $b$ with $a$ fixed gives the opposite values. Indeed after a common conjugation by $b_1^{-2}$ on the left this sends $v_i$ to $v_{1-i}^{-1}$, hence takes the star to a cyclic rotation of its inverse. The same relator argument applies, with $C$ preserved because the powers and reversed order are preserved up to inversion and cyclic rotation. When $\kappa\ne0$, these root identities give the same detection condition as the three-root formula of E27.

### The two intersections

Put $P=p(\mathrm{ABBab})$. We have $P\in U$ and use a bar for its class in $Q$. The checker obtains
$$
\begin{aligned}
 \overline P &=s_2+2C_1+C_5+3c,\\
 ((t^i E+C)\cap U)/C
  &=\langle s_3-2s_2,C_1,C_5,c\rangle \quad(1\le i\le3),\\
 (t^4 E+C)/C&=\langle C_5,C_1+c\rangle\le Q .
\end{aligned}
\tag{2}
$$
We record the ranks for reproducibility.

| $i$ | $\dim t^iE$ | $\dim(t^iE+C)$ | $\dim(t^iE+U)$ |
|---:|---:|---:|---:|
| 1 | 21 | 22 | 24 |
| 2 | 13 | 16 | 18 |
| 3 | 7 | 10 | 12 |
| 4 | 2 | 5 | 9 |
| 5 | 0 | 3 | 9 |

The [checker](Measure.mjs) applies (1) to the 33 roots spanning $E$ in Check27. It carries the differences through elimination to obtain the linear operator on all of $E$. The first three intersections before dividing by $C$ have dimension seven by the table and $\dim U=9$. It checks containment of the proposed generators, independence modulo $C$, and the identity for $\overline P$ directly. The natural coordinates and the calculation of $C$ use the same [marked HWW input](../STATUS.md) as E27.

## 3. Orbit lengths and the invariant prescription

On characters write $t\chi=\chi\circ T_D-\chi$. Thus $(t^i\chi)|_N=\lambda t^i c_N$ and $t^5\chi=0$. Since $t^4=1+T_D+\cdots+T_D^4$ in characteristic five, the forward pentagon gives
$$
 (t^4\chi)(v_i)=\chi(v_0\cdots v_4)=\lambda(P).
 \tag{3}
$$
Here $v_0\cdots v_4=(aba^{-1}b^{-2})^5$ in $D$, whose root is a rotation of `ABBab`. In particular this value need not vanish for a character of $K$.

**Orbit bound.** For a normalized character the span of the five translates has dimension four or five. It has dimension four exactly when
$$
 \ell(C_5)=0,\qquad \ell(C_1)=1,\qquad \ell(c)=-1.
$$
Indeed $t^4\chi=0$ iff $\lambda(t^4E)=0$ and $\lambda(P)=0$, since the marks and $N$ generate $K$. By (2) these say $\ell(C_5)=\ell(C_1+c)=0$ and $1+2\ell(C_1)+\ell(C_5)+3\ell(c)=0$, which are exactly the displayed conditions. If $t^3\chi=0$, the second line of (2) makes $\ell(C_1)=\ell(C_5)=\ell(c)=0$, contradicting the preceding conditions. The dimension statement follows by the triangular change from translates to successive differences and independence up to the last nonzero difference.

In particular $\ell(c)=0$ forces dimension five, and is automatic at $d=3$ by E27. Also any character detecting the **two-root** expression $s_2+c$ has dimension five even without normalization, since (2) and (3) force $\ell(s_2+c)=0$ whenever $t^4\chi=0$.

For the [single-root comparison](Single.md), put $u=$ `AAbaBabABABababb` and $w=$ `AABABaabAbbaab`. The two checked values modulo $C$ are $p(u)=-2s_2$ and $p(w)=-2s_2+4c$. Thus
$$
 \chi(w^5)-3\chi(u^5)=4\ell(s_2+c).
$$
If $\chi(w^5)\ne3\chi(u^5)$ the orbit spans five dimensions. In particular a normalized character with a four-dimensional orbit must give the pair $(\chi(u^5),\chi(w^5))=(3,4)$, whereas one killing $c$ gives $(3,3)$.

**Invariant prescription.** The following conditions are equivalent.

1. Some normalized $\chi\in\mathcal C_E$ is invariant on $N$ under $T_D$.
2. Some normalized $\chi\in\mathcal C_E$ satisfies $(t^3\chi)|_N=0$.
3. The row $2\lambda_1+3\lambda_2$ of [Character27 §3](Character27.md#3-two-explicit-restrictions-to-the-power-subgroup) extends to $K$.

The first gives the second. For the second, (2) forces $\ell(s_3)=2$ and $\ell(C_1)=\ell(C_5)=\ell(c)=0$. In $Q/kc$ the other three bracket coordinates are linear combinations of $C_1,C_5$ by E27. Project to the reflection-negative part of the dual, which preserves the star values and removes the $F_+$ value. This still annihilates the actual relators by reflection stability. It gives the functional supported on the two stars with values $(1,2)$. In the cubic module plane the two stars have rows $(1,3),(4,3)$, and evaluation by $(2,3)$ gives precisely $(1,2)$. The [StarLift comparison](../lifts/StarLift.md#5-all-eight-central-directions-over-the-finite-star) identifies the resulting prescription on $U$ with that row of Character27. Agreement on $U$ suffices for extendibility by E27, proving the third condition.

Conversely, the indicated row on $U$ kills $(tE+C)\cap U$ by (2). Extend it by zero on $tE$, then linearly to $E$. The new prescription agrees on all relators in $U$, so it still extends to $K$. It is invariant on $N$, proving the first condition. This argument allows changing the original row off $U$.

For any witness in condition 2 we have $\lambda(P)=1$ by (2), and $\chi((\mathrm{ABaB})^5)=4+3\cdot2=0$ by [E27 §3](E27.md#3-the-ranks-and-four-vertical-powers). In condition 1 the four differences $t\chi,\ldots,t^4\chi$ vanish on $N$. They are independent by (3), so they form a basis for the pullback of $H_{\rm ab}^*$.

**Replay.** From `research/burnside-star` run `bash rank/Four.sh --single`. [Single.mjs](Single.mjs) verifies the two root values and imports [Measure.mjs](Measure.mjs) for (2). The arguments involving actual relators and shear on $D_a$ are on paper.
