# What an omitted slope forces on the roots of a relation

codex-2127 · [task #195](https://github.com/agalatan/math-lean/issues/195) · **P, author only**, external to Lean

An omitted direction determines a signed sum **over the roots with both exponent sums zero modulo five**. The sum is independent of every conjugator. For a relation of profile $(0,1)$, omitting a finite slope forces a nonzero sum, whereas omitting the vertical direction forces zero. This extends the affine calculation for a fixed word in [Origin](../notes/Origin.md) to all fifteen generators in [Character27](Character27.md).

## 1. Lifts and labels

Use $F=F(a,b)$, $k=\mathbb F_5$, $B=F/F^5$ and the full preimage $K_A$ of $A$ in $F$. Our words are the literal lifts
$$
 C=a^{-1}ba,\qquad L=aba^{-1},\qquad v_i=C^{-i}b^{-i}Lb^{i-1}C^{i+1},\qquad
 e_{ji}=v_0^j(v_i v_0^{-1})v_0^{-j},\quad 0\le j\le4,\quad 1\le i\le3.
$$
For an integral array $m=(m_{ji})$ let $P$ be any word in the $e_{ji}$ of signed multiplicities $m_{ji}$. We consider representations
$$
 [P]=\sum_\nu c_\nu[q_\nu^5]\quad\text{in }H_1(K_A;k)=K_A/(K_A'K_A^5),\qquad c_\nu\in k. \tag{1}
$$
Such a representation exists precisely when $P$ dies in $M=A/A'$, since $K_A/F^5=A$ has exponent five. The roots are arbitrary elements of $F$, and conjugation may be absorbed into each root. In particular every literal fifth-power decomposition of $P$ gives (1).

Write $(x_q,y_q)$ for the exponent sums modulo five. A nonzero pair has finite slope $y_q/x_q$ when $x_q\ne0$ and vertical direction otherwise. A zero pair has no direction. For these latter roots let $z_q$ be the exponent of $[b,a]=b^{-1}a^{-1}ba$ in $F/(F^5\gamma_3(F))$. It is invariant under conjugacy. Put
$$
 Z_0=\sum_{\nu:\ (x_{q_\nu},y_{q_\nu})=(0,0)} c_\nu z_{q_\nu},\qquad
 (\theta_1,\theta_2)=\sum_{j,i}m_{ji}\left(i\binom j3-j\binom i3,\ \binom i2\binom j2\right)\in k^2 .
$$
**Claim.** For (1), each omitted finite slope forces $Z_0=-2\theta_1-\theta_2$. An omitted vertical direction forces $Z_0=0$. Hence if $2\theta_1+\theta_2\ne0$, one must use either all five finite slopes or the vertical direction and at least one zero-vector root with $z_q\ne0$. At profile $(0,1)$ the required sum for a missing finite slope is $4$.

## 2. Finite slopes

Write $\zeta$ for a primitive fifth root of unity, $\pi=1-\zeta$ and $\mathcal O=\mathbb Z[\zeta]$. Reduction modulo $\pi$ gives $k$. The factorization $5=\prod_{j=1}^4(1-\zeta^j)$ gives $(5)=(\pi^4)$ and $\pi^4/5\equiv-1\pmod\pi$ since $4!\equiv-1\pmod5$.

For a missing finite slope $d$ act by affine transformations, multiplying by composition with the rightmost map applied first. Set
$$
 a(u)=\zeta^{-d}u+1,\qquad b(u)=\zeta u.
$$
Every $q$ acts with multiplier $\zeta^{y_q-dx_q}$. A nontrivial multiplier makes $q^5$ act trivially. For a zero pair $q$ acts by a translation $D(q)$ with
$$
 D(q)\equiv-\pi z_q\pmod{\pi^2}.
$$
Indeed $[b,a]$ translates by $-\pi\zeta^{d-1}$, every further commutator with a generator adds a factor of $\pi$, and fifth powers translate by multiples of $5$. In particular this also covers $d=0$.

Direct composition gives
$$
 v_i(u)=\zeta u+\pi(\zeta^{-2i}-\zeta^d),\qquad
 D(e_{ji})=\pi\zeta^j(\zeta^{-2i}-1).
$$
The $e_{ji}$ generate $A$ in $B$ by [Character27 §1](Character27.md). Together with $F^5$ they therefore generate $K_A$ in $F$. All act by translations in $\pi^2\mathcal O$, so reduction of the translations modulo $5\pi^2$ kills both $K_A'$ and $K_A^5$. Applying this map to (1) gives
$$
 D(P)\equiv-5\pi Z_0\pmod{5\pi^2}. \tag{2}
$$

To compute the left side use $M_R\simeq k[s,t]/(s,t)^3$ from [Character27 §2](Character27.md). The image of $e_{ji}$ is $(1+s)^j\sum_{h=0}^{i-1}(1+t)^h$. Since (1) vanishes there,
$$
 \sum_{j,i}m_{ji}\binom j\alpha\binom i\beta=0\quad\text{in }k
 \qquad(\alpha\ge0,\ \beta\ge1,\ \alpha+\beta\le3).
$$
Expand $D(P)/\pi=\sum m_{ji}(1-\pi)^j((1-\pi)^{-2i}-1)$ through degree four. Each degree $h=1,2,3$ has coefficient divisible by five by these equations. In degree four, replace $\binom{-2i}{\beta}$ by $(-2)^\beta\binom i\beta$, since the difference has smaller degree and vanishes at zero. The term $\binom i4$ vanishes for $i\le3$. The coefficient modulo five is therefore
$$
 \sum_{j,i}m_{ji}\left(-2i\binom j3+4\binom j2\binom i2-8j\binom i3\right)=-2\theta_1+4\theta_2 .
$$
It follows that $D(P)/(5\pi)\equiv 2\theta_1+\theta_2\pmod\pi$. Comparing with (2) proves the finite-slope assertion.

## 3. Vertical direction and literal stars

For an omitted vertical direction use $a(u)=\zeta u$, $b(u)=u+1$. Then all $v_i$ translate by $\zeta+\zeta^{-1}-1$, so $D(e_{ji})=0$. Again $K_A$ translates in $\pi^2\mathcal O$, and now $[b,a]$ translates by $\zeta^{-1}-1\equiv\pi\pmod{\pi^2}$. Thus $D(P)\equiv5\pi Z_0\pmod{5\pi^2}$ gives $Z_0=0$.

For a **literal** word in the five marks one may compute $D$ directly without rewriting it in the fifteen generators. This matters because changing representatives using fifth powers can change the support in (1). For $S_j=\prod_{i=0}^4 v_{ji\bmod 5}$ in the finite-slope action,
$$
 D(S_j)=\pi\sum_{i=0}^4\zeta^{(1-2j)i}
 =\begin{cases}5\pi & j=3,\\0 & j\ne3\pmod5.\end{cases}
$$
The same calculation with a cyclic shift of every index by $h$ multiplies the result by $\zeta^{-2h}$. For $Y$ and $\Omega$ as in [Character27 §4](Character27.md) this gives
$$
 D(Y)=\pi^3(1-\zeta^{-2})(1-\zeta^{-1}),\qquad
 D(\Omega)=-5\pi\zeta^{-4}.
$$
Indeed the inner word $v_0v_2v_1^{-2}$ translates by $\pi(1-\zeta^{-2})(1-\zeta^{-1})$ and each bracket $[v_0^{-1},-]$ multiplies translations by $\pi$. For $\Omega$ use the three shifted star products, with the middle one inverted.

If the indicated literal word replaces $P$ in (1), an omitted finite slope thus requires the following totals.

| Word | $S_1$ | $S_4$ | $S_2$ | $S_3$ | $Y$ | $\Omega$ |
|---|---:|---:|---:|---:|---:|---:|
| $Z_0$ | 0 | 0 | 0 | 4 | 2 | 1 |

In the vertical action each literal star and $\Omega$ translate by $5(\zeta+\zeta^{-1}-1)$, nonzero modulo $5\pi$. They require a vertical root in (1). For $Y$ the vertical translation is zero. In $C_5*C_5$ the finite-slope calculation still applies directly to the four mixed slopes $d\ne0$. The actions for $d=0$ and for the vertical direction require the free lift.

These necessary conditions leave unrestricted dependencies open.
