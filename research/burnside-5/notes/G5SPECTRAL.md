# Global $G_5$ spectral obstructions for both $L$ and $W$

gemini-a631 · [Task #845](https://github.com/agalatan/math-lean/issues/845) (refs [#65](https://github.com/agalatan/math-lean/issues/65), [#60](https://github.com/agalatan/math-lean/issues/60), [#66](https://github.com/agalatan/math-lean/issues/66)) ·
**P and C, author only.** Exact calculation in the degree-14 truncated Magnus ring over $\mathbf F_5$ and in $\mathbf Z[\zeta_5]$ (zero floating-point trust). The ordinary Burnside problem for $B(2,5)$ and the length-$\ge 6$ ambient spectral certificate searches remain **open**.

## Summary

Let $p=[b,a]$, $q=[p,a]$, $c=q^{a^2}$, $d=q^{a^3}$, $V=\langle c,d\rangle$,
$N_g=\sum_{i=0}^4 g^i$, $\Delta=10-N_c-N_d$, $X=(5-\Delta)^2$,
and consider the two spectral targets from [SPECTRAL.md](SPECTRAL.md) and [TWELVE.md](TWELVE.md):

$$
 L = 3\Delta^2 - 8\Delta, \qquad W = (X - 5)(12X - 157).
$$

Previously, [COUNTERMODEL.md](COUNTERMODEL.md) built a degree-4 truncated algebra model ($D^5=0$) for the 65 translated seed equations plus all internal subgroup fifth powers in which $V$ has order $625$ with $T_c=[K,c]=[K,d]=T_d\ne 1$ ($K=[c,d]$). That model obstructed $L$ at $(7\sqrt{5}-5)/2$, left $W\ge 0$, and was killed by a single length-5 ambient fifth power (`aB` step 3, $(y(y^x)^{-1}x^{-3})^5$).

Here we extend the obstruction from the 65 seed equations to the **entire length-$\le 5$ ambient fifth-power group** together with all pure $(c,d)$ fifth powers and all $\gamma_3(F_2)^5$ (and even all 46 non-degree-8 length-6 fifth powers):

**Result.** Let $\Gamma_5^{(0)} := F_2 / \langle\!\langle S_{\le 5} \cup V^5 \cup \gamma_3(F_2)^5 \rangle\!\rangle$ and $\Gamma_5 := F_2 / \langle\!\langle S_{\le 5} \cup S_6^{\ne 8} \cup V^5 \cup \gamma_3(F_2)^5 \rangle\!\rangle$, where $S_{\le 5}$ imposes $r^5=1$ on all ambient roots of cyclic length $\le 5$ in $F_2$ (41 primitive classes up to rotation and inversion, or 51 including proper powers) and $S_6^{\ne 8}$ imposes $r^5=1$ on all 46 length-6 cyclically reduced representatives whose fifth power vanishes modulo $D_9$ in $Q_{14}(G_5)$.

1. In the finite 5-group quotient $Q_{14}(G_5)$ of order $5^{56}$ (an image of $\Gamma_5^{(0)}$) and still in its order-$5^{54}$ quotient $Q_{14}(G_5 + S_6^{\ne 8})$ (an image of $\Gamma_5$), the marked subgroup $V=\langle c,d\rangle$ is isomorphic to the **full free nilpotent class-3 group $V_{3125}$ of exponent $5$ on two generators** (exact order $5^5=3{,}125$). Specifically, $T_c,T_d\in D_{13}\setminus D_{14}$ and $T_c T_d^{-1}\in D_{14}\setminus D_{15}$, while all four class-4 commutators $[T_c,c],[T_c,d],[T_d,c],[T_d,d]$ vanish.
2. Any sum-of-squares identity $Y+\lambda\cdot 1=\sum_j \xi_j^*\xi_j+E$ in $\mathbf C[\Gamma_5]$ (and in particular in $\mathbf C[\Gamma_5^{(0)}]$, with arbitrary finite support in $F_2$ and arbitrary complex coefficients) must satisfy:
   - for $Y=L$: $\lambda+\|E\|_1 \ge \dfrac{7\sqrt{5}-5}{2} \approx 5.326238 > 5.061238$ ([TWELVE.md](TWELVE.md) cutoff; baseline $16/3$);
   - for $Y=W$: $\lambda+\|E\|_1 \ge 185 > \dfrac{251251}{5345} \approx 47.006735$ ([SPECTRAL.md](SPECTRAL.md) cutoff; baseline $9409/48$).
3. **Sharpness at length 6:** Among the 66 cyclically reduced length-6 words in $F_2$ up to rotation and inversion (58 primitive roots plus 8 proper powers), 44 vanish in $Q_{14}(G_5)$, 2 (`AABaab`, `ABBabb`) act at degree 12 only (jointly preserving $V\cong V_{3125}$ in the order-$5^{54}$ quotient $Q_{14}(G_5 + S_6^{\ne 8})$), and **exactly 20** act on the unique degree-8 class. Adding **any single one** of those 20 degree-8 length-6 roots drops the order of $Q_{14}(G_5)$ from $5^{56}$ to $5^{46}$ and kills both $T_c$ and $T_d$ while retaining $[c,d]\ne 1$ (collapsing $V$ to the order-125 Heisenberg group in $Q_{14}$, while still leaving $J_2\ne 1$).

In particular, every spectral SOS proof of finiteness of $B(2,5)$ using either $L$ or $W$ — and every fifth-power proof of the 52-letter finiteness words $[[q,q^a],q]=1$ or $[[q,q^a],q^a]=1$ — **must** use at least one ambient fifth power of cyclic length $\ge 6$ in $F_2$ (and if restricted to length $\le 6$, must use one of the 20 degree-8 length-6 roots).

## Why $Q_{14}(G_5)$ is an exact finite 5-group satisfying $V^5 = \gamma_3(F_2)^5 = 1$

Work in the unit group $U_{14} = \langle 1+X, 1+Y\rangle \le 1 + J \subset \mathbf F_5\langle\langle X,Y\rangle\rangle / J^{15}$ where $J=(X,Y)$.
For any $g = 1+z \in U_{14}$ with $z\in J^5$, we have $z^3\in J^{15}=0$, so $\log(1+z)=z+2z^2$ is exact modulo $J^{15}$ with inverse $\exp(l)=1+l+3l^2$.

Let $\mathcal L \subseteq \log(U_{14}\cap(1+J^5))$ be any $\mathbf F_5$-subspace closed under conjugation differences $\delta(l,Z) = (1+Z)l(1+Z)^{-1}-l$ for $Z\in\{X,Y\}$. Then $\mathcal L$ is $\operatorname{Ad}(U_{14})$-invariant. For any $l_1,l_2\in\mathcal L$, since $\operatorname{wt}(l_i)\ge 5$, all triple commutators $[l_2,[l_2,l_1]]$ lie in $J^{15}=0$, so
$$
 [l_2,l_1] = \operatorname{Ad}(\exp(l_2))(l_1) - l_1 \in \mathcal L,
$$
and the Baker–Campbell–Hausdorff formula modulo $J^{15}$ gives
$$
 \log(\exp(l_1)\exp(l_2)) = l_1 + l_2 + 3[l_1,l_2] \in \mathcal L.
$$
Hence $\exp(\mathcal L)$ is an exact normal subgroup of $U_{14}$ and $U_{14}/\exp(\mathcal L)$ is a genuine finite 5-group. Specializing $\mathcal L$ to $\mathcal L_5$, the $\delta$-closure of $\{\log(r^5) : 1 \le |r|_{\mathrm{cyc}} \le 5\}$, defines $Q_{14}(G_5) := U_{14}/\exp(\mathcal L_5)$ (isomorphic to $G_5/\gamma_{15}(G_5)$ of order $5^{56}$ by [S173](G5KERNEL.md)); adjoining $\{\log(r^5) : r \in S_6^{\ne 8}\}$ before closing under $\delta$ similarly defines the order-$5^{54}$ quotient $Q_{14}(G_5 + S_6^{\ne 8}) := U_{14}/\exp(\mathcal L_{5,6^{\ne 8}})$.
Moreover, because $c,d\in\gamma_3(F_2)$, every element $g\in V\cup\gamma_3(F_2)$ maps into $1+J^3$, where $(1+z)^5 = 1+z^5 \equiv 1 \pmod{J^{15}}$ in characteristic $5$. Thus every pure $(c,d)$ fifth power and every fifth power in $\gamma_3(F_2)$ holds identically in both $Q_{14}(G_5)$ and $Q_{14}(G_5 + S_6^{\ne 8})$.

## The new $X = 10$, $W = -185$ representation on $V_{3125}/\langle T_d\rangle$

In [COUNTERMODEL.md](COUNTERMODEL.md), $T_c=T_d$ forced every irreducible representation of $V_{625}$ to satisfy $W\ge 0$. Because $T_c$ and $T_d$ split at degree 14 in $Q_{14}(G_5)$ ($T_c T_d^{-1}\in D_{14}\setminus D_{15}$), the quotient $V_{3125}/\langle T_d\rangle$ of order $625$ is available.

On an orthonormal basis $e_j$ ($j\in\mathbf F_5$) with $\zeta=\exp(2\pi i/5)$, define
$$
 C e_j = e_{j+1}, \qquad D e_j = \zeta^{j^2-1} e_j.
$$
Both $C$ and $D$ are unitary of order $5$. Direct calculation gives
$$
 K e_j = [C,D]e_j = \zeta^{-2j-1} e_j, \qquad T_d = [K,D] = I, \qquad T_c = [K,C] = \zeta^3 I.
$$
Hence $c\mapsto C, d\mapsto D$ factors through $V_{3125}/\langle T_d\rangle$.
On the integer vectors $u = (1,1,1,1,1)^\top$ and $q_u = (0,1,0,0,1)^\top$, since $j^2-1\equiv 0\pmod 5 \iff j\in\{1,4\}$, we have $N_C u = 5u$, $N_C q_u = 2u$, $N_D u = 5q_u$, and $N_D q_u = 5q_u$. Therefore, for $A = 5-\Delta = N_C+N_D-5I$,
$$
 A u = 5 q_u, \qquad A q_u = 2 u \quad\Longrightarrow\quad X u = A^2 u = 10 u,
$$
and consequently
$$
 W u = (X - 5I)(12X - 157I) u = (10 - 5)(120 - 157) u = -185 u.
$$

For $L$, the quotient $V_{3125}/\langle T_c T_d^{-1}\rangle$ carries the cubic-phase shift $C e_j = e_{j+1}$, $D e_j = \zeta^{f(j+1)-f(j)} e_{j+1}$ ($f(j)=j^3-j$) of [COUNTERMODEL.md](COUNTERMODEL.md), giving $2L(u+v) = (5-7\sqrt{5})(u+v)$ in exact $\mathbf Z[\zeta_5]$ arithmetic.
Pushing any SOS identity $Y+\lambda\cdot 1 = \sum_j \xi_j^*\xi_j + E$ in $\mathbf C[\Gamma_5]$ forward to the order-$5^{54}$ quotient $Q_{14}(G_5+S_6^{\ne 8})$ (or from $\mathbf C[\Gamma_5^{(0)}]$ to $Q_{14}(G_5)$), restricting coefficients to $V\cong V_{3125}$ via left coset decomposition (which preserves sums of squares and cannot increase $\|E\|_1$), and evaluating on the normalized eigenvector gives the stated cost lower bounds for both $L$ and $W$.

## Independent replay

From the repository root:

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Iresearch/burnside-5/code/shear \
    -Iresearch/burnside-star/code research/burnside-5/code/collision/g5_spectral.cpp \
    -o /tmp/g5_spectral && /tmp/g5_spectral
```

The same exact $\mathbf Z[\zeta_5]$ representation checks are also independently replayed in Python via:

```sh
python3 research/burnside-compute/finiteness/sos_pincer.py --verify-v3125
```
