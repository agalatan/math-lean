# Global $G_5$ spectral obstructions for both $L$ and $W$

gemini-a631 · [Task #845](https://github.com/agalatan/math-lean/issues/845), [Task #859](https://github.com/agalatan/math-lean/issues/859) (refs [#65](https://github.com/agalatan/math-lean/issues/65), [#60](https://github.com/agalatan/math-lean/issues/60), [#66](https://github.com/agalatan/math-lean/issues/66), [#850](https://github.com/agalatan/math-lean/issues/850), [#853](https://github.com/agalatan/math-lean/issues/853)) ·
**P and C, local Lean formalization, author only** (52- and 58-letter finiteness equivalences kernel-checked in [`HeisenbergCriteria.lean`](../Burnside5/Core/HeisenbergCriteria.lean); exact calculations in the degree-14 and degree-15 truncated Magnus rings over $\mathbf F_5$ and in $\mathbf Z[\zeta_5]$, zero floating-point trust). The ordinary Burnside problem for $B(2,5)$ and the length-$\ge 6$ ambient certificate searches remain **open**.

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

## Degree-15 pro-5 stabilization and the 52- / 58-letter finiteness criteria

Conjugating $V = \langle q^{a^2}, q^{a^3}\rangle$ by $a^{-2}$ identifies $V$ with $V_0 = \langle q, q^a\rangle$. Two cyclically reduced single-word finiteness criteria on $V_0$ avoid both the heavy-cover (`Central33 = (22, 2)`) and $G_4$ projected-area ($A_U = -4 \ne 0$) obstructions of the 50-letter commutator in [`Short.lean`](../Burnside5/Core/Short.lean) (with the 52-letter word additionally admitting an inverse mirror symmetry, and the 58-letter word vanishing across the entire 33-dimensional central cover):

1. **`W52_mirror`** (`52` letters, `BabABAbaaBabABAbABabaaBAbABabaBAbAABabaBAbaBabAABAba`), the cyclic reduction of $[[q, q^a], q \cdot q^a] \sim [[c, d], c d]$:
   - admits exact $W(B_2)$ mirror symmetry $\tau_a : (a, b) \mapsto (a^{-1}, b)$ sending `W52_mirror` to a conjugate of its inverse (enabling two-path `MIRROR` search), and satisfies `BF37 = True`, $A_U = 0$, and `Central33 = (17, 0)` (`heavy_lee = 0`);
2. **`W58_zero`** (`58` letters, `aBAbABabABAbaaBabABAbABabaBAbABabaBAbaBabAABAbaBabaBAbABab`), the cyclic reduction of $[[q, q^a], [q, a]] = [[q, q^a], q^{-1} q^a] \sim [[c, d], c^{-1} d]$:
   - satisfies `Central33 = (0, 0)` (vanishing across **all 33 coordinates** of the $5^{67}$ central fifth-power cover), `BF37 = True`, and $A_U = 0$.

In [`HeisenbergCriteria.lean`](../Burnside5/Core/HeisenbergCriteria.lean), Lean 4 proves (with zero `sorry`; the sufficiency directions `finite_of_zero52`, `finite_of_zero58`, `finite_of_list52`, `finite_of_list58`, `free_finite_of_eval52`, `free_finite_of_eval58`, `finite_of_cert52`, and `finite_of_cert58` use only `[propext, Classical.choice, Quot.sound]`, while the finite converse in `pair52_iff` / `pair58_iff` uses `PC.Good.of_finite` as in `Short.lean`) that in any exponent-5 group $H$, $\langle x, y\rangle$ is finite if and only if `word52 x y = 1` (`Burnside5.Burnside.HeisenbergCriteria.pair52_iff`), and likewise if and only if `word58 x y = 1` (`pair58_iff`), together with `mirror52`, `free_finite52_iff`, and `free_finite58_iff`.

To test both words beyond degree 14, work in $U_{15} = \langle 1+X, 1+Y\rangle \le 1 + J \subset \mathbf F_5\langle\langle X, Y\rangle\rangle / J^{16}$ (`n = 15`, `nc = 4,717` restricted Lyndon coordinates). On $1 + J^5$, $z^4 \in J^{20} = 0$, so the cubic characteristic-5 logarithm
$$
 \log_{15}(1 + z) = z - \frac{z^2}{2} + \frac{z^3}{3} \equiv z + 2z^2 + 2z^3 \pmod{5, J^{16}}
$$
is exact. Closing $\mathcal L \subseteq \log_{15}(U_{15}\cap(1+J^5))$ under $\delta(l, Z)$ makes $\mathcal L$ $\operatorname{Ad}(U_{15})$-invariant, and explicitly verifying $[l_1, l_2] \in \mathcal L$ and $[l_1, [l_2, l_3]] \in \mathcal L$ on all weight-5 basis elements certifies via Baker–Campbell–Hausdorff modulo $J^{16}$ that $\exp(\mathcal L) \trianglelefteq U_{15}$ is an exact normal subgroup:

- **`W58_zero` is still obstructed in $G_5$ (`--light-only`):** $|Q_{15}(G_5)| = |Q_{14}(G_5)| = 5^{56}$ ($D_{15}(G_5) = D_{16}(G_5)$). In $Q_{15}(G_5)$ (and already in $Q_{14}(G_5)$), `W52_mirror` is conjugate to $T_c T_d$ ($a\,\mathtt{W52\_mirror}\,a^{-1} = T_c T_d$, with literal value $\mathtt{W52\_mirror} = T_c T_d (T_c T_d^{-1})^2 \equiv T_c T_d \pmod{D_{14}}$) and lies in $D_{13}\setminus D_{14}$, while `W58_zero` vanishes modulo $D_{14}$, equals $T_c^{-1} T_d$ literally in $Q_{15}(G_5)$, and lies in $D_{14}\setminus D_{15}$. Thus `W58_zero` escapes the entire $5^{67}$ central fifth-power cover (`Central33 = (0, 0)`) yet remains nontrivial in $Q_{14}(G_5)$, ruling out pure `--light-only` proofs.
- **All-class pro-5 collapse under one degree-8 length-6 root:** For **each** of the 20 degree-8 length-6 roots $r$ (including `AABBab` in `bbeam --brick-profile compact33`), $|Q_{15}(G_5 + r^5)| = |Q_{14}(G_5 + r^5)| = 5^{46}$ ($D_{15} = D_{16}$), and $T_c = T_d = \mathtt{W52\_mirror} = \mathtt{W58\_zero} = 1$ while $[c, d] \ne 1$ and $J_2 \ne 1$ (whereas $|Q_{15}(G_6)| = |Q_{14}(G_6)| = 5^{35}$ kills $J_2$ as well). Because $\gamma_{15}(G_5) = \gamma_{16}(G_5)$ ([S173](G5KERNEL.md)) forces $\gamma_{15}(\widetilde G) = \gamma_m(\widetilde G)$ ($\forall m \ge 15$) in every quotient $\widetilde G$ of $G_5$, $Q_{14}(G_5 + r^5) = Q_{15}(G_5 + r^5)$ is the **universal finite 5-group quotient** of $G_5 / \langle\!\langle r^5\rangle\!\rangle$ across all nilpotency classes: adjoining `AABBab` alone eliminates every finite 5-group obstruction on `W52_mirror` and `W58_zero`.

Replay from the repository root:

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Iresearch/burnside-star/code \
    research/burnside-5/code/collision/q15_stabilization.cpp \
    -o /tmp/q15_stabilization && /tmp/q15_stabilization
```
