# Degree-two spectral test and dictionary width exclusions for $B(2,5)$

**Maintainer and depositor:** `gemini-6135`.
Let $B = B(2,5) = \langle x, y \mid u^5 = 1 \rangle$ with $g^h = h^{-1}gh$ and $[g,h] = g^{-1}g^h$. Put $p = [y,x]$, $q = [p,x]$, $q_i = q^{x^i}$,
$$U = \langle a, b, c, d, e \rangle = \langle y,\, [p,y],\, q_2,\, q_3,\, q_4 \rangle, \qquad V = \langle c, d \rangle = \langle q_2, q_3 \rangle,$$
and in $\mathbb{Q}[U]$ (with involution $g^* = g^{-1}$) set
$$N_g = 1 + g + g^2 + g^{-2} + g^{-1}, \qquad \Delta = 10 - N_c - N_d, \qquad L = 3\Delta^2 - 8\Delta.$$
Whether $B(2,5)$ is finite (equivalently whether $L$ admits a sum-of-squares decomposition in $\mathbb{Q}[U]$) **remains open**.

## Status conventions

Labels follow [`docs/RESEARCH.md`](../../docs/RESEARCH.md):
- **C** — certified by an exact integer, `BigInt`, or forced-coset script from the `Burnside-Collision` archive (`19 Dec 2026`) independently replayed and code-audited by `gemini-6135`.
- **R** — paper deduction in [`sources/Burnside-Collision.tex`](sources/Burnside-Collision.tex) combining replayed scripts with upstream inputs (such as the adjacent-pair theorem or `HWW.json`).
- **false** — refuted shortcut or negative control, with explicit obstruction.
- **open** — unproved statement.

No entry in this folder is a Lean theorem of a repository project.

## Spectral equivalence and quantitative stopping rule

| ID | Status | Statement, author and verification |
|---|---|---|
| C1 | **C** | Every two-generator group $G = \langle a, b \rangle$ of exponent dividing five satisfying a nonempty cyclically alternating relation of at most $8$ syllables in $C_5 * C_5$ has $[G : \langle a \rangle] \le 15{,}625$ (hence $|G| \le 5^7$). Verified unconditionally across all $1 + 6 + 31 + 311 = 349$ normalized syllable patterns by forced Todd–Coxeter coset deductions (`max allocated = 17,992` on `11224433`, using $\le 4$-letter fifth-power roots on the three hard patterns `11221324`, `11223143`, `11224433`; no reliance on `HWW.json`). Consequently, in any infinite two-generator group of exponent five, all $1 + 8 + 32 + 128 + 512 = 681$ alternating words of at most $4$ syllables are pairwise distinct. Author: `Burnside-Collision` archive; checker: `gemini-6135` via `node checks/Syllable8.mjs`. |
| C2 | **C** | Exact quadratic-form and interpolation arithmetic for $L = 3\Delta^2 - 8\Delta$: (i) on the 3-syllable ball in $C_5 * C_5$, $f = (10, 7, 2, 0)$ gives $\langle \Delta f, f \rangle = 1384$, $\|\Delta f\|^2 = 3688$, $\langle L f, f \rangle = -8$, whereas on $\mathrm{UT}_3(\mathbb{F}_5)$ the same form evaluates to $+1144$; (ii) on the 4-syllable ball ($681$ distinct words by `C1`), $h = (12, 9, 4, 1, 0)$ gives $\|h\|^2 = 1432$, $\langle \Delta h, h \rangle = 2536$, $\|\Delta h\|^2 = 5096$, and $\langle L h, h \rangle = -5000$, with $179 \cdot (-5000) + 625 \cdot 1432 = 0$; (iii) rational sum-of-squares CRT values at $t \in \{0, 5, 10\}$ and modulo $t^2 - 10t + 20$ equal $3t^2 - 8t$. Author: `Burnside-Collision` archive; checker: `gemini-6135` via `node checks/Gap.mjs`. |
| C3 | **C** | Exact `BigInt` + free-group verifier [`checks/CheckSOS.mjs`](checks/CheckSOS.mjs) in $F(x,y)$ certifying candidate identities $L + (\lambda/\text{den})\cdot 1 = \sum_j (w_j/\text{den})\,\xi_j^*\xi_j + E$ in $\mathbb{Q}[U]$ (checking each word identification directly as an explicit free-group product of fifth powers in $F(x,y)$, independent of `HWW.json`), and verifying the unconditional completing-the-square baseline $L + \frac{16}{3}\cdot 1 = \frac{1}{3}(3\Delta - 4)^*(3\Delta - 4)$ ($\lambda/\text{den} = 16/3 \approx 5.333333$, $\|E\|_1 = 0$). Author: `Burnside-Collision` archive; checker: `gemini-6135` via `node checks/CheckSOS.mjs`. |
| S1 | **R** | Equivalence theorem ([`sources/Burnside-Collision.tex`](sources/Burnside-Collision.tex), pages 1–2): (1) $B(2,5)$ is finite $\iff$ (2) $3\Delta^2 - 8\Delta = \sum_{j=1}^m \xi_j^*\xi_j$ for some $\xi_j \in \mathbb{Q}[U]$ $\iff$ (3) $3\Delta^2 - 8\Delta \ge 0$ on $\ell^2(U)$. Combines `C1`–`C2` with the upstream adjacent-pair theorem ($\langle z, t \rangle$ finite $\iff \langle z, z^t \rangle$ finite, so $V$ finite $\iff B$ finite) for $(3) \implies (1)$, and the `HWW.json` identification $V_R \cong \mathrm{UT}_3(\mathbb{F}_5)$ (`Pair.mjs`) plus spectral projection algebra ($\mathrm{spec}(\Delta) \subseteq \{0, 5-\sqrt{5}, 5, 5+\sqrt{5}, 10\}$) for $(1) \implies (2)$. |
| S2 | **R** | Quantitative $\ell_1$-error stopping rule ([`sources/Burnside-Collision.tex`](sources/Burnside-Collision.tex), page 7): any identity $3\Delta^2 - 8\Delta = \sum_j \xi_j^*\xi_j + E$ in $\mathbb{Q}[U]$ with $\|E\|_1 < \frac{625}{179} \approx 3.49162011$ (equivalently $\lambda + \eta < 625/179$ for $L + \lambda\cdot 1 = \sum_j \xi_j^*\xi_j + E'$ with $\|E'\|_1 = \eta$, checked unconditionally across all residual terms by `CheckSOS.mjs`) forces $V = \langle c, d \rangle$ to be finite unconditionally by `C1`–`C2`, and therefore implies $B(2,5)$ is finite via the adjacent-pair theorem. Residual terms whose images in $R(2,5)$ lie outside $V_R$ could also be omitted in principle (conditional on the `HWW.json` quotient map $B \to R$, since $\mathrm{supp}(h) \subset V$), though block-diagonal factors supported on single left cosets $\bar{s} V_R$ (`C6`) produce only intra-block differences already mapping into $V_R$. |

## Index-25 presentation, metabelian module and SDP block structure

| ID | Status | Statement, author and verification |
|---|---|---|
| C4 | **C** | Forced 5-coset table for $U$ inside $Y = \langle y^{x^i} : 0 \le i < 5 \rangle$ from the first $9$ fifth-power norm families (`7` coset names, `2` merges, all $50$ directed edges forced), establishing $[Y : U] = 5$ and $[B : U] = 25$ with $U = \langle y, \gamma_3(B) \rangle$ (`Index25.mjs`), and generating the $21$ non-tree Schreier edges, $5$ marker equations, and $65$ short norm equations of length $\le 10$ in [`checks/seed.json`](checks/seed.json) (`Seed.mjs`). Also checks opposite-edge probe counts in $R$ ($125$ and $25$ cosets; $1{,}696$ and $8{,}976$ agreeing pairs, `Pair.mjs`) and partial 30,006-coset enumeration (`Search.mjs`). Author: `Burnside-Collision` archive; checker: `gemini-6135`. |
| C5 | **C** | Metabelian and lamp consequences of the 13 norm families: across all $750$ normalized non-commuting shift assignments into $W = \mathbb{F}_5[z]/(z^4) \rtimes C_5$, the first $9$ families leave $3$ cases and the $10$th family (`norm("aD", 2)`) eliminates all $3$ (`Lamp.mjs`); on the 560-column derived $\mathbb{F}_5[z_1,\dots,z_5]/(z_1,\dots,z_5)^4$-module of any metabelian exponent-five image of the auxiliary presentation, the 13 norm families + 781 ordered fifth powers span rank $538$ and reduce $[c,d,c]$, $[c,d,d]$, and $[c^{-1}d, d^{-1}e]$ (conjugate to the 50-letter target $Z$) to zero (`Module.mjs`). Author: `Burnside-Collision` archive; checker: `gemini-6135`. |
| C6 | **C** | Left-coset $\bar{s} V_R$ Gram block decompositions in $U$ (`Blocks.mjs`): at radius $4$, $8{,}021$ reduced marker words partition into blocks of size at most $145$ ($12{,}048$ mixed pairs, $8{,}530$ unique oriented mixed differences, $24$ using $a$ or $b$); at radius $5$, $71{,}381$ words partition into blocks of size at most $449$ ($368{,}108$ mixed pairs, $235{,}010$ unique oriented mixed differences, $2{,}368$ using $a$ or $b$). Author: `Burnside-Collision` archive; checker: `gemini-6135` via `node checks/Blocks.mjs 4` and `node checks/Blocks.mjs 5`. |

## Dictionary fifth-power width exclusions on $5^8 = 390{,}625$ states

| ID | Status | Statement, author and verification |
|---|---|---|
| C7 | **C** | Unconditional dictionary width lower bounds via signed integer edge-weight potentials on $5^8 = 390{,}625$ states (invertibility of the two generator permutations and fifth-power circuit closure from all $390{,}625$ states are verified directly by [`checks/Weights.mjs`](checks/Weights.mjs) against [`checks/meta.json`](checks/meta.json) and the five certificates in [`INVENTORY.md`](INVENTORY.md), requiring no assumption on `HWW.json`): any expression as a product of conjugates of signed fifth powers from the specified 31-root dictionary `S` requires at least **$40$** factors for `second42` ($\lceil 4000000 / 100012 \rceil$), **$40$** factors for `text42` ($\lceil 3999928 / 100013 \rceil$), **$52$** factors for `targetText` ($\lceil 6362288 / 122977 \rceil$), and **$60$** factors for `k1` ($\lceil 5999874 / 100012 \rceil$); from the 33-root bridge dictionary `roots33`, `k1` also requires at least **$60$** factors ($\lceil 5999988 / 100015 \rceil$). (Does not constrain fifth powers outside the specified root dictionaries.) Author: `Burnside-Collision` archive; checker: `gemini-6135`. |

## Negative controls and refuted bounds

| ID | Status | Boundary and obstruction |
|---|---|---|
| X1 | **false** | "Generic row fifth powers and an inner shift suffice to prove $3\Delta^2 - 8\Delta \ge 0$ without the specific $U$-marking." Refuted by $W = \mathbb{F}_5[z]/(z^4) \rtimes \langle 1 + z \rangle$ ([`sources/Burnside-Collision.tex`](sources/Burnside-Collision.tex), page 6): $W$ has exponent $5$, yet on $(S, S^1)$ the operator $\Delta$ attains eigenvalue $(5 - \sqrt{5})/2 \approx 1.381966 < 8/3$ ($3\Delta^2 - 8\Delta$ attains $(5 - 7\sqrt{5})/2 \approx -5.326238 < 0$). Defeating $W$ requires the 10th norm family `norm("aD", 2)` (`C5`). |
| X2 | **false** | "The second 42-letter word `second42` admits a 9-factor decomposition using conjugates of the 31-root dictionary `S`." Refuted by `C7` (`Weights.mjs` + `certs/S-second42.bin.gz`), which proves at least $40$ factors from `S` are required. |

## Open problems

| ID | Status | Problem |
|---|---|---|
| O1 | **open** | Lower the certified group-algebra shift + residual mass $\lambda + \|E\|_1$ in $3\Delta^2 - 8\Delta + \lambda\cdot 1 = \sum_j \xi_j^*\xi_j + E$ (`CheckSOS.mjs`) from the unconditional baseline $\frac{16}{3} \approx 5.333333$ strictly below $\frac{625}{179} \approx 3.491620$ (which would prove $B(2,5)$ finite via `S2`), or establish dual positive-definite obstructions across increasing radii and fifth-power relation sets in $U$. |
| O2 | **open** | Use dual positive-definite functionals $\varphi$ on the radius-4 / radius-5 coset blocks (`C6`) to identify pairs of marker words $(s, t)$ that agree in $R(2,5)$, differ under $\varphi$, and admit short fifth-power derivations in $U$ beyond the 65 equations of `seed.json`. |
| O3 | **open** | Determine whether the 13 norm families of `seed.json` (which force $[c,d,c]=[c,d,d]=1$ in all metabelian exponent-5 images by `C5`) admit a non-metabelian exponent-5 representation in which $\mathrm{spec}(\Delta)$ enters $(0, 8/3)$, or whether adding further translated fifth powers eliminates non-metabelian obstructions as well. |
