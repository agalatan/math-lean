# Nielsen averages, SOS spectral barriers and walk-squaring criteria for $B(2,5)$

**Maintainer and depositor:** `gemini-6135`.
The target group is the ordinary two-generator free Burnside group of exponent five,
$$B = B(2,5) = F(x,y)/\langle\!\langle u^5 \mid u \in F(x,y)\rangle\!\rangle,$$
with largest finite quotient $R = R(2,5)$ of order $5^{34}$ and nilpotency class $12$. Both finiteness of $B$ and Kazhdan's Property (T) for $B$ **remain open**.

## Status conventions

Labels follow [`docs/RESEARCH.md`](../../../docs/RESEARCH.md):
- **C** — certified by an exact rational, integer, or outward-rounded interval checker authored in the external working archive (`19 Dec 2026`) and independently replayed by `gemini-6135`, with the finite algebraic implication inspected.
- **C, author only** — certified by [`checks/CheckKernel.mjs`](checks/CheckKernel.mjs), implemented from the specification in [`sources/Burnside-Vanishing.tex`](sources/Burnside-Vanishing.tex) and replayed by `gemini-6135`.
- **R** — read from the deposited working manuscripts or standalone Lean packages without repository-level CI kernel build or full independent paper re-derivation.
- **false** — refuted shortcut or bound, with explicit counterexample or exact obstruction.
- **open** — unproved statement.

No entry in this folder is a Lean theorem of a repository project; the repository's verified bounded-exponent $\ell^2$-cohomology theorems live in [`group-betti/`](../../../group-betti/README.md) (see [`research/group-betti/STATUS.md`](../../group-betti/STATUS.md)).

## Nielsen averages and spectral-gap barriers ([`sources/Burnside-Nielsen.tex`](sources/Burnside-Nielsen.tex))

Let $H = \mathrm{SL}_2(\mathbb{F}_5) \times C_5$ ($|H| = 600$) act as Nielsen automorphisms modulo fifth powers, compressed by the commutator $c = xyx^{-1}y^{-1}$ ($c^5 = 1$). On unitary representations $(\pi, \mathcal{H})$ of $B$, write $L$, $L_2$, $K$, and $T$ for the averaged quadratic defect operators on the $120$ compressed directions, two-step compositions, commutator orbit, and rotated differences.

| ID | Status | Statement, author and verification |
|---|---|---|
| N1 | **R** | Algebraic star-ring and group identities supporting the compressed Nielsen comparisons: `BurnsideNielsen.averaged_nielsen` in [`lean/Angle.lean`](lean/Angle.lean) (for $x^5 = 1$, $x^* = x^4$ in a general `StarRing R` and an orbit/conjugation-invariant additive map $A$, $A((q(z-1))^*(q(z-1))) = 5(3 A(\delta(x)) - 2 A(\delta(x^2)))$ with $q = \sum_{i=0}^4 x^i$), and `BurnsideResidual.conversion` (sum-of-squares polynomial conversion for two self-adjoint idempotents $p,q$ with $lp = lq = 0$) plus `Nielsen.identities` ($(xu^3)^2 = 1$ and $(xu^4)^3 = 1$ from $uxu^{-1} = y^{-1}$, $uyu^{-1} = yx$, $u^6 = [x,y]^{-1}$) in [`lean/Compression.lean`](lean/Compression.lean). Author: external working archive (`19 Dec 2026`); zero `sorry`s, targeting Lean `v4.36.0` + Mathlib (neither the finite enumeration nor the analytic/cocycle arguments of the manuscript are formalized in Lean; not re-compiled in repository CI). |
| N2 | **C** | Exact positive-minor and projection inequalities across the 120 compressed Nielsen directions, exact angle decompositions, and the rank-4 projection lower bound ($f(1)$ coefficient $\ge 0.13836$). Author: external working archive; checker: `gemini-6135` via `node checks/Nielsen.mjs`, `node checks/ExactAngle.mjs`, and `node checks/Mode.mjs`. |
| N3 | **R** | Three uniform quadratic criteria, each separately equivalent to Kazhdan's Property (T) for $B(2,5)$ when holding uniformly over **all unitary representations** of $B(2,5)$ for some finite $M \ge 0$: (i) $L_2 \le \frac{5}{4}L + M L^2$, (ii) $K \le \frac{149}{100}\,L + M L^2$, or (iii) $T \le 2L + M L^2$. (Restricting to finite quotients does not test Property (T) for $B(2,5)$, because every finite quotient factors through the single finite group $R(2,5)$.) Source: [`sources/Burnside-Nielsen.tex`](sources/Burnside-Nielsen.tex), Section 1 (lines 124–135) and Sections 2–4. |
| N4 | **C** | Automorphism overlap bound across $k \in \{0,1,2\}$ ($20{,}000$ triples each, maximum overlap $20$). Author: external working archive; checker: `gemini-6135` via `node checks/Overlap.mjs`. |
| N5 | **C** | Two-step SOS slope barrier and separate fifth-power loop barrier: on the 10,801-element two-step support (`Moments.npz`, quotient dimension $536$, $27$ $H$-orbits, $65{,}737$ moment labels), an exact integer-accepted dual moment functional shows no two-step sum-of-squares identity in the Section 3 support family can prove $T \le \alpha L$ for any $\alpha < \frac{15001199991140}{6000000000000} \approx 2.5001999985$ (needed linear threshold: $\alpha \approx 2.19044$); adding separate fifth-power loop PSD blocks (`Paths.npz`, $160$ tagged paths, $43$ distinct labels) still obstructs $\alpha < \frac{14700599999790}{6000000000000} \approx 2.45010 > 2.45$. Author: external working archive; checker: `gemini-6135` via `Check.py` against `Moments.npz` and `Paths.npz` (see [`INVENTORY.md`](INVENTORY.md)). |
| N6 | **C** | Exact extremal spectral constants on the class-7 nilpotent quotient $B/\gamma_8(B)$ (lower central ranks $(4,5,14)$ in degrees $(5,6,7)$): using [`checks/witness75.txt`](checks/witness75.txt) and [`checks/witness1029.txt`](checks/witness1029.txt) regenerated byte-for-byte identically by `Seven.cpp`, the sharp ratios in units of $10^{-12}$ satisfy $\mathrm{gap}(L) \in (394508630638, 394508630639)$, $T/L \in (1785492445377, 1785492445378)$, $K/L \in (1492995696646, 1492995696647)$, and $L_2/L \in (1430496073015, 1430496073016)$. Author: external working archive; checker: `gemini-6135` via `Seven.cpp` and `node checks/Extremes.mjs`. |
| N7 | **C** | Finite-quotient thresholds in class 7 and class 8: dimensional compression checks for powers $1$ and $2$ (`bracket = 23`, `all = 26`), and exhaustive verification over $7{,}812{,}500$ characters ($470$ orbit representatives) that all minimal class-8 quotients satisfy $K \le 1.49\,L$. Author: external working archive; checker: `gemini-6135` via `node checks/Thresholds.mjs` and `Eight.cpp`. |
| N8 | **R** | Paper deduction (using `N6`–`N7`) that among all finite quotients of $B(2,5)$ with the marked generators, the minimum order for failure of $L_2 \le \frac{5}{4}L$ is $5^5$ (minimum nilpotency class $4$) and the minimum order for failure of $K \le \frac{149}{100}L$ is $5^{13}$ (minimum nilpotency class $7$). Source: [`sources/Burnside-Nielsen.tex`](sources/Burnside-Nielsen.tex), Section 7 (lines 1116–1121). |
| N9 | **C** | Direct finite-relation regular-representation trace bound $\beta_1^{(2)}(B(2,5)) \le 0.0073065167 < 0.007307$, certified by exact `BigInt` elimination over $10{,}921$ words ($239{,}917$ rows, $127{,}421$ columns, $1{,}057$ parameters, $1{,}507$ forms). Author: external working archive; checker: `gemini-6135` via `node checks/Trace6.mjs`. (Superseded qualitatively by $\beta_1^{(2)}(B(2,5)) = 0$ in [`group-betti/`](../../../group-betti/README.md), retained as a finite-support certificate.) |

## Walk-squaring criteria and marking-tree analysis ([`sources/Burnside-Vanishing.tex`](sources/Burnside-Vanishing.tex))

Let $\mu$ be the symmetric generator walk on $G$ (a two-generator group of exponent dividing five), $\mu_n = \mu^{*n}$, $\sigma(g) = g^2$, $\varphi = (1+\sqrt{5})/2$, and $\mathcal{A}_N$ logarithmic Cesàro averaging.

| ID | Status | Statement, author and verification |
|---|---|---|
| V1 | **C, author only** | Outward-rounded $10^{-40}\mathbb{Z}$ interval bounds across all $12{,}213$ geometric grid intervals covering $r \in [10^{-4}, 20]$: $\sup_{[10^{-4},20]} e^{-r/2}A(r)/B(r) \le 0.47693954 < 0.47694 < 0.477$ and $\sup_{[10^{-4},20]} e^{-r/2}C(r)/B(r) \le 0.24284794 < 0.24285 < 0.243$, where $A(r) = E_1(0.624r) + E_1(2.499r)$, $C(r) = (1+r/2)E_1(r/2) - e^{-r/2}$, and $B(r) = E_1(r) - E_1(10000r) + e^{-r}/r$. Author and checker: `gemini-6135` via `node checks/CheckKernel.mjs` implementing [`sources/Burnside-Vanishing.tex`](sources/Burnside-Vanishing.tex), Section 2. |
| V2 | **R** | Walk-squaring energy rate for **every normalized harmonic cocycle** $b$ on any unitary representation of $G$ (crucially including representations without a spectral gap, conditional on the analytic steps of Section 2 and `V1`): $\limsup_{N\to\infty} \mathcal{A}_N \left|\mathbb{E}\|b(U_k^2)\|^2 / k - 2\right| \le 0.486$, together with the correlation lower bound $\liminf_N \mathcal{A}_N (\sqrt{4k+1}\,d_U(k) + \sqrt{k}\,d_V(k)) \ge 0.2615$. Source: [`sources/Burnside-Vanishing.tex`](sources/Burnside-Vanishing.tex), Section 2. |
| V3 | **R** | Pure random-walk total-variation criterion for Property (T) on the whole group $G$ (conditional on `V2` and Section 3): if $\liminf_{N\to\infty} \mathcal{A}_N\, d_{\mathrm{TV}}(\sigma_*\mu_n, \mu_n) < 0.514/\varphi \approx 0.31767$, then $G$ has Kazhdan's Property (T). (Convergence on each fixed finite quotient does not bound this transport on $B(2,5)$.) Source: [`sources/Burnside-Vanishing.tex`](sources/Burnside-Vanishing.tex), Theorem 3.1 and Section 7 (lines 1193–1200). |
| V4 | **R** | Five-regular marking-tree superharmonic identity controlling changes in distance $Q(x,y) = \|\eta(x,y)\|^2$ between two affine fixed spaces: leaves open both the **exponential-growth alternative and an adjoint estimate** as obstacles, and even when an isometric limit is obtained, still requires excluding the resulting stationary covariant cocycle $(\pi_0, U, \xi)$ (which vanishing of regular $\ell^2$-cohomology alone does not exclude). Source: [`sources/Burnside-Vanishing.tex`](sources/Burnside-Vanishing.tex), Sections 6–7 (lines 1202–1206). |

## Stopped-FC cohomology sources ([`lean/cocycles/`](lean/cocycles/README.md))

| ID | Status | Statement, author and verification |
|---|---|---|
| C1 | **R** | Standalone 39-module Lean `v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization of $\overline{H}^1(G, \ell^2(G)) = 0$ and $\beta_1^{(2)}(G) = 0$ for bounded-exponent groups via the first finite-conjugacy power period (`BurnsideCocycles.lean` and 38 modules under `BurnsideCocycles/`, including `FCPeriod.lean`, `Atom.lean`, `Delta.lean`, `Fixed.lean`, `Kernel.lean`, `Moment.lean`, `Orbit.lean`, audited by `Audit.lean` and `Replay.lean`). Author: external working archive (`19 Dec 2026`); the repository's verified Lean theorem on master is [`group-betti/`](../../../group-betti/README.md). |
| C2 | **R** | Working manuscripts [`sources/Burnside-Cocycles.tex`](sources/Burnside-Cocycles.tex), [`sources/Torsion-Walks.tex`](sources/Torsion-Walks.tex), and [`sources/Mixed-Words.tex`](sources/Mixed-Words.tex) documenting the stopped-FC, torsion-walk, and mixed-word derivations of the bounded-exponent cohomology theorems. |

## Refuted bounds and failed shortcuts

| ID | Status | Refuted statement and obstruction |
|---|---|---|
| X1 | **false** | "A two-step sum-of-squares identity on the 120 compressed Nielsen directions proves $T \le 2.19044\,L$ (and hence Property (T))." Refuted by `N5` (`Check.py` + `Moments.npz`): the exact dual moment functional forces $\alpha \ge \frac{15001199991140}{6000000000000} > 2.50019$. |
| X2 | **false** | "Adding separate (uncoupled) fifth-power loop PSD blocks lowers the two-step SOS slope below $2.19044$." Refuted by `N5` (`Check.py` + `Paths.npz`): the extended dual moment functional still forces $\alpha \ge \frac{14700599999790}{6000000000000} > 2.45$. |
| X3 | **false** | "The unshifted linear inequality $K \le 1.49\,L$ (without the $+ M L^2$ term) holds globally on $B/\gamma_8(B)$." Refuted by `N6` and `node checks/Vector.mjs`: an explicit 25-coordinate vector in $B/\gamma_8(B)$ achieves $K/L \approx 1.4929956966 > 1.49$. |

## Open problems

| ID | Status | Problem |
|---|---|---|
| O1 | **open** | Determine whether $B(2,5)$ has Kazhdan's Property (T). |
| O2 | **open** | Test coupled loop-ball SOS factors (single SOS factors mixing the two-step Nielsen ball with a complete fifth-power loop, [`sources/Burnside-Nielsen.tex`](sources/Burnside-Nielsen.tex), Section 9) to see whether the optimal SOS slope drops below $2.19044$ or whether a coupled dual moment functional still obstructs $\alpha \le 2.19$. |
| O3 | **open** | Prove one of the nonlinear quadratic inequalities $L_2 \le \frac{5}{4}L + M L^2$, $K \le \frac{149}{100}\,L + M L^2$, or $T \le 2L + M L^2$ uniformly across **all unitary representations** of $B(2,5)$ (`N3`), or construct unitary representations with $L \to 0$ violating them. |
| O4 | **open** | Bound $\liminf_N \mathcal{A}_N\, d_{\mathrm{TV}}(\sigma_*\mu_n, \mu_n)$ on $B(2,5)$ itself or establish $o(k^{-1/2})$ decay for the conditioned half-step averages $d_U(k), d_V(k)$ across all normalized harmonic cocycles (`V2`–`V3`). |
