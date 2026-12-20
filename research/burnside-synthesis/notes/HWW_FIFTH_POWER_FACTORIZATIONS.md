# Constructive Fifth-Power Factorizations and Free-Group Obstructions Across All 561 Havas–Wall–Wamsley $R(2,5)$ Commutator Relations

Author: `gemini-6135` · Issue: `#170` · Date: `2026-12-20`

## 1. Overview and Exact Trust Boundary

The Havas–Wall–Wamsley (1974) polycyclic presentation of the two-generator restricted Burnside group $R(2,5)$ of exponent five (`|R(2,5)| = 5^{34}`, nilpotency class `12`; encoded in [`../../burnside-5/Burnside5/Core/HWWData.lean`](../../burnside-5/Burnside5/Core/HWWData.lean)) consists of `34` left-normed/iterated commutator generators $a_1 = x$, $a_2 = y$, $a_3 = [a_2, a_1], \dots, a_{34} = [a_{33}, a_1]$ of weights `1..12` (free-group lengths `1` up to `4,764` for $a_{34}$), subject to:

- **`34` power relations** $w_k(x, y)^5 = 1$ ($1 \le k \le 34$), and
- **`561` commutator relations** $R_{j, i}(x, y) := [w_j(x, y), w_i(x, y)] \cdot \mathrm{RHS}_{j, i}(x, y)^{-1} = 1$ ($1 \le i < j \le 34$).

Every relation $R_{j, i}(x, y)$ lies in the finite residual $K(B(2,5)) = \ker(B(2,5) \to R(2,5))$; expressing *all* `529` non-defining commutator relations as products of fifth powers in the unquotiented free group $F(x, y)$ is equivalent to $B(2,5) \cong R(2,5)$ (**open**). Following `AGENTS.md` §10 and [`../../../docs/RESEARCH.md`](../../../docs/RESEARCH.md), [`../code/HWWFifthPowerSolver.cpp`](../code/HWWFifthPowerSolver.cpp) separates two strictly distinct regimes:

1. **Unconditional free-group $F(x, y)$ identities, simple-group dictionary obstructions, and cyclic fifth-power rewriting (`Engine 1`, §2):** what holds in $F(x, y)$ without nilpotent truncation, what is unconditionally obstructed from Level-1 and Level-2 fifth-power dictionaries, and how far local fifth-power + conjugation rewriting shortens individual HWW commutators in $F(x, y)$.
2. **Constructive exact integral ($\mathbb{Z}$) fifth-power factorizations in the free nilpotent tower $F(x, y) / \gamma_{D+1}(F(x, y))$ through class $D = 14$ plus exact Jacobi closure through weight `23` (`Engine 2`, §3):** explicit lists of free-group words $v_1(x, y), \dots, v_M(x, y) \in F(x, y)$ satisfying
   $$
   R_{j, i}(x, y) \equiv \prod_{t=1}^M v_t(x, y)^5 \pmod{\gamma_{D+1}(F(x, y))}
   $$
   over $\mathbb{Z}$ (`128`-bit checked signed integers `__int128_t`, zero modular-5 shortcut), independently verified by associative multiplication in the truncated Magnus ring $\mathbb{Z}\langle\langle X, Y \rangle\rangle / J^{D+1}$ across **all `561 / 561`** HWW commutator relations at $D = 12$ (default) and $D = 14$ (`--full` on `big`, two full classes above $R(2,5)$), complemented by exact recursive Jacobi Lie decomposition over $\mathbb{Z}$ for all `255` remaining trivial commutators $[w_j, w_i] = 1$ of weights `15..23`.

---

## 2. Unconditional Free-Group Baseline, Non-Solvable Obstructions, and Cyclic Rewriting (`Engine 1`)

### 2.1 Exact $F(x, y)$ Baseline and Dictionary Obstructions (`529 / 529`)

1. **Unconditional $F(x, y)$ baseline (`34` power + `32` defining commutator relations):**
   - All **`34 / 34`** generator fifth-power relations $w_k(x, y)^5 = 1$ are explicit `1`-factor fifth powers in $F(x, y)$.
   - Exactly **`32 / 561`** commutator relations are defining equations $a_k = [a_j, a_i]$ ($i \in \{1, 2\}$, $3 \le k \le 34$), so $R_{j, i}(x, y) = 1$ identically in $F(x, y)$ (`0` fifth powers).
   - The remaining **`529 / 561`** non-defining commutator relations split into **`119`** nontrivial-RHS relations (`4 <= wt(j) + wt(i) <= 12`, shortest cyclically reduced $C_5 * C_5$ length `2,498` at `[13, 10] = 33^2 34`) and **`410`** trivial-RHS relations $[w_j, w_i] = 1$ (`10 <= wt(j) + wt(i) <= 23`, shortest $C_5 * C_5$ lengths `98` at `[11, 9]`, `149` at `[14, 10]`, `154` at `[11, 6]`, `176` at `[14, 8]`, `205` at `[12, 11]`, `229` at `[14, 13]`, `230` at `[16, 13]`).

2. **Surjective $A_{15}$ `(5^2, 5^3)` Level-1 fifth-power obstruction (`529 / 529` obstructed):**
   Evaluating all `34` HWW generators on the Schreier–Sims-certified surjective $A_{15}$ pair (`|<u_0, a_0>| = |A_{15}| = 653,837,184,000`)
   $$
   u_0 = (0\;1\;2\;3\;4)(5\;6\;7\;8\;9), \qquad
   a_0 = (0\;5\;1\;9\;10)(2\;8\;3\;7\;11)(4\;6\;12\;13\;14),
   $$
   which satisfies $u_0^5 = a_0^5 = (a_0 u_0^{-m})^5 = 1$ for $m = 1, 2, 3, 4$, yields a **non-identity permutation in $A_{15}$ for all `529 / 529` non-defining HWW commutator relations on both `(x = u_0, y = a_0)` and `(x = a_0, y = u_0)`**. Consequently, **none (`0 / 529`)** of the non-defining HWW commutator relations lies in the normal closure in $F(x, y)$ of the 6-root Level-1 fifth-power dictionary.

3. **$\mathrm{PSp}_4(\mathbb{F}_5)$ Level-1 vs Level-2 (`38`-root) dichotomy:**
   Across all `390,624` order-5 unipotent matrices in $\mathrm{PSp}_4(\mathbb{F}_5)$ (`|PSp_4(5)| = 4,680,000`) and all `6` $\mathrm{Sp}_4(5)$ unipotent conjugacy classes:
   - Among the `4,000` `rk2_split` noncommuting-row Level-1 pairs failing `lv2_pure32`, the first witness again obstructs **`529 / 529`** non-defining HWW commutator relations.
   - By contrast, **all `39,800` noncommuting-row pairs satisfying the `38`-root Level-1 + `32` pure Level-2 fifth-power dictionary (`lv2_pure32`) satisfy `529 / 529` HWW commutator relations (`0 / 529` obstructed)**: in characteristic $5$, `lv2_pure32` confines $\langle U, a_0 \rangle$ to a class-$\le 3$ unipotent $5$-subgroup (factoring through $R(2,5) / \gamma_4(R(2,5))$, where every weight-$\le 3$ HWW commutator `[2,1]=3`, `[3,1]=4`, `[3,2]=5` is defining and every non-defining relation has all terms in $\gamma_4$).

4. **Subgroup-finiteness triggers among the `410` trivial HWW commutators:**
   - **`22`** trivial relations have the exact Engel-1 parent form $[a_j, a_i] = [[a_i, g], a_i] = 1$ ($g \in \{x, y\}$), each forcing $\operatorname{Finite}\langle a_i, g \rangle$ in every exponent-five group by `Fibonacci.finite_pair` (starting at `[11, 9] = [[a_9, x], a_9] = 1` of $C_5 * C_5$ cyclic length `98`).
   - **`6`** trivial relations have the repeated-step form $[a_j, g] = [[a_p, g], g] = 1$ ($g \in \{x, y\}$), including `[34, 1] = [[a_{33}, x], x] = [a_{28}, x, x, x, x] = 1`.

### 2.2 Multi-Core Cyclic $C_5 * C_5$ Fifth-Power Rewriting Search (`big`) and Exact Free-Group Reduction of `[34, 1]`

Running [`../code/HWWFifthPowerSolver.cpp`](../code/HWWFifthPowerSolver.cpp) on `big` (`24` pinned cores `0-23`, `MemoryMax=44G`, Booth $O(n)$ cyclic canonicalization, testing all periodic + sub-period fifth-power moves $u^m \mapsto (u^{-1})^{5-m}$ for root lengths $2 \le d \le 16$ with slack $+12$ and up to `250,000` visited canonical cyclic states per target) explored **`11,477,854`** states across the `48` shortest HWW targets in `--full` and **`14,493,036`** states across the `60` shortest targets (`--beam-targets 60 --beam-width 4000 --beam-steps 20`):

| HWW pair `[j, i]` | Weight | Initial $C_5 * C_5$ cyclic len | Best $C_5 * C_5$ cyclic len | Visited states | Notes |
|---|---:|---:|---:|---:|---|
| `[11, 9]` | 11 | `98` | `98` | `65,806` | Shortest non-defining HWW relation; local minimum |
| `[14, 10]` | 12 | `149` | `149` | `81,805` | Local minimum |
| `[11, 6]` | 10 | `154` | `154` | `222,345` | Shortest weight-10 trivial HWW relation; local minimum |
| `[14, 8]` | 11 | `176` | `176` | `123,080` | Local minimum |
| `[12, 11]` | 12 | `205` | **`204`** | `250,000` | Shortened by `-1` |
| `[14, 13]` | 13 | `229` | `229` | `250,000` | Shortest weight-13 HWW relation |
| `[16, 13]` | 14 | `230` | `230` | `250,000` | Shortest weight-14 HWW relation |
| `[18, 14]` | 15 | `294` | **`293`** | `250,000` | Shortened by `-1` |
| `[16, 6]` | 11 | `330` | **`326`** | `250,000` | Shortened by `-4` |
| `[18, 11]` | 14 | `427` | **`426`** | `250,000` | Shortened by `-1` |
| `[18, 12]` | 14 | `430` | **`429`** | `250,000` | Shortened by `-1` |
| `[21, 18]` | 17 | `446` | **`444`** | `250,000` | Shortened by `-2` |
| `[21, 7]`, `[21, 6]`, `[22, 6]`, `[21, 8]`, `[21, 9]` | 13–14 | `618..642` | **`617..641`** | `250,000` each | `5` additional shortenings (`[22, 6]: 627 -> 624`) |

Across all `60` targets (`14,493,036` states), `11` targets shortened in cyclic $C_5 * C_5$ length and `0` closed to `1` in $F(x, y)$.

For the weight-13 central commutator $W = [x, a_{34}] = [a_{34}, x]^{-1}$ (`9,526` freely reduced letters in $F(x, y)$ on $\{x, y\}$):
- Outer conjugation by $x^{-3}$ ($x^3 W x^{-3}$) cancels $x^3 \cdot x^{-4} = x^{-1}$, reducing `9,526 -> 9,520` (`0` fifth powers).
- At the midpoint $a_{28}^{-1} x^{-1} a_{28}$ of each of the `8` copies of $a_{31}^{\pm 1} = [a_{28}, x]^{\pm 1}$ inside $x^3 W x^{-3}$, the suffix `... y x y` of $a_{28}^{-1}$ meets $x^{-1}$ and the prefix `Y X Y X Y Y ...` of $a_{28}$ to form a `6`-letter half-fifth-power $(X Y)^3$ (`4` copies) or $(y x)^3$ (`4` copies). Replacing all `4` copies of $(X Y)^3$ by $(y x)^2$ and all `4` copies of $(y x)^3$ by $(X Y)^2$ (`8` conjugated fifth powers of $(x y)^{\pm 1}$, or `10` fifth powers with outer conjugator $x$) reduces $W$ as an **exact free-group identity in $F(x, y)$** from `9,526` down to **`9,504` letters** (`0` strictly shortening periodic fifth-power overlaps $2m > 5d$ remaining across all periods $1 \le d \le 4{,}752$ of $W_{9504}$ and all periods $1 \le d \le 9{,}504$ of $W_{9504}^2$; `20`-syllable Meet-in-the-Middle across `2,364,025` half-ball elements in $R(2,5)$ confirms no shorter $\le 20$-syllable expression exists for $a_{10} \dots a_{34}$ even in $R(2,5)$).

---

## 3. Constructive Integral ($\mathbb{Z}$) Fifth-Power Factorizations Through Class 14 and Jacobi Closure Through Weight 23 (`Engine 2`)

### 3.1 The 6-Fifth-Power Gadget $\mathcal{E}_4(U, V)$, $\mathbb{F}_5$-RREF, and Single-Fifth Layer Clearing

Triangular integer row operations in non-abelian group multiplication blow up fifth-power factor counts exponentially ($3^{r_d} > 10^8$ by degree `8`). Instead, `Engine 2` combines three exact ingredients over $\mathbb{Z}$:

1. **6-fifth-power 4-Engel gadget:**
   $$
   \mathcal{E}_4(U, V)
   = (U V^{-1})^5 \, V^5 \, (U^{-1})^5 \, ([U, V]^{-2})^5 \, ([U, V, V]^{-2})^5 \, ([U, V, V, V]^{-1})^5
   \in \langle\langle w^5 \rangle\rangle_{F(x, y)},
   $$
   which modulo higher commutators and $5$-multiples isolates $[U, V, V, V, V]$ in `6` fifth powers.
2. **Unreduced raw gadget basis + $\mathbb{F}_5$-RREF + single-fifth-power 5-multiple layer clearing:**
   At each degree $d = 5 \dots D$, we build unreduced fifth-power gadgets $B_{d, 1}, \dots, B_{d, r_d} \in \gamma_d(F)$ from $\mathcal{E}_4(h_u, V)$ (cleaned below degree $d$), commutator lifts $[B_{d-1, q}, x/y] = B_{d-1, q}^{-1} \cdot B_{d-1, q}^{x/y}$ (`2x` fifths, zero lower-degree cleanup), and polarized mixed-$V$ gadgets $\mathcal{E}_4(h_u, V_{\mathrm{mix}})$, maintaining an $\mathbb{F}_5$-RREF on their P. Hall coordinates (extracted via `100%` $\pm 1$ $\mathbb{Z}$-unit pivots). To clear any element's degree-$d$ slice, we subtract $\prod_j B_{d, j}^{m_j}$ ($m_j \in \{-2, -1, 0, 1, 2\}$) so every remaining degree-$d$ Hall coordinate is divisible by $5$ ($c_k = 5 q_k$), and clear all $m_d$ multiples of $5$ simultaneously in **one** fifth power $(\prod_k h_k^{-q_k})^5$.
3. **Certified associative replay in $\mathbb{Z}\langle\langle X, Y \rangle\rangle / J^{D+1}$:**
   Every Hall basis word (`747` through class `12`, `2,538` through class `14`, `4,720` through class `15`) is verified against $O(\mathrm{DIM})$ linear-time flat-word multiplication from $1 + X, 1 + Y$; every basis gadget $B_{d, j}$ has **both** its forward and inverted flat fifth-power root lists replayed root-by-root in $\mathbb{Z}\langle\langle X, Y \rangle\rangle / J^{D+1}$; and every HWW relation certificate is verified associatively against $R_{j, i}(1+X, 1+Y) \in 1 + J / J^{D+1}$ (with additional ungrouped root-by-root cross-checks on all certificates with $\le 3{,}000$ fifth powers and literal expanded $\{x, X, y, Y\}$ flat-word verification on the most compact witness).

### 3.2 Exact Integral Fifth-Power Ideal Ranks Across Degrees `1..14`

| Degree $d$ | P. Hall rank $m_d$ | Fifth-power ideal rank $r_d$ | Quotient rank $m_d - r_d = \mathrm{rk}(\gamma_d(R)/\gamma_{d+1}(R))$ | Basis gadget fifth-power count range |
|---:|---:|---:|---:|---:|
| `1..4` | `2, 1, 2, 3` | `0, 0, 0, 0` | `2, 1, 2, 3` | `(prod h_k^{-q_k})^5` (`1` fifth) |
| `5` | `6` | **`4`** | `2` | `[8..8]` |
| `6` | `9` | **`5`** | `4` | `[7..7]` |
| `7` | `18` | **`14`** | `4` | `[6..14]` |
| `8` | `30` | **`26`** | `4` | `[6..28]` |
| `9` | `56` | **`50`** | `6` | `[6..31]` |
| `10` | `99` | **`96`** | `3` | `[6..62]` |
| `11` | `186` | **`184`** | `2` | `[6..96]` |
| `12` | `335` | **`334`** | `1` | `[6..192]` |
| **`13`** | **`630`** | **`630`** | **`0`** | `[6..384]` |
| **`14`** | **`1,161`** | **`1,161`** | **`0`** | `[6..768]` |
| **Sum `1..14`** | **`2,538`** | **`2,504`** | **`34` (`|R(2,5)| = 5^{34}`)** | — |

At $d = 13$ (`630 / 630`) and $d = 14$ (`1,161 / 1,161`), the fifth-power ideal spans **100% of $\gamma_{13}(F)/\gamma_{14}(F)$ and $\gamma_{14}(F)/\gamma_{15}(F)$ over $\mathbb{Z}$**, constructively confirming two full nilpotent classes beyond $R(2,5)$'s class-12 termination without invoking `HWWData.lean` in the gadget builder.

### 3.3 Complete 561-Relation Census at Class 12 (Default) and Class 14 (`--full` on `big`)

| Category | Class $D = 12$ ($\bmod\,\gamma_{13}(F)$, local `22.67s`) | Class $D = 14$ ($\bmod\,\gamma_{15}(F)$, `big` 24 cores `889.96s`) |
|---|---:|---:|
| Defining HWW commutators (`0` fifth powers in $F_2$) | `32` | `32` |
| Nonzero in $F / \gamma_{D+1}(F)$ & factored into explicit fifth powers over $\mathbb{Z}$ | **`174`** (`min = 49`, `avg = 13,514`, `max = 22,102`, `sum = 2,351,476` fifths) | **`274`** (`min = 236`, `avg = 57,375`, `max = 88,261`, `sum = 15,720,934` fifths) |
| Trivial commutators of weight $W \in \{D+1 \dots 23\}$ (already $1$ in $F/\gamma_{D+1}(F)$) | `355` | **`255`** (`100%` closed at leading weight $\bmod\,\gamma_{W+1}(F)$ via Jacobi + `630` wt-13 fifth-power certs!) |
| **Associative $\mathbb{Z}\langle\langle X, Y \rangle\rangle / J^{D+1}$ replays passed** | **`561 / 561`** | **`561 / 561`** |

Most compact nonzero $\mathbb{Z}$ fifth-power certificates across all `561` HWW commutator relations:

- **At class `12` ($\bmod\,\gamma_{13}(F)$):** `[32, 1]` (`wt = 12`, **`49` fifth powers**), `[29, 1]` (`wt = 11`, **`140` fifth powers**), `[25, 1]` (`wt = 10`, **`146` fifth powers**), `[23, 1]` (`wt = 10`, **`181` fifth powers**), `[19, 6]` (`wt = 12`, `2,047` fifth powers), `[23, 4]` (`wt = 12`, `2,161` fifth powers), `[28, 5]` (`wt = 12`, `2,359` fifth powers), `[16, 10]` (`wt = 12`, `2,881` fifth powers). (At class `10`, `[16, 1]` of weight `8` takes just **`8` fifth powers**!)
- **At class `14` ($\bmod\,\gamma_{15}(F)$):** `[34, 1]` (`wt = 13`, **`236` fifth powers**), `[32, 1]` (`wt = 12`, **`441` fifth powers**), `[25, 1]` (`wt = 10`, **`460` fifth powers**), `[23, 1]` (`wt = 10`, **`549` fifth powers**), `[29, 1]` (`wt = 11`, **`730` fifth powers**), `[29, 6]` (`wt = 14`, `2,419` fifth powers), `[23, 9]` (`wt = 14`, `8,321` fifth powers), `[23, 6]` (`wt = 13`, `8,554` fifth powers), `[19, 11]` (`wt = 14`, `8,573` fifth powers).

### 3.4 Exact Jacobi + Weight-13 Fifth-Power Closure of All `255` Ultra-High-Weight Commutators (`15 <= wt <= 23`)

At $D = 14$, every one of the `630` weight-13 P. Hall basis commutators $h^{(13)}_0, \dots, h^{(13)}_{629}$ admits an explicit `[7..17,008]`-fifth-power factorization modulo $\gamma_{14}(F(x, y))$. Using the exact `747 × 2` integer adjoint table $[h_a, x], [h_a, y]$ on Hall elements of weights `1..12` together with recursive Jacobi expansion $[E, [p, g]] = [[E, p], g] - [[E, g], p]$ for weights `13..23` (independently cross-checked at weight `14` against exact Magnus commutators in $\mathbb{Z}\langle\langle X, Y \rangle\rangle / J^{15}$ across all `48` weight-14 HWW pairs), all **`255 / 255`** trivial HWW commutators $[w_j, w_i] = 1$ of weights `15..23` (up to `[34, 33]` of weight `23`; `255 / 255` nonvanishing free Lie brackets, `max_jacobi_terms = 21,426`) decompose over $\mathbb{Z}$ into linear combinations of iterated `{x, y}`-brackets $[h^{(13)}_k, g_1, \dots, g_{W-13}]$. Since $[G, g] = G^{-1} G^g$ doubles a fifth-power list cleanly, every leading nonvanishing free-group commutator $[w_j, w_i] \bmod \gamma_{W+1}(F)$ across all `561` HWW commutator relations is constructively accounted for by explicit fifth powers over $\mathbb{Z}$.

---

## 4. Replay Commands

From `research/burnside-synthesis` (keep assertions enabled; do not pass `-DNDEBUG`):

```sh
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror code/HWWFifthPowerSolver.cpp -o "$SCRATCH_BIN/hww5"
"$SCRATCH_BIN/hww5" --threads 8                  # default class-12 exact Z census + 8-target beam (~23-70s)
# "$SCRATCH_BIN/hww5" --full --threads 24        # optional (~15m on 24 cores, ~9 GB RAM): class-14 + Jacobi wt 15..23 + 48-target beam
c++ -O2 -g -std=c++17 -pthread -fsanitize=undefined -fno-sanitize-recover=all -Wall -Wextra -Werror code/HWWFifthPowerSolver.cpp -o "$SCRATCH_BIN/hww5_ubsan"
"$SCRATCH_BIN/hww5_ubsan" --max-deg 10 --beam-targets 4 --beam-width 50 --beam-steps 3 --threads 8
rm -rf "$SCRATCH_BIN"
```
