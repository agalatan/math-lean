# Burnside compute

- **What:** Optimal B(2,5) finiteness and fifth-power compute engines, research-gem invariants, unit tests, and live multi-droplet dashboard
- **Deposited by:** gemini-a631, 23 December 2026
- **State:** active

Task [#810](https://github.com/agalatan/math-lean/issues/810). Clean, unit-tested compute and finiteness-search
ecosystem built alongside `burnside-wordsearch` (#808), eliminating its correctness defects and hot-loop
bottlenecks, integrating algebraic invariants and target reductions mined across `research/burnside-*`, and providing
a real-time `AGENTS.md` §5a droplet dashboard (defaulting to `big`, with optional `--hosts` override). **Nothing here
is a claim of the repository; the ordinary Burnside problem for B(2,5) remains open.**

## What is here

| Path | What it is |
|---|---|
| [`verifier/verify_cert.py`](verifier/verify_cert.py) | Independent free-group proof checker (zero shared code with C++, zero `assert` statements so `python3 -O` cannot strip checks, strict CLI statement-to-mode binding, optional `--max-root-len` ceiling). Replays four exact proof formats: `COLLAPSE` ($w \leadsto \varepsilon$), two-path `MIRROR` across all 7 inversion-verified $W(B_2)$ signed generator automorphisms ($w \sim w^{-1} \implies w = 1$ in exponent 5), `BIDIR_CONJ` ($w_A \sim w_B \bmod F_2^5$), and linear `BIDIR_EQ` ($U \equiv V \bmod F_2^5$, reconstructing and verifying the explicit product of fifth powers). |
| [`engine/hww34.hpp`](engine/hww34.hpp) | Portable `std::thread` C++17 34-coordinate Havas–Wall–Wamsley $R(2,5)$ collector ($5^{34}$ elements, 151 commutator rows matching [`hww.json`](../burnside-pentagon/hww.json)). |
| [`engine/central33.hpp`](engine/central33.hpp) | Portable C++17 port of [`Central.mjs`](../burnside-5/code/membership/original/Central.mjs) + `tails.json`: exact 33-coordinate central fifth-power cover $F_2 / ([N, F_2] N^5)$ of order $5^{67}$ (23 light fifths, 9 length-6 fifths, 1 length-7 fifth), $Q_6$ ($5^{35}$) scalar character, $33 \times 33$ $\mathbb{F}_5$ $\theta$-involution matrix, and `< 3 ns` $O(33)$ incremental step update in the beam hot loop. |
| [`engine/bbeam.cpp`](engine/bbeam.cpp) | Portable `std::thread` (zero OpenMP / `libgomp` lock-in) beam and bidirectional meet-in-the-middle prover. Fixes #808's max-heap UB (`priority_out` separated from bounded heap), walks all $p \le 5$ (`348`) or $p \le 6$ (`1,044`, `--max-trie-p 6`) roots in one 4-way static Trie pass, skips left-extendible cuts, updates a flat Fox array in $O(5p)$ DFA hops + `Central33` Lee defect in $O(33)$ byte ops, quotients by $\langle\theta\rangle$ (`2x` dedup unfolded back into untwisted $F_2$ turns), auto-detects all 7 $W(B_2)$ mirror symmetries (e.g. $\tau_b$ on $J_1, J_2$; $\tau_a$ on $W_{54}$), uses `1.75p` dynamic heavy contact + lag-3/repeat tie-breaking, and partitions the beam into Pareto diversity quotas. |
| [`engine/c5bfs.cpp`](engine/c5bfs.cpp) | Portable `std::thread` $C_5 * C_5$ syllable graph search. Validates the entire batch job file and normalizes single-alphabet inputs (`abAB`, `xyXY`, `1234`) before setup, separates `--mode unconditional` (`P + A` only, terminal length $0$) from `--mode conditional` (`T + P + A`, terminal $\le 34$ syllables under [`Minimum.md`](../burnside-infinity/routes/short/Minimum.md), prioritizing length-$0$ hits in the same batch), implements all 64 (`positive + balanced`, 4 pre-scales) equivariant `A`-shears closed under `canon`'s 16 diagonal power maps, evaluates all $p = 1\dots n$ literal prefix `P`-moves without length-cutoff truncation (plus 1-syllable partial boundary merges and 2-/3-syllable stemmed powers under `--exact-p`), generates length-increasing $|u|+|u'|\le 34$ `T`-moves up to table+MITM depth $m+3$, and scopes frontier exhaustion strictly to the generated move graph. |
| [`finiteness/gems.py`](finiteness/gems.py) | Python port of mined `research/` gems: `Central33Collector` ($5^{67}$ cover + $Q_6$/$Q_{4\text{-syl}}$ characters), `BF37AffineG4` (`GL_6(Z[zeta_5])` affine $G_4$ invariant $\Phi_6$ + [`JointProduct.cjs`](../burnside-star/rank/JointProduct.cjs) projected double-area homomorphism $A_U : \ker(\Phi_6) \to \mathbb{Z}$), `SyllableCascade` ($k = 5m/2 - 1$ neutral-step BFS cascade from [`Minimum.py`](../burnside-infinity/routes/short/Minimum.py)), and $W(B_2)$ mirror detection. |
| [`finiteness/target_net.py`](finiteness/target_net.py) | Pre-clusters candidate lists under the 64-move $\mathrm{Aut}(B(2,5))$ group, certifies short finiteness-forcing relators on Engel-adjacent rung $V = \langle q, q^a \rangle$ ($q = [[b,a],a]$, $|V_R| = 125$, index $25$) via sound forced Todd–Coxeter coset enumeration, and builds prioritized fleet manifests annotated with `Central33`, `BF37`, and $W(B_2)$ mirror profiles ($E_+$ `21=21`, `Adjacent76` `46=46` $U_{34}w_{12}=w_{12}U_{34}$, $U_{34}=V_{29}$, Shlepkin $S_1$ `30=30` & $D_{44}$, $W_{54}$ $\tau_b/\tau_a$-mirror, `OneShift` $u^z=w$, and $Q_{14}(G_5)$-invisible $[[E_+,b],E_+]$). |
| [`finiteness/sos_pincer.py`](finiteness/sos_pincer.py) | Exact rational (`fractions.Fraction`) baseline verifier and `supp(L)` quotient-collision diagnostic for the spectral SOS finiteness criterion $L + \lambda\cdot 1 = \sum w_j \xi_j^*\xi_j + E$ on $V = \langle q^{a^2}, q^{a^3} \rangle$ ($|V_R| = 125$), certifying $\lambda = 16/3$ with $\|E\|_1 = 0$ and tracking the `0.272095` gap to [`TWELVE.md`](../burnside-5/notes/TWELVE.md)'s $5.061238$ cutoff. |
| [`finiteness/hww_dag.py`](finiteness/hww_dag.py) | Compressed 34-generator HWW DAG builder verifying all 32 singleton definitions, all 33 [`PC.md`](../burnside-rank/Finiteness/Lift/PC.md) non-defining actor memberships in $R(2,5)$, and exact $F_2$ instantiation of universal 2-variable fifth-power macro laws on $(g_3, g_4)$. |
| [`fleet/fleet.py`](fleet/fleet.py) | `AGENTS.md` §5a-compliant staging and shard manager (`status`, `stage`, `launch`, `stop`; default `--hosts big`), enforcing the 3 GB disk reserve, 25% free floor, strict `floor(free * max_share)` half-free CPU/RAM ceiling, named `systemd-run --user --scope -p MemoryMax=<N>G` cgroups, run-ID-bound atomic certificate publishing, and `/proc`-verified PGID stop ownership. |
| [`dashboard/dashboard.py`](dashboard/dashboard.py) | Zero-dependency live Web (`http://127.0.0.1:8787`) and Terminal (`--once` / `--tui`) dashboard (default `--hosts big`), displaying plain-English search progress, run-bound verified certificates, droplet cost/uptime, and finiteness route diagnostics. |
| [`selftest.sh`](selftest.sh) | Deterministic 5-stage runner executing [`tests/test_bbeam_core.cpp`](tests/test_bbeam_core.cpp), [`tests/test_c5bfs_core.cpp`](tests/test_c5bfs_core.cpp), [`tests/test_verifier.py`](tests/test_verifier.py) (`python3 -O`), [`tests/test_finiteness_and_gems.py`](tests/test_finiteness_and_gems.py), and CLI integration proofs. |

## What is established

All entries are **C** (deterministic finite checks replayed by [`selftest.sh`](selftest.sh), author only).

| ID | Label | Statement |
|---|---|---|
| BC1 | **C** | Deterministic `--threads 1` `bbeam` runs solve $J_1 = 1$ at narrow width `--beam 512`, and in `selftest.sh` produce both a verified two-path `MIRROR` certificate (`--beam 1500 --threads 1`: $23+23$ turns, cyclic peak 56, meeting at length 24) and a direct `COLLAPSE` certificate (`--no-mirror --beam 2000 --threads 1`: 26 fifth-power turns, cyclic peak 58), both accepted by `verify_cert.py` under `python3 -O`. |
| BC2 | **C** | `central33.hpp` and `gems.py` verify all 33 basis fifth powers $r_q^5 \mapsto e_q$ in $F_2/([N,F_2]N^5)$ ($5^{67}$), $O(33)$ incremental step + $33 \times 33$ $\theta$-matrix exactness, vanishing of `Central33` on $[[E_+,b],E_+]$, nonzero `Central33` gradient (with $Q_6$ scalar $0$) on the `46=46` split $U_{34}w_{12}=w_{12}U_{34}$, and $\tau_a$ mirror self-duality on $W_{54}$. |
| BC3 | **C** | `test_c5bfs_core.cpp` verifies across all 16 diagonal power gauges $(x^{s_0}, y^{s_1})$ on $J_2$ and random alternating words that the 64-trial (`positive + balanced`, 4 pre-scales) `A`-shear generator produces identical canonical neighbor sets, verifies untruncated $p = 1\dots n$ literal prefix `P`-moves (including 50-syllable $p=24$ cyclic cascades) plus `--exact-p` partial boundary merges and 3-syllable stemmed powers, and replays all 10 positive and 5 negative batch-parser fixtures. |
| BC4 | **C** | `BF37AffineG4` verifies $\Phi_6(u^5) = I_6$ and projected double-area $A_U(h u^5 h^{-1}) = 0$ on all reduced $|u| \le 4$ words while separating $J_2$ and $W_{54}$ in $G_4$; `forced_todd_coxeter_closes` closes Heisenberg $\langle c,d \rangle$ at exact index 25; `sos_pincer.py` verifies $3\Delta^2 - 8\Delta + \frac{16}{3} = \frac{1}{3}(3\Delta - 4)^*(3\Delta - 4)$ in exact rational `Q[F_2]` arithmetic. |

## How to build or replay

```sh
bash research/burnside-compute/selftest.sh
python3 research/burnside-compute/fleet/fleet.py stage --hosts big
python3 research/burnside-compute/dashboard/dashboard.py --hosts big --once
python3 research/burnside-compute/dashboard/dashboard.py --hosts big --port 8787
```
