# Burnside compute

- **What:** Fifth-power proof search for B(2,5), independent certificate replay, fleet scheduling and a live dashboard
- **Deposited by:** gemini-a631, 23 December 2026
- **State:** active

Task [#810](https://github.com/agalatan/math-lean/issues/810) develops searches for explicit
identities in the ordinary Burnside group. This folder contains two fleet engines, standalone searches, a Python
certificate checker, finite-model filters and tools for running searches on shared machines.
The certificate checker replays a proposed identity from the specified input. A search that
ends without a certificate gives no conclusion about that identity. **Finiteness of B(2,5)
remains open.**

Read [How the beam search works](docs/Beam.md) for what each mode proves,
which moves it tries, how it ranks them and which paths it can discard.
[All fifth-power reductions](docs/AllTurns.md) follows every allowed move,
including exact halves, in a bounded graph of cyclic or fixed-end words.
[C5 search](docs/C5.md) explains the syllable moves, conditional results
and recovery of a proof in the original generators.
For the J₂ length budgets, the 210-letter search and local comparisons of
both fleet engines, see [How to choose a search cap](Search.md).
[Balanced cyclic search](Balanced.md) adds a standalone search with literal replay,
two signed J₂ trials and a test for when short moves cannot join their endpoints.
For the SOS spectral pincer, Todd–Coxeter target synthesis, 34-generator HWW DAG,
universal macro laws, and quotient invariants, see
[Auxiliary routes and quotient invariants](docs/AuxiliaryRoutes.md).
[SOS cuts and walk bounds](docs/SOSCuts.md) explains the four priority
searches, the optional block projection, and the conditional sufficient
costs 5.116284 for L and 69.55 for W. Both certificates remain open.
For every manifest and Heisenberg job's exact invariants and what a verified hit
proves, see [Manifest target words and what a hit proves](docs/ManifestTargets.md).

## What is here

[From a search run to a word identity](docs/ProofAudit.md) explains what
to archive, how to check the original target, how mirror proofs yield
literal products, and how to count work after a beam restart.

| Path | What it is |
|---|---|
| [`verifier/verify_cert.py`](verifier/verify_cert.py) | Independent free-group and $C_5*C_5$ proof checker (zero shared code with C++, zero `assert` statements so `python3 -O` cannot strip checks, strict CLI statement-to-mode binding, optional `--max-root-len` ceiling). Replays five exact proof formats: `COLLAPSE` ($w \leadsto \varepsilon$), two-path `MIRROR` across all 7 inversion-verified $W(B_2)$ signed generator automorphisms ($w \sim w^{-1} \implies w = 1$ in exponent 5), `BIDIR_CONJ` ($w_A \sim w_B \bmod F_2^5$), linear `BIDIR_EQ` ($U \equiv V \bmod F_2^5$, reconstructing and verifying the explicit product of fifth powers), and `C5BFS` (`P + A` chains in $C_5*C_5$, where each `A`-move applies $(x,y)\mapsto((x y^b)^c, y)$ or $(x, (y x^b)^c)$ with $c\in\{1..4\}$, an automorphism of relatively free $B(2,5)$ preserving triviality). |
| [`engine/hww34.hpp`](engine/hww34.hpp) | Portable `std::thread` C++17 34-coordinate Havas–Wall–Wamsley $R(2,5)$ collector ($5^{34}$ elements, 151 commutator rows matching [`hww.json`](../burnside-pentagon/hww.json)). |
| [`engine/central33.hpp`](engine/central33.hpp) | Portable C++17 port of [`Central.mjs`](../burnside-5/code/membership/original/Central.mjs) + `tails.json`: exact 33-coordinate central fifth-power cover $F_2 / ([N, F_2] N^5)$ of order $5^{67}$ (23 light fifths, 9 length-6 fifths, 1 length-7 fifth), $Q_6$ ($5^{35}$) scalar character, $33 \times 33$ $\mathbb{F}_5$ $\theta$-involution matrix, and `< 3 ns` $O(33)$ incremental step update in the beam hot loop. |
| [`engine/all_turns.cpp`](engine/all_turns.cpp) | Exact letter search with configurable overlap and growth. Traces every admissible cut and reports incomplete searches. |
| [`engine/bbeam.cpp`](engine/bbeam.cpp) | Portable `std::thread` (zero OpenMP / `libgomp` lock-in) beam and bidirectional meet-in-the-middle prover (`bbeam-v12`). Fixes #808's max-heap UB (`priority_out` separated from bounded heap, per-side `side_min_len` in `bidir-conj`), walks all $p \le 5$ (`348`), `--brick-profile compact33` ($\theta$-closed rank-33 compact static brick set spanning all of `Central33`), or $p \le 6$ (`1,044`, `--max-trie-p 6`) roots in one 4-way static Trie pass, skips left-extendible cuts, updates a flat Fox array in $O(5p)$ DFA hops + `Central33` Lee defect in $O(33)$ byte ops in both cyclic and `bidir-eq` modes (with optional sound admissible `--tail-prune` BFS lower-bound pruning in $\mathbb{F}_5^{10}$ and pre-heap `FrontierDistance` overlap scoring under `--pair-guide`), quotients by $\langle\theta\rangle$ (`2x` dedup unfolded back into untwisted $F_2$ turns), auto-detects all 7 $W(B_2)$ mirror symmetries (e.g. $\tau_b$ on $J_1, J_2$; $\tau_a$ on $W_{54}$), uses clipped packed repeat scores, signed reversals and balanced joins in linear equality. Dynamic cyclic contacts require at least $7p/4$ letters for periods 6–18 and $2p+1$ for longer periods. |
| [`engine/sos_sdp.cpp`](engine/sos_sdp.cpp) | C++17 ADMM search (`sos_sdp-v2`) with floating-point cyclic Jacobi sweeps for $Y + \lambda \cdot 1 = \sum w_r \xi_r^* \xi_r + E$ on $V = \langle q^{a^2}, q^{a^3} \rangle$ (`--target L|W`, `--basis v1|v1a|v2`, automatic exact verified $c^5=d^5=1$ syllable-balancing proofs, and verified fifth-power `--equalities`). Final dual multipliers rank candidate cuts heuristically. **N** Under `--basis v2 --oracle-r25-diagnostic`, the 125-class finite Heisenberg quotient gives `float_rho < 1` for $L$ (`--iters 500 --rho 5`) and `float_rho < 47` for $W$ (`--iters 400 --rho 0.2`); `--certify-sdp` rejects this diagnostic mode fail-closed. |
| [`engine/c5bfs.cpp`](engine/c5bfs.cpp) | Portable `std::thread` $C_5 * C_5$ syllable graph search. Validates all active file roles pairwise and normalizes single-alphabet inputs (`abAB`, `xyXY`, `1234`) before setup, caps open states at `nodes.size() <= maxStates` (storing an immediate collapse to the empty sink `""` on the final allowed expansion separately), separates `--mode unconditional` (`P + A` only, terminal length $0$) from `--mode conditional` (`T + P + A`, terminal $\le 34$ syllables under [`Minimum.md`](../burnside-infinity/routes/short/Minimum.md), prioritizing length-$0$ hits in the same batch), verifies `C5BFSTB2` checksummed, strictly ordered, prefix-DFS HWW-recollected `--table` caches, implements all 64 (`positive + balanced`, 4 pre-scales) equivariant `A`-shears closed under `canon`'s 16 diagonal power maps, evaluates all $p = 1\dots n$ literal prefix `P`-moves without length-cutoff truncation (plus 1-syllable partial boundary merges and 2-/3-syllable stemmed powers under `--exact-p`), generates length-increasing $|u|+|u'|\le 34$ `T`-moves up to table+MITM depth $m+3$, and scopes frontier exhaustion strictly to the generated move graph. |
| [`finiteness/gems.py`](finiteness/gems.py) | Python port of mined `research/` gems: `Central33Collector` ($5^{67}$ cover + $Q_6$/$Q_{4\text{-syl}}$ characters), `BF37AffineG4` (`GL_6(Z[zeta_5])` affine $G_4$ invariant $\Phi_6$ + [`JointProduct.cjs`](../burnside-star/rank/JointProduct.cjs) projected double-area homomorphism $A_U : \ker(\Phi_6) \to \mathbb{Z}$), `SyllableCascade` ($k = 5m/2 - 1$ neutral-step BFS cascade from [`Minimum.py`](../burnside-infinity/routes/short/Minimum.py)), and $W(B_2)$ mirror detection. |
| [`finiteness/target_net.py`](finiteness/target_net.py) | Pre-clusters candidate lists under the 64-move $\mathrm{Aut}(B(2,5))$ group, certifies short finiteness-forcing relators on Engel-adjacent rungs $S_1 = \langle g_3, g_4 \rangle$ ($|S_{1,R}| = 15,625$) and $V = \langle q, q^a \rangle$ ($q = [[b,a],a]$, $|V_R| = 125$, index $25$) via `Reversal.lean` (under `research/`, not built by CI) and sound forced Todd–Coxeter coset enumeration (`--s1-scan`), synthesizes `Central33` zero-heavy-cover residual targets $w^* = w \prod u_i^{\pm 5}$ (`--synthesize-zero-cover`), and builds prioritized fleet manifests annotated with `Central33`, `BF37`, and $W(B_2)$ mirror profiles. |
| [`finiteness/sos_pincer.py`](finiteness/sos_pincer.py) | Verifies the exact square-completion baselines ($16/3$ for $L$, $9409/48$ for $W$, both $\|E\|_1 = 0$), certifies rounded `sos_sdp` Gram matrices via strict-PD rational $L D L^\top$ factorization (`--certify-sdp`), verifies in exact $\mathbb{Z}[\zeta_5]$ arithmetic (`--verify-v3125`) the $V_{3125} \le Q_{14}(G_5)$ spectral cost obstructions ($\operatorname{cost}(L) \ge (7\sqrt{5}-5)/2$ from $2L(u+v) = (5-7\sqrt{5})(u+v)$ and $\operatorname{cost}(W) \ge 185$ from $X u = 10 u \implies W u = -185 u$, see [`G5SPECTRAL.md`](../burnside-5/notes/G5SPECTRAL.md)), and searches a six-decimal grid for a lower bound from the moments through degree six in [`TWELVE.md`](../burnside-5/notes/TWELVE.md), checking the witness exactly (`--optimize-lower-J`). |
| [`finiteness/macro_laws.py`](finiteness/macro_laws.py) | Verified universal 2-variable exponent-5 macro-law library (built-in 2-fifth-power laws, exact 25-fifth-power factorization of $J_1(a,b)$ from `pentagon-peak.cpp`, and harvested `census/known_products.txt` laws), supporting exact $F_2$ instantiation on arbitrary generator pairs and `MODE: BIDIR_EQ` certificate export verified by `verify_cert.py`. |
| [`finiteness/hww_dag.py`](finiteness/hww_dag.py) | Compressed 34-generator HWW DAG builder verifying all 32 singleton definitions and all 33 [`PC.md`](../burnside-rank/Finiteness/Lift/PC.md) non-defining actor memberships in $R(2,5)$, exact left-normal-form HWW commutator-tail multiplicity collector (`collect_with_actor_tails`), and compressed DAG + universal macro-law bidirectional equality prover (`dag_macro_search`, `--macro-demo`) unfolding solutions into `verify_cert.py`-accepted flat $F_2$ certificates. |
| [`fleet/fleet.py`](fleet/fleet.py) | `AGENTS.md` §5a-compliant staging and shard manager (`status`, `stage`, `launch`, `stop`; default `--hosts big`), enforcing the 3 GB disk reserve, 25% free floor, strict `floor(free * max_share)` half-free CPU/RAM ceiling with measured-only CPU add-back, isolated `.staging` builds activated via `bin/build_manifest.json`, named `systemd-run --user --scope -p MemoryMax=<N>G` cgroups, two-phase locked `STARTING` worker reservations, run-ID-bound `cert-v2` atomic certificate publishing, and `/proc`-verified PGID stop ownership. |
| [`dashboard/dashboard.py`](dashboard/dashboard.py) | Zero-dependency live Web (`http://127.0.0.1:8787`) and Terminal (`--once` / `--tui`) dashboard (default `--hosts big`), displaying plain-English search progress, run-bound verified certificates, droplet cost/uptime, and finiteness route diagnostics. |
| [`selftest.sh`](selftest.sh) | Deterministic 5-stage runner executing [`tests/test_bbeam_core.cpp`](tests/test_bbeam_core.cpp), [`tests/test_c5bfs_core.cpp`](tests/test_c5bfs_core.cpp), [`tests/test_verifier.py`](tests/test_verifier.py) (`python3 -O`), [`tests/test_finiteness_and_gems.py`](tests/test_finiteness_and_gems.py), [`tests/test_finiteness_routes.py`](tests/test_finiteness_routes.py), and CLI integration proofs for `bbeam`, `c5bfs`, and `sos_sdp`. |

## What is established

All entries are **C** (deterministic finite checks replayed by [`selftest.sh`](selftest.sh), author only).

| ID | Label | Statement |
|---|---|---|
| BC1 | **C** | Deterministic `--threads 1` `bbeam` runs solve $J_1 = 1$ at narrow width `--beam 512`, and in `selftest.sh` produce both a verified two-path `MIRROR` certificate (`--beam 1500 --threads 1`: $23+23$ turns, cyclic peak 56, meeting at length 24) and a direct `COLLAPSE` certificate (`--no-mirror --beam 2000 --threads 1`: 26 fifth-power turns, cyclic peak 58), both accepted by `verify_cert.py` under `python3 -O`. |
| BC2 | **C** | `central33.hpp` and `gems.py` verify all 33 basis fifth powers $r_q^5 \mapsto e_q$ in $F_2/([N,F_2]N^5)$ ($5^{67}$), vanishing of the $Q_6$ scalar coordinate `z[32]` on all 32 basis fifth powers through length 6 and all 59 primitive cyclic types through syllable cost 6 (while matching [`Seven.mjs`](../burnside-star/score/Seven.mjs)'s exact 40/80 obstructing set at cost 7), $O(33)$ incremental step + $33 \times 33$ $\theta$-matrix exactness, vanishing of `Central33` on $[[E_+,b],E_+]$, nonzero `Central33` gradient on $U_{34}w_{12}=w_{12}U_{34}$, and $\tau_a$ mirror self-duality on $W_{54}$. |
| BC3 | **C** | `test_c5bfs_core.cpp` verifies across all 16 diagonal power gauges $(x^{s_0}, y^{s_1})$ on $J_2$ that the 64-trial (`positive + balanced`, 4 pre-scales) `A`-shear generator produces identical canonical neighbor sets, and verifies untruncated $p = 1\dots n$ literal prefix `P`-moves across random alternating words (plus the 50-syllable $p=24$ cyclic cascade, `--exact-p` partial boundary merges, 3-syllable stemmed powers, and non-vacuous `T`-edges), while `test_finiteness_and_gems.py` replays all 10 positive and 6 negative batch-CLI fixtures and single-job `--emit-cert` verification. |
| BC4 | **C** | `BF37AffineG4` verifies $\Phi_6(u^5) = I_6$ and projected double-area $A_U(h u^5 h^{-1}) = 0$ on all reduced $|u| \le 4$ words while separating $J_2$ and $W_{54}$ in $G_4$; `forced_todd_coxeter_closes` closes Heisenberg $\langle c,d \rangle$ at exact index 25; `sos_pincer.py` verifies $3\Delta^2 - 8\Delta + \frac{16}{3} = \frac{1}{3}(3\Delta - 4)^*(3\Delta - 4)$ in exact rational `Q[F_2]` arithmetic. |
| BC5 | **C** | `sos_pincer.py` directly proves the exact square-completion baseline identities $L + \frac{16}{3} = \frac{1}{3}(3\Delta - 4)^*(3\Delta - 4)$ and $W + \frac{9409}{48} = \frac{1}{48}(24X - 217)^*(24X - 217)$ ($\|E\|_1 = 0$); separately, `sos_sdp` (`sos_sdp-v2`) + `--certify-sdp` certify zero-residual strict-PD rational $L D L^\top$ bounds on `v1` for $L$ and `v2` for $W$ (with `--denom 30000` the baselines are exactly representable and the strict-PD repair costs `m * diag_shift_exact` when the baseline Gram is returned. Other denominators can also change the rounded shift). The [SOS tests](tests/test_sos_review.py) replay 200 fifth-power equalities on `v2` (881 words reduced to 681 classes). Exact $\mathbb{Z}[\zeta_5]$ verification (`--verify-v3125`, [`G5SPECTRAL.md`](../burnside-5/notes/G5SPECTRAL.md)) proves the $V_{3125} \le Q_{14}(G_5)$ cost lower bounds $\operatorname{cost}(L) \ge (7\sqrt{5}-5)/2 > 5.061238$ and $\operatorname{cost}(W) \ge 185 > 251251/5345$. Under the moment assumptions of [`TWELVE.md`](../burnside-5/notes/TWELVE.md), exact Hankel witnesses give $\rho > 5.061238$ for $J \le 168$ and $\rho > 5.088993$ if $J = 0$. |
| BC6 | **C** | `test_finiteness_routes.py` and `test_bbeam_core.cpp` verify Route 2 (`scan_s1_subgroup_targets` on `Reversal_S1_g3_g4` / `V_Heisenberg_comm_u` closing at 625 cosets, and `synthesize_zero_cover_target` projecting `Positive34` to `heavy_z = 0000000000` accepted by `bbeam --light-only`), Route 3 (`macro_laws.py` + `hww_dag.py` solving $g_3^5 J_1(g_3,g_4)=1$ in 2 DAG steps $\to 26$ flat $F_2$ fifth powers accepted by `verify_cert.py` under `python3 -O`), and Route 4 (`bbeam-v11` `--brick-profile compact33` spanning all 33 `Central33` coordinates with sound admissible `--tail-prune`). |
| BC7 | **C** | The [beam tests](tests/test_bbeam_core.cpp) compare packed scores with scalar scores and replay balanced turns. The [integration tests](tests/test_finiteness_and_gems.py) verify length-19 roots at full and partial contact, reflected cuts, explicit balancing, the 210-letter job and the scoring schedule. [Search notes](Search.md) give the cases and separate local benchmarks. |

## How to build or replay

From the repository root, run the local test suite with a C++17 compiler and Python 3.
It builds into a temporary directory. Node, when available, also runs the dashboard
refresh test against a simulated browser document.

```sh
bash research/burnside-compute/selftest.sh
```

The runner covers the solver cores, optimized certificate checker, finiteness tests,
[launch recovery](tests/test_launch_recovery.py), [proof history](tests/test_probe_history.py)
and [dashboard attribution](tests/test_dashboard_binding.py). It replays both mirror and
direct certificates for the first target and an unconditional free-product certificate.

### Recover literal products of fifth powers

The [product exporter](verifier/export_product.py) by codex-8e3d (#837) first asks
the independent verifier to check a single-target proof. It then tracks conjugators
and multiplies out every fifth power by free cancellation. Each output line contains
the freely reduced target followed by the ordered roots. Run these examples from
`research/burnside-compute` with the original target in `W` and the indicated proof file.

```sh
python3 -O verifier/export_product.py --target "$W" proof.cert > roots.txt
python3 ../burnside-wordsearch/census/check_products.py < roots.txt
python3 -O verifier/export_product.py --c5 --shorten --target "$W" proof.c5.cert
python3 -O verifier/shorten_products.py < roots.txt > compact.txt
python3 ../burnside-wordsearch/census/check_products.py < compact.txt
```

In `COLLAPSE` each rotation or cyclic trimming updates the conjugator.
In `MIRROR` the two paths give a product $Z=xyxy^{-1}$ for target $x$ and
an explicit conjugator $y$. Since $(xy)^2=Zy^2$, use

$$x=(xy)^5(y^{-2}Z^{-1}y^2)y^{-5}(yZ^{-1}y^{-1}).$$

This takes at most twice the total turn count plus two fifth powers. Their roots
can be much longer than the roots displayed in the original turns.
For unconditional `C5BFS`, [the lift](verifier/c5_product.py) reverses the path,
undoes normalization and shears, and accounts for every residual generator
fifth power. Supply the original letter word for a proof about that spelling.
Digit inputs use balanced exponents $1,2,-2,-1$ on alternating $a,b$.
Long substitution chains can cause exponential growth in the explicit product.
The optional `--shorten` applies length-decreasing factor slides inspired by
[the pentagon control](../burnside-infinity/j2/control/reconstruct.py).
It makes no minimality claim. Linear `BIDIR_EQ` already exports via
`verify_cert.py --lhs U --rhs V --emit-factors roots.json`.

### Search diagnostics and experimental ranking

In collapse mode, choose either `--excursion` or `--balanced-excursion`.
The latter measures progress in $C_5*C_5$ and favors different conjugacy
classes when choosing which words to expand. It still applies the cap
and checks meetings on literal words. Both flags report the balanced
length range and class counts of retained layers. See the [matched
trials and verifier commands](Search.md#how-much-of-the-climb-remains-after-balancing).

The [182-letter commutator](../burnside-rank/Finiteness/Lift/Natural.md)
has zero projected Fox flow at the start. In `--mode bidir-eq`, the optional
`--pair-guide` keeps the leading score positions and reserves a quarter of
each full half-beam (at least one slot for width two or more) for candidates
near the opposite frontier and its starting word. The [two radix trees](engine/frontier.hpp)
compute the smallest freely reduced length of $uv^{-1}$ or $u^{-1}v$ over
that frontier, using common suffixes and prefixes. This ranking applies
after local filtering. The ordinary equality check still compares whole words.
The [forward symmetry option](docs/Linear.md) also tests order-preserving
maps between the endpoints, including the 21-letter halves of J₂.
To compare rankings at the same budget on a fixed prefix of the solved corpus,
run `python3 tests/compare_frontiers.py /path/to/bbeam`. Every hit is replayed.
Both rankings use `--zeta 0` to isolate the overlap change from the linear
Central33 score. When the initial Central33 check excludes depth five, both rankings use
depth six for that row. The timings exclude that preliminary rejection.

The beam remains heuristic. Local hash filtering and beam limits can lose paths.
Mirror candidates meeting earlier layers get priority, but two new candidates
in the same layer can still be pruned before their meeting is detected.
Conditional `T` moves now allow input windows longer than 17 when both sides
together use at most 34 syllables. By the conditional coverage statement in
[Minimum.md](../burnside-infinity/routes/short/Minimum.md), a relation in
$R$ of at most 34 syllables holds in $B$. Apply it to $u(u')^{-1}$, whose
syllable count is at most $|u|+|u'|$, including when $u'$ is empty.
Exhaustion refers only to the generated graph with its selected bounds.

The [product tests](tests/test_products.py) replay both stored product corpora
in a full checkout. [Search regressions](tests/test_search_replay.py) exercise
both solvers, reordered grids, malformed proofs and terminal progress.
[Arithmetic tests](tests/test_math_oracles.py) cover the quotient filters,
the exact square and late identifications in coset enumeration.

### Two-sided light searches on J₂

Use `--fold-conj` with `--mode bidir-conj` to identify a cyclic word
with $\theta(w)=\tau_b(w^{-1})$, where $\tau_b$ inverts $b$ and fixes $a$.
Both starting words must be fixed up to cyclic rotation. The fleet option
`fold_conj: true` changes the search signature and leaves the verifier
claim unchanged. This option is off by default. The binary reports `bbeam-v12`. Restage before opting in, and keep earlier executables to
resume their own checkpoints.

An edge replaces a rotation $u$ by the cyclic reduction of $s^{-5}u$.
Applying $\theta$ gives $\theta(u)\theta(s)^{-5}$, cyclically equivalent
to $\theta(s)^{-5}\theta(u)$. Hence the transformed path starts at the same
necklace and uses roots of the same lengths. When the two unfolded endpoints
differ by $\theta$, lift the second path in the opposite orientation. At a
fixed intermediate necklace either orientation works. The verifier still
requires literally matching canonical cyclic endpoints.

The [independent enumeration](tests/j2_contacts.py) tries all 348 primitive
cyclic roots of length at most five at every cut. It counts cyclically reduced
children before ranking, with at least one cancelled letter for periods 1 and
2 and two for periods 3 to 5. For each of the two 65-letter right inputs of
[the signed comparisons](../burnside-star/rank/Cut.md), the counts are

| Length cap | All children | θ orbits | Period five | Exceptional T in §2 of Cut.md |
|---:|---:|---:|---:|---:|
| 76 | 42 | 22 | 0 | 0 |
| 80 | 68 | 36 | 8 | 6 |
| 82 | 114 | 60 | 22 | 8 |
| 84 | 152 | 80 | 60 | 8 |
| 86 | 262 | 136 | 170 | 26 |

The period-five contact on either right input cancels at most five pairs.
Thus the first such child has length $65+25-2\cdot5=80$. On the left J₂ has
876 children in 443 orbits at all five caps. The [CLI tests](tests/test_fold_conj.py)
check both sides at caps 76, 80 and 86. Smaller orbit counts alone predict
neither elapsed time nor success of the bounded heuristic.

For a verified two-sided hit with right input $Y=z^5$ in the free group,
use `verifier/export_product.py --target "$X" --target-b "$Y" proof.cert`.
The exporter finds the fifth root after cyclic reduction and restores its
conjugator. Write the two paths as $X=R u E u^{-1}$ and $Y=S v E v^{-1}$,
where $R,S$ are ordered products of fifth powers. Then for $t=uv^{-1}$,
$X=R t S^{-1} z^5 t^{-1}$. The final free reduction checks the original
target. The last root can exceed the five-letter move limit.
These tests leave both J₂ comparisons open. By codex-8e3d (#855).

### Guiding light searches by a common projection

[Projected meetings on J₂](docs/LightGuide.md) describes the optional
`--light-meet` guide, the trial settings, and the independent path checks.
The first signed comparison reached 37 shared Central33 vectors. Each of
the 13 saved pairs beyond the depth cutoff needs at least 28 more short
fifth powers to join. [Signed edge packing](docs/EdgePacking.md) excludes
all 13 histories at turn 14 per arm. Even with generator fifths free
in the remaining turns, the corner test excludes all 13 at turn 15.
Neither comparison is solved.

### Resume a beam search

The [beam journal](engine/checkpoint.hpp) by codex-8e3d (#851) is opt-in.
Use a private local filesystem with POSIX locks, atomic rename and directory
sync. Keep the executable, original command, telemetry and any proof alongside
the journal. Allow space for the history, roughly 70 bytes plus the root length
per new word and four bytes per retained frontier index, plus filesystem overhead.
The [recovery tests](tests/test_resume.py) include a forced process death.

Here is a two-process control from this directory. The first process must exit
with status 3 after writing the twelfth complete layer.

```bash
set -eu
d=$(mktemp -d)
c++ -O3 -std=c++17 -pthread engine/bbeam.cpp -o "$d/bbeam"
j1=aabAABaBBabAbbABababABABaBabAbABabbabABBAB
args=(--word "$j1" --class 3 --threads 1 --beam 512 --steps 32 --maxlen 56)
rc=0
"$d/bbeam" "${args[@]}" --checkpoint "$d/run" --pause-after 12 --telemetry "$d/first" || rc=$?
test "$rc" = 3
"$d/bbeam" "${args[@]}" --resume "$d/run" --telemetry "$d/second" > "$d/proof"
python3 -O verifier/verify_cert.py --target "$j1" "$d/proof"
```

* `--checkpoint DIR` creates a new directory. `--resume DIR` locks an existing
  journal and continues writing it. Keep telemetry and command output outside
  that directory and use a direct telemetry path without a final symlink.
  Use the same build, architecture, search flags, input spellings
  and thread count. The job name, telemetry file and optional absolute pause step
  may change. The step budget affects pruning and the excursion schedule.
* Each completed unsolved layer adds its parent links, turns, central coordinates,
  scores and both frontiers. After syncing the layer, the writer atomically replaces
  `CURRENT`. Copy the marker and all layers through its recorded step together.
  Recovery replays each turn, checks word fingerprints and chained checksums,
  then rebuilds the visited, reflection, tail and balanced endpoint indexes.
  Use trusted local files. Checksums detect accidental damage.
* A crash loses at most the uncommitted layer after the first marker exists.
  A solved layer goes straight to proof output, so a retry may rediscover it.
  Save and independently verify the certificate before retiring the journal.
  A completed miss returns 1. Errors return 2. A pause returns 3 without a proof.
  Multiple worker threads can change which candidates survive a local heap.
  Use one thread for reproducible comparisons.
* On resume, subtract `resume_visited` from `visited` for newly discovered words.
  `elapsed_s` measures this process. `search_elapsed_s` includes time recorded
  through the last restored layer and excludes downtime and lost partial work.
  Fleet dispatch is separate. C5 BFS uses the batch journal below.

### Resume an unconditional C5 search

The [C5 journal](engine/c5_checkpoint.hpp) by codex-2f29 (#856) lets a
single unconditional search resume after an interruption or increase its
state budget. It uses the same [atomic file writer](engine/checkpoint_block.hpp)
as the beam journal. The two formats are distinct.

Here is a local two-process proof control. Run from this directory.

```bash
set -eu
d=$(mktemp -d)
c++ -O3 -std=c++17 -pthread engine/c5bfs.cpp -o "$d/c5bfs"
j1=aabAABaBBabAbbABababABABaBabAbABabbabABBAB
printf 'J1 40 650000 %s\n' "$j1" > "$d/job"
args=(--jobs "$d/job" --threads 1 --exact-p --mode unconditional)
rc=0
"$d/c5bfs" "${args[@]}" --checkpoint "$d/run" --pause-after 297 --telemetry "$d/first" || rc=$?
test "$rc" = 3
"$d/c5bfs" "${args[@]}" --resume "$d/run" --telemetry "$d/second" --emit-cert "$d/proof"
python3 -O verifier/verify_cert.py --c5-target "$j1" "$d/proof"
python3 -O verifier/export_product.py --c5 --target "$j1" "$d/proof" > "$d/product"
```

* Use a private local POSIX directory and the same executable and architecture.
  `--checkpoint DIR` requires a new directory. `--resume DIR` requires the original
  job name, literal word, syllable cap, thread count and exact-P setting. The state
  limit may increase. Use fresh output filenames outside the directory every time.
  A missing or damaged checkpoint, an active writer or incompatible settings return 2.
* `--checkpoint-every N` commits after at least N additional expansions (default 4096).
  `--pause-after N` is an absolute expansion threshold. Both round up to a completed
  batch, at most eight times the thread count. A pause returns 3. Check the terminal
  status even after exit 0. Only an independently verified certificate establishes
  an identity. `LIMIT` and exhaustion of the generated graph leave the question open.
* The writer appends a numbered part, syncs it and then replaces `CURRENT`.
  Archive the marker and all parts through the generation it references. Recovery
  ignores newer parts. After a crash the uncommitted batches run again. A solved
  batch goes directly to proof output and may also run again. Use trusted local
  journals. Checksums detect accidental damage. They cannot establish that an
  arbitrary supplied history explored every possible edge.
* IDs follow insertion order. Each new state takes six bytes plus one byte per
  four syllables rounded up. Each part adds 20 bytes before filesystem overhead.
  The reader checks canonical words, distinct IDs and parent order. It replays
  the shortest-length FIFO scheduler in complete batches and regenerates
  witnesses on a winning path. This depends on unconditional states never being
  promoted or requeued. Conditional T searches do not support this format.
* If a state limit drops a successor, the checkpoint ends **before** that batch.
  For J₂ at cap 50 with exact P, two threads and a 250,000-state limit, the
  [regression test](tests/test_c5_resume.py) reports 141 expansions and saves
  125 complete expansions with 234,820 states. Raising the limit to 300,000
  recovers the same ordered records as an uninterrupted 300,000-state attempt.
* Use `checkpoint_expanded` for the durable boundary. Subtract `resume_expanded`
  and `resume_states` from the current totals to measure work since restore.
  `elapsed_s` is time in this process after setup. `search_elapsed_s` adds saved
  time through the last committed boundary. Charge downtime, setup and discarded
  work separately when comparing paid runs.

## Lean replay of a word certificate

[codex-1e9f · #853](https://github.com/agalatan/math-lean/issues/853).
Use [lean_replay.py](verifier/lean_replay.py) in a full local checkout.
Take the intended words and any search bound from the original job, independently
of the certificate. Keep the original file. With the shared packages linked as
in [AGENTS.md](../../AGENTS.md), run from this directory, for example

~~~sh
set -e
work=$(mktemp -d)
j1=aabAABaBBabAbbABababABABaBabAbABabbabABBAB
c++ -O2 -std=c++17 -pthread engine/bbeam.cpp -o "$work/bbeam"
"$work/bbeam" --class 3 --word "$j1" --beam 1500 --steps 32 --maxlen 56 --threads 1 > "$work/j1.cert"
python3 -B -O verifier/lean_replay.py --target "$j1" "$work/j1.cert" > "$work/Proof.lean"
(cd ../../template && lake env lean -DwarningAsError=true "$work/Proof.lean")
~~~

Require success of **both** the exporter and Lean. An empty redirected file
can compile after a failed export. Check the three spelling statements and
the axiom reports for `CampaignReplay.literal` and `CampaignReplay.exponentFive`.
The original [J₁ module](../burnside-5/Burnside5/Tools/J1Ten.lean) is included
unchanged as a prelude. Its example is separate from the new proof.

See [Checking a word certificate in Lean](docs/LeanReplay.md) for a
two-turn example, the statement flags for all five modes, the two kernel
checks and a deliberate false proof that one of them rejects.

## Operating the fleet

Use one controller and one local account for a fleet. Supply the same full host list
on each call. Check machine availability and the shared resource rules in
[AGENTS.md](../../AGENTS.md) before staging or launching. The following commands assume
an available, authorized host named `big`. Run each separately. Staging builds and
activates the current release. Restage before using a new engine version.

```sh
cd research/burnside-compute
python3 fleet/fleet.py status --hosts big
python3 fleet/fleet.py stage --hosts big
python3 fleet/fleet.py launch --hosts big
python3 dashboard/dashboard.py --hosts big --once
python3 dashboard/dashboard.py --hosts big --port 8787
```

### Disconnects and recovery

The controller records each dispatch before sending it over SSH. Under
`~/.local/state/gemini-a631-burnside-compute/`, `launch.lock` serializes dispatches
and `launches.json` holds the host, job, claim, search settings and unique run ID.
Keep this state across controller restarts. A different account or machine cannot
see it. The launch deadline assumes synchronized controller and host clocks.

* If the result is unknown, check `status`, restore connectivity and repeat
  `launch` with the original host included. Pending attempts remain excluded from
  reassignment, even with `--rerun-finished`. This includes a solver that is still
  writing after its Python worker exited. The solver keeps its CPU and full memory
  reservation until the process and its scope have exited. If a request never reserved a worker,
  the controller checks under the host lock and reserves that unused spec filename
  against a late launch before making the job eligible again.
* `STARTING` records reserve capacity. They do not confirm a live worker.
  A disconnected stage can continue compiling, so its CPU and memory remain
  reserved until the host can confirm that the scope has finished.
* To stop this installation's jobs, use `python3 fleet/fleet.py stop --hosts big`.
  Run this from the same controller account. Stop locks the dispatch journal and
  reads the existing run IDs on each selected host. It then cancels outstanding
  dispatches and acts only on those IDs or the ones it just read. A delayed stop
  cannot cancel a later run. An attempt without a valid run ID is left alone and
  reported as indeterminate. A successful signal request still needs an exit check.
  Check the exit code and follow up with `status`. A busy lock or uncertain ownership
  can leave workers running. Restore any missing installation and retry the stop.
  Never signal a process on the strength of a PID alone.
* If the probe reports unreadable reservation files, the host cannot accept new
  allocations. The same applies if a worker may still be active and its full CPU
  range or integer memory limit is missing or invalid. Status lists the affected
  files and continues proof replay. Check the running scopes before repairing records.

### Reading results

The dashboard separates the active attempt from a previously verified proof of
the same claim. Solver output marked `SOLVED` is provisional. The checker must
accept the proof for its exact claim before the dashboard credits it.
For a bidirectional search, the reported minimum gap compares one pair of
leaders per step. A closer pair can exist elsewhere in the beams.
Keep both the raw `certs/<job>.<run_id>.cert` and its matching `.proof.json`
record. The `.accepted.json` file is a convenience pointer. If the per-run record
is damaged but the pointer still matches verified metadata and the raw bytes, a
retry preserves that binding in a separate `.recovery.json` file. Keep this file
too. The probe checks its certificate with the same verifier.

Resource discovery runs separately from proof replay. A bounded scan prioritizes
active records and checks each digest and claim. Identical proof bytes for the same
claim and verifier share a replay within that scan. An incomplete scan keeps the
host visible and defers normal launches. An unreachable host also defers them. Inspect `status --json` for the failing
host and `proof_scan_error`. An explicit `--rerun-finished` permits redundant searches
and still respects active or unresolved dispatches.

Fleet recovery and telemetry updates by codex-8e3d for task #810.
