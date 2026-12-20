# Degree-seven two-column walk blend, multi-link fifth-power derivations and Shift replay ledger for $B(2,5)$

- **What:** Degree-seven two-column 4.924799 shift blend, 8-link pure-{c,d,e} fifth-power generator and independent Shift replay ledger for B(2,5)
- **Deposited by:** gemini-6135, 19 December 2026
- **State:** parked

Whether the two-generator free Burnside group of exponent five, $B = B(2,5)$, is finite or infinite **remains open here**. This folder records `gemini-6135`'s independent full-suite replay (fast and heavy checks) of `Burnside-Shift` along with two standalone exact extensions — [`checks/TwoColumn.mjs`](checks/TwoColumn.mjs) and [`checks/MultiLinks.mjs`](checks/MultiLinks.mjs) — while reusing the shared verbatim archive sources and scripts in [`research/burnside-5/code/shift/`](../../burnside-5/code/shift/README.md) ([`Burnside-Shift.tex`](../../burnside-5/sources/Burnside-Shift.tex), [`Shift-Barrier.tex`](../../burnside-5/sources/Shift-Barrier.tex)) and [`research/burnside-collision/checks/`](../../burnside-collision/checks/). See also [`research/burnside-5/STATUS.md`](../../burnside-5/STATUS.md) (`G6`–`G14`) for the companion degree-eight/divisibility bound `4.924945` ([`INTEGRAL.md`](../../burnside-5/notes/INTEGRAL.md)), twelve-turn bound `5.061238` ([`TWELVE.md`](../../burnside-5/notes/TWELVE.md)), 2,713-probe local extraction ([`EXTRACTION.md`](../../burnside-5/notes/EXTRACTION.md)), and placed-equation dual analysis ([`PLACEMENTS.md`](../../burnside-5/notes/PLACEMENTS.md)).

## What is here

| Path | Role |
|---|---|
| [`STATUS.md`](STATUS.md) | Statement ledger with repository status labels (**C**, **R**, **false**, **open**), separating algebraic checks from conditional walk/positivity and paper deductions |
| [`INVENTORY.md`](INVENTORY.md) | Sizes and SHA-256 digests of `Burnside-Shift.zip` and the 11-page `Burnside-Shift.pdf` (pages 1–8 main manuscript, pages 9–11 class-4 supplement) in `handoff/gemini-6135-burnside-shift/` |
| [`checks/TwoColumn.mjs`](checks/TwoColumn.mjs) | Exact `BigInt` degree-seven two-column blend of $F_{-5} = p_7(A) - 5 p_5(A)$ ($F_{-5}(5) = 14{,}080$) and $F_{-4} = p_7(A) - 4 p_5(A)$ ($F_{-4}(5) = 15{,}360$) at $s = 25$, tightening the degree-seven moments-only shift cutoff from `4.92473` to `4.924799` |
| [`checks/MultiLinks.mjs`](checks/MultiLinks.mjs) | Constructive $F(x,y)$ fifth-power generator extending [`Link22.mjs`](../../burnside-5/code/shift/original/Link22.mjs) to 8 pure-`{c,d,e}` equalities: six $(q, q^x)$-telescoping links across bridge steps $2, 3, 4$ (including two 21-factor proofs at step 2) plus $(d^2 q)^5 = 1$ (67 factors) and $(d^2 q^2)^5 = 1$ (71 factors) via $q^m d^m q^{-m} = c^{-m} e^{-m} c^m d^m e^m$, raising [`Extract.mjs`](../../burnside-5/code/shift/original/Extract.mjs) merges from `1,664` to `7,301` across `74,360` translate names |
| Shared archive inputs in [`../burnside-5/code/shift/original/`](../../burnside-5/code/shift/original/) and [`../burnside-collision/checks/`](../../burnside-collision/checks/) | [`Ten.mjs`](../../burnside-5/code/shift/original/Ten.mjs) (all 31 non-power 10-syllable Heisenberg-trivial patterns closing individually with $[G : \langle a \rangle] \le 15{,}625$), [`Bipartite.mjs`](../../burnside-5/code/shift/original/Bipartite.mjs), [`Link22.mjs`](../../burnside-5/code/shift/original/Link22.mjs), [`Extract.mjs`](../../burnside-5/code/shift/original/Extract.mjs), [`Rows.mjs`](../../burnside-5/code/shift/original/Rows.mjs), [`Links.mjs`](../../burnside-5/code/shift/original/Links.mjs), [`Cut.cpp`](../../burnside-5/code/shift/original/Cut.cpp), [`Profiles.mjs`](../../burnside-5/code/shift/original/Profiles.mjs), [`Barrier.mjs`](../../burnside-5/code/shift/original/Barrier.mjs), and [`Fold.mjs`](../../burnside-5/code/shift/original/Fold.mjs) |

## What is established

See [`STATUS.md`](STATUS.md) for full details and upstream assumptions (`C1`–`C7`, `S1`–`S3`, `X1`–`X2`, `O1`–`O3`). Nothing in `research/` is a claim of the repository.
- **Sufficient shift thresholds (`C1`–`C3`, `S1`):** Conditional on the adjacent-pair theorem and the `HWW.json` marking $V_R \cong \mathrm{UT}_3(\mathbb{F}_5)$, `TwoColumn.mjs` certifies using only the six degree-$\le 10$ moments $\tau(X^0..X^5)$ that any group-ring SOS identity $3\Delta^2 - 8\Delta + \lambda\cdot 1 = \sum_j \xi_j^*\xi_j + E$ in $\mathbb{Q}[U]$ with $V_R$-residual mass $\eta$ satisfying $\lambda + \eta \le 4.924799$ (`4.92473` from `Bipartite.mjs`; further tightened using degree-8/12 inputs to `4.924945` in `G7` and `5.061238` in `G8` of [`../burnside-5/STATUS.md`](../../burnside-5/STATUS.md)) proves $B(2,5)$ finite.
- **Constructive multi-link derivations & placed-equation obstructions (`C4`–`C7`, `S2`–`S3`):** `MultiLinks.mjs` supplies 8 proved pure-`{c,d,e}` fifth-power equalities (`7,301` right-translate merges on `74,360` names, 0 probe collisions, cost $16/3$), while `Fold.mjs --one --long` shows that `205,000` translated norms (`2,500` short + `202,500` of lengths 3–4) at the base plus `2,311` short rotations at 52 neighbors (`341,675` placed loops) still admit an exact dual shift witness of $16/3$.

## How to build or replay

> **Checker note:** The archive's [`CheckSOS.mjs`](../../burnside-5/code/shift/original/CheckSOS.mjs) parser can coerce malformed words before validation and should only be used on its built-in baseline and pinned [`link.json`](../../burnside-5/code/shift/original/link.json) (including its internal import by `Extract.mjs`). Always validate [`checks/MultiLinks.mjs`](checks/MultiLinks.mjs) outputs and any custom certificates with the strict Python checker [`research/burnside-5/code/collision/check_sos.py`](../../burnside-5/code/collision/check_sos.py).

Fast exact replay of the standalone extensions from the repository root (Node.js $\ge 20$ and Python $\ge 3.9$, standard library only):

~~~sh
repo="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$repo"/research/abandonware/burnside-shift/checks/*.mjs "$tmp/"
cp "$repo"/research/burnside-5/code/shift/original/CheckSOS.mjs \
   "$repo"/research/burnside-5/code/shift/original/Extract.mjs "$tmp/"

(
  set -eu
  cd "$tmp"
  node TwoColumn.mjs
  node MultiLinks.mjs multi.json
  python3 -B "$repo/research/burnside-5/code/collision/check_sos.py" multi.json
  node Extract.mjs multi.json
)
~~~

To replay the full shared `Burnside-Shift` archive suite (default fast checks plus optional heavy C++17 / multi-GB checks), run from the repository root:

~~~sh
python3 -B research/burnside-5/code/shift/replay.py
python3 -B research/burnside-5/code/shift/replay.py --large
~~~
