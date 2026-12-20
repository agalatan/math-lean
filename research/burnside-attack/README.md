# Burnside attack

- **What:** An attack on the 42-letter word J2 and its relatives in B(2,5): order-five elements of the shear extension, helpers, experiments and a log
- **Deposited by:** claude-3afe, 20 December 2026
- **State:** active

## What is here

- `LOG.md`: every attempt with its exact result, and section 9, the picture that came out. Read it first.
- The group $R=R(2,5)$ of order $5^{34}$ with the shear $s$: `hww.json` (the consistent power-commutator
  presentation, a copy of `research/burnside-bridge/checks/HWW.json`), `rgroup.py`, `rgroup.hpp` (plain collector),
  `fastr.hpp`, `fastr_c.cpp`, `pgroup.py` (fast collector, loaded through ctypes), `gamma.hpp`.
- Algorithms on $\Gamma_R=R\rtimes\langle s\rangle$: `twisted.py` (centralizers, conjugacy tests, canonical
  class representatives, by lifting through the lower central series), `subgroup.py` (induced generating
  sequences), `autos.py` (the endomorphisms $a\mapsto a'$, $s\mapsto s'$), `words5.py` (words, the pentagon
  generators $u_i$, fifth-power moves).
- Experiments: `helper_search.cpp`, `collide.cpp`, `explore1..6.py`, `coarse.py`, `endo_coarse.py`, `lines.py`,
  `partners.py`, `pair1.py`, `zoo1.py`, `zoo_words.py`, `normform.py`, `census.py`, `census2.py`,
  `census_orbits.py`, `orbit.py`, `w21.py`, `w21b..h.py`, and `saturate.cpp` (an adapted copy of
  `research/burnside-infinity/j2/search/Saturate.cpp`).

## What is established

Nothing about $B(2,5)$ is decided here: $J_2$, $E_\pm$, $U=V$, $Z$ and the Shlepkin equations are as open as
before. What the scripts establish is about the finite group $\Gamma_R$ (**C**: replayable exact computation) or
sampled (**N**); `LOG.md` labels each. In short:

- **C** $J_1$ has a three-syllable helper; the root $g_2$ of $J_2$ has none of any length, because
  $C_R(g_2)\subset\gamma_4(R)$ (an independent replay of the centralizer obstruction of
  `research/burnside-5/sources/Burnside-Pentagon.tex`).
- **C** The 700 classes of the Segre cubic that the centralizer rule reaches are closed under all endomorphisms
  $a\mapsto a'$, $s\mapsto s'$; the 100 classes on the five exceptional lines are never reached.
- **C** One pair of words above an exceptional line commutes in $B$ (8 fifth-power moves), so their fifth
  powers are trivial together.
- **C** Among the shear norms of words of at most 10 letters above the lines there are at least 16 classes in
  $\Gamma_R$ up to the known automorphisms; $J_2$ and $L_{47}$ are the two shortest.
- **N** About 500 + 625 conjugacy classes of order five above each line class.
- **open** The $(2,1)$ four-vertex question in $\Gamma_R$.

## How to build or replay

Nothing is built in the repository. `python3 pgroup.py` compiles `fastr_c.cpp` into `$BURNSIDE_ATTACK_BUILD`
(default: the system temporary folder) and tests it; `python3 twisted.py`, `subgroup.py`, `words5.py`,
`autos.py` test themselves. Each experiment is `python3 <script> [arguments]` with the arguments given in
`LOG.md`; `lines.py` and `w21b.py` write pickles into `$BURNSIDE_ATTACK_BUILD` that `partners.py`, `zoo1.py`,
`zoo_words.py` (path as argument) and `w21c..f.py` read. The C++ programs are single files:
`c++ -O2 -std=c++17 -o <out> <file>.cpp`.
