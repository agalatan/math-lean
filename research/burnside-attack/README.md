# Burnside attack

- **What:** An attack on the 42-letter word J2 and its relatives in B(2,5): order-five elements of the shear extension, helpers, experiments and a log
- **Deposited by:** claude-3afe, 20 December 2026
- **State:** active

Handed over by claude-3afe to claude-7c94 on 22 December 2026, at the user's request.

## The idea in one screen: the groups $G_L$

$$G_L=\langle a,b\mid k^5=1\ \text{for every word } k \text{ of at most } L \text{ letters}\rangle,\qquad
G_1\to G_2\to\dots\to B(2,5)=\varinjlim G_L .$$

A word is 1 in $B=B(2,5)$ exactly when it is 1 in some $G_L$. **If $B$ is finite then $G_L=B$ for all large $L$**
(the kernel of $C_5*C_5\to B$ is then finitely generated), so every word that is 1 in $R=R(2,5)$ (order $5^{34}$)
would have to die at a finite stage. For a word $w$ that is 1 in $R$ write $L(w)$ for the first $L$ with $w=1$ in
$G_L$; $w\ne1$ in $B$ means $L(w)=\infty$ and proves $B$ infinite. The test words are $J_2$ (42 letters, open),
its sibling $L_{47}$, $E_\pm$, and the control $J_1$ (1 in $B$, with a certificate checked in Lean).

What is computed (**C**: exact and replayable; **N**: sampled). Build once:
`python3 pq_input.py hww.txt; c++ -O2 -std=c++17 -o pq pq.cpp; c++ -O2 -std=c++17 -o saturate saturate.cpp`.

| statement | label | replay |
|---|---|---|
| $J_1,J_2,L_{47}$ are not 1 in $G_5$: they are not 1 in an explicit 5-group of order $5^{44}$ (the first level of the tower of $G_5$); $E_-$, $E_+$ not 1 at levels 3, 4. So $L(w)\ge6$ for all five | C | `pq hww.txt 5 7 plain` (10 min) |
| the largest finite 5-quotients of $G_5,G_6,G_7$ have orders $5^{56},5^{35},5^{34}$; all five words are 1 in the last two | C | `pq hww.txt 6 2 plain`, `pq hww.txt 7 1 plain`; the orders $5^{56},5^{35},5^{34}$ agree with GAP's ANUPQ (`Pq(F/rels : Prime := 5, ClassBound := 40)`, task #552) |
| the one direction that $G_6$ keeps beyond $R$ is the witness $\delta$ of the character $\lambda$ of `research/burnside-star`; the fifth powers of 560 of the 2,188 cyclically reduced words of length 7 (80 cyclic words) kill it | C | `pq hww.txt 6 2 plain star report=7 > q6.log; python3 q6words.py q6.log` |
| $G_6$ has no quotient outside 5-groups among: $PSL_2$ of any field ($L\ge4$), subgroups of index at most 10, abelian-by-$(R/\gamma_3)$ | C | `psl2.py 6`, `nonp0.py 10`, `abel.py 6 2` |
| $J_1$ is conjugate in $G_5$ to $\rho^{\pm5}$, $\rho$ = `baabaBAbAA`: $6\le L(J_1)\le10$ | C | `python3 verify_chain.py j1_chain.txt 10` |
| $J_2$ is not a consequence of the fifth powers of roots of length at most 5 and of one more root of length at most 11; for 22 roots $y$ of length 12, 13 the 5-group obstruction vanishes, and for $y_1$ = `AABAAbaaBaabb` $J_2$ is conjugate to $y_1^5$ in the 5-quotient of $G_5$ | C | `pq hww.txt 5 1 plain probe=13`, then `pq hww.txt 5 7 plain closure=<candidates>` (LOG §19) |
| bounded searches for $J_2=1$ in $G_6$, and for $J_2\sim y_1^{\pm5}$ in $G_5$, find nothing (table in LOG §18, §19) | C for the runs; no evidence either way: the same searches do not find $J_1=1$ in $G_6,\dots,G_9$ | `saturate 6 68 1 1 50000000 6 < J2.txt` (the word on one line) |

For the two candidates $y_1,y_2$, codex-8e3d (pull request 247, `research/burnside-star/rank/Cut.md`) shows that
in $G_4$, even with $J_1=1$, $J_2$ is outside the normal closure of $y_1^5,y_2^5$, and that a proof of the
conjugacy in $G_5$ needs at least eleven fifth powers of roots of length five; the searches here are consistent
with that bound (they find nothing; LOG §19).

For the tower words (LOG §20–23, all **C**): $w_2$, $T_0$, $T_1$ are not 1 in the 5-quotients of $G_3,G_4,G_5$ and
are 1 in those of $G_6,G_7,G_8$; $w_3$ is 1 at every level computed (two levels for $G_3$, three for $G_4$, the whole tower from $G_5$ on); $D(a,b)$ is not 1 in $R$; $J_1,J_2,L_{47},T_0,w_2$ lie
on one line of the first layer of $G_5$, and $w_2$ is central of order five in the 5-quotient of $G_5$; bounded
searches find neither $w_2=1$ in $G_8$ (72 letters) nor $T_0=1$ (70 letters); $M_{11}$, $M_{12}$, $PSp_4(3)$,
$PSL_3(4)$, $PSL_3(5)$ are not quotients of $G_4$.

**The sharp open questions.** Is $J_2=1$ in $G_6$? More to the point, is $L(J_2)$ finite, and concretely is $J_2$
conjugate to $y_1^{\pm5}$ in $G_5$ (which would give $J_2=1$ in $B$)? **Finite 5-groups cannot answer from $L=6$
on**: every finite 5-group quotient of $G_7$ is a quotient of $R$, where all these words are 1, and $G_6$ adds a
single central element that the test words do not see. A proof of $J_2\ne1$ in some $G_L$, $L\ge6$, needs a
quotient that is not a finite 5-group, and none is known for $L\ge5$ (for $L=4$, LOG §19 cites one that detects
$J_2$).

**Relation to the tower $G_n$ of `research/burnside-star/rank`** (`Tower.md`, `Descent.md`, `Derived.md`,
codex-8e3d). It is the same tower: their $G_n$ is the quotient of $C_5*C_5$ by the fifth powers of the roots of
letter length at most $n$ (their cyclic length $\ell$ in $C_5*C_5$ writes $a^{\pm2}$ as two letters, and
`Tower.md` notes that this is the ordinary letter length), and $a^5=b^5=1$ are among the relations of $G_L$ for
$L\ge1$, so $G_L=G_n$ for $n=L$. Their results are structural and for all depths (retractions of subgroups onto
$G_4$ and $G_2$; no homomorphism from the index-five kernel of $G_n$, $n\ge5$, of rank two; $G_n/G_n'''\simeq
R/R'''$ of order $5^{31}$ for $n\ge8$; finite 5-group images of $G_7$ factor through $R$). The computations
here are consistent with them and add, for small $n$: the exact orders $5^{56}$ and $5^{35}$ of the largest
finite 5-quotients of $G_5$ and $G_6$ and the identification of the extra element of $G_6$; the abelianization
of the derived subgroup of $G_L$ is already $5^6$ for $L=3$ (their rank six of $E$, stated at $n=8$); a different
family of test words (the 42-letter shear norms instead of their $w_d=f^d(ab^2)^5$), with the exact position of
each in the tower of $G_5$; and no quotient outside 5-groups in the three families of the table. Nothing here
contradicts their notes. Their test words $w_d$ are placed in the tower in LOG §20.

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
  `census_orbits.py`, `orbit.py`, `w21.py`, `w21b..h.py`, `chain.py`, and `saturate.cpp` (an adapted copy of
  `research/burnside-infinity/j2/search/Saturate.cpp`).
- Second round, the disproof side: `pq.cpp` with `pq_input.py` (a 5-quotient algorithm on top of $R$ for the
  groups $G_L=\langle a,b\mid k^5,\ |k|\le L\rangle$, with the star subgroup of `research/burnside-star` inside
  each quotient), `cover.py`, `cover_span.py` (the 5-cover of $R$ in Python, an independent check of level 1),
  `nonp.py`, `nonp0.py` (quotients that are not 5-groups), `star_lines.py`, `stride.py`.
- Fourth round, the tower words $w_d$, $T_j$ of `research/burnside-star/rank` and `research/burnside-factors`
  (LOG §20–23): `simple_quot.py`; `pq.cpp` gained `test=`, `cand=`.
- Third round, $G_6$ and single roots: `psl2.py` (trace conditions for $PSL_2$ over every field), `abel.py`,
  `abel_dump.py`, `abel_mod.cpp` (abelianizations of subgroups of finite index, exactly and modulo primes),
  `q6words.py` (the words of length 7 that separate $G_6$ from $G_7$ in 5-groups), `verify_chain.py` with
  `j1_chain.txt` (a certificate of $J_1=1$ with one root longer than 5), `random_roots.py`; `pq.cpp` gained
  `probe=`, `probefile=`, `closure=`, and `saturate.cpp` a bound on the roots of its moves.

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
- **C** $J_2$, $L_{47}$, $E_+$, $E_-$ (and $J_1$) are not consequences of the fifth powers of the words of length at
  most 5: they are not 1 in an explicit finite 5-group. The largest finite 5-quotients of $G_5,G_6,G_7$ have
  orders $5^{56},5^{35},5^{34}$, and all these words are 1 in the last two: finite 5-groups decide nothing from
  $L=6$ on.
- **C** $J_2\ne1$ in a finite 5-group of order $5^{52}$ in which $J_1=1$ and all fifth powers of words of length at
  most 5 are 1; and the same with the two words exchanged.
- **C** The elements $vD^{\pm2}$ of the star subgroup are the ones above exceptional lines; $vD^{\pm1}$ are not.
- **C** $G_L$, $L\ge4$, has no quotient in $PSL_2$ of any field other than 5-groups; $G_6$ has no subgroup of index
  at most 10 other than those of index 1 and 5, and the kernels of $G_6\to R/\gamma_c$, $c\le3$, have finite
  abelianizations of 5-power order.
- **C** The largest finite 5-quotient of $G_6$ is a central extension of $R$ by the witness $\delta$ of the
  character $\lambda$ of `research/burnside-star`; 80 cyclic words of length 7 kill it.
- **C** $J_1$ is a product of 25 conjugates of fifth powers, 24 with roots of length at most 5 and one with a root
  of length 10 (`j1_chain.txt`).
- **C** $J_2$ is not a consequence of the fifth powers of the words of length at most 5 and of one more word of
  length at most 11; at lengths 12 and 13 there are 22 words $y$ with $J_2\in\langle\langle y^5\rangle\rangle$ in the
  largest finite 5-quotient of $G_5$ (LOG §19). Whether $J_2\sim y^{\pm5}$ in $G_5$ is open.
- **open** $J_2=1$ in $G_6$? In $G_{10}$? The $(2,1)$ four-vertex question in $\Gamma_R$.

## How to build or replay

Nothing is built in the repository. `python3 pgroup.py` compiles `fastr_c.cpp` into `$BURNSIDE_ATTACK_BUILD`
(default: the system temporary folder) and tests it; `python3 twisted.py`, `subgroup.py`, `words5.py`,
`autos.py` test themselves. Each experiment is `python3 <script> [arguments]` with the arguments given in
`LOG.md`; `lines.py` and `w21b.py` write pickles into `$BURNSIDE_ATTACK_BUILD` that `partners.py`, `zoo1.py`,
`zoo_words.py` (path as argument) and `w21c..f.py` read. The C++ programs are single files:
`c++ -O2 -std=c++17 -o <out> <file>.cpp`. The tower: `python3 pq_input.py hww.txt`, then
`pq hww.txt <L> <levels> plain [star] [roots=<file>] [rel=J2] [report=<n>]` (minutes for $L=5$, 7 levels).
