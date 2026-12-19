# Random mixed words, girth and regular cohomology

The [paper](main.pdf) starts with three applications.

- **Theorem A.** A two-generator residually finite torsion $5$-group admits generating
  triples $(y^3,ay,by^2)$ of exponential girth in balls of linear radius.
- **Theorem B.** One nontrivial law forces vanishing of first reduced regular cohomology
  for $1<p<\infty$. At $p=1$ all torsion groups have vanishing, even with no uniform order bound.
- **Theorem C.** For countable ICC groups with positive first $\ell^2$-Betti number,
  invariant von Neumann subalgebras come from subgroups. The result also holds almost surely
  for random subalgebras equivariant under any nontrivial normal subgroup. A nonscalar sample
  has scalar relative commutant. The Lean results use reduced regular cohomology, with the
  Betti-number comparison supplied by the literature.

## The common estimate

Take independent endpoints of a finitely supported generating walk on a group $G$.
Project them to the quotient by the elements with finite conjugacy class.
When the first reduced regular cohomology is nonzero for some $1\le p\le2$
(excluding virtually cyclic groups at $p=1$), the endpoints simultaneously avoid
all reduced mixed relations with up to $\lfloor e^{an}\rfloor$ variable letters,
$k\le e^{an}$ walks and coefficients of length at most $\lfloor an\rfloor$ **each**.
For some $a,c,C>0$ the probability of any such relation at time $n$ is at most $Ce^{-cn}$.
The walk need not be symmetric or lazy.

## Results and scope

Here $V_p(G)$ denotes first reduced cohomology with real regular coefficients. Open
`GroupBetti` for the names below. The eight main propositions are grouped in the statement file.

- `GroupBetti.mixed_words_le_two` proves the estimate above. `GroupBetti.mixed_words` takes
  positive harmonic projection trace instead. Only positivity is used. It is independent of
  the symmetric generating set by `MW.harmonicTrace_pos_independent`. We make no numerical
  identification of the trace with a homological Betti number.
- `MW.includeReduced_injective_le_two` proves injectivity of the coordinate inclusion
  $V_p(G)\to V_q(G)$ on reduced cohomology for every finite $q>p$ in this range, even for
  groups that are not finitely generated. `MW.torsion_one_zero` proves $V_1(G)=0$ for every
  torsion group, including those of unbounded exponent.
- `GroupBetti.dictionary` gives a finite coefficient estimate from nonzero real reduced
  regular cohomology in degree one, for $1\le p<\infty$ with virtually cyclic groups
  excluded at $p=1$. The decay exponent is $1$ under finite-set expansion and $1/3$ otherwise.
- `GroupBetti.vanishing_of_law` covers arbitrary groups satisfying a nontrivial ordinary
  law, excluding only infinite virtually cyclic groups at one. For bounded exponent the exception drops out
  (`MW.bounded_exponent_zero`). In particular, `GroupBetti.burnside` proves
  vanishing for the full $B(2,5)$ for every finite $p\ge1$ with real regular coefficients.
- `MW.VN.relative_rigidity` proves the deterministic classification. For countable ICC
  $G$ with $V_p(G)\ne0$ and the same exclusion at one, `MW.VN.RandomVN.rigidity_of_regular_class`
  and `MW.VN.RandomVN.irreducible_of_regular_class` prove the random classification and
  the relative commutant assertion. The probability-preserving action and equivariance
  are required only for $1\ne K\triangleleft G$. The field has the two measurability
  hypotheses in §9.3. Section 9.4 derives a free Haar limit inside each nonscalar sample
  on a conull set. That last deduction from returning conjugates is a paper proof.
- For a homomorphism whose kernel has bounded exponent, `MW.Order.rates_of_bounded_kernel`
  proves equality of the lower and upper exponential order rates with their respective images
  along every sequence, allowing infinite orders. `MW.Order.rates_mod_fc` applies this to
  the quotient by a finite FC-centre.
- `MW.torsion_profile` constructs, for each prime $\ell$, a two-generator residually finite
  torsion $\ell$-group with $V_q(G)\ne0$ for all finite $q\ge2$ and an infinite subgroup $K$. In the real two-column regular model
  the space $U$ of cocycle pairs vanishing on $K$ satisfies
  $1/(2\ell)\le\dim_G U\le 1/\ell$. Every nonzero member gives an unbounded
  nonproper cocycle.

## Reading the formalization

| Start here | Contents |
|---|---|
| [Statement](GroupBetti/Statement.lean) | The eight main claims and their definitions, independent of the proof modules |
| [Main results](GroupBetti/MainResult.lean) | Proofs of all eight main propositions and selected applications |
| [Root module](GroupBetti.lean) | Imports MainResult and its proof dependencies |
| [Article](main.pdf) and [TeX source](main.tex) | The manuscript and an appendix matching results to Lean |
| [Research ledger](../research/group-betti/STATUS.md) | Formal claims, hypotheses, scope and open questions |
| [Axiom report](Axioms.lean) | All reported theorems and the [required main results](axioms/required.txt) |

The [required list](axioms/required.txt) matches the standalone propositions one for one.
The [full report](Axioms.lean) also checks the consequences and comparison theorems in the ledger.

## Build

From the repository root, use the pinned Lean and Mathlib versions. The PDF check recompiles the article and verifies that the committed [main.pdf](main.pdf) carries the current source hash.

```sh
scripts/packages.sh group-betti
scripts/build_pdf.sh --check group-betti
python3 scripts/make_arxiv.py --check group-betti
cd group-betti
lake build --wfail
lake env lean Axioms.lean | python3 ../scripts/check_axioms.py group-betti
```

After editing the article, run `scripts/build_pdf.sh group-betti` from the repository root and commit `main.pdf` with the source.
