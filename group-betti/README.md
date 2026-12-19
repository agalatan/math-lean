# Random mixed words, girth and regular cohomology

The [paper](main.pdf) starts with three applications.

- **Theorem A.** A two-generator residually finite torsion $5$-group admits generating
  triples $(y^3,ay,by^2)$ of exponential girth in balls of linear radius.
- **Theorem B.** One nontrivial law forces vanishing of first reduced regular cohomology
  for $1<p<\infty$. At $p=1$ all torsion groups have vanishing, even with no uniform order bound.
- **Theorem C.** For countable ICC groups with positive first $\ell^2$-Betti number,
  invariant von Neumann subalgebras come from subgroups. The result also holds almost surely
  for random subalgebras equivariant under any nontrivial normal subgroup. A nonscalar sample
  has scalar relative commutant and contains a sequence of group unitaries converging in joint
  moments with $L(G)$ to a Haar unitary free from $L(G)$. The Lean results use reduced
  regular cohomology. The comparison with the first Betti number comes from the literature.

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
`GroupBetti` for the names below. The [statement file](GroupBetti/Statement.lean) and its imports give the formal claims.

- `MW.five_girth` proves Theorem A, including generation for every endpoint and the tail
  estimate for every time. `MW.VN.girth_moments` gives exact moments below the girth.
  `MW.torsion_nonvanishing` supplies the torsion example in Theorem B.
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
  law, excluding only infinite virtually cyclic groups at one (`MW.law_reduced_one_nontrivial_iff`,
  `MW.virtuallyCyclic_ordinaryLaw`, and `MW.virtuallyCyclic_reduced_one_nontrivial` prove
  sharpness at $p=1$). Under nonamenability, regular $\ell^p$-coboundaries are closed and
  virtually cyclic groups are excluded (`MW.lpCoboundary_closed`, `MW.nonamenable_not_virtuallyCyclic`),
  so ordinary regular $H^1(G,\lambda_p)$ vanishes for all $1\le p<\infty$ under ordinary or
  positive-limsup probabilistic laws (`MW.ordinary_lp_vanishing_of_law`,
  `MW.ordinary_lp_vanishing_of_probabilistic_law`). For bounded exponent the exception drops out
  (`MW.bounded_exponent_zero`), and `GroupBetti.burnside` proves vanishing for the full $B(2,5)$
  for every finite $p\ge1$.
- `MW.law_hilbert_regular_zero` extends regular vanishing under any nontrivial ordinary law to
  $\ell^2(G,E)$ for arbitrary complete real Hilbert multiplicity $E$ (including $\mathbb C$ via
  `MW.law_complex_regular_zero`), with closedness under nonamenability (`MW.law_hilbert_regular_inner`)
  and a fixed-point-or-Følner dichotomy (`MW.law_hilbert_fixed_or_folner`). Beyond regular
  coefficients, `MW.square_row_zero_of_reduced_two` and `MW.law_square_row_zero` annihilate
  harmonic cocycles along any single square-summable matrix-coefficient row, and
  `MW.prime_exponent_reduced_zero` kills $\overline H^1(G,\pi)$ on nonamenable finitely generated
  groups of prime exponent whenever finite diagonal-moment vectors are total.
- `MW.VN.subalgebra_rigidity` proves the cohomological form of Theorem C. For countable
  ICC $G$ with $V_p(G)\ne0$ and the same exclusion at one, only a nontrivial normal
  subgroup needs to act. The two measurability assumptions on a random field appear in §9.3.
  The fixed classification and scalar relative commutant hold without countability
  (`MW.VN.relative_rigidity` and `MW.VN.relative_irreducible`).
- `MW.VN.relative_free_haar` and `MW.VN.RandomVN.free_haar_of_regular_class` prove the
  fixed and random free limits of §9.4. One sequence works for every fixed
  $*$-polynomial with coefficients in $L(G)$. Its values converge in trace and satisfy
  $\liminf_n\|P(v_n)\|\ge\|P(u)\|$ for the free Haar unitary $u$ in $L(G*\mathbb Z)$.
- For arbitrary groups $G,D$, `MW.VN.liftHom_onto` identifies the regular copy of each
  factor with its full subgroup algebra. `MW.VN.free_factors` proves that these two
  algebras generate $L(G*D)$ and that every nonempty alternating product of centered
  elements has trace zero.
- For $H=G/\operatorname{FC}(G)$, `MW.VN.walk_free_moments` gives trace convergence
  and the lower norm bound for the projected walks with all $L(H)$ coefficients.
  Under rapid decay on $H$, `MW.VN.walk_strong_limit` adds norm convergence for all
  $C_r^*(H)$ coefficients on the same event. Only the joint law at each time is prescribed.
- For a homomorphism whose kernel has bounded exponent, `MW.Order.rates_of_bounded_kernel`
  proves equality of the lower and upper exponential order rates with their respective images
  along every sequence, allowing infinite orders. `MW.Order.rates_mod_fc` applies this to
  the quotient by a finite FC-centre. Conversely, subexponential maximum element orders along
  a subsequence of word-ball radii kill $V_p(G)$ for $1\le p\le2$ and `Hilbert.chosenTrace G`
  (`MW.Order.vanishing_of_subexponential_orders`, `MW.Order.trace_zero_of_subexponential_orders`),
  and sub-$\exp(a n^{\theta(G)})$ growth kills $V_p(G)$ for all $1\le p<\infty$
  (`MW.Order.vanishing_of_substretched_orders`).
- `Hilbert.bounded_or_proper` and `MW.BP.bpzero_of_exponent` prove property $(\mathrm{BP}_0)$
  for every group of bounded exponent (including $B(d,m)$ via `MW.BP.bpzero_burnside`).
  At exponent five, if a mixing Hilbert cocycle satisfies $\|b(h)\|\le C$ for infinitely many $h$,
  then $4\|b(g)\|^2\le(5+\sqrt5)C^2$ for every $g$ (`Hilbert.sharp_five`).
  On $\bigoplus_{\mathbb N}C_5$ equality holds for some $g$, while $\|b(h)\|=C$ for all but
  finitely many $h$ (`Hilbert.golden_sharp_example`). By contrast,
  `MW.torsion_profile` constructs, for each prime $\ell$, a two-generator residually finite
  torsion $\ell$-group failing $(\mathrm{BP}_0)$, with $V_q(G)\ne0$ for all finite $q\ge2$ and an infinite subgroup $K$. In the real two-column regular model
  the space $U$ of cocycle pairs vanishing on $K$ satisfies
  $1/(2\ell)\le\dim_G U\le 1/\ell$. Every nonzero member gives an unbounded
  nonproper cocycle.

## Reading the formalization

| Start here | Contents |
|---|---|
| [Statement](GroupBetti/Statement.lean) | The main claims and their definitions, independent of the proof modules |
| [Main results](GroupBetti/MainResult.lean) | Proofs of the main propositions and selected applications |
| [Free moments](GroupBetti/Statement/FreeHaar.lean) | The coefficient algebra, signed words and target free product |
| [Free factors](GroupBetti/FreeFactors.lean) | Alternating centered products and generation of the ambient algebra |
| [Norm limits](GroupBetti/Statement/StrongLimit.lean) | Simultaneous evaluations with fixed reduced coefficients |
| [Matrix entries](GroupBetti/MovingLower.lean) and [norm approximation](GroupBetti/NormExtend.lean) | The lower bound and the extension from finite Fourier sums |
| [Returning conjugates](GroupBetti/HaarReturns.lean) | Two indices suffice for a separating sequence, even for torsion |
| [Embedding](GroupBetti/HaarEmbed.lean) and [convergence](GroupBetti/HaarMoments.lean) | The regular representation on right cosets and the Fourier coordinate estimate |
| [Root module](GroupBetti.lean) | Imports MainResult and its proof dependencies |
| [Article](main.pdf) and [TeX source](main.tex) | The manuscript and an appendix matching results to Lean |
| [Research ledger](../research/group-betti/STATUS.md) | Formal claims, hypotheses, scope and open questions |
| [Axiom report](Axioms.lean) | All reported theorems and the [required main results](axioms/required.txt) |

The [required list](axioms/required.txt) covers the three introductory results and the main estimates.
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
