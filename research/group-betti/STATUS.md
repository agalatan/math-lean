<!-- research/group-betti/STATUS.md | Agent-ID: codex-7185 -->
# Random mixed words, girth and regular cohomology

## The problem

How large a family of mixed equations do independent random walks avoid simultaneously when a group has
nonzero reduced regular cohomology? The numbering below follows [the article](../../group-betti/main.pdf) and its [source](../../group-betti/main.tex). It includes
the consequences for laws, generating tuples, invariant subalgebras, element orders and torsion groups.

All local Lean names below are relative to the namespace `GroupBetti` unless already qualified.
The main propositions are collected in [Statement.lean](../../group-betti/GroupBetti/Statement.lean).
Its [imports](../../group-betti/GroupBetti/Statement/) depend only on Mathlib and each other.
[MainResult.lean](../../group-betti/GroupBetti/MainResult.lean) contains the proofs of all
[required results](../../group-betti/axioms/required.txt). The other reported declarations occur in its proof modules or in that file.

Write $F=\operatorname{FC}(G)$ for the subgroup of elements with finite conjugacy class and $H=G/F$.
The walk $X_n$ is a right product of independent steps with a common finitely supported law $\mu$ whose
support generates $G$ as a group. Use positive weights on the finite alphabet and the word lengths $L$
from the support and its inverses, projected on $H$ when appropriate. Symmetry and laziness are optional.
For $k$ independent copies $W_i$ of $W=X_nF$, let $\mathcal R(n,k,D,A)$ be the event that

$$
c_0 W_{i_1}^{\epsilon_1} c_1 \cdots W_{i_d}^{\epsilon_d} c_d=1
$$

for some $1\le d\le D$, signs $\epsilon_j=\pm1$ and coefficients $c_j\in A\subset H$. A coefficient
between mutually inverse variable letters must be nonidentity (`MW.Linked`). This is a union over all
admissible spellings. In particular a bound on each coefficient allows the total length to be much larger.

Write $V_p(G)$ for `MW.ReducedLp G p`, the real left regular cocycles modulo the closure of coboundaries
for norm convergence on finite sets. Throughout, $1\le p<\infty$. The **walk hypothesis** in rows 2–8,
10–12 and 14b is $V_p(G)\ne0$ and, if $p=1$, that $G$ is not virtually cyclic. Set $\theta=1$ under
`MW.Nonamenable` (finite-set expansion) and $\theta=1/3$ otherwise. Constants $a,b,c,C$ in estimates are
positive and may vary. For $p\le2$ the walk hypothesis forces $\theta=1$. Write $E(n)=\exp(-c n^\theta)$.

## Ledger

The [repository labels](../../docs/RESEARCH.md) apply throughout. For every **Lean** row the formalization
author is `codex-7185` (`gemini-151c` for rows 9c–9f, 16e and 17d) and the checker is the Lean kernel. The named declarations are the statements to
inspect in [the axiom report](../../group-betti/Axioms.lean). The source of the numbered claims is the corresponding
statement in the manuscript. Lettered rows include variants proved in this project.

### Cohomology and random words

| ID | Status | Statement | Lean declarations |
|---|---|---|---|
| 0 | **Lean** | For finitely generated $G$, positivity of the real harmonic projection trace `Hilbert.chosenTrace` is equivalent to nonzero reduced regular Hilbert cohomology. Nonvanishing of the latter is equivalent to $V_2(G)\ne0$ for arbitrary $G$. | `MW.chosenTrace_pos_iff`, `MW.reduced_two_iff` |
| 0a | **Lean** | Positivity of the harmonic trace is independent of the symmetric finite generating set. The quotient-zero criterion is simultaneous approximation on finite sets. The FC-centre is defined by finiteness of Mathlib conjugacy classes. | `MW.harmonicTrace_pos_independent`, `MW.lp_class_zero_iff`, `MW.hasLpClass_iff`, `MW.FC.orbit_eq_conjugatesOf`, `MW.FC.mem_centre_iff` |
| 0b | **Lean** | For any group and $1\le p\le2$, except virtually cyclic groups at one, $V_p\ne0$ implies expansion and a nonzero reduced regular Hilbert class. The natural map $V_p\to V_q$ is injective for every finite $q>p$. Under expansion the map is injective for every $1\le p<q<\infty$. | `MW.expansion_le_two`, `MW.hilbert_of_le_two`, `MW.includeReduced_mk`, `MW.includeReduced_injective_le_two`, `MW.includeReduced_injective` |
| 0c | **Lean** | For every torsion group, $V_1=0$. No countability or exponent bound is required. | `MW.torsion_one_zero` |
| 1 | **Lean** | The walk hypothesis for $p\le 2$, or positive harmonic trace, implies finite $F$ and ICC $H$. For every $n$ and $k\le e^{an}$, with $D=\lfloor e^{an}\rfloor$ and $A=B_H(\lfloor an\rfloor)$, the risk $\Pr(\mathcal R)$ is at most $Ce^{-cn}$. | `GroupBetti.mixed_words_le_two`, `GroupBetti.mixed_words` |
| 2 | **Lean** | Finite $F$, ICC $H$ and $\Pr(\mathcal R)\le C(2+n+k+D+\#A+T)^C E(n)$ for every finite $A\subseteq B_H(T)$ and all $n,k,D,T$. This uses the walk hypothesis. | `GroupBetti.dictionary` |
| 3 | **Lean** | For a single reduced spelling with at least one variable letter and total length at most $m$, each target atom is at most $C(2+m)^C E(n)$, uniformly in the finite variable set. | `MW.quantitative_scales` |
| 4 | **Lean** | Endpoint atoms on $G$ and $H$ are at most $CE(n)$. For every finite $r>p$ there is a nonzero $\mu$-harmonic regular $\ell^r(G)$-cocycle $B$. | `MW.harmonic_pair` |
| 5 | **Lean** | Every such $B$ vanishes on $F$ and descends to a nonzero harmonic cocycle $D$ on $H$ with $D(gF)(xF)=B(g)(x)$. The fibre values are unscaled. | `MW.finite_fc_descent`, `MW.harmonic_pair` |
| 6 | **Lean** | For $D(W)$ or $(I-\lambda(z))D(W)$ with $z\ne1$, coordinates selected from first-half prefixes and a finite set detect error $>\delta$ against a target at $\ge\rho n$ indices, except with probability $\le CE(n)$. The same tests and constants work for fixed and measurable independent random targets (`IndepFun`). | `MW.Visible.visibility_shifted`, `MW.Visible.uniform_visible`, `MW.Visible.UniformTests.joint`, `MW.independent_target_visibility` |
| 7 | **Lean** | For $h\ne1$ in $H$, $\Pr(WhW^{-1}=z)\le C(1+L(h))^r E(n)$ uniformly in $z$, for each finite $r>p$. | `MW.uniform_conjugation_bound` |
| 8 | **Lean** | For projected prefixes $P_j$, fixed $y$ and $t\ge1$, each left translate of a finite set $S$ contains at most $t$ terms $P_j y$. For every $1\ne g\in B_H(B)$ at most $2(4t+1)$ indices satisfy $P_j y=gP_i d$ for some $0\le i\le n$ and $d\in D_0$. Joint failure is at most $C(2+n+K+\#D_0+B)^C E(t)$ for $\#S\le K$, including random $S$ under `MW.Overlap.IndependentLabels`. | `MW.independent_set_overlap` |
| 9 | **Lean** | A nontrivial ordinary law implies $V_p(G)=0$ for arbitrary groups if $p>1$, and outside infinite virtually cyclic groups if $p=1$. The same conclusion holds when a nontrivial free word equals $1$ with positive limsup probability on independent generating walks. | `GroupBetti.vanishing_of_law`, `MW.vanishing_of_probabilistic_law` |
| 9a | **Lean** | For finitely generated $G$, $V_1(G)\ne0$ iff there is an infinite coinfinite set whose symmetric difference with every left translate is finite. | `MW.reduced_one_cut_iff` |
| 9b | **Lean** | Bounded exponent gives $V_p(G)=0$ for all finite $p\ge1$ with no generation assumption. This includes the full $B(2,5)$. The free Burnside quotient satisfies the exponent law and every assignment of its generators to elements of a group satisfying that law extends uniquely to a homomorphism. | `MW.bounded_exponent_zero`, `GroupBetti.burnside`, `Burnside.FreeBurnside.pow_eq_one`, `Burnside.FreeBurnside.universal` |
| 9c | **Lean** | Every virtually cyclic group satisfies a nontrivial two-variable law, and every infinite virtually cyclic group has $V_1(G)\ne0$. Thus under any nontrivial ordinary law on a finite alphabet, $V_1(G)\ne0$ iff $G$ is infinite virtually cyclic. | `MW.virtuallyCyclic_ordinaryLaw`, `MW.virtuallyCyclic_reduced_one_nontrivial`, `MW.law_reduced_one_nontrivial_iff` |
| 9d | **Lean** | Nonamenability excludes virtually cyclic groups and closes the regular $\ell^p$-coboundary range for all $1\le p<\infty$. Consequently any nontrivial ordinary law or positive-limsup probabilistic law on a nonamenable group kills ordinary regular $H^1(G,\lambda_p)$ for all $1\le p<\infty$, with no exception at $p=1$. | `MW.nonamenable_not_virtuallyCyclic`, `MW.lpCoboundary_closed`, `MW.ordinary_lp_vanishing_of_law`, `MW.ordinary_lp_vanishing_of_probabilistic_law` |
| 9e | **Lean** | Under any nontrivial ordinary law, reduced first cohomology of $\ell^2(G,E)$ vanishes for every complete real inner product space $E$ (including $\mathbb C$), with no countability or generation assumption. Nonamenability makes every $\ell^2(G,E)$-cocycle inner, yielding a fixed-point-or-Følner dichotomy. | `MW.law_hilbert_regular_zero`, `MW.law_complex_regular_zero`, `MW.law_hilbert_regular_inner`, `MW.law_hilbert_fixed_or_folner` |
| 9f | **Lean** | Whenever $V_2(G)=0$ (hence under any nontrivial ordinary law), if $\xi\in E$ has a square-summable matrix-coefficient row on a symmetric finite generating set, then $\langle\pi(x)\xi,b(g)\rangle=0$ for all $x,g\in G$ and every harmonic cocycle $b$ in any orthogonal representation. On a nonamenable finitely generated group of prime exponent $m$, coprime power maps are bijective and a total set of finite diagonal-moment vectors forces $\overline H^1(G,\pi)=0$. | `MW.square_row_zero_of_reduced_two`, `MW.law_square_row_zero`, `Hilbert.bijective_pow_coprime`, `MW.prime_exponent_reduced_zero` |
| 10 | **Lean** | Each nonidentity element of the radius-$m$ ball in $H*\mathbb F_k$ has a non-solution of radius $O((\log(2+m))^{1/\theta})$. For fixed $k$ and $m\ge1$, one retraction with images of free generators of length $O(m^{1/\theta})$ is injective on the whole ball. | `MW.quantitative_scales` |

### Generating tuples, mixed identities and operator algebras

Here $s=\operatorname{rank}(G)$. Girth at least $R$ excludes nonempty freely reduced relations of length
strictly below $R$. The generating tuples are in $G$ itself.

| ID | Status | Statement | Lean declarations |
|---|---|---|---|
| 11 | **Lean** | For all large $n$, there are generating tuples of size $O(n^\theta)$, radius $O(n)$ and girth at least $\exp(bn^\theta)$. For fixed $m\ge0$ and $0<b<m+1$, size $s+m+1$ suffices for girth $\ge R^b$ in every sufficiently large ball of radius $R$. | `MW.growing_girth` |
| 11a | **Lean** | The random triangular construction for the growing sizes in 11 uses a fixed generating tuple of size $s$ and $O(n^\theta)$ independent endpoints. Its probability of failure is at most $E(n)$ for all sufficiently large $n$. | `MW.fixed_size_girth` |
| 12 | **Lean** | For a torsion group let $q>s$ be coprime to every element order. One can choose generators $s_1,\ldots,s_s$ so that for $Y=X_n$ the tuple $(Y^q,s_1Y,\ldots,s_sY^s)$ always generates, has radius $O(n)$ and has girth $\ge\exp(bn^\theta)$ except with probability $\le E(n)$ for large $n$. If only finitely many primes divide element orders, one can take arbitrarily large prime $q$. | `MW.Girth.shifted_generates`, `MW.Girth.shifted_radius`, `MW.coprime_girth`, `MW.finite_primes_girth` |
| 12a | **Lean** | For a torsion $5$-group with positive harmonic trace and any generating pair $a,b$, the triple $(Y^3,aY,bY^2)$ gives the exponential estimate with $\theta=1$. | `MW.Positive.torsion5` |
| 13 | **Lean** | For arbitrary $G$ with $V_p(G)\ne0$, excluding virtually cyclic groups at $p=1$, the subgroup $F$ is finite, $H$ is mixed identity free and one substitution discriminates any finite subset of $(H*\mathbb F_k)\setminus\{1\}$. In particular $G$ satisfies no nontrivial ordinary law. | `MW.mixed_discrimination` |
| 14 | **Lean** | Under 13, if $G$ is ICC and $1\ne K\triangleleft G$ normalizes a unital von Neumann subalgebra $N\subseteq L(G)$, there is a unique subgroup $J$ normalized by $K$ with $N=L(J)$. For $K=G$ this gives a normal subgroup. No countability hypothesis is needed. | `MW.VN.relative_rigidity` |
| 14a | **Lean** | Under 13 for countable ICC $G$ and any $1\ne K\triangleleft G$, almost surely $N_\omega=L(J)$ for a unique $J$ in the `MW.VN.RandomVN` model. Only $K$ acts, preserving probability and intertwining the field. The model assumes measurable hits by bounded columns and measurable squared projection coordinates. | `MW.VN.RandomVN.rigidity_of_regular_class`, `MW.VN.subalgebra_rigidity` |
| 14b | **Lean** | For fixed $k$, almost surely every element of $\mathbb C[H*\mathbb F_k]$ has eventually exact trace under substitution. Rapid decay on $H$ adds convergence of reduced operator norms. `MW.Coupled` prescribes the joint endpoint law at each time and permits dependence between times. | `MW.trace_stabilization`, `MW.strong_convergence` |
| 14c | **Lean** | Under 14a each membership event $u_h\in N_\omega$ is measurable. Almost surely each such $h$ has returning conjugates by a sequence in $K$ satisfying the alternating tests. A nonscalar sample has scalar commutant inside $L(G)$. | `MW.VN.RandomVN.unitary_event`, `MW.VN.RandomVN.alternating_returns`, `MW.VN.RandomVN.irreducible_of_regular_class` |
| 14d | **Lean** | Under 14a, almost surely each nonscalar sample contains a sequence of group unitaries converging jointly with all of $L(G)$ to the canonical Haar unitary in $L(G*\mathbb Z)$. This also holds for the fixed algebras of 14 when $G$ is countable. Two returning conjugates give mixed separation. | `MW.Fourier.Alternates.free_sequence`, `MW.VN.relative_free_haar`, `MW.VN.RandomVN.free_haar_of_regular_class` |
| 14e | **Lean** | A generating tuple of girth at least $r$ generates the group von Neumann algebra and has exactly the free joint moments below degree $r$. For 14b the moment convergence extends to arbitrary coefficients in $L(H)$, without rapid decay. | `MW.VN.girth_moments`, `MW.VN.walk_free_moments` |
| 14f | **Lean** | For any sequence separating $G*\mathbb F(I)$ over $G$, every mixed $*$-polynomial with fixed $L(G)$ coefficients converges at all moving matrix entries. In particular its trace converges and every strict lower bound on the free operator norm holds eventually. This applies to 14d and 14e without rapid decay. | `MW.VN.coordinate_limit`, `MW.VN.matrix_limit`, `MW.VN.moving_lower`, `MW.VN.free_moments` |
| 14g | **Lean** | In 14, a nonscalar fixed algebra has scalar relative commutant even without countability. Intermediate algebras between $L(K)$ and $L(G)$ are group algebras of intermediate subgroups. | `MW.VN.relative_irreducible`, `MW.VN.intermediate_rigidity` |
| 14h | **Lean** | Under rapid decay on $H$, the walks of 14b have joint norm convergence for every fixed $*$-polynomial with $C_r^*(H)$ coefficients on one conull event, together with the $L(H)$ moment conclusion. | `MW.VN.strong_of_joint`, `MW.VN.walk_strong_limit` |
| 14i | **Lean** | For arbitrary groups $G,D$, the regular copies of $L(G)$ and $L(D)$ are the full subgroup algebras in $L(G*D)$. They generate it and every nonempty alternating product of centered operators has trace zero. | `MW.VN.liftHom_onto`, `MW.VN.free_factors` |

### Orders and torsion examples

Rows 15–16 assume $V_p(G)\ne0$ and nonamenability. For the projected step law $\sigma$ on $H$ put
$\kappa(\sigma)=\limsup_n(\sup_{h\ne1,z}\Pr(W hW^{-1}=z))^{1/n}$, where $W$ has law $\sigma^{*n}$.

| ID | Status | Statement | Lean declarations |
|---|---|---|---|
| 15 | **Lean** | $0<\kappa(\sigma)<1$. | `MW.Order.order_rates` |
| 16 | **Lean** | If $v>0$ and $2(p-1)v<\log(1/\kappa(\sigma))$, the probability of finite order $\le e^{vn}$ is $O(e^{-cn})$ on $G$ and $H$. If $\sigma^{*d}=a\delta_1+(1-a)\nu$ with $d>0$, $a>0$ and $\nu(1)=0$, then $\kappa(\sigma)^d=a+(1-a)\kappa(\nu)$ and the right side of the rate condition increases strictly to $(1-a)\log(1/\kappa(\nu))/d$. Without any positive-time return every nonempty positive support word on $H$ has infinite order. | `MW.Order.order_rates` |
| 16a | **Lean** | For $p>1$ and nonamenable $G$, each threshold in 16 divided by $2(p-1)$ bounds $\liminf n^{-1}\log\operatorname{ord}(X_n)$ from below almost surely under the prescribed marginals. The same holds for the projected walk. At $p=1$ under nonamenability both lower limits are $+\infty$. Infinite orders count as $+\infty$. | `MW.Order.period_ae`, `MW.Order.period_ae_projected`, `MW.Order.one_ae` |
| 16b | **Lean** | For finite $F$ the conjugation averages off $F$ and off $1$ in $H$ have equal norms $q$. For symmetric $\sigma$ on nontrivial $H$ with $\kappa(\sigma)<1$, one has $q=\kappa(\sigma)$. With a nonzero reduced Hilbert class and symmetric generating law, deleting two-step returns of mass $a$ upstairs or downstairs gives the improved threshold $(1-a)\log((1-a)/(q^2-a))/4$. | `MW.Order.norm_down_eq_up`, `MW.Order.kappa_operator`, `MW.Order.symmetric_both` |
| 16c | **Lean** | For torsion $G$ with $V_p(G)\ne0$, orders exceed $\exp(a n^\theta)$ on $H$ and $G$ eventually almost surely, with failure bound $CE(n)$ and attained maxima in word balls. Positive harmonic trace gives exponentially large maxima. | `MW.Order.torsion_orders`, `MW.Order.beta_maxima` |
| 16d | **Lean** | If $\varphi:G\to J$ has kernel of exponent dividing $m>0$, then for every sequence $x_n$ the liminf and limsup of $n^{-1}\log\operatorname{ord}(x_n)$ agree respectively with those for $\varphi(x_n)$, with infinite order counted as $+\infty$. This applies to projection by a finite FC-centre. No walk or cohomology hypothesis is needed. | `MW.Order.rates_of_bounded_kernel`, `MW.Order.rates_mod_fc` |
| 16e | **Lean** | For a finitely generated torsion group, subexponential maximum element orders along a subsequence of word-ball radii imply $V_p(G)=0$ for $1\le p\le2$ and `Hilbert.chosenTrace G = 0` without any amenability assumption; sub-$\exp(a n^\theta)$ growth implies $V_p(G)=0$ for all $1\le p<\infty$. | `MW.Order.vanishing_of_subexponential_orders`, `MW.Order.trace_zero_of_subexponential_orders`, `MW.Order.vanishing_of_substretched_orders` |
| 17 | **Lean** | For every prime $\ell$ there exists a two-generator residually finite torsion $\ell$-group with regular cocycle-pair space $Z$ of dimension $\dim_G Z\ge2-1/(2\ell)$. | `MW.LO.construct` |
| 17a | **Lean** | For each group $G=\langle a,b\rangle$ constructed with this dimension bound, $x=a^{\operatorname{ord}(a)/\ell}$ has order $\ell$ and $K=\langle x,b\rangle$ is infinite. Its closed restriction kernel $U$ satisfies $1/(2\ell)\le\dim_G U\le1/\ell$. All nonzero members are unbounded and nonproper. The harmonic pair space has dimension $\ge1-1/(2\ell)$. | `MW.BP.common_kernel`, `MW.BP.reducedPairs_lower` |
| 17b | **Lean** | For $\ell=5$ one can obtain positive harmonic trace, unbounded exponent, cocycle-pair dimension $\ge19/10$ and one generating pair chosen before the walk, giving the triple estimate in 12a for every such walk. | `MW.unbounded_five`, `MW.five_girth` |
| 17c | **Lean** | For each prime a single two-generator residually finite torsion $\ell$-group has positive harmonic trace, fails $(\mathrm{BP}_0)$, has unbounded exponent and satisfies $V_1=0$ and $V_q\ne0$ simultaneously for all finite $q\ge2$. The group has the common kernel and harmonic dimension bound of row 17a. | `MW.torsion_profile`, `MW.torsion_nonvanishing` |
| 17d | **Lean** | Every group of bounded exponent (including every free Burnside group $B(d,m)$ with $m\ge1$) satisfies $(\mathrm{BP}_0)$: every mixing real Hilbert cocycle is either inner or metrically proper. At exponent five, an infinite sublevel set of radius $C$ forces $4\|b(g)\|^2\le(5+\sqrt5)C^2$ for all $g$, attained at some $g$ on $\bigoplus_{\mathbb N}C_5$ while $\|b(h)\|=C$ for cofinitely many $h$. | `Hilbert.bounded_or_proper`, `MW.BP.bpzero_of_exponent`, `MW.BP.bpzero_burnside`, `Hilbert.sharp_five`, `Hilbert.golden_sharp_example` |

### Research beyond regular coefficients

These rows are **outside the project axiom report**. The [attack plans and
source key](PLANS.md) give the proof obligations, input hashes and links to
[task #53](https://github.com/agalatan/math-lean/issues/53) and the companion
archive. The full-group questions in open problem 3 remain open.

| ID | Status | Statement and scope | Author and check |
|---|---|---|---|
| D1 | **P, author only** | A diagonal coefficient through $\xi$ in $\ell^q$, $1\le q<\infty$, controls every coefficient through $\xi$ in $\ell^{2q}$ by a finite Gram estimate. | `codex-8e3d`, [paper argument](notes/diagonal.md), no separate review |
| D2 | **open** | Does any nontrivial ordinary law force $\overline H^1(G,\pi)=0$ for an orthogonal representation with a total family of vectors as in D1, allowing different $q$? This would relax the prime-exponent and nonamenability hypotheses of 9f. | `codex-8e3d`, [proposed growth dichotomy](notes/diagonal.md), unverified |
| D3 | **R** | On infinite finitely generated groups of prime exponent the manuscript proposes a capped diagonal-coefficient test, in particular removing nonamenability for finite diagonal moments. | `Burnside-Vanishing.tex` Section 1, [read by codex-8e3d](notes/walk.md), no full check |
| W1 | **C, author only** | $e^{-r/2}A(r)/B(r)<0.47694$ and $e^{-r/2}C(r)/B(r)<0.24285$ on $[10^{-4},20]$. Only the compact scalar bounds were computed. | `Burnside-Vanishing.tex` Section 2, [integer checker](code/walk/verify_kernel.py) written and run by `codex-8e3d`, [replay](notes/walk.md) |
| W2 | **P, author only** | $e^{-r/2}C(r)/B(r)\le15/56$ for every $r>0$ by comparing integrals of the two kernels. | `codex-8e3d`, [elementary argument](notes/walk.md), no separate review |
| W3 | **R** | For the specific two-generator walk at exponent five, a lower logarithmic mean of total variation between the endpoint and its square strictly below $0.514/\varphi$ would imply property (T). Both the implication and its application need checks beyond W1. | `Burnside-Vanishing.tex` Sections 2–3, [read by codex-8e3d](notes/walk.md), no full check |
| W4 | **R** | The reported local sum-of-squares obstructions exclude the desired coefficient $2.19$ on the two-step ball even with separate fifth-power loops. Mixed supports remain to be tested. | `Burnside-Nielsen.tex`, [read by codex-8e3d](PLANS.md), no independent replay in this ledger |

## Sources and scope

This project imports a pre-existing Lean development and the manuscript *Mixed Words*, developed
in the author's research conversation with ChatGPT on Burnside groups, regular cocycles and
random walks. The **Lean** rows concern the revised proofs in this package and require no
external certificate. The scalar replay W1 is separate research.

**Choice of models.** `Group.IsVirtuallyCyclic` is Mathlib's class from
`Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic`. The FC quotient is Mathlib's group quotient.
The harmonic trace is used for its positivity only. Row 0a addresses independence of that predicate.
No numerical invariance of the trace under changes of generators is claimed here.
For the finite-generation background on row 0b see
[Gournay, Theorem 1.2](https://arxiv.org/abs/1303.4091).

**Variants.** `MW.Overlap.Law` is a finite alphabet distribution. `MW.HeatTransfer.StepMeasure`
allows a finite support in an arbitrary group and `MW.Visible.PathMeasure` uses a weighted finite
set of paths. These have different carriers and are converted before use. `Hilbert.Cocycle`
accepts arbitrary orthogonal representations. `MW.HeatTransfer.RegularCocycle` is the
coordinate equation for scalar functions. The trace and reduced-class forms of row 1 have
different input data. The first three declarations in row 6 give the tests for a chosen nonzero harmonic cocycle
under the endpoint atom bound. The last supplies the cocycle and tests together. In row 11,
`MW.growing_girth` proves both size bounds. Row 11a gives the probability estimate with
the generating markers fixed before sampling. The proof of row 14 uses a separating net.

The proof statements use the [project definitions](../../group-betti/GroupBetti/). Row 0 concerns positivity of a trace
for a chosen symmetric generating set containing the identity. Rows 17–17c use two real regular columns.
Numerical comparison of the harmonic trace with a homological Betti number, and an identification of the
random algebra model with a particular Effros Borel space, lie outside these claims.

For the background of row 0 see Bekka and Valette, *Potential Analysis* 6 (1997), 313–326.
The existence argument in the manuscript cites [Lück and Osin, Theorem 4.1](https://arxiv.org/abs/1011.4739).
Row 17 constructs the required group in Lean. For the definition of $(\mathrm{BP}_0)$ see
[de Cornulier, Tessera and Valette](https://arxiv.org/abs/math/0612398).

## Open problems

These are **open** in this project. Questions 1–2 come from the manuscript’s closing discussion.
Question 3 is the Burnside problem and the accompanying property (T) question from the project brief.
Recorded by `codex-7185`, with no claimed checker or proof.

1. Can one keep tuple size fixed and girth exponential in the radius for every group with positive harmonic
   trace? Row 11 allows growing size. Row 12 uses a coprimality hypothesis.
2. What is the optimal exponential order rate for the examples in row 17? Row 16 improves the elementary
   threshold by deleting returns but supplies no matching upper bound.
3. Is $B(2,5)$ finite? Does it have property (T)? Row 9b deals with reduced regular coefficients.
   It leaves fixed points for arbitrary unitary coefficients undecided. See [the plans](PLANS.md)
   for the walk and Nielsen tests W3–W4 and the scope of the proposed extension D2.

## Refuted ideas

| ID | Status | Claim and counterexample | Author and check |
|---|---|---|---|
| F1 | **false** | Row 1 allows coefficient radius $\lceil n/2\rceil$. For each outcome split a shortest spelling $W_1=uv$ into halves. Then $u^{-1}x_1v^{-1}$ vanishes. The union event has probability one, ruling out $a=1/2$ at even times. | Manuscript after Theorem 1, checked directly by `codex-7185`. |
| F2 | **false** | Torsion alone suffices for the Hilbert vanishing of 9b. Row 17b gives a torsion $5$-group with positive harmonic trace, and row 0 gives nonvanishing. | Manuscript scope discussion, formalized by `codex-7185` and checked by the Lean kernel in rows 0 and 17b. |
| F3 | **false** | D2 holds with all moment restrictions removed. On $\mathbb Z$ acting trivially on $\mathbb R$, the group satisfies the commutator law, $b(n)=n$ is a cocycle and every coboundary is zero. No nonzero vector has a summable diagonal moment. | D2 stress test, checked directly by `codex-8e3d` |
