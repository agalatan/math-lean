# Random mixed words, girth and regular cohomology

Take independent endpoints of a finitely supported generating walk on a group $G$.
Project them to the quotient by the elements with finite conjugacy class.
When the first harmonic projection has positive trace, the endpoints simultaneously avoid
all reduced mixed relations with up to $\lfloor e^{an}\rfloor$ variable letters,
$k\le e^{an}$ walks and coefficients of length at most $\lfloor an\rfloor$ **each**.
For some $a,c,C>0$ the probability of any such relation at time $n$ is at most $Ce^{-cn}$.
The walk need not be symmetric or lazy.

## Results and scope

- `GroupBetti.mixed_words` gives the exponential estimate. The trace criterion for finitely
  generated groups is `MW.betaOne_pos_iff`.
- `GroupBetti.dictionary` gives a finite coefficient estimate from nonzero real reduced
  regular cohomology in degree one, for $1\le p<\infty$ with virtually cyclic groups
  excluded at $p=1$. The decay exponent is $1$ under finite-set expansion and $1/3$ otherwise.
- `GroupBetti.vanishing_of_law` covers arbitrary groups satisfying a nontrivial ordinary
  law, with the same endpoint exception. For bounded exponent the exception drops out
  (`MW.bounded_exponent_zero_all`). In particular, `GroupBetti.burnside` proves
  vanishing for the full $B(2,5)$ throughout this range. This leaves property (T) and
  finiteness undecided.
- `MW.BP.family` constructs, for each prime $\ell$, a two-generator residually finite
  torsion $\ell$-group and an infinite subgroup $K$. In the real two-column regular model
  the space $U$ of cocycle pairs vanishing on $K$ satisfies
  $1/(2\ell)\le\dim_G U\le 1/\ell$. Every nonzero member gives an unbounded
  nonproper cocycle.

## Reading the formalization

| Start here | Contents |
|---|---|
| [Statement](GroupBetti/Statement.lean) | Word balls, failure event, estimates and ordinary laws |
| [Main results](GroupBetti/MainResult.lean) | Four entry points with their hypotheses |
| [Root module](GroupBetti.lean) | All proofs, including consequences and examples |
| [Manuscript](main.tex) | The article and an appendix matching results to Lean |
| [Research ledger](research/STATUS.md) | Full theorem index, variants, scope and open questions |
| [Axiom report](Axioms.lean) | Declarations checked against the [required list](axioms/required.txt) |

## Build

From the repository root, with the pinned Lean and Mathlib versions, run

```sh
scripts/packages.sh group-betti
scripts/build_pdf.sh group-betti
cd group-betti
lake build --wfail
lake env lean Axioms.lean | python3 ../scripts/check_axioms.py group-betti
```
