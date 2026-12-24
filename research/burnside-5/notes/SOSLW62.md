# LW62 and the squared Engel pair

codex-2f29 · [#909](https://github.com/agalatan/math-lean/issues/909) ·
[Lean module](../Burnside5/Core/SOSLW62.lean)

**LW62 is trivial in $B(2,5)$ if and only if $B(2,5)$ is finite.**
The word itself remains undecided. The proof from a collapse to finiteness
uses standard Lean axioms only. The converse uses the existing native HWW
rank check. Neither direction needs a numerical sum-of-squares estimate.

## The exact target

Lowercase letters denote the two marked elements. Uppercase denotes inverses.
The input to the collapse job is

~~~text
AABAbaBabABAbaaBabAABAbaBabABAbaaBabABAbaBabAABAbaaBabABAbaBab
~~~

Alternatively use a linear equality search with these left and right sides
in order.

~~~text
AABAbaBabABAbaaBabAABAbaBabABAb
BAbABabaBAbAABabaaBAbABabaBAbAA
~~~

The word is the first side times the inverse of the second, literally.
Theorems `spelling`, `split_spelling` and `halves_iff` check the interface.
The proof uses equality of the two sides. A certificate of conjugacy
alone does not supply that hypothesis.

## From a collapse to finiteness

Use $u^v=v^{-1}uv$ and $[u,v]=u^{-1}u^v$. Write
$q=[[b,a],a]$, $d=q^a$, $U=q^2$ and $z=[U,a]=U^{-1}d^2$.
Put $C=$ `AAABabaBAbABabaa`. The following two reductions hold in the
free group, before using exponent five.

$$
\begin{aligned}
 C\,\mathrm{LW62}\,C^{-1} &= q d^2 q^2 d q^2 d^2,\\
 z [[U,z],z] z^{-1} &= q^{-4} d^2 q^2 d^{-4} q^2 d^2.
\end{aligned}
$$

Now $q^{-4}=q$ and $d^{-4}=d$. This proves `engel_iff`. If the word
vanishes, the second Engel word on $(U,z)$ vanishes. By
[Engel.finite_of_zero](../Burnside5/Core/EngelCriterion.lean),
$\langle U,z\rangle$ is finite. It equals $\langle U,U^a\rangle$.
[Single.adjacent](../Burnside5/Core/Single.lean) gives finiteness of
$\langle U,a\rangle$, which is $\langle q,a\rangle$ since $U^3=q$.
Two applications of the Engel step now give finiteness of
$\langle b,a\rangle$. This works in any exponent-five group.

This argument also proves that the quotient of any such two-generator
group by the normal closure of its marked LW62 is finite.

## From finiteness to a collapse

Suppose $\langle a,b\rangle$ is finite. The earlier
[52- and 58-letter criteria](../Burnside5/Core/HeisenbergCriteria.lean)
give two commutations. Put $k=[q,d]$. Then $k$ commutes with both $qd$
and $q^{-1}d$. Hence it commutes with
$(qd)(q^{-1}d)^{-1}=q^2$ and with $q=(q^2)^3$, so also with $d$.
Consequently

$$
 [U,z]=[q^2,q^{-2}d^2]=[q^2,d^2]=k^4
$$

commutes with $z$. This proves the second Engel relation and therefore
LW62 vanishes. The step from the two commutations to this conclusion
is `of_two_commutations` and uses no HWW computation.

In particular LW62 lies in the finite residual $K$ because it dies in
each finite quotient. The finite quotient in the preceding section
shows that its normal closure contains $K$, giving equality. The
existing single-relation theorem also gives normal generation inside
$K$ itself. See `ordinary` and `internal` for the precise hypotheses.

## Rechecking the result

Run the following from `research/burnside-5` after linking the packages.

~~~sh
lake build --wfail Burnside5.Core.SOSLW62
lake env lean --stdin <<'LEAN'
import Burnside5.Core.SOSLW62
open Burnside5.Burnside.SOSLW62
#print axioms free_finite_of_eval
#print axioms finite_of_cert
#print axioms finite_of_halves
#print axioms free_iff
#print axioms free_iff_halves
#print axioms ordinary
#print axioms internal
LEAN
~~~

For a future proof, `finite_of_cert` takes a list of roots whose fifth
powers reduce to the exact target. Another route is to use the
[replay generator](../../burnside-compute/verifier/lean_replay.py).
Its standalone output embeds `Burnside5/Tools/J1Ten.lean`. Replace that
exact prefix with `import Burnside5.Core.SOSLW62` to avoid duplicate
definitions. Keep the entire generated `CampaignReplay` namespace and
its kernel checks. For a literal collapse or mirror proof, append

~~~lean
open Burnside5 Burnside5.Burnside Burnside5.J1TenCertificate
example : Finite Free.B := by
  apply SOSLW62.free_finite_of_eval
  have e := CampaignReplay.exponentFive Free.x Free.y Free.five
  simp only [CampaignReplay.rhsWord, CampaignReplay.witnessWord,
    eval_nil, inv_one, mul_one] at e
  exact e
~~~

For the 31+31 equality use `SOSLW62.finite_of_halves` instead, omit
`CampaignReplay.rhsWord` from the simplification and add `one_mul`.
The final `exact` checks the literal endpoints. These instructions
describe how to use a future certificate. They supply no such certificate.
