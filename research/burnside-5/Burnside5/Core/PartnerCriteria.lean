-- Burnside5/Core/PartnerCriteria.lean
import Burnside5.Core.FortyTwo
import Burnside5.Core.HeisenbergCriteria

namespace Burnside5

/-! Explicit heavy fifth-power partners matching the 42-, 52-, and 58-letter finiteness
criteria and the 76-letter neighbor commutator in `Q₁₅(G₅) ≅ G₅^(5)` (`|Q₁₅(G₅)| = 5^56`).

Each partner word `P` is verified in the Lean kernel to evaluate to `1` in every group of
exponent dividing five via a two- or one-element `J1TenCertificate` reduction (`decide +kernel`).
Consequently, any `BIDIR_CONJ` certificate replayed by `verifier/lean_replay.py` (`exponentFive`)
witnessing `eval x y lhsWord = eval x y witnessWord * eval x y P * (eval x y witnessWord)⁻¹`
immediately yields `eval Free.x Free.y lhsWord = 1`; for the 52- and 58-letter criteria this
proves `Finite Free.B` using standard axioms (`[propext, Classical.choice, Quot.sound]`) only,
and for the 42-letter criterion via `FortyTwo.finite_of_zero` (`Axis.passA`/`Axis.passB`, zero
HWW table dependence). -/
namespace Burnside.PartnerCriteria
open Subgroup J1TenCertificate J1TenCertificate.Letter HeisenbergCriteria

/-- `{a, b, A, B}` campaign spelling of `FortyTwo.letters` (`a ↦ x`, `b ↦ y`). -/
def ab42 : String := "BAbABaabAABaabABAbaBabABAbaaBAAbaaBAbABaba"

/-- `ab42` encoded as a `J1TenCertificate.Word` (`lean_replay.py` `lhsWord`). -/
def certTarget42 : Word :=
  [B, A, b, A, B, a, a, b, A, A, B, a, a, b, A, B, A, b,
   a, B, a, b, A, B, A, b, a, a, B, A, A, b, a, a, B, A,
   b, A, B, a, b, a]

theorem certTarget42_spelling : certTarget42.map encode = ab42.toList := by decide +kernel

theorem eval_certTarget42 {G : Type*} [Group G] (x y : G) :
    eval x y certTarget42 = FortyTwo.word x y := rfl

/-- Palindromic 60-letter 2-factor length-6 fifth-power partner `(AABBab)^5 * (baBBAA)^5`
matching `a B^2 * FortyTwo.word * b^2 A` in `Q₁₅(G₅)` (`m_min = 2` for `6 ≤ |u|_cyc ≤ 11`;
single-root `p_min^(1) ≥ 12`). -/
def abPartner60_W42 : String :=
  "AABBabAABBabAABBabAABBabAABBabbaBBAAbaBBAAbaBBAAbaBBAAbaBBAA"

def partner60_W42 : Word :=
  [A, A, B, B, a, b, A, A, B, B, a, b, A, A, B, B, a, b,
   A, A, B, B, a, b, A, A, B, B, a, b, b, a, B, B, A, A,
   b, a, B, B, A, A, b, a, B, B, A, A, b, a, B, B, A, A,
   b, a, B, B, A, A]

theorem partner60_W42_spelling : partner60_W42.map encode = abPartner60_W42.toList := by
  decide +kernel

def roots60_W42 : List Word :=
  [[A, A, B, B, a, b],
   [b, a, B, B, A, A]]

theorem partner60_W42_checked : reduce roots60_W42 [] = partner60_W42 := by decide +kernel

/-- 78-letter 2-factor length-7 fifth-power partner `(BAbabaB)^5 * (AbABBabbABAbaBa)^5`
matching `a b^2 a^2 * word52 * A^2 B^2 A` (`abbaa · word52 · AABBA`) in `Q₁₅(G₅)`
(`m_min = 2` for `6 ≤ |u|_cyc ≤ 8`). -/
def abPartner78_W52 : String :=
  "BAbabaBBAbabaBBAbabaBBAbabaBBAbabaBAbABBabbABABabbABABabbABABabbABABabbABAbaBa"

def partner78_W52 : Word :=
  [B, A, b, a, b, a, B, B, A, b, a, b, a, B, B, A, b, a,
   b, a, B, B, A, b, a, b, a, B, B, A, b, a, b, a, B, A,
   b, A, B, B, a, b, b, A, B, A, B, a, b, b, A, B, A, B,
   a, b, b, A, B, A, B, a, b, b, A, B, A, B, a, b, b, A,
   B, A, b, a, B, a]

theorem partner78_W52_spelling : partner78_W52.map encode = abPartner78_W52.toList := by
  decide +kernel

def roots78_W52 : List Word :=
  [[B, A, b, a, b, a, B],
   [A, b, A, B, B, a, b, b, A, B, A, b, a, B, a]]

theorem partner78_W52_checked : reduce roots78_W52 [] = partner78_W52 := by decide +kernel

/-- 82-letter single-commutator length-7 fifth-power partner `[(AAbbABB)^(-5), ABBAbab]`
matching central `word58` directly (`g = 1`) in `Q₁₅(G₅)` (`m_min = 2` for `6 ≤ |u|_cyc ≤ 8`). -/
def abPartner82_W58 : String :=
  "AAbbABBAAbbABBAAbbABBAAbbABBAAbbABBBABabbabbaBBaabbaBBaabbaBBaabbaBBaabbaBBaBBAbab"

def partner82_W58 : Word :=
  [A, A, b, b, A, B, B, A, A, b, b, A, B, B, A, A, b, b, A, B, B,
   A, A, b, b, A, B, B, A, A, b, b, A, B, B,
   B, A, B, a, b, b, a, b, b, a, B, B, a, a, b, b, a, B, B,
   a, a, b, b, a, B, B, a, a, b, b, a, B, B, a, a, b, b, a,
   B, B, a, B, B, A, b, a, b]

theorem partner82_W58_spelling : partner82_W58.map encode = abPartner82_W58.toList := by
  decide +kernel

def roots82_W58 : List Word :=
  [[A, A, b, b, A, B, B],
   [B, A, B, a, b, b, a, b, b, a, B, B, a, B, B, A, b, a, b]]

theorem partner82_W58_checked : reduce roots82_W58 [] = partner82_W58 := by decide +kernel

/-- 76-letter cyclically reduced neighbor commutator `[U, w]` (`Finiteness/Adjacent/README.md`)
and its 45-letter single length-9 fifth-power partner `(AAbaBAbAB)^5` in `Q₁₅(G₅)`. -/
def abAdjacent76 : String :=
  "ABabABabaBAbaBAbABabaBAAbaBAbaBabABabAABaabABAbaBabABabABAbaBAbaaBAbABabaBAb"

def certTargetAdj76 : Word :=
  [A, B, a, b, A, B, a, b, a, B, A, b, a, B, A, b, A, B, a, b,
   a, B, A, A, b, a, B, A, b, a, B, a, b, A, B, a, b, A, A, B,
   a, a, b, A, B, A, b, a, B, a, b, A, B, a, b, A, B, A, b, a,
   B, A, b, a, a, B, A, b, A, B, a, b, a, B, A, b]

theorem certTargetAdj76_spelling : certTargetAdj76.map encode = abAdjacent76.toList := by
  decide +kernel

def abPartner45_Adj76 : String := "AAbaBAbABAAbaBAbABAAbaBAbABAAbaBAbABAAbaBAbAB"

def partner45_Adj76 : Word :=
  [A, A, b, a, B, A, b, A, B, A, A, b, a, B, A, b, A, B,
   A, A, b, a, B, A, b, A, B, A, A, b, a, B, A, b, A, B,
   A, A, b, a, B, A, b, A, B]

theorem partner45_Adj76_spelling : partner45_Adj76.map encode = abPartner45_Adj76.toList := by
  decide +kernel

def roots45_Adj76 : List Word := [[A, A, b, a, B, A, b, A, B]]

theorem partner45_Adj76_checked : reduce roots45_Adj76 [] = partner45_Adj76 := by decide +kernel

section Evaluation
variable {G : Type*} [Group G] (x y : G)

theorem eval_partner60_eq_one (law : ∀ g : G, g ^ 5 = 1) : eval x y partner60_W42 = 1 :=
  (cert x y partner60_W42_checked).symm.trans (trivial x y law roots60_W42)

theorem eval_partner78_eq_one (law : ∀ g : G, g ^ 5 = 1) : eval x y partner78_W52 = 1 :=
  (cert x y partner78_W52_checked).symm.trans (trivial x y law roots78_W52)

theorem eval_partner82_eq_one (law : ∀ g : G, g ^ 5 = 1) : eval x y partner82_W58 = 1 :=
  (cert x y partner82_W58_checked).symm.trans (trivial x y law roots82_W58)

theorem eval_partner45_eq_one (law : ∀ g : G, g ^ 5 = 1) : eval x y partner45_Adj76 = 1 :=
  (cert x y partner45_Adj76_checked).symm.trans (trivial x y law roots45_Adj76)

/-- Any conjugacy relation `eval x y lhs = w * eval x y rhs * w⁻¹` with `eval x y rhs = 1`
forces `eval x y lhs = 1`. -/
theorem eval_eq_one_of_conj {lhs rhs w : Word}
    (hrhs : eval x y rhs = 1)
    (hconj : eval x y lhs = eval x y w * eval x y rhs * (eval x y w)⁻¹) :
    eval x y lhs = 1 := by
  rw [hconj, hrhs, mul_one, mul_inv_cancel]

/-- A `BIDIR_CONJ` certificate (`lean_replay.py` `exponentFive`) connecting `certTargetAdj76`
to `partner45_Adj76` proves `eval x y certTargetAdj76 = 1` in every exponent-5 group. -/
theorem adj76_eq_one_of_conj_partner45 (law : ∀ g : G, g ^ 5 = 1) (w : Word)
    (h : eval x y certTargetAdj76 = eval x y w * eval x y partner45_Adj76 * (eval x y w)⁻¹) :
    eval x y certTargetAdj76 = 1 :=
  eval_eq_one_of_conj x y (eval_partner45_eq_one x y law) h

end Evaluation

section FinitenessBridges

/-- Sufficiency of `eval Free.x Free.y certTarget42 = 1` via `FortyTwo.finite_of_zero`
(avoiding `PC.Good.of_finite` and the 34-generator HWW table; uses `Axis.passA`/`Axis.passB`). -/
theorem free_finite_of_eval42 (hz : eval Free.x Free.y certTarget42 = 1) : Finite Free.B := by
  have fin := FortyTwo.finite_of_zero Free.five hz
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype (fun z => ⟨⟨z, mem_top z⟩, rfl⟩)

/-- A `BIDIR_CONJ` certificate (`lean_replay.py` `exponentFive`) connecting `certTarget42`
to `partner60_W42` proves `Finite Free.B` via `FortyTwo.finite_of_zero`. -/
theorem free_finite_of_W42_conj_partner60 (w : Word)
    (h : eval Free.x Free.y certTarget42 =
      eval Free.x Free.y w * eval Free.x Free.y partner60_W42 * (eval Free.x Free.y w)⁻¹) :
    Finite Free.B :=
  free_finite_of_eval42
    (eval_eq_one_of_conj Free.x Free.y (eval_partner60_eq_one Free.x Free.y Free.five) h)

/-- A `BIDIR_CONJ` certificate (`lean_replay.py` `exponentFive`) connecting `certTarget52`
to `partner78_W52` proves `Finite Free.B` using standard axioms only. -/
theorem free_finite_of_W52_conj_partner78 (w : Word)
    (h : eval Free.x Free.y certTarget52 =
      eval Free.x Free.y w * eval Free.x Free.y partner78_W52 * (eval Free.x Free.y w)⁻¹) :
    Finite Free.B :=
  free_finite_of_eval52
    (eval_eq_one_of_conj Free.x Free.y (eval_partner78_eq_one Free.x Free.y Free.five) h)

/-- A `BIDIR_CONJ` certificate (`lean_replay.py` `exponentFive`) connecting `certTarget58`
to `partner82_W58` proves `Finite Free.B` using standard axioms only. -/
theorem free_finite_of_W58_conj_partner82 (w : Word)
    (h : eval Free.x Free.y certTarget58 =
      eval Free.x Free.y w * eval Free.x Free.y partner82_W58 * (eval Free.x Free.y w)⁻¹) :
    Finite Free.B :=
  free_finite_of_eval58
    (eval_eq_one_of_conj Free.x Free.y (eval_partner82_eq_one Free.x Free.y Free.five) h)

end FinitenessBridges

end Burnside.PartnerCriteria

end Burnside5
