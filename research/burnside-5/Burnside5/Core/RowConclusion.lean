-- Burnside5/Core/RowConclusion.lean
import Burnside5.Core.RowCosets
import Burnside5.Core.Residual

namespace Burnside5

namespace Burnside.Row
open Subgroup
variable {G : Type*} [Group G]

private theorem shear_two (x y : G) (m : ℕ) :
    cj x ((x^m*y)^2) = cj (cj x (y^2)) ((cj x y)^m) := by
  have pow : (cj x y)^m = cj (x^m) y := by
    simpa [MulAut.conj_apply, cj] using (map_pow (MulAut.conj y⁻¹) x m).symm
  have fac : (x^m*y)^2 = x^m * (y^2 * cj (x^m) y) := by
    rw [pow_two, pow_two]; unfold cj; group
  rw [fac, pow, show ∀ a b c : G, cj a (b*c) = cj (cj a b) c by
    intro a b c; unfold cj; group]
  rw [Triangle.cj_fix ((Commute.refl x).pow_right m)]
  unfold cj; group

private theorem shear_four (h : Five G) (x y : G) (m : ℕ) :
    cj x ((x^m*y)^4) = cj (cj x (y^4)) (x^m)⁻¹ := by
  rw [Table.powFour h, Table.powFour h, mul_inv_rev]
  unfold cj; group

/-- The subgroup commuting with all three families from the row calculation
contains a subgroup of finite index. -/
theorem finite_row (five : Five G) {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤)
    (H : Subgroup G)
    (h₀ : ∀ m : ℕ, cj (Words.c x y) (x^m) ∈ H)
    (h₁ : ∀ m : ℕ, hword x (x^m*y) ∈ H)
    (h₂ : ∀ m : ℕ, cj (hword x (x^m*y)) (cj x ((x^m*y)^2)) ∈ H) :
    H.FiniteIndex := by
  have hyx : closure ({y,x} : Set G) = ⊤ := by rw [Set.pair_comm, gen]
  have hi := isFiniteRelIndex_top_iff.mpr (Normalizer.finiteN five y x hyx)
  have link (k : ℕ) : cj (cj x (y^k)) y = cj x (y^(k+1)) := by
    rw [pow_succ]; unfold cj; group
  have rel : H.IsFiniteRelIndex (Normalizer.N y x) := by
    unfold Normalizer.N Normalizer.b Normalizer.c Normalizer.f Normalizer.e
    refine Table.table five H x (cj x y) (cj x (y^2)) (cj x (y^3)) (cj x (y^4))
      y rfl ?_ (link 2) (link 3) ?_ h₀ ?_ ?_
    · simpa only [pow_one] using link 1
    · rw [link 4, five]; simp [cj]
    · intro m
      simpa only [hword, shear_two, shear_four five] using h₁ m
    · intro m
      simpa only [hword, shear_two, shear_four five] using h₂ m
  exact isFiniteRelIndex_top_iff.mp (rel.trans hi)

theorem kill (five : Five G) {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤)
    (rigid : ∀ (H : Subgroup G) [H.FiniteIndex] (z : G), (∀ a ∈ H, cm z a = 1) → z = 1) :
    Kill x y := by
  intro v hv hu hw
  let H := Subgroup.centralizer ({v} : Set G)
  have hH : H.FiniteIndex := finite_row five gen H
    (fun m => mem_centralizer_singleton_iff.mpr (hv m).symm)
    (fun m => mem_centralizer_singleton_iff.mpr (hu m).symm)
    (fun m => mem_centralizer_singleton_iff.mpr (hw m).symm)
  exact rigid H v (fun _ ha => Triangle.cm_one_iff.mpr (mem_centralizer_singleton_iff.mp ha).symm)

open Residual

theorem kill_of_quotient {B : Type*} [Group B] [Group.FG B] [(K B).FiniteIndex]
    (five : Five B) {x y : B ⧸ C B} (gen : closure ({x,y} : Set (B ⧸ C B)) = ⊤) :
    Kill x y :=
  kill (five_of_surjective five _ (QuotientGroup.mk'_surjective (C B))) gen
    (centralizes_finiteIndex five)

end Burnside.Row

end Burnside5
