-- Burnside5/Core/RadicalEqQuotient.lean
import Burnside5.Core.RadicalEqSharp

namespace Burnside5

/-!
The sharp class bound modulo the centre of the residual. Any failure of
the bound upstairs has its last nontrivial commutator in that centre.
-/
namespace Burnside.RadicalEq
open Subgroup Residual
open scoped commutatorElement
variable {G D : Type*} [Group G] [Group D]

theorem quotient_upper [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    {n : ℕ} (eq : K G = (⊤ : Subgroup G).lowerCentralSeries n)
    (q : G →* D) (sur : Function.Surjective q) (ker : q.ker = C G ⊓ K G) :
    C G = (upperCentralSeries D n).comap q := by
  have : Group.IsPerfect (K G) := perfect h
  have rev (i : ℕ) : (upperCentralSeries D i).comap q ≤ C G := by
    induction i with
    | zero => rw [upperCentralSeries_zero,MonoidHom.comap_bot,ker]; exact inf_le_left
    | succ i ih =>
      apply centralizer_lift
      apply commutator_le.mpr
      intro a ha b _
      apply ih
      change q ⁅a,b⁆ ∈ upperCentralSeries D i
      rw [map_commutatorElement]
      exact mem_upperCentralSeries_succ_iff.mp ha _
  refine le_antisymm ?_ (rev n)
  have aux (i j : ℕ) (e : i + j = n) :
      C G ⊓ (⊤ : Subgroup G).lowerCentralSeries i ≤ (upperCentralSeries D j).comap q := by
    induction j generalizing i with
    | zero =>
      rw [Nat.add_zero] at e
      rw [upperCentralSeries_zero,MonoidHom.comap_bot,ker,eq,e]
    | succ j ih =>
      intro x hx y
      obtain ⟨z,rfl⟩ := sur y
      rw [← map_commutatorElement]
      exact ih (i+1) (by omega)
        ⟨commutator_le_left (C G) ⊤ (commutator_mem_commutator hx.1 (mem_top z)),
         commutator_mem_commutator hx.2 (mem_top z)⟩
  simpa using aux 0 n (Nat.zero_add _)

theorem sharp_mod_center {H : Type} [Group H] {x y : H} (h : Five H)
    (gen : closure ({x,y} : Set H) = ⊤) :
    C H = (upperCentralSeries (H ⧸ (C H ⊓ K H : Subgroup H)) 12).comap
      (QuotientGroup.mk' (C H ⊓ K H)) := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact quotient_upper h (residual_gamma h gen) _ (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _)

end Burnside.RadicalEq

end Burnside5
