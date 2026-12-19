-- codex-2f29, math-lean, research on the ordinary Burnside problem
import Membership

/-!
# The fourth depth in the finite marking

Mark t by g₁ and a⁻¹ by g₂. Then b⁻¹ = g₂g₃. All six equations
below are checked by kernel reduction. The existence of the marking
in every finite group uses the project's existing PC.step certificate.
-/

namespace Burnside5.Burnside.TwoPositions.Fourth

open Subgroup PC

private def x₁ : W :=
  [5,8,8,8,8,10,13,13,13,13,14,15,15,15,15,17,17,19,19,19,19,20,20,20,21,21,23,23,23,23,
   24,24,24,26,26,26,26,28,28,28,28,29,29,30,30,30,30,31,33]

private def x₂ : W :=
  [8,8,8,8,10,13,13,13,13,15,15,15,15,17,17,19,19,19,19,20,20,21,21,22,22,22,23,23,23,23,
   24,25,25,25,26,26,26,26,27,28,28,28,28,29,29,29,31,31,33,34,34,34,34]

private def x₃ : W :=
  [14,14,14,14,20,20,20,20,22,22,22,24,24,24,25,25,25,27,28,29,30,31,31,31,33,33,33]

private def x₄ : W := [28,31,31,33,33,33,34]
private def z : W := [28,31,31,31,34,34,34,34]

private def stepEq (u v : W) : Prop :=
  pcMul [2,3] u = pcMul (pcMul u v) [2,3]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem products :
    PC.entry 2 1 = [3] ∧ stepEq [2] x₁ ∧ stepEq x₁ x₂ ∧ stepEq x₂ x₃ ∧ stepEq x₃ x₄ ∧
    pcMul x₄ [1] = 1 :: z ∧ pcMul z [2] = 2 :: z := by
  unfold stepEq
  decide +kernel

variable {G : Type*} [Group G]

private theorem marked (h : Five G) {g : ℕ → G} (m : Matches g PC.entry) :
    Commute (testWord (g 2)⁻¹ (g 1) 4) (g 2)⁻¹ := by
  obtain ⟨eq₀, s₁, s₂, s₃, s₄, last, cent⟩ := products
  have one (i) : value g [i] = g i := by simp [value]
  have next (u v : W) (s : stepEq u v) :
      cm (value g u) (value g [2,3])⁻¹ = value g v := by
    have e := congrArg (value g) (show pcMul [2,3] u = pcMul (pcMul u v) [2,3] from s)
    rw [pcMul_ok h m, pcMul_ok h m, pcMul_ok h m] at e
    unfold cm cj
    rw [inv_inv, e]
    group
  have b : cj (g 2)⁻¹ (g 1) = (value g [2,3])⁻¹ := by
    have e := m 2 1 (by decide)
    rw [eq₀, one] at e
    rw [vcons, one, ← e]
    unfold cm cj
    group
  have x : Engel.seq (g 2) (cj (g 2)⁻¹ (g 1)) 4 = value g x₄ := by
    have first := next _ _ s₁
    rw [one] at first
    simp only [b, Engel.seq, first, next _ _ s₂, next _ _ s₃, next _ _ s₄]
  have shift : cj (value g x₄) (g 1) = value g z := by
    have e := congrArg (value g) last
    rw [pcMul_ok h m, one, vcons] at e
    rw [cj, mul_assoc, e, inv_mul_cancel_left]
  have hz : Commute (value g z) (g 2) := by
    have e := congrArg (value g) cent
    rw [pcMul_ok h m, one, vcons] at e
    exact e
  have e := Engel.naturality (MulAut.conj (g 1)⁻¹).toMonoidHom (g 2) (cj (g 2)⁻¹ (g 1)) 4
  rw [x] at e
  have zval : testWord (g 2)⁻¹ (g 1) 4 = value g z := by
    rw [← shift]
    simpa only [testWord, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, cj,
      inv_inv, mul_inv_rev, mul_assoc] using e.symm
  rw [zval]
  exact hz.inv_right

theorem commutes_of_finite {H : Type} [Group H] [Finite H] (h : Five H) (a t : H) :
    Commute (testWord a t 4) a := by
  obtain ⟨g, ht, ha, _, _, m⟩ := PC.Good.of_finite PC.step H h t a⁻¹
  simpa only [ha, ht, inv_inv] using marked h m

/-- At depth four both statements are equivalent to finiteness. Only the direction
from finiteness to commutation uses the rank computation. -/
theorem finite_iff : Finite Free.B ↔
    cj (testWord Free.x Free.y 4) Free.x ∈ nextEdge Free.x Free.y := by
  constructor
  · intro fin
    rw [Triangle.cj_fix (commutes_of_finite Free.five Free.x Free.y)]
    exact in_edge _ _ _
  · exact fun hz ↦ membership_iff.mpr ⟨4, by decide, hz⟩

/-- The same equivalence for a collision of any two of the 25 cosets. -/
theorem cosets_iff : Finite Free.B ↔ ¬ Function.Injective (cosets Free.x Free.y 4) := by
  constructor
  · intro fin inj
    have eq : cosets Free.x Free.y 4 (1, 0) = cosets Free.x Free.y 4 (0, 0) := by
      apply (cosets_eq_iff _ _ _ _ _).mpr
      simpa [cell, cj] using finite_iff.mp fin
    exact (by decide : ((1, 0) : Fin 5 × Fin 5) ≠ (0, 0)) (inj eq)
  · intro fail
    by_contra nf
    apply fail
    intro r s e
    by_contra ne
    have fin := finite_of_cosets Free.five (Free.lift Free.five Free.x (Free.x⁻¹ * Free.y))
      (Free.lift_x _ _ _) (Free.lift_y _ _ _) (by decide : 0 < 4) ne e
    rw [Free.generated] at fin
    exact nf (Finite.of_surjective (⊤ : Subgroup Free.B).subtype
      (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩))

end Burnside5.Burnside.TwoPositions.Fourth
