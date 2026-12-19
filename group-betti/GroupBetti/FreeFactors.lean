-- group-betti/GroupBetti/FreeFactors.lean
import GroupBetti.Statement.FreeFactors
import GroupBetti.FreeNormal
import GroupBetti.VSupport

/-! # Freeness for the two subgroup von Neumann algebras

A nonzero matrix coefficient of a product picks out a word in the Fourier
supports of its factors. Only one inner product at a time is expanded.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Monoid.Coprod
open scoped Classical InnerProductSpace

variable {Γ : Type*} [Group Γ]

private theorem split_support {a b : Op Γ} (ha : InLG a) {z : Γ}
    (hz : vec (a*b) z ≠ 0) : ∃ x, vec a (z*x⁻¹) ≠ 0 ∧ vec b x ≠ 0 := by
  by_contra hn
  apply hz
  change a (vec b) z = 0
  rw [op_coefficient, lp.inner_eq_tsum]
  refine Eq.trans (tsum_congr ?_) tsum_zero
  intro x
  change ⟪star a (e z) x, vec b x⟫_ℂ = 0
  by_cases hx : vec b x = 0
  · rw [hx, inner_zero_right]
  · have h : vec a (z*x⁻¹) = 0 := by
      by_contra h
      exact hn ⟨x, h, hx⟩
    rw [star_e_apply, ha, h, map_zero, inner_zero_left]

private theorem support_word (K : Bool → Subgroup Γ) (w : List (Bool × Op Γ))
    (hs : ∀ a ∈ w, a.2 ∈ groupVN (K a.1) ∧ vec a.2 1 = 0)
    (z : Γ) (hz : vec (w.map Prod.snd).prod z ≠ 0) :
    ∃ v : List (Bool × Γ), v.map Prod.fst = w.map Prod.fst ∧
      (v.map Prod.snd).prod = z ∧ ∀ a ∈ v, a.2 ≠ 1 ∧ a.2 ∈ K a.1 := by
  induction w generalizing z with
  | nil =>
    have he : z = 1 := by
      by_contra h
      apply hz
      change e (1 : Γ) z = 0
      simp [e_apply, h]
    exact ⟨[], rfl, he.symm, by simp⟩
  | cons a w ih =>
    obtain ⟨ha, hzero⟩ := hs a List.mem_cons_self
    rw [List.map_cons, List.prod_cons] at hz
    obtain ⟨x, hx, ht⟩ := split_support (standard_groupVN _ _ ha) hz
    obtain ⟨v, htag, hv, hK⟩ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) x ht
    refine ⟨(a.1, z*x⁻¹) :: v, ?_, ?_, ?_⟩
    · simp [htag]
    · simp [hv]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨fun (h : z*x⁻¹ = 1) => hx (by rw [h, hzero]), support_groupVN _ ha _ hx⟩
      · exact hK b hb

/-- The two subgroup algebras generate the ambient group von Neumann algebra,
and every nonempty alternating product of centered operators has trace zero. -/
theorem free_factors (G H : Type*) [Group G] [Group H] :
    FreelyGenerate (groupVN (inl : G →* Monoid.Coprod G H).range)
      (groupVN (inr : H →* Monoid.Coprod G H).range) := by
  constructor
  · intro N hL hR
    apply groupVN_le
    intro x hx
    clear hx
    induction x using Monoid.Coprod.induction_on with
    | inl g => exact hL (lhs_mem_groupVN ⟨g, rfl⟩)
    | inr h => exact hR (lhs_mem_groupVN ⟨h, rfl⟩)
    | mul x y hx hy => rw [← lhs_mul]; exact N.mul_mem hx hy
  intro w hw hc hs
  by_contra hn
  let K (b : Bool) : Subgroup (Monoid.Coprod G H) := if b then inr.range else inl.range
  have hm : ∀ a ∈ w, a.2 ∈ groupVN (K a.1) ∧ vec a.2 1 = 0 := by
    intro a ha
    simpa only [K, apply_ite groupVN] using hs a ha
  obtain ⟨v, htag, hv, hK⟩ := support_word K w hm 1 hn
  refine alternating_ne_one v ?_ ?_ hK hv
  · intro h
    exact hw (List.map_eq_nil_iff.mp (by rw [← htag, h]; rfl))
  · have h : (w.map Prod.fst).IsChain (· ≠ ·) := (List.isChain_map _).mpr hc
    rw [← htag] at h
    exact (List.isChain_map _).mp h

end GroupBetti.MW.VN
