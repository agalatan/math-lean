-- group-betti/GroupBetti/FCControl.lean
import GroupBetti.HeatTransferLength
import GroupBetti.FCMaximum

/-! Generating sets, word length and regular cocycle estimates on the FC quotient. -/

open Finset GroupBetti.MW.HeatTransfer
open scoped lp
namespace GroupBetti.MW.FC

variable {G H : Type*} [Group G] [Group H]

/-- Passing to a quotient preserves generation by a set. -/
theorem closure_image_top {U : Set G} {φ : G →* H}
    (hφ : Function.Surjective φ) (hgen : Subgroup.closure U = ⊤) :
    Subgroup.closure (φ '' U) = ⊤ := by
  rw [← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective φ hφ]

/-- Merging all weights over each fibre preserves the generating condition. -/
theorem push_generates {μ : StepMeasure G} {φ : G →* H} (hφ : Function.Surjective φ)
    (hgen : SupportGenerates μ) : SupportGenerates (push μ φ) := by
  classical
  unfold SupportGenerates at hgen ⊢
  apply top_unique
  rw [← closure_image_top hφ hgen]
  apply Subgroup.closure_mono
  rintro _ ⟨s, ⟨hs, hp⟩, rfl⟩
  refine ⟨mem_image_of_mem φ hs, ?_⟩
  change 0 < ∑ t ∈ μ.S with φ t = φ s, μ.w t
  exact hp.trans_le (single_le_sum (f := μ.w) (fun t ht => μ.pos t (mem_filter.mp ht).1)
    (mem_filter.mpr ⟨hs, rfl⟩))

variable {S : Finset G} {b : Q G → Q G → ℝ}

theorem projected_generators [DecidableEq (Q G)] (h1 : (1 : G) ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    1 ∈ S.image (proj G) ∧ (∀ t ∈ S.image (proj G), t⁻¹ ∈ S.image (proj G)) ∧
      Subgroup.closure (S.image (proj G) : Set (Q G)) = ⊤ := by
  refine ⟨by simpa using mem_image_of_mem (proj G) h1, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨s⁻¹, hsym s hs, map_inv _ _⟩
  · rw [coe_image]
    exact closure_image_top onto hgen

/-- Word length on the quotient has balls controlled by the original alphabet.
The energy estimate is simultaneous over all finite coordinate sets. -/
theorem quotient_control (h1 : (1 : G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hb : RegularCocycle b)
    (hm : ∀ g, Memℓp (b g) 2) :
    ∃ (len : Q G → ℕ) (L : ℝ), MW.Length len ∧ (∀ s ∈ S, len (proj G s) ≤ 1) ∧
      (∀ T : ℕ, ∃ A : Finset (Q G), (∀ g, g ∈ A ↔ len g ≤ T) ∧ A.card ≤ S.card ^ (T+1)) ∧
      0 ≤ L ∧ ∀ g (F : Finset (Q G)), (∑ x ∈ F, |b g x|^2) ≤ (L * len g)^2 := by
  classical
  obtain ⟨h1', hs', hg'⟩ := projected_generators h1 hsym hgen
  obtain ⟨len, hlen, hl, hballs, hbound⟩ := word_length h1' hs' hg'
  let v : Q G → ℓ²(Q G,ℝ) := fun g => ⟨b g, hm g⟩
  have hv : Burnside.Cocycle (Burnside.leftRegular (Q G) ℝ) v := by
    intro g h
    apply lp.ext
    funext x
    exact hb g h x
  let L := ∑ s ∈ S.image (proj G), ‖v s‖
  have hL : 0 ≤ L := sum_nonneg fun _ _ => norm_nonneg _
  have hsL : ∀ s ∈ S.image (proj G), ‖v s‖ ≤ L :=
    fun _ hs => single_le_sum (f := fun s => ‖v s‖) (fun _ _ => norm_nonneg _) hs
  refine ⟨len, L, hlen, fun s hs => hl _ (mem_image_of_mem _ hs), ?_, hL, ?_⟩
  · intro T
    obtain ⟨A, hA, hc⟩ := hballs T
    exact ⟨A, hA, hc.trans (Nat.pow_le_pow_left card_image_le _)⟩
  · intro g F
    have hu := (Burnside.lp_sum_sq_le (v g) F).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hbound g v hv L hL hsL) 2)
    simpa only [Real.norm_eq_abs] using hu

/-- A nonzero cocycle is detected by a single letter before projection. -/
theorem nonzero_step (h1 : (1 : G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : RegularCocycle b) (hn : ∃ g x, b g x ≠ 0) :
    ∃ s ∈ S, ∃ x, b (proj G s) x ≠ 0 := by
  classical
  by_contra! hzero
  obtain ⟨_, _, hg'⟩ := projected_generators h1 hsym hgen
  have hv : ∀ x, b 1 x = 0 := by
    intro x
    simpa using hzero 1 h1 x
  have hall (g : Q G) : ∀ x, b g x = 0 := by
    have hg : g ∈ Subgroup.closure (S.image (proj G) : Set (Q G)) := by
      rw [hg']
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨s, hs, rfl⟩ := mem_image.mp h
      exact hzero s hs
    | one => exact hv
    | mul u v _ _ hu hv' => intro x; rw [hb, hu, hv', add_zero]
    | inv u _ hu =>
      intro x
      have hh := hb u⁻¹ u x
      rw [inv_mul_cancel, hv, hu, add_zero] at hh
      exact hh.symm
  obtain ⟨g, x, hn⟩ := hn
  exact hn (hall g x)

end GroupBetti.MW.FC
