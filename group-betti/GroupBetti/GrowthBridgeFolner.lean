-- group-betti/GroupBetti/GrowthBridgeFolner.lean
import GroupBetti.ControlledFolner
import GroupBetti.HeatTransferLength

/-! # From good approximations on the generators to reduced triviality

The controlled Følner argument is expressed directly as a dichotomy
between fast growth and vanishing. No classification of slow growth
groups is used.
-/
namespace GroupBetti.MW.HeatTransfer
open Finset Filter
open scoped ENNReal Pointwise
variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : G → G → ℝ}

private theorem generator_error (hp : 0 < p.toReal) (hb : RegularCocycle b)
    {ε : ℝ} {v : Seq G p}
    (h : ∀ s ∈ S, ∃ d : Seq G p, (∀ x, d x = b s x - (v x - v (s⁻¹*x))) ∧ ‖d‖ ≤ ε)
    (n : ℕ) {g : G} (hg : g ∈ S^n) :
    ∃ d : Seq G p, (∀ x, d x = b g x - (v x - v (g⁻¹*x))) ∧ ‖d‖ ≤ n*ε := by
  induction n generalizing g with
  | zero =>
    simp at hg
    subst g
    refine ⟨0,fun x => ?_,by simp⟩
    have hz : b 1 x = 0 := by simpa using hb 1 1 x
    simp [hz]
  | succ n ih =>
    rw [pow_succ'] at hg
    obtain ⟨s,hs,g,hg2,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨d,hd,hd'⟩ := h s hs
    obtain ⟨e,he,he'⟩ := ih hg2
    let u : Seq G p := ⟨fun x => e (s⁻¹*x), (memℓp_gen_iff hp).mpr
      (((Equiv.mulLeft s⁻¹).summable_iff).mpr ((lp.memℓp e).summable hp))⟩
    have hu : ‖u‖ = ‖e‖ := by
      rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp e]
      congr 1
      exact (Equiv.mulLeft s⁻¹).tsum_eq (fun i => ‖e i‖ ^ p.toReal)
    refine ⟨d+u,fun x => ?_,(norm_add_le _ _).trans ?_⟩
    · change d x + e (s⁻¹*x) = _
      rw [hd,he,hb,mul_inv_rev,mul_assoc]
      ring
    · rw [hu,Nat.cast_succ,add_mul,one_mul]
      linarith

theorem almostInner_of_generator (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hp : 0 < p.toReal) (hb : RegularCocycle b)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : Seq G p, ∀ s ∈ S, ∃ d : Seq G p,
      (∀ x, d x = b s x - (v x - v (s⁻¹*x))) ∧ ‖d‖ ≤ ε) : AlmostInner p b := by
  obtain ⟨len,_,_,_,hl⟩ := word_length_power h1 hsym hgen
  intro K ε hε
  let L := K.sup len
  let δ := ε / ((L:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨v,hv⟩ := h δ hd
  refine ⟨v,v.property,fun g hg => ?_⟩
  obtain ⟨d,he,hd'⟩ := generator_error hp hb hv (len g) (hl g)
  have hL : (len g:ℝ) ≤ L := Nat.cast_le.mpr (le_sup (f:=len) hg)
  have ht : ‖d‖ < ε := by
    have hδ : δ * ((L:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hL hd.le]
  have hr := Real.rpow_lt_rpow (norm_nonneg _) ht hp
  rw [lp.norm_rpow_eq_tsum hp] at hr
  simp_rw [he] at hr
  exact hr

theorem controlled_folner (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hg : ¬ FastGrowth S)
    (hp : 1 < p.toReal) (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p) : AlmostInner p b :=
  almostInner_of_generator h1 hsym hgen (by linarith) hb (controlled_gen h1 hsym hg hp hb hm)

end GroupBetti.MW.HeatTransfer
