-- group-betti/GroupBetti/HeatTransferControl.lean
import GroupBetti.HeatTransferLength

/-! Word length bounds with arbitrary finite exponents. -/
namespace GroupBetti.MW.HeatTransfer
open Finset
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] {S : Finset G}

theorem finite_control (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    {p : ℝ≥0∞} (hp : 1 ≤ p.toReal) {b : G → G → ℝ}
    (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p) :
    ∃ (len : G → ℕ) (L:ℝ), MW.Length len ∧ (∀ s ∈ S, len s ≤ 1) ∧
      (∀ T : ℕ, ∃ A : Finset G, (∀ g, g ∈ A ↔ len g ≤ T) ∧ A.card ≤ S.card ^ (T+1)) ∧
      0 ≤ L ∧ ∀ g (F : Finset G), (∑ x ∈ F, |b g x|^p.toReal) ≤ (L * len g)^p.toReal := by
  classical
  have hp0 : 0 < p.toReal := by linarith
  have : Fact (1 ≤ p) := ⟨(ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.toReal_pos_iff.mp hp0).2.ne).mp (by rwa [ENNReal.toReal_one])⟩
  let c (g : G) : Seq G p := ⟨b g,hm g⟩
  have htri (u v : G) : ‖c (u*v)‖ ≤ ‖c u‖ + ‖c v‖ := by
    have hh : Memℓp (fun x => b v (u⁻¹*x)) p :=
      memℓp_gen (((hm v).summable hp0).comp_injective (Equiv.mulLeft u⁻¹).injective)
    let w : Seq G p := ⟨_,hh⟩
    have he : c (u*v) = c u + w := lp.ext (funext fun x => hb u v x)
    have hw : ‖w‖ = ‖c v‖ := by
      rw [lp.norm_eq_tsum_rpow hp0,lp.norm_eq_tsum_rpow hp0]
      exact congrArg (fun x : ℝ => x^(1/p.toReal))
        ((Equiv.mulLeft u⁻¹).tsum_eq (fun x => ‖b v x‖^p.toReal))
    rw [he,← hw]
    exact norm_add_le _ _
  obtain ⟨len,hl,hs,hB,hpow⟩ := word_length_power h1 hsym hgen
  obtain ⟨t,_,hmax⟩ := S.exists_max_image (fun s => ‖c s‖) ⟨1,h1⟩
  let L := ‖c t‖
  have hL : 0 ≤ L := norm_nonneg _
  have hword (n : ℕ) (g : G) (hg : g ∈ S^n) : ‖c g‖ ≤ L*n := by
    induction n generalizing g with
    | zero =>
      have he : c 1 = 0 := by
        apply lp.ext
        funext x
        have h := hb 1 1 x
        simp at h
        exact h
      simp at hg
      simp [hg,he]
    | succ n ih =>
      rw [pow_succ] at hg
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hg
      rw [Nat.cast_succ,mul_add,mul_one]
      exact (htri u v).trans (add_le_add (ih _ hu) (hmax _ hv))
  refine ⟨len,L,hl,hs,hB,hL,fun g F => ?_⟩
  refine le_trans ?_ (Real.rpow_le_rpow (norm_nonneg _) (hword _ g (hpow g)) hp0.le)
  rw [lp.norm_rpow_eq_tsum hp0]
  have h := ((hm g).summable hp0).sum_le_tsum F (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  simpa only [Real.norm_eq_abs,c] using h

theorem p_control (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    {q : ℕ} (hq : 1 ≤ q) {b : G → G → ℝ}
    (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) (q:ℝ≥0∞)) :
    ∃ (len : G → ℕ) (L:ℝ), MW.Length len ∧ (∀ s ∈ S, len s ≤ 1) ∧
      (∀ T : ℕ, ∃ A : Finset G, (∀ g, g ∈ A ↔ len g ≤ T) ∧ A.card ≤ S.card ^ (T+1)) ∧
      0 ≤ L ∧ ∀ g (F : Finset G), (∑ x ∈ F, |b g x|^q) ≤ (L * len g)^q := by
  have hp : 1 ≤ (q:ℝ≥0∞).toReal := by simp [hq]
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using finite_control h1 hsym hgen hp hb hm

end GroupBetti.MW.HeatTransfer
