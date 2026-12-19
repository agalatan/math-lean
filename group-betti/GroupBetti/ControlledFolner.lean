-- group-betti/GroupBetti/ControlledFolner.lean
import GroupBetti.GrowthAverage
import GroupBetti.GrowthRatio
import GroupBetti.Sublinear

/-! # Controlled Følner averaging for regular cocycles -/
namespace GroupBetti.MW.HeatTransfer
open Finset Filter Real
open scoped ENNReal Pointwise
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

omit [DecidableEq G] in
private theorem average_displacement {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {b : G → G → ℝ} (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (A : Finset G) (ha : 0 < (A.card : ℝ)) (s x : G) :
    let V : G → Seq G p := fun g => ⟨b g, hm g⟩
    let v := (A.card : ℝ)⁻¹ • ∑ g ∈ A, V g
    let d := (A.card : ℝ)⁻¹ • ((∑ g ∈ A, V (s*g)) - ∑ g ∈ A, V g)
    d x = b s x - (v x - v (s⁻¹*x)) := by
  dsimp only
  simp only [lp.coeFn_smul, lp.coeFn_sum, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
    Finset.sum_apply, smul_eq_mul]
  have h (g : G) := hb s g x
  simp_rw [h]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

private theorem average_bound {n a c : ℕ} {ε C : ℝ}
    (ha : 0 < (a : ℝ)) (he : 0 < ε) (hC : 0 < C)
    (hr : ((n:ℝ)+1) * ((c:ℝ) - a) ≤ C * a) :
    (a:ℝ)⁻¹ * (2 * ((c:ℝ) - a) * (ε/(2*C) * ((n+1:ℕ):ℝ))) ≤ ε := by
  rw [inv_mul_le_iff₀ ha, Nat.cast_add, Nat.cast_one]
  have hu := mul_le_mul_of_nonneg_left hr he.le
  field_simp
  linarith

/-- With controlled relative boundary and sublinear cocycle growth, the
averages over suitable balls are approximately fixed by every generator. -/
theorem controlled_gen (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hg : ¬ FastGrowth S) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    {b : G → G → ℝ} (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Seq G p, ∀ s ∈ S, ∃ d : Seq G p,
      (∀ x, d x = b s x - (v x - v (s⁻¹*x))) ∧ ‖d‖ ≤ ε := by
  obtain ⟨C, hC, hratio⟩ := controlled_ratio h1 hsym hg
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (sublinear_any S hp hb hm (ε/(2*C)) (by positivity))
  obtain ⟨n, hn, hr⟩ := hratio N
  let V : G → Seq G p := fun g => ⟨b g, hm g⟩
  let A := S^n
  have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1, by simpa [A] using (Finset.pow_mem_pow h1 : (1:G)^n ∈ S^n)⟩)
  refine ⟨(A.card : ℝ)⁻¹ • ∑ g ∈ A, V g, ?_⟩
  intro s hs
  refine ⟨(A.card : ℝ)⁻¹ • ((∑ g ∈ A, V (s*g)) - ∑ g ∈ A, V g),
    average_displacement hb hm A ha s, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  have he := avg_boundary (S := S) (L := ε/(2*C)*((n+1:ℕ):ℝ)) h1 n hs V (hN (n+1) (by omega))
  exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ha.le)).trans
    (average_bound ha hε hC hr)

end
end GroupBetti.MW.HeatTransfer
