-- group-betti/GroupBetti/OrderAlmostSure.lean
import GroupBetti.OrderTheorem
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Almost sure lower bounds on the order exponent
Only the one-time endpoint distributions are needed. This covers any
coupling of the finite walk laws, including a single infinite random walk. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap Filter MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section

variable {G Ω T : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {X : Ω → G} {v α : ℝ} {P : OuterMeasure T} {W : ℕ → T → G}

/-- Agreement of all endpoint laws. -/
def Marginals (μ : Law Ω) (X : Ω → G) (P : OuterMeasure T) (W : ℕ → T → G) : Prop :=
  ∀ (n : ℕ) (E : G → Prop), P {x | E (W n x)} =
    ENNReal.ofReal ((μ.iid (Fin n)).pr (fun ω => E (endpt X n ω)))

/-- Infinite order contributes +∞, irrespective of how orderOf encodes it. -/
def orderExponent (n : ℕ) (g : G) : ℝ≥0∞ :=
  if IsOfFinOrder g then ENNReal.ofReal (log (orderOf g) / n) else ∞

theorem FastOrder.ae (h : FastOrder μ X v) (hw : Marginals μ X P W) :
    ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, ¬ Short (exp (v*n)) (W n x) := by
  obtain ⟨D,η,hD,hη,h⟩ := h
  let E (n : ℕ) := {x | Short (exp (v*n)) (W n x)}
  let q := exp (-η)
  have hq : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hh (n : ℕ) : P (E n) ≤ ENNReal.ofReal (D*q^n) := by
    unfold E q
    rw [hw n (Short (exp (v*n))), ←exp_nat_mul,mul_comm (n:ℝ)]
    exact ENNReal.ofReal_le_ofReal (h n)
  have hs := (summable_geometric_of_lt_one hq0 hq).mul_left D
  have he : (∑' n, P (E n)) ≤ ENNReal.ofReal (∑' n : ℕ, D*q^n) := by
    apply le_of_tendsto (ENNReal.tendsto_nat_tsum (fun n => P (E n)))
    apply Eventually.of_forall
    intro N
    apply le_trans (sum_le_sum (s:=range N) (fun n _ => hh n))
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hs.sum_le_tsum _ (fun _ _ => by positivity))
  exact ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)

theorem FastOrder.ae_liminf (h : FastOrder μ X v) (hw : Marginals μ X P W) :
    ∀ᵐ x ∂P, ENNReal.ofReal v ≤ liminf (fun n => orderExponent n (W n x)) atTop := by
  filter_upwards [h.ae hw] with x hx
  refine le_liminf_of_le (h:=?_)
  filter_upwards [hx,eventually_gt_atTop 0] with n hn hn'
  unfold orderExponent
  split
  · rename_i hf
    have hlt : exp (v*n) < orderOf (W n x) := lt_of_not_ge (fun e => hn ⟨hf,e⟩)
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr
      ((lt_log_iff_exp_lt (lt_trans (exp_pos _) hlt)).mpr hlt).le)
  · exact le_top

/-- An open interval of admissible rates gives the closed lower bound on
the almost sure liminf. -/
theorem ae_threshold (hα : 0 < α) (h : ∀ v, 0 < v → v < α → FastOrder μ X v)
    (hw : Marginals μ X P W) :
    ∀ᵐ x ∂P, ENNReal.ofReal α ≤ liminf (fun n => orderExponent n (W n x)) atTop := by
  let t (j : ℕ) := α - α*(1/((j:ℝ)+1))
  have ht : Tendsto t atTop (𝓝 α) := by
    simpa [t] using (tendsto_const_nhds (x:=α)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul α)
  have hs : ∀ᵐ x ∂P, ∀ j : ℕ, 0 < t j →
      ENNReal.ofReal (t j) ≤ liminf (fun n => orderExponent n (W n x)) atTop := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : 0 < t j
    · have hlt : t j < α := sub_lt_self _ (by positivity)
      filter_upwards [(h _ hj hlt).ae_liminf hw] with x hx using fun _ => hx
    · exact Eventually.of_forall (fun _ e => (hj e).elim)
  filter_upwards [hs] with x hx
  exact le_of_tendsto (ENNReal.tendsto_ofReal ht)
    ((ht.eventually (lt_mem_nhds hα)).mono (fun j hj => hx j hj))

/-- Original walk, using the strict gain whenever a return block is chosen.
The formulation at a common marginal law requires no independence assumptions
on the realizations of the endpoints. -/
theorem period_ae [DecidableEq G] {p : ℝ≥0∞}
    (h : HasLpClass G p) (hp : 1 < p.toReal) (hg : Generates μ X)
    (he : Burnside.Expands (HeatTransfer.symmetric (HeatTransfer.push μ X)))
    (hw : Marginals μ X P W) :
    let Y := FC.proj G ∘ X
    let L := fun x => liminf (fun n => orderExponent n (W n x)) atTop
    (∀ᵐ x ∂P, ENNReal.ofReal (log (1/kappa μ Y) / (2*(p.toReal-1))) ≤ L x) ∧
    ∀ d : ℕ, 0 < d → 0 < returnMass μ Y d →
      ∃ hm : returnMass μ Y d < 1,
        let a := returnMass μ Y d
        let ρ := retained μ Y d hm
        ∀ᵐ x ∂P, ENNReal.ofReal (((1-a)/d * log (1/kappa ρ (endpt Y d))) /
          (2*(p.toReal-1))) ≤ L x := by
  obtain ⟨hl,hu,hr,hd,_⟩ := order_rates_of_expansion h hp.le hg he
  have ht : 0 < log (1/kappa μ (FC.proj G ∘ X)) := by
    rw [one_div,log_inv]
    exact neg_pos.mpr (log_neg hl hu)
  have hc : 0 < 2*(p.toReal-1) := by positivity
  constructor
  · exact ae_threshold (div_pos ht hc)
      (fun v hv hs => (hr v hv ((lt_div_iff₀' hc).mp hs)).2) hw
  · intro d hd' ha
    obtain ⟨hm,_,_,_,_,_,hs,hr'⟩ := hd d hd' ha
    exact ⟨hm,ae_threshold (div_pos (ht.trans hs) hc)
      (fun v hv hb => (hr' v hv ((lt_div_iff₀' hc).mp hb)).2) hw⟩

end
end GroupBetti.MW.Order
