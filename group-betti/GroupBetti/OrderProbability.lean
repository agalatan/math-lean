-- group-betti/GroupBetti/OrderProbability.lean
import GroupBetti.Order

/-! # The finite probability estimate for two independent walks
This contains both conditionings, a coordinate estimate, and the final
Markov and visibility argument. The two laws can differ. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {G Ω Ξ : Type*} [Group G] [Fintype Ω] [Fintype Ξ]
    {K r σ τ C D δ η : ℝ} {μ : Law Ω} {ν : Law Ξ} {U : Ω → G} {V : Ξ → G}

/-- Product law, with no assumption that the two walks have equal length. -/
def joint (μ : Law Ω) (ν : Law Ξ) : Law (Ω × Ξ) where
  w p := μ.w p.1 * ν.w p.2
  pos p := mul_nonneg (μ.pos _) (ν.pos _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, ν.total, mul_one, μ.total]

def NormBound (f : G → ℝ) (r C : ℝ) (U : Ω → G) : Prop :=
  ∀ ω (E : Finset G), ∑ z ∈ E, |signal f (U ω) z|^r ≤ C

def cost (K r σ C : ℝ) : ℝ := (K^(r-1) * (σ*C))^r⁻¹

theorem cost_eq (hK : 0 ≤ K) (hr : 1 ≤ r) (hs : 0 ≤ σ) (hC : 0 ≤ C) :
    cost K r σ C = K^(1-r⁻¹) * (σ^r⁻¹ * C^r⁻¹) := by
  have hr' : r ≠ 0 := by linarith
  rw [cost,mul_rpow (rpow_nonneg hK _) (mul_nonneg hs hC),mul_rpow hs hC,
    ← rpow_mul hK,sub_mul,mul_inv_cancel₀ hr',one_mul]

theorem conditional (hK : 0 ≤ K) (hr : 1 ≤ r) (hs : 0 ≤ σ) (hat : Atoms μ U σ)
    (W : Ω → G) (v : G) (hw : ∀ ω, W ω = U ω*v⁻¹ ∨ W ω = v*(U ω)⁻¹)
    (f : G → ℝ) (x : G) (hf : ∀ E : Finset G, ∑ z ∈ E, |signal f v z|^r ≤ C) :
    (∑ ω, μ.w ω * ∑ h ∈ powers K (W ω), |signal f v (h⁻¹*x)|) ≤ cost K r σ C := by
  let a (h : G) := signal f v (h⁻¹*x)
  have he (E : Finset G) : ∑ h ∈ E, |a h|^r ≤ C := by
    have hi : Function.Injective (fun h : G => h⁻¹*x) :=
      fun _ _ he => inv_injective (mul_right_cancel he)
    have h := hf (E.image (fun h => h⁻¹*x))
    rw [sum_image hi.injOn] at h
    exact h
  have h := multiplicity μ (fun ω => powers K (W ω)) hr hs hK
    (fun ω => powers_card hK _) (Atoms.power μ U hat hs v W hw) a he
  have hp : 0 ≤ ∑ ω, μ.w ω * ∑ h ∈ powers K (W ω), |a h| :=
    sum_nonneg (fun _ _ => mul_nonneg (μ.pos _) (sum_nonneg (fun _ _ => abs_nonneg _)))
  have hr' : 0 < r := by linarith
  have hh := rpow_le_rpow (rpow_nonneg hp _) h (inv_nonneg.mpr hr'.le)
  rwa [rpow_rpow_inv hp hr'.ne'] at hh

omit [Group G] in
theorem integrate (μ : Law Ω) (ν : Law Ξ) (F : Ω → Ξ → ℝ) (C : ℝ)
    (h : ∀ x, ∑ y, ν.w y * F x y ≤ C) :
    ∑ p, (joint μ ν).w p * F p.1 p.2 ≤ C := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x, μ.w x * C := by
      apply sum_le_sum
      intro x _
      simp only [joint,mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (h x) (μ.pos x)
    _ = C := by rw [← sum_mul,μ.total,one_mul]

omit [Group G] in
theorem flip (μ : Law Ω) (ν : Law Ξ) (F : Ω → Ξ → ℝ) :
    ∑ p, (joint μ ν).w p * F p.1 p.2 = ∑ p, (joint ν μ).w p * F p.2 p.1 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  simp only [joint,mul_comm]

/-- At every deterministic coordinate, the expectation on the event is small.
The first cost is the contribution of the U-vector conditioned on U, with τ
the conjugation atom bound of V. The second interchanges their roles. -/
theorem coordinate (hK : 0 ≤ K) (hr : 1 ≤ r) (hs : 0 ≤ σ) (ht : 0 ≤ τ)
    (hu : Atoms μ U σ) (hv : Atoms ν V τ)
    {f : G → ℝ} (hC : NormBound f r C U) (hD : NormBound f r D V) (x : G) :
    (∑ p, (joint μ ν).w p *
      (if Short K (U p.1*(V p.2)⁻¹) then |signal f (U p.1) x - signal f (V p.2) x| else 0))
      ≤ cost K r τ C + cost K r σ D := by
  let H (i : Ω) (j : Ξ) := powers K (U i*(V j)⁻¹)
  let A (i : Ω) (j : Ξ) := ∑ h ∈ H i j, |signal f (U i) (h⁻¹*x)|
  let B (i : Ω) (j : Ξ) := ∑ h ∈ H i j, |signal f (V j) (h⁻¹*x)|
  apply le_trans (b := ∑ p, (joint μ ν).w p * (A p.1 p.2 + B p.1 p.2))
  · exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (isolate f (U p.1) (V p.2) x _ rfl) ((joint μ ν).pos p)
  simp only [mul_add,sum_add_distrib]
  apply add_le_add
  · apply integrate μ ν A
    intro i
    exact conditional hK hr ht hv (fun j => U i*(V j)⁻¹) (U i)
      (fun _ => Or.inr rfl) f x (hC i)
  · rw [flip μ ν B]
    apply integrate ν μ (fun j i => B i j)
    intro j
    exact conditional hK hr hs hu (fun i => U i*(V j)⁻¹) (V j)
      (fun _ => Or.inl rfl) f x (hD j)

/-- Uniform visibility on an arbitrary finite coordinate set. -/
def VisibleOn (μ : Law Ω) (U : Ω → G) (f : G → ℝ) (E : Finset G) (δ η : ℝ) :=
  ∀ c : G → ℝ, μ.pr (fun i => ∀ x ∈ E, |signal f (U i) x - c x| ≤ δ) ≤ η

private def quiet (E : Finset G) (f : G → ℝ) (δ : ℝ) (u v : G) : Prop :=
  ∀ x ∈ E, |signal f u x - signal f v x| ≤ δ

theorem probability (hK : 0 ≤ K) (hr : 1 ≤ r) (hs : 0 ≤ σ) (ht : 0 ≤ τ)
    (hu : Atoms μ U σ) (hv : Atoms ν V τ)
    {f : G → ℝ} (hC : NormBound f r C U) (hD : NormBound f r D V)
    {E : Finset G} (hδ : 0 < δ) (hvis : VisibleOn μ U f E δ η) :
    (joint μ ν).pr (fun p => Short K (U p.1*(V p.2)⁻¹)) ≤
      η + E.card * (cost K r τ C + cost K r σ D) / δ := by
  let bad (i : Ω) (j : Ξ) := quiet E f δ (U i) (V j)
  have bh : (joint μ ν).pr (fun p => bad p.1 p.2) ≤ η := by
    have hh := integrate ν μ (fun j i => if bad i j then 1 else 0) η (by
      intro j
      simp only [mul_ite,mul_one,mul_zero]
      exact hvis (signal f (V j)))
    rw [flip ν μ (fun j i => if bad i j then 1 else 0)] at hh
    simpa only [mul_ite,mul_one,mul_zero,Law.pr] using hh
  let d (p : Ω × Ξ) (x : G) :=
    if Short K (U p.1*(V p.2)⁻¹) then |signal f (U p.1) x - signal f (V p.2) x| else 0
  have hh (p : Ω × Ξ) : 0 ≤ ∑ x ∈ E, d p x := by
    apply sum_nonneg; intro x _; unfold d; split <;> simp
  rw [← sub_le_iff_le_add',le_div_iff₀ hδ]
  apply le_trans (b := ∑ p, (joint μ ν).w p * ∑ x ∈ E, d p x)
  · apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left bh _) hδ.le)
    unfold Law.pr
    rw [← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro p _
    by_cases h : Short K (U p.1*(V p.2)⁻¹)
    · rw [ite_eq_left h]
      by_cases he : bad p.1 p.2
      · rw [ite_eq_left he,sub_self,zero_mul]
        exact mul_nonneg ((joint μ ν).pos _) (hh _)
      · rw [ite_eq_right he,sub_zero]
        apply mul_le_mul_of_nonneg_left _ ((joint μ ν).pos _)
        unfold bad quiet at he
        push Not at he
        obtain ⟨x,hx,hx'⟩ := he
        apply le_trans _ (single_le_sum (f:=d p) (by
          intro z _; simp [d,h]) hx)
        simpa [d,h] using hx'.le
    · rw [ite_eq_right h]
      have h' : 0 ≤ (if bad p.1 p.2 then (joint μ ν).w p else 0) := by
        split <;> simp [Law.pos]
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hδ.le).trans
        (mul_nonneg ((joint μ ν).pos _) (hh _))
  · simp only [mul_sum]
    rw [sum_comm]
    exact (sum_le_card_nsmul E _ _ (fun x _ => coordinate hK hr hs ht hu hv hC hD x)).trans
      (by simp [nsmul_eq_mul,mul_add])

end
end GroupBetti.MW.Order
