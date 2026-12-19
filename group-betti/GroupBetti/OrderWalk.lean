-- group-betti/GroupBetti/OrderWalk.lean
import GroupBetti.OrderProbability
import GroupBetti.OverlapHeat

/-! # Exact split of a walk and the power norm of its regular cocycle -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {K r σ τ C δ η : ℝ} {μ : Law Ω}
    {X : Ω → G} {f : G → ℝ}

theorem Atoms.inverse (ha : Atoms μ X σ) (hs : 0 ≤ σ) :
    Atoms μ (fun ω => (X ω)⁻¹) σ := by
  intro a z ha'
  by_cases hz : z = 1
  · have hh (ω) : (X ω)⁻¹ * a * ((X ω)⁻¹)⁻¹ ≠ z := by
      intro he
      apply ha'
      simpa [hz,mul_assoc] using congrArg (fun y => X ω*y*(X ω)⁻¹) he
    simpa only [Law.pr,ite_eq_right (hh _),sum_const_zero] using hs
  apply le_trans _ (ha z a hz)
  apply μ.mono
  intro ω h
  rw [← h]
  group

theorem Atoms.regular (ha : Atoms μ X σ) {a : G} (hne : a ≠ 1) (z : G) :
    μ.pr (fun ω => X ω = z) ≤ σ :=
  (μ.mono (C:=fun ω => X ω * a * (X ω)⁻¹ = z*a*z⁻¹)
    (by intro ω he; rw [he])).trans (ha _ _ hne)

omit [Fintype Ω] in
theorem NormBound.inverse (ha : NormBound f r C X) :
    NormBound f r C (fun ω => (X ω)⁻¹) := by
  intro ω E
  have hh := ha ω (E.image (fun z => X ω * z))
  rw [sum_image (mul_right_injective (X ω)).injOn] at hh
  apply le_trans (b := ∑ z ∈ E, |signal f (X ω) (X ω*z)|^r) _ hh
  apply sum_le_sum
  intro z _
  simp [signal,abs_sub_comm]

def endpt (X : Ω → G) (m : ℕ) (ω : Fin m → Ω) := walk X ω m

theorem split_walk (μ : Law Ω) (X : Ω → G) (m l : ℕ) (E : G → Prop) :
    (μ.iid (Fin (m+l))).pr (fun ω => E (endpt X (m+l) ω)) =
      (joint (μ.iid (Fin m)) (μ.iid (Fin l))).pr
        (fun p => E (endpt X m p.1 * endpt X l p.2)) := by
  have h (m : ℕ) (D : G → Prop) :
      (μ.iid (Fin (m+l))).pr (fun ω => D (walk X ω (m+l))) =
      ∑ η, (μ.iid (Fin l)).w η * (μ.iid (Fin m)).pr
        (fun ω => D (walk X ω m * walk X η l)) := by
    induction m generalizing D with
    | zero =>
      rw [Nat.zero_add]
      apply sum_congr rfl
      intro η _
      by_cases hh : D (walk X η l) <;> simp [walk,hh,Law.pr,Law.iid]
    | succ m ih =>
      rw [Nat.succ_add,endpoint_rec]
      have hstep (a : Ω) := ih (fun z => D (X a * z))
      simp_rw [hstep]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro η _
      rw [endpoint_rec μ X m (fun x => D (x * walk X η l)),mul_sum]
      apply sum_congr rfl
      intro w _
      rw [mul_left_comm]
      simp only [mul_assoc]
  unfold endpt
  rw [h m E]
  simp only [Law.pr,joint,Fintype.sum_prod_type,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [mul_comm]

omit [Fintype Ω] in
theorem NormBound.walk (ha : NormBound f r C X) (hr : 1 ≤ r) (m : ℕ) :
    NormBound f r ((m:ℝ)^r*C) (endpt X m) := by
  intro ω E
  let d (j : ℕ) (z : G) := f ((Overlap.walk X ω (j+1))⁻¹*z) - f ((Overlap.walk X ω j)⁻¹*z)
  have he (z : G) : signal f (endpt X m ω) z = ∑ j ∈ range m, d j z := by
    simpa [signal,endpt,Overlap.walk,d] using
      (sum_range_sub (fun j => f ((Overlap.walk X ω j)⁻¹*z)) m).symm
  have hj (j : ℕ) (hj : j ∈ range m) : ∑ z ∈ E, |d j z|^r ≤ C := by
    have hi := mem_range.mp hj
    let x := (Overlap.walk X ω j)⁻¹
    have h := ha (ω ⟨j,hi⟩) (E.image (fun z => x*z))
    rw [sum_image (mul_right_injective x).injOn] at h
    simpa only [x,d,signal,Overlap.walk,dite_eq_left hi,mul_inv_rev,mul_assoc] using h
  calc
    _ ≤ ∑ z ∈ E, (m:ℝ)^(r-1) * ∑ j ∈ range m, |d j z|^r := by
      apply sum_le_sum
      intro z _
      rw [he]
      apply (rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs _ _) (by linarith : 0 ≤ r)).trans
      simpa using rpow_sum_le_const_mul_sum_rpow (range m) (fun j => d j z) hr
    _ ≤ (m:ℝ)^(r-1) * (m*C) := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (Nat.cast_nonneg _) _)
      simpa [nsmul_eq_mul] using sum_le_card_nsmul (range m)
        (fun j => ∑ z ∈ E, |d j z|^r) C hj
    _ = _ := by
      by_cases h : m = 0
      · simp [h, Real.zero_rpow (by linarith : r ≠ 0)]
      have hm : (m:ℝ) ≠ 0 := by exact_mod_cast h
      rw [← mul_assoc,rpow_sub_one hm,div_mul_cancel₀ _ hm]

/-- The order bound for the original iid walk. Just the original conjugation
atoms are needed, even for nonsymmetric increments. -/
theorem finite_walk {m l : ℕ} (hK : 0 ≤ K) (hr : 1 ≤ r) (hs : 0 ≤ σ) (ht : 0 ≤ τ)
    (hu : Atoms (μ.iid (Fin m)) (endpt X m) σ)
    (hv : Atoms (μ.iid (Fin l)) (endpt X l) τ)
    (hC : NormBound f r C X) {E : Finset G} (hδ : 0 < δ)
    (hvis : VisibleOn (μ.iid (Fin m)) (endpt X m) f E δ η) :
    (μ.iid (Fin (m+l))).pr (fun ω => Short K (endpt X (m+l) ω)) ≤
      η + E.card * (cost K r τ ((m:ℝ)^r*C) + cost K r σ ((l:ℝ)^r*C)) / δ := by
  rw [split_walk μ X m l (Short K)]
  simpa only [inv_inv] using probability hK hr hs ht hu (hv.inverse ht)
    (hC.walk hr m) (hC.walk hr l).inverse hδ hvis

end
end GroupBetti.MW.Order
