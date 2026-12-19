-- group-betti/GroupBetti/OrderOperator.lean
import GroupBetti.OrderAlmostSure

/-! # The real Hilbert operator of the conjugation walk -/
namespace GroupBetti.MW.Order
open Finset Real Overlap Filter
open scoped Classical ENNReal lp RealInnerProductSpace
noncomputable section

variable {G Ω Ξ : Type*} [Group G] [Fintype Ω] [Fintype Ξ]
    {μ : Law Ω} {ν : Law Ξ} {X : Ω → G} {Y : Ξ → G}

abbrev NZ (G : Type*) [Group G] := {x : G // x ≠ 1}
abbrev Space (G : Type*) [Group G] := ℓ²(NZ G, ℝ)

def back (s : G) (x : NZ G) : NZ G :=
  ⟨s⁻¹*x.val*s,fun h => x.property (by simpa [mul_assoc] using congrArg (fun y => s*y*s⁻¹) h)⟩

def perm (s : G) : NZ G ≃ NZ G where
  toFun := back s
  invFun := back s⁻¹
  left_inv x := Subtype.ext (by simp [back,mul_assoc])
  right_inv x := Subtype.ext (by simp [back,mul_assoc])

private theorem p2 : 0 < (2:ℝ≥0∞).toReal := by norm_num

def shift (s : G) (v : Space G) : Space G :=
  ⟨fun x => v (back s x), (memℓp_gen_iff p2).mpr
    ((perm s).summable_iff.mpr ((lp.memℓp v).summable p2))⟩

def conjugate (s : G) : Space G ≃ₗᵢ[ℝ] Space G where
  toFun := shift s
  invFun := shift s⁻¹
  left_inv v := by
    apply lp.ext
    funext x
    exact congrArg (fun y => v y) ((perm s).right_inv x)
  right_inv v := by
    apply lp.ext
    funext x
    exact congrArg (fun y => v y) ((perm s).left_inv x)
  map_add' v w := by apply lp.ext; rfl
  map_smul' c v := by apply lp.ext; rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow p2,lp.norm_eq_tsum_rpow p2 v]
    congr 1
    exact (perm s).tsum_eq (fun x => ‖v x‖ ^ (2:ℝ≥0∞).toReal)

def operator (μ : Law Ω) (X : Ω → G) : Space G →L[ℝ] Space G :=
  ∑ i, μ.w i • (conjugate (X i)).toContinuousLinearEquiv.toContinuousLinearMap

theorem operator_apply (μ : Law Ω) (X : Ω → G) (v : Space G) :
    operator μ X v = ∑ i, μ.w i • conjugate (X i) v := by
  simp [operator]

theorem operator_eval (μ : Law Ω) (X : Ω → G) (v : Space G) (x : NZ G) :
    operator μ X v x = ∑ i, μ.w i * v (back (X i) x) := by
  rw [operator_apply]
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rfl

def basis (x : NZ G) (a : ℝ) : Space G := lp.single 2 x a

theorem entry (μ : Law Ω) (X : Ω → G) (x y : NZ G) (n : ℕ) :
    (operator μ X ^ n) (basis x 1) y =
      (μ.iid (Fin n)).pr (fun ω => endpt X n ω * x.val * (endpt X n ω)⁻¹ = y.val) := by
  induction n generalizing y with
  | zero =>
    by_cases h : x = y
    · subst y
      simp [basis,Law.pr,Law.iid,endpt,walk]
    · have he : x.val ≠ y.val := fun e => h (Subtype.ext e)
      simp [basis,Law.pr,endpt,walk,he,Pi.single_eq_of_ne (Ne.symm h)]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,operator_eval]
    unfold endpt
    rw [endpoint_rec μ X n (fun u => u * x.val * u⁻¹ = y.val)]
    apply sum_congr rfl
    intro i _
    rw [ih]
    have he (z : G) : z*x.val*z⁻¹ = (back (X i) y).val ↔
        X i*z*x.val*(X i*z)⁻¹ = y.val := by
      change z*x.val*z⁻¹ = (X i)⁻¹*y.val*X i ↔ _
      rw [← mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
      simp only [mul_assoc,mul_inv_rev]
    simp only [endpt,he]

theorem operator_bound (μ : Law Ω) (X : Ω → G) :
    Geometric μ X 1 ‖operator μ X‖ := by
  intro n x y hx
  by_cases hy : y = 1
  · have hh (ω) : endpt X n ω * x * (endpt X n ω)⁻¹ ≠ y := by
      intro e
      have hg := congrArg (fun z => (endpt X n ω)⁻¹*z*endpt X n ω) e
      exact hx (by simpa [hy,mul_assoc] using hg)
    simp only [Law.pr,ite_eq_right (hh _),sum_const_zero]
    positivity
  rw [←entry μ X ⟨x,hx⟩ ⟨y,hy⟩ n]
  let v := basis (G:=G) ⟨x,hx⟩ 1
  have hn : ‖v‖ = 1 := by simp [v,basis,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]
  have he := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    ((operator μ X ^ n) v) ⟨y,hy⟩
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply he.trans
  apply ((operator μ X ^ n).le_opNorm v).trans
  rw [hn,mul_one,one_mul]
  have : Nontrivial (Space G) := ⟨v,0,norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)⟩
  exact norm_pow_le _ _

def SymmetricStep (μ : Law Ω) (X : Ω → G) :=
  ∀ F : G → ℝ, Visible.expect μ (fun x => F (X x)) = Visible.expect μ (fun x => F (X x)⁻¹)

theorem SymmetricStep.symmetric (hs : SymmetricStep μ X) (v w : Space G) :
    ⟪operator μ X v,w⟫ = ⟪v,operator μ X w⟫ := by
  rw [operator_apply,operator_apply,sum_inner,inner_sum]
  simp only [real_inner_smul_left,real_inner_smul_right]
  have h (g : G) : ⟪conjugate g v,w⟫ = ⟪v,conjugate g⁻¹ w⟫ :=
    (conjugate g).inner_map_eq_flip _ _
  simp_rw [h]
  exact (hs (fun g => ⟪v,conjugate g w⟫)).symm

theorem SymmetricStep.deleted (hs : SymmetricStep μ X) {a : ℝ} (ha : a < 1)
    (h : Deleted μ X ν Y 2 a) : SymmetricStep ν Y := by
  intro F
  have ht : avg μ X 2 F = avg μ X 2 (fun z => F z⁻¹) := by
    rw [avg_add μ X 1 1,avg_add μ X 1 1]
    have h₁ (x : G) : avg μ X 1 (fun y => F (x*y)) =
        avg μ X 1 (fun y => F (x*y⁻¹)) := by
      rw [avg_one,avg_one]
      exact hs (fun y => F (x*y))
    simp_rw [h₁]
    rw [avg_one,hs (fun x => avg μ X 1 (fun y => F (x*y⁻¹)))]
    simp only [avg_one,Visible.expect,mul_inv_rev,mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  rw [h,h,inv_one,avg_one,avg_one] at ht
  exact mul_left_cancel₀ (by linarith : 1-a ≠ 0) (add_left_cancel ht)

end
end GroupBetti.MW.Order
