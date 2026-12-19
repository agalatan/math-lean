-- group-betti/GroupBetti/RDBase.lean
import GroupBetti.VAlgebra

/-! Finite group algebra elements under substitution in regular representations. -/
noncomputable section
namespace GroupBetti.MW.RD
open MW.VN Finset
open scoped Classical ComplexInnerProductSpace
variable {D G : Type*} [Group D] [Group G]

def eval (φ : D →* G) (T : Finset D) (f : D → ℂ) : Op G :=
  ∑ x ∈ T, f x • lhs (φ x)

def RapidDecay (len : G → ℕ) (C s : ℝ) : Prop :=
  ∀ (R : ℕ) (T : Finset G) (f : G → ℂ), (∀ x ∈ T, len x ≤ R) →
    ‖eval (MonoidHom.id G) T f‖ ≤ C * (1+(R:ℝ))^s * ‖vec (eval (MonoidHom.id G) T f)‖

theorem vec_eval (φ : D →* G) (T : Finset D) (f : D → ℂ) :
    vec (eval φ T f) = ∑ x ∈ T, f x • e (φ x) := by
  simp only [vec,eval,_root_.sum_apply,_root_.smul_apply,lhs_e,mul_one]

theorem norm_vec_eval (φ : D →* G) (T : Finset D) (f : D → ℂ)
    (hinj : Set.InjOn φ (T : Set D)) :
    ‖vec (eval φ T f)‖ = ‖vec (eval (MonoidHom.id D) T f)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  congr 1
  simp only [vec_eval,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    inner_e,e_apply,MonoidHom.id_apply]
  refine sum_congr rfl fun x hx => congrArg (fun z => f x * z) (sum_congr rfl fun y hy => ?_)
  simp [hinj.eq_iff hy hx]

end GroupBetti.MW.RD
