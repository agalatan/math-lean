-- group-betti/GroupBetti/RDPolynomial.lean
import GroupBetti.ChainWordSequence
import GroupBetti.RDBase

/-! # The reduced operator of an actual group algebra element -/
noncomputable section
namespace GroupBetti.MW.RD
open MW.Mixed MW.VN
open scoped Classical ComplexInnerProductSpace
variable {G I : Type*} [Group G]

def regularOp (A : MonoidAlgebra ℂ G) : Op G :=
  eval (MonoidHom.id G) A.coeff.support A.coeff

theorem regularOp_push (Y : I → G) (A : MonoidAlgebra ℂ (FP G I)) :
    regularOp (push ℂ Y A) = eval (subst Y) A.coeff.support A.coeff := by
  unfold regularOp
  rw [coeff_push]
  exact Finsupp.sum_mapDomain_index (h := fun g c => c • lhs g)
    (fun g => by
      apply ContinuousLinearMap.ext
      intro v
      simp only [_root_.smul_apply, _root_.zero_apply, zero_smul]) (fun g x y => by
      apply ContinuousLinearMap.ext
      intro v
      simp only [_root_.smul_apply, _root_.add_apply, add_smul])

theorem regularOp_trace (A : MonoidAlgebra ℂ G) :
    vec (regularOp A) 1 = A.coeff 1 := by
  simp only [regularOp,vec_eval,MonoidHom.id_apply,lp.coeFn_sum,Finset.sum_apply,
    lp.coeFn_smul,Pi.smul_apply,e_apply,smul_eq_mul]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro g _ hg
    simp [Ne.symm hg]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

end GroupBetti.MW.RD
