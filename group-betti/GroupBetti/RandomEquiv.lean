-- group-betti/GroupBetti/RandomEquiv.lean
import GroupBetti.RandomBase

/-! # Equivariance of projections for random subalgebras

The conjugation action permutes the regular basis and carries closed
column spaces into each other. Uniqueness of orthogonal projection
therefore gives an exact identity of coefficients for every parameter.
-/
noncomputable section
namespace GroupBetti.MW.VN
open MeasureTheory
open scoped Classical lp InnerProductSpace
variable {G : Type*} [Group G]
local instance (N : VonNeumannAlgebra (V G)) : CompleteSpace (space N) :=
  (show IsClosed (space N : Set (V G)) from (columns N).isClosed_topologicalClosure).completeSpace_coe


theorem prj_norm (N : VonNeumannAlgebra (V G)) (w : G) : ‖prj N w‖ ≤ 1 := by
  unfold prj
  exact ((space N).norm_starProjection_apply_le _).trans_eq (e_norm _)

theorem prj_mem (N : VonNeumannAlgebra (V G)) (w : G) : prj N w ∈ space N := by
  unfold prj
  exact Submodule.starProjection_apply_mem _ _

theorem prj_orth (N : VonNeumannAlgebra (V G)) (w : G) (v : V G) (hv : v ∈ space N) :
    inner ℂ (e w - prj N w) v = 0 := by
  unfold prj
  exact Submodule.starProjection_inner_eq_zero _ _ hv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def act (x : G) := permute (MulAut.conj x⁻¹).toEquiv

private theorem act_apply (x : G) (v : V G) (z : G) :
    act x v (Fourier.conj x z) = v z := by
  change v (x⁻¹ * (x*z*x⁻¹) * (x⁻¹)⁻¹) = v z
  simp [mul_assoc]

private theorem act_inv (x : G) (v : V G) : act x (act x⁻¹ v) = v := by
  apply lp.ext
  funext z
  change v ((x⁻¹)⁻¹ * (x⁻¹ * z * (x⁻¹)⁻¹) * ((x⁻¹)⁻¹)⁻¹) = v z
  simp [mul_assoc]

private theorem act_basis (x w : G) : act x (e w) = e (Fourier.conj x w) := by
  apply lp.ext
  funext z
  change e w (x⁻¹ * z * (x⁻¹)⁻¹) = e (x*w*x⁻¹) z
  simp only [e_apply,inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul]
  rw [← mul_assoc x w,eq_mul_inv_iff_mul_eq]

private theorem RandomVN.transport (B : RandomVN G P) (x : G) (ω : Ω)
    {v : V G} (hv : v ∈ space (B.N ω)) : act x v ∈ space (B.N (B.T x ω)) := by
  have hm : Set.MapsTo (act x) (columns (B.N ω) : Set (V G)) (columns (B.N (B.T x ω))) := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hw
    have ha' : a ∈ B.N ω := ha
    refine Submodule.mem_map.mpr ⟨translate x a,B.equiv x ω _ ha',?_⟩
    apply lp.ext
    funext z
    change vec (translate x a) z = vec a (x⁻¹*z*(x⁻¹)⁻¹)
    rw [(standard_groupVN ⊤ a (B.sub ω ha')).translate_apply,inv_inv]
  exact hm.closure (permute_continuous _) hv

theorem RandomVN.prj_equiv (B : RandomVN G P) (x : G) (ω : Ω) (w z : G) :
    prj (B.N (B.T x ω)) (Fourier.conj x w) (Fourier.conj x z) =
      prj (B.N ω) w z := by
  have he : prj (B.N (B.T x ω)) (Fourier.conj x w) = act x (prj (B.N ω) w) := by
    unfold prj
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (B.transport x ω (prj_mem _ _))
    intro v hv
    have hg : act x⁻¹ v ∈ space (B.N ω) := by
      simpa only [← B.mul,inv_mul_cancel,B.one] using B.transport x⁻¹ (B.T x ω) hv
    have h : inner ℂ (act x (e w - prj (B.N ω) w)) (act x (act x⁻¹ v)) = 0 :=
      (permute_inner _ _ _).trans (prj_orth _ _ _ hg)
    have hsub (u u' : V G) : act x (u-u') = act x u - act x u' := permute_sub _ _ _
    rw [act_inv,hsub,act_basis] at h
    exact h
  rw [he,act_apply]

end GroupBetti.MW.VN
