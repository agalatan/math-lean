-- group-betti/GroupBetti/VProjection.lean
import GroupBetti.VAlgebra
import GroupBetti.VWeak

/-! # Orthogonal projection and matrix coefficients in the tracial Hilbert space

The projection is characterized by orthogonality. For the product estimate
no bounded representative of the projected vector is necessary. Taking the
adjoint of a column extends to the conjugate-linear isometry given by
inversion and complex conjugation.
-/
noncomputable section
namespace GroupBetti.MW.VN
open scoped ENNReal lp Classical ComplexConjugate InnerProductSpace
variable {G : Type*} [Group G] {K : Subgroup G} {N : VonNeumannAlgebra (V G)}

private theorem ht : 0 < (2:ℝ≥0∞).toReal := by norm_num

def permute (p : Equiv.Perm G) (v : V G) : V G :=
  ⟨fun x => v (p x), memℓp_gen (((lp.memℓp v).summable ht).comp_injective p.injective)⟩

omit [Group G] in
theorem permute_apply (p : Equiv.Perm G) (v : V G) (x : G) : permute p v x = v (p x) := rfl

omit [Group G] in
theorem permute_sub (p : Equiv.Perm G) (v w : V G) :
    permute p (v-w) = permute p v - permute p w := by apply lp.ext; rfl

omit [Group G] in
theorem permute_norm (p : Equiv.Perm G) (v : V G) :
    ‖permute p v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow ht, lp.norm_eq_tsum_rpow ht v]
  exact congrArg (fun y : ℝ => y^(1/(2:ℝ≥0∞).toReal))
    (p.tsum_eq (fun x => ‖v x‖^(2:ℝ≥0∞).toReal))

omit [Group G] in
theorem permute_continuous (p : Equiv.Perm G) : Continuous (permute p) := by
  apply Isometry.continuous
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← permute_sub, permute_norm]

omit [Group G] in
theorem permute_inner (p : Equiv.Perm G) (v w : V G) :
    inner ℂ (permute p v) (permute p w) = inner ℂ v w := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact p.tsum_eq (fun x => inner ℂ (v x) (w x))

def rt (x : G) (b : V G) : V G := permute (Equiv.mulRight x⁻¹) b

theorem rt_apply (x : G) (b : V G) (y : G) : rt x b y = b (y*x⁻¹) := rfl

theorem rt_norm (x : G) (b : V G) : ‖rt x b‖ = ‖b‖ := permute_norm _ _

def jstar (v : V G) : V G :=
  ⟨fun x => star (v x⁻¹), memℓp_gen (p := 2) (by
    simp only [norm_star]
    exact ((lp.memℓp v).summable ht).comp_injective (Equiv.inv G).injective)⟩

theorem jstar_apply (v : V G) (x : G) : jstar v x = star (v x⁻¹) := rfl

theorem jstar_norm (v : V G) : ‖jstar v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow ht, lp.norm_eq_tsum_rpow ht v]
  apply congrArg (fun y : ℝ => y^(1/(2:ℝ≥0∞).toReal))
  refine Eq.trans ?_ ((Equiv.inv G).tsum_eq (fun x => ‖v x‖^(2:ℝ≥0∞).toReal))
  apply tsum_congr
  intro i
  change ‖star (v i⁻¹)‖ ^ (2:ℝ≥0∞).toReal = ‖v i⁻¹‖ ^ (2:ℝ≥0∞).toReal
  rw [norm_star]

theorem jstar_continuous : Continuous (jstar (G := G)) := by
  apply Isometry.continuous
  rw [isometry_iff_dist_eq]
  intro x y
  have he : jstar (x-y) = jstar x - jstar y := by
    apply lp.ext
    funext g
    exact star_sub (x g⁻¹) (y g⁻¹)
  rw [dist_eq_norm, dist_eq_norm, ← he, jstar_norm]

private theorem map_space (F : V G → V G) (hc : Continuous F)
    (hF : ∀ a ∈ N, F (vec a) ∈ columns N)
    {v : V G} (hv : v ∈ space N) : F v ∈ space N := by
  have hh : (columns N : Set (V G)) ⊆ F ⁻¹' (space N : Set (V G)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
    exact (columns N).le_topologicalClosure (hF a ha)
  exact (closure_minimal hh ((columns N).isClosed_topologicalClosure.preimage hc)) hv

theorem jstar_mem (hs : Standard N) {v : V G} (hv : v ∈ space N) :
    jstar v ∈ space N := by
  refine map_space _ jstar_continuous ?_ hv
  intro a ha
  refine Submodule.mem_map.mpr ⟨star a, (show star a ∈ N from star_mem ha), ?_⟩
  apply lp.ext
  funext x
  exact (hs a ha).star_apply x

theorem op_space_mem {a : Op G} (ha : a ∈ N) {v : V G} (hv : v ∈ space N) :
    a v ∈ space N := by
  refine map_space a a.continuous ?_ hv
  intro d hd
  exact Submodule.mem_map.mpr ⟨a*d, (show a*d ∈ N from mul_mem ha hd), rfl⟩

private def cv (w : G) := permute (MulAut.conj w).toEquiv

private theorem cv_mem (hs : Standard N) (hK : Stable K N) {w : G} (hw : w ∈ K)
    {v : V G} (hv : v ∈ space N) : cv w v ∈ space N := by
  refine map_space _ (permute_continuous _) ?_ hv
  intro a ha
  refine Submodule.mem_map.mpr ⟨translate w⁻¹ a, hK w⁻¹ (K.inv_mem hw) a ha, ?_⟩
  apply lp.ext
  funext x
  change vec (translate w⁻¹ a) x = vec a (w*x*w⁻¹)
  rw [(hs a ha).translate_apply, inv_inv]

private theorem cv_fixed (w : G) : cv w (e w) = e w := by
  apply lp.ext
  funext x
  change e w (w*x*w⁻¹) = e w x
  simp only [e_apply, mul_inv_eq_iff_eq_mul, mul_right_inj]

private theorem cv_inv (w : G) (v : V G) : cv w (cv w⁻¹ v) = v := by
  apply lp.ext
  funext x
  change v (w⁻¹ * (w*x*w⁻¹) * (w⁻¹)⁻¹) = v x
  simp [mul_assoc]

/-- The orthogonal projection of a group basis vector onto the closed
column space is invariant under conjugation by that group element. -/
theorem project (hs : Standard N) (hK : Stable K N) {w : G} (hw : w ∈ K) :
    ∃ b : V G, b ∈ space N ∧ ‖b‖ ≤ 1 ∧ Fourier.Invariant b w ∧
      ∀ x ∈ space N, inner ℂ (b - e w) x = 0 := by
  let U := space N
  have : IsClosed (U : Set (V G)) := (columns N).isClosed_topologicalClosure
  have : CompleteSpace U := IsClosed.completeSpace_coe
  let b := U.starProjection (e w)
  have hb : b ∈ U := (U.orthogonalProjectionOnto (e w)).property
  have hnorm : ‖b‖ ≤ 1 := by
    refine (U.starProjection.le_opNorm _).trans ?_
    have he : ‖e w‖ = 1 := by rw [e, lp.norm_single (by norm_num), norm_one]
    rw [he, mul_one]
    exact U.starProjection_norm_le
  have ho : ∀ x ∈ U, inner ℂ (b - e w) x = 0 := by
    apply (U.mem_orthogonal' _).mp
    rw [← neg_sub]
    exact Uᗮ.neg_mem (U.sub_starProjection_mem_orthogonal _)
  have hc : cv w b ∈ U := cv_mem hs hK hw hb
  have ho' (x : V G) (hx : x ∈ U) : inner ℂ (cv w b - e w) x = 0 := by
    have hh := ho (cv w⁻¹ x) (cv_mem hs hK (K.inv_mem hw) hx)
    have hu : inner ℂ (cv w (b - e w)) (cv w (cv w⁻¹ x)) = 0 :=
      (permute_inner _ _ _).trans hh
    rw [cv_inv, show cv w (b - e w) = cv w b - e w by
      exact (permute_sub _ _ _).trans (congrArg (cv w b - ·) (cv_fixed w))] at hu
    exact hu
  have he : cv w b = b := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hd := U.sub_mem hc hb
    have hh := sub_eq_zero.mpr ((ho' _ hd).trans (ho _ hd).symm)
    rwa [← inner_sub_left, sub_sub_sub_cancel_right] at hh
  refine ⟨b, hb, hnorm, ?_, ho⟩
  intro x
  exact congrArg (fun v : V G => v x) he

/-- Matrix coefficient of a product with an arbitrary square-summable vector. -/
theorem jstar_product {a : Op G} (ha : InLG a) (b : V G) (x : G) :
    jstar (star a b) x = inner ℂ (rt x b) (vec a) := by
  have he (v : V G) : inner ℂ v (e x⁻¹) = star (v x⁻¹) := by
    rw [e, lp.inner_single_right, RCLike.inner_apply, one_mul]
    rfl
  have hrt : permute (Equiv.mulRight x⁻¹) (a (e x⁻¹)) = vec a := by
    apply lp.ext
    funext y
    change a (e x⁻¹) (y*x⁻¹) = vec a y
    rw [ha, inv_inv, inv_mul_cancel_right]
  rw [jstar_apply, ← he, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ← permute_inner (Equiv.mulRight x⁻¹),
    hrt, rt]

theorem translate_op_bound (u : G) (a : Op G) : ‖translate u a‖ ≤ ‖a‖ := by
  have hn (s : G) (x : V G) : ‖lhs s x‖ = ‖x‖ := (Burnside.leftRegular G ℂ s).norm_map x
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [translate, mul_apply_eq_comp, mul_apply_eq_comp, hn]
  exact (a.le_opNorm _).trans_eq (congrArg (‖a‖ * ·) (hn _ x))

/-- The product column stays in the closed tracial space. In particular
there is no operator-norm assumption on b. -/
theorem matrix_coeff (hs : Standard N) (hK : Stable K N) {u : G} (hu : u ∈ K)
    {A : Op G} (hA : A ∈ N) {b : V G} (hb : b ∈ space N) :
    ∃ v : V G, v ∈ space N ∧ ‖v‖ ≤ ‖A‖*‖b‖ ∧
      ∀ x, v x = inner ℂ (rt x b) (vec (translate u A)) := by
  have ht := hK u hu A hA
  refine ⟨jstar (star (translate u A) b), jstar_mem hs (op_space_mem (star_mem ht) hb),
    ?_, jstar_product (hs _ ht) b⟩
  rw [jstar_norm]
  refine ((star (translate u A)).le_opNorm _).trans ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right (translate_op_bound u A) (norm_nonneg _)

/-- Fourier form of the coefficient identity. -/
theorem matrix_fourier (hs : Standard N) (hK : Stable K N) {u : G} (hu : u ∈ K)
    {A : Op G} (hA : A ∈ N) {b : V G} (hb : b ∈ space N) :
    ∃ v : V G, v ∈ space N ∧ ‖v‖ ≤ ‖A‖*‖b‖ ∧
      ∀ x, v x = Fourier.product (vec A) b u x := by
  obtain ⟨v,hv,hn,he⟩ := matrix_coeff hs hK hu hA hb
  refine ⟨v,hv,hn,fun x => (he x).trans ?_⟩
  exact (product_inner (vec A) b u x (rt_apply x b) ((hs _ hA).translate_apply u)).symm

end GroupBetti.MW.VN
