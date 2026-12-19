-- group-betti/GroupBetti/VSupport.lean
import GroupBetti.VGenerated

/-! # Intrinsic identification of the subgroup

Right translations and the diagonal support projection belong to the
commutant. They recover the group convolution matrix and its support
directly from the concrete bicommutant.
-/
noncomputable section
namespace GroupBetti.MW.VN
open scoped lp Classical ENNReal
variable {G : Type*} [Group G]

private def rightShift (g : G) : Op G := by
  have hp : (0:ℝ) < (2:ℝ≥0∞).toReal := by norm_num
  let R : V G →ₗ[ℂ] V G := {
    toFun := fun v => ⟨fun x => v (x*g⁻¹),(memℓp_gen_iff hp).mpr
      (((Equiv.mulRight g⁻¹).summable_iff).mpr ((lp.memℓp v).summable hp))⟩
    map_add' := by intro v w; apply lp.ext; rfl
    map_smul' := by intro t v; apply lp.ext; rfl }
  refine R.mkContinuous 1 (fun v => ?_)
  rw [one_mul,lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp v]
  exact le_of_eq (congrArg (fun r : ℝ => r ^ (1 / (2:ℝ≥0∞).toReal))
    ((Equiv.mulRight g⁻¹).tsum_eq (fun x => ‖v x‖ ^ (2:ℝ≥0∞).toReal)))

private theorem rightShift_apply (g : G) (v : V G) (x : G) :
    rightShift g v x = v (x*g⁻¹) := rfl

theorem standard_groupVN (H : Subgroup G) : Standard (groupVN H) := by
  intro a ha g x
  rw [← SetLike.mem_coe,coe_groupVN] at ha
  have hc : rightShift g ∈ Set.centralizer (lhs '' (H : Set G)) := by
    rintro _ ⟨s,_,rfl⟩
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext y
    simp [mul_apply_eq_comp,lhs_apply,rightShift_apply,mul_assoc]
  have he : rightShift g (e 1) = e g := by
    apply lp.ext
    funext y
    simp [rightShift_apply,e_apply,mul_inv_eq_one]
  rw [← he]
  change (a * rightShift g) (e 1) x = _
  rw [← Set.mem_centralizer_iff.mp ha _ hc]
  rfl

private def cut (H : Subgroup G) : Op G := by
  let P : V G →ₗ[ℂ] V G := {
    toFun := fun v => ⟨fun x => if x ∈ H then v x else 0,
      (lp.memℓp v).mono' (fun x => by split <;> simp)⟩
    map_add' := by
      intro v w
      apply lp.ext
      funext x
      change (if x ∈ H then v x + w x else 0) =
        (if x ∈ H then v x else 0) + (if x ∈ H then w x else 0)
      split <;> simp
    map_smul' := by
      intro t v
      apply lp.ext
      funext x
      change (if x ∈ H then t • v x else 0) = t • (if x ∈ H then v x else 0)
      split <;> simp }
  refine P.mkContinuous 1 (fun v => ?_)
  rw [one_mul]
  apply lp.norm_mono (by norm_num)
  intro x
  change ‖if x ∈ H then v x else 0‖ ≤ _
  split <;> simp

private theorem cut_apply (H : Subgroup G) (v : V G) (x : G) :
    cut H v x = if x ∈ H then v x else 0 := rfl

theorem support_groupVN (H : Subgroup G) {a : Op G} (ha : a ∈ groupVN H)
    (x : G) (hx : vec a x ≠ 0) : x ∈ H := by
  rw [← SetLike.mem_coe,coe_groupVN] at ha
  have hc : cut H ∈ Set.centralizer (lhs '' (H : Set G)) := by
    rintro _ ⟨s,hs,rfl⟩
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext y
    simp [mul_apply_eq_comp,lhs_apply,cut_apply,H.mul_mem_cancel_left (H.inv_mem hs)]
  have he : cut H (e 1) = e 1 := by
    apply lp.ext
    funext y
    by_cases h : y = 1 <;> simp [cut_apply,e_apply,h]
  by_contra hn
  apply hx
  change a (e 1) x = _
  rw [← he]
  change (a * cut H) (e 1) x = _
  rw [← Set.mem_centralizer_iff.mp ha _ hc,mul_apply_eq_comp,cut_apply,ite_eq_right hn]

theorem mem_groupVN_iff (H : Subgroup G) {a : Op G} :
    a ∈ groupVN H ↔ InLG a ∧ ∀ x, vec a x ≠ 0 → x ∈ H := by
  refine ⟨fun h => ⟨standard_groupVN H _ h,support_groupVN H h⟩,?_⟩
  rintro ⟨ha,h⟩
  apply (in_iff (standard_groupVN H) ha).mpr
  exact space_of_support fun g hg =>
    (lhs_mem_iff (standard_groupVN H) g).mp (lhs_mem_groupVN (h g hg))

@[simp] theorem lhs_mem_groupVN_iff {H : Subgroup G} {g : G} :
    lhs g ∈ groupVN H ↔ g ∈ H := by
  exact ⟨fun h => support_groupVN H h g (by simp [vec_lhs,e_apply]),lhs_mem_groupVN⟩

@[simp] theorem groupVN_le_iff {H J : Subgroup G} :
    groupVN H ≤ groupVN J ↔ H ≤ J := by
  exact ⟨fun h _ hx => lhs_mem_groupVN_iff.mp (h (lhs_mem_groupVN hx)),
    fun h => groupVN_le (fun _ hx => lhs_mem_groupVN (h hx))⟩

theorem groupVN_injective : Function.Injective (groupVN (G:=G)) := by
  intro H J he
  exact le_antisymm (groupVN_le_iff.mp he.le) (groupVN_le_iff.mp he.ge)

theorem mem_groupVN_inf_iff (H J : Subgroup G) {a : Op G} :
    a ∈ groupVN (H ⊓ J) ↔ a ∈ groupVN H ∧ a ∈ groupVN J := by
  simp only [mem_groupVN_iff,Subgroup.mem_inf]
  exact ⟨fun h => ⟨⟨h.1,fun x hx => (h.2 x hx).1⟩,
    ⟨h.1,fun x hx => (h.2 x hx).2⟩⟩,
    fun h => ⟨h.1.1,fun x hx => ⟨h.1.2 x hx,h.2.2 x hx⟩⟩⟩

theorem stable_groupVN_iff (K H : Subgroup G) :
    Stable K (groupVN H) ↔ K ≤ Subgroup.normalizer (H : Set G) := by
  constructor
  · intro hs
    have hc (u : G) (hu : u ∈ K) (x : G) (hx : x ∈ H) : u*x*u⁻¹ ∈ H := by
      have hh := hs u hu (lhs x) (lhs_mem_groupVN hx)
      rw [translate,lhs_mul,lhs_mul] at hh
      exact lhs_mem_groupVN_iff.mp hh
    intro u hu
    rw [Subgroup.mem_normalizer_iff]
    intro x
    exact ⟨hc u hu x, fun h => by
      simpa [mul_assoc] using hc u⁻¹ (K.inv_mem hu) (u*x*u⁻¹) h⟩
  · intro h u hu a ha
    obtain ⟨ha,hs⟩ := (mem_groupVN_iff H).mp ha
    refine (mem_groupVN_iff H).mpr ⟨ha.translate u,fun x hx => ?_⟩
    rw [ha.translate_apply] at hx
    have h' := (Subgroup.mem_normalizer_iff.mp (h hu) (u⁻¹*x*u)).mp (hs _ hx)
    simpa [mul_assoc] using h'

theorem existsUnique_groupVN {K : Subgroup G} {N : VonNeumannAlgebra (V G)}
    (hs : Stable K N) (he : ∃ H, N = groupVN H) :
    ∃! H : Subgroup G, K ≤ Subgroup.normalizer (H : Set G) ∧ N = groupVN H := by
  obtain ⟨H,rfl⟩ := he
  refine ⟨H,⟨(stable_groupVN_iff K H).mp hs,rfl⟩,fun J hJ => ?_⟩
  exact groupVN_injective hJ.2.symm

end GroupBetti.MW.VN
