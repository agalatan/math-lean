-- group-betti/GroupBetti/BetaIff.lean
import GroupBetti.Global

/-! # Faithfulness of the harmonic trace in degree one

Right translation turns any nonzero edge coefficient into a coefficient
at the identity. Orthogonal projection then detects this coefficient in
a strictly positive diagonal entry, for every symmetric generating set.
-/
noncomputable section
namespace GroupBetti.MW
open Burnside Finset
open scoped ENNReal lp Classical RealInnerProductSpace
variable {G : Type*} [Group G] {S : Finset G}

private theorem generator_coordinate {b : G → ℓ²(G,ℝ)} (hb : Cocycle (regular G) b)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hn : ∃ g, b g ≠ 0) :
    ∃ s : S, ∃ x : G, b s x ≠ 0 := by
  by_contra! hz
  obtain ⟨g,hg⟩ := hn
  apply hg
  have hm : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
  clear hg
  induction hm using Subgroup.closure_induction with
  | mem g hs => exact lp.ext (funext (hz ⟨g,hs⟩))
  | one => exact cocycle_one hb
  | mul x y _ _ hx hy => rw [hb,hx,hy,map_zero,add_zero]
  | inv x _ hx =>
    have h := hb x⁻¹ x
    rwa [inv_mul_cancel,cocycle_one hb,hx,map_zero,add_zero,eq_comm] at h

private theorem right_shift {b : G → ℓ²(G,ℝ)} (hb : Cocycle (regular G) b)
    (hh : ∑ s ∈ S, b s = 0) (x : G) :
    ∃ z ∈ harmonicTuples S, ∀ s : S, z s 1 = b s x := by
  let c : G → ℓ²(G,ℝ) := fun g => ⟨fun y => b g (y*x), memℓp_gen
    (((lp.memℓp (b g)).summable (by norm_num)).comp_injective (Equiv.mulRight x).injective)⟩
  have hc : Cocycle (regular G) c := by
    intro g h
    apply lp.ext
    funext y
    change b (g*h) (y*x) = b g (y*x) + b h ((g⁻¹*y)*x)
    rw [hb,lp.coeFn_add,Pi.add_apply,regular_apply,mul_assoc]
  have hhc : ∑ s ∈ S, c s = 0 := by
    apply lp.ext
    funext y
    have hu := congrArg (fun v : ℓ²(G,ℝ) => v (y*x)) hh
    simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_zero,Pi.zero_apply] at hu ⊢
    exact hu
  refine ⟨_,⟨c,hc,hhc,rfl⟩,fun s => ?_⟩
  change b s (1*x) = _
  rw [one_mul]

private theorem diagonal (e : EdgeSpace S) :
    ⟪harmonicProjection S e,e⟫ = ⟪harmonicProjection S e,harmonicProjection S e⟫ := by
  let U := (Submodule.span ℝ (harmonicTuples S)).topologicalClosure
  have : CompleteSpace U := (Submodule.span ℝ (harmonicTuples S)).isClosed_topologicalClosure.completeSpace_coe
  have h := (U.mem_orthogonal _).mp (U.sub_starProjection_mem_orthogonal e) _
    (U.starProjection_apply_mem e)
  rw [inner_sub_right] at h
  exact sub_eq_zero.mp h

private def edge (s : S) : EdgeSpace S := WithLp.toLp 2 (fun t : S =>
  if t = s then lp.single 2 (1 : G) (1 : ℝ) else 0)

private theorem edge_inner (s : S) (z : EdgeSpace S) : ⟪z,edge s⟫ = z s 1 := by
  rw [PiLp.inner_apply,Finset.sum_eq_single s]
  · simp [edge,lp.inner_single_right]
  · intro t _ hne
    simp [edge,hne]
  · simp

theorem HasClass.trace_pos (h : HasClass G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : 0 < harmonicTrace S := by
  obtain ⟨b,hb,hh,hn⟩ := h.harmonic hsym hgen
  obtain ⟨s,x,hx⟩ := generator_coordinate hb hgen hn
  obtain ⟨z,hz,hval⟩ := right_shift hb hh x
  change 0 < ∑ t : S, ⟪harmonicProjection S (edge t),edge t⟫
  simp_rw [diagonal]
  refine sum_pos' (fun _ _ => real_inner_self_nonneg) ⟨s,mem_univ _,real_inner_self_pos.mpr ?_⟩
  let V := Submodule.span ℝ (harmonicTuples S)
  let U := V.topologicalClosure
  have : CompleteSpace U := V.isClosed_topologicalClosure.completeSpace_coe
  intro hzero
  have hu : z ∈ U := V.le_topologicalClosure (Submodule.subset_span hz)
  have he := (U.mem_orthogonal _).mp ((U.starProjection_apply_eq_zero_iff).mp hzero) z hu
  rw [edge_inner,hval] at he
  exact hx he

theorem HasClass.beta_pos [Group.FG G] (h : HasClass G) : 0 < betaOne G := by
  obtain ⟨_,hsym,hgen⟩ := (exists_symmetric_generators G).choose_spec
  exact h.trace_pos hsym hgen

theorem betaOne_pos_iff [Group.FG G] :
    0 < betaOne G ↔ Nontrivial (ReducedH1 (regular G)) :=
  ⟨fun h => (class_of_beta h).reduced,fun h => (class_of_reduced h).beta_pos⟩

theorem harmonicTrace_eq_zero_iff (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    harmonicTrace S = 0 ↔ Subsingleton (ReducedH1 (regular G)) := by
  constructor
  · intro h
    apply not_nontrivial_iff_subsingleton.mp
    exact fun hn => ((class_of_reduced hn).trace_pos hsym hgen).ne' h
  · intro h
    have hc : ¬HasClass G := fun h' => not_nontrivial_iff_subsingleton.mpr h h'.reduced
    unfold HasClass at hc
    push Not at hc
    have hs : Submodule.span ℝ (harmonicTuples S) = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro z ⟨b,hb,hh,rfl⟩
      have hz : b = 0 := funext (harmonic_almostInner_zero S hsym hgen hb hh (hc b hb))
      rw [SetLike.mem_coe, Submodule.mem_bot]
      ext s
      simp [hz]
    have hp : harmonicProjection S = 0 := by
      ext1 x
      have hm : harmonicProjection S x ∈ (Submodule.span ℝ (harmonicTuples S)).topologicalClosure := by
        unfold harmonicProjection
        exact Submodule.starProjection_apply_mem _ _
      rw [hs] at hm
      change harmonicProjection S x ∈ closure ((⊥ : Submodule ℝ (EdgeSpace S)) : Set (EdgeSpace S)) at hm
      simpa using hm
    simp [harmonicTrace,hp]

theorem harmonicTrace_pos_iff (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    0 < harmonicTrace S ↔ Nontrivial (ReducedH1 (regular G)) := by
  refine ⟨fun h => ?_,fun hn => (class_of_reduced hn).trace_pos hsym hgen⟩
  by_contra hn
  exact h.ne' ((harmonicTrace_eq_zero_iff hsym hgen).mpr (not_nontrivial_iff_subsingleton.mp hn))

/-- Only positivity enters the walk theorem. It is independent of the marking. -/
theorem harmonicTrace_pos_independent {T : Finset G}
    (hs : ∀ s ∈ S, s⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (ht : ∀ t ∈ T, t⁻¹ ∈ T) (hk : Subgroup.closure (T : Set G) = ⊤) :
    0 < harmonicTrace S ↔ 0 < harmonicTrace T :=
  (harmonicTrace_pos_iff hs hg).trans (harmonicTrace_pos_iff ht hk).symm

theorem betaOne_eq_zero_iff [Group.FG G] :
    betaOne G = 0 ↔ Subsingleton (ReducedH1 (regular G)) := by
  obtain ⟨_,hsym,hgen⟩ := (exists_symmetric_generators G).choose_spec
  exact harmonicTrace_eq_zero_iff hsym hgen

end GroupBetti.MW
