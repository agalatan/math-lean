-- group-betti/GroupBetti/Burnside/Reduced.lean
import GroupBetti.Statement.Hilbert

/-! # Harmonic representatives and reduced first cohomology -/

noncomputable section

/-!
The reduced cohomology criterion for a symmetric finite generating set.
We construct a harmonic representative for each class by Hilbert projection.
Only the values on the generators are projected. The limits on all other
elements follow from the cocycle equations.
-/

namespace GroupBetti.Burnside
open Filter
open scoped RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E} {S : Finset G}

private theorem inv_eq (hb : Cocycle π b) (g : G) : b g⁻¹ = -(π g⁻¹ (b g)) := by
  have h1 := hb 1 1
  simp at h1
  exact eq_neg_of_add_eq_zero_left (by rw [← hb, inv_mul_cancel, h1])

/-- Pointwise limits on a generating set extend to a limiting cocycle. -/
private theorem extendLimit (hgen : Subgroup.closure (S : Set G) = ⊤)
    (f : ℕ → G → E) (hf : ∀ n, Cocycle π (f n))
    (hl : ∀ g ∈ S, ∃ v, Tendsto (fun n => f n g) atTop (𝓝 v)) :
    ∃ c : G → E, Cocycle π c ∧ ∀ g, Tendsto (fun n => f n g) atTop (𝓝 (c g)) := by
  have he (g : G) : ∃ v, Tendsto (fun n => f n g) atTop (𝓝 v) := by
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g h => exact hl g h
    | one =>
      refine ⟨0, ?_⟩
      have h1 (n : ℕ) : f n 1 = 0 := by
        have h := hf n 1 1
        simpa using h
      simp_rw [h1]
      exact tendsto_const_nhds
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + π x b, ?_⟩
      simp_rw [fun n => hf n x y]
      exact ha.add (((π x).continuous.tendsto b).comp hb)
    | inv x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨-(π x⁻¹ a), ?_⟩
      simp_rw [fun n => inv_eq (hf n) x]
      exact (((π x⁻¹).continuous.tendsto a).comp ha).neg
  choose c hc using he
  refine ⟨c, fun x y => ?_, hc⟩
  apply tendsto_nhds_unique (hc (x*y))
  simp_rw [fun n => hf n x y]
  exact (hc x).add (((π x).continuous.tendsto (c y)).comp (hc y))

private def gradients (π : Rep G E) (S : Finset G) :
    E →ₗ[ℝ] PiLp 2 (fun _ : S => E) where
  toFun v := WithLp.toLp 2 (fun s : S => v - π s v)
  map_add' v w := by
    ext s
    simp [PiLp.add_apply]
    abel
  map_smul' t v := by
    ext s
    simp [PiLp.smul_apply, smul_sub]

private theorem harmonic_of_perp (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hb : Cocycle π b) (hp : ∀ v : E, ∑ s ∈ S, ⟪v - π s v, b s⟫ = 0) :
    ∑ s ∈ S, b s = 0 := by
  have h (v : E) : ⟪v, ∑ s ∈ S, b s⟫ = 0 := by
    have hi (s : G) : ⟪π s v, b s⟫ = -⟪v, b s⁻¹⟫ := by
      rw [inv_eq hb, inner_neg_right, neg_neg, LinearIsometryEquiv.inner_map_eq_flip]
      rw [map_inv]
      rfl
    have hperm : ∑ s ∈ S, ⟪v, b s⁻¹⟫ = ∑ s ∈ S, ⟪v, b s⟫ :=
      Finset.sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) hsym hsym
        (fun s _ => inv_inv s) (fun s _ => inv_inv s) (fun _ _ => rfl)
    have hzero := hp v
    simp_rw [inner_sub_left, hi, sub_neg_eq_add, Finset.sum_add_distrib, hperm] at hzero
    rw [inner_sum]
    linarith
  exact inner_self_eq_zero.mp (h _)

/-- Each reduced cohomology class admits a harmonic representative. -/
theorem exists_harmonic [CompleteSpace E] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) :
    ∃ c : G → E, Cocycle π c ∧ ∑ s ∈ S, c s = 0 ∧ AlmostInner π (b - c) := by
  let L := gradients π S
  let K := L.range.topologicalClosure
  have : CompleteSpace K := L.range.isClosed_topologicalClosure.completeSpace_coe
  let x : PiLp 2 (fun _ : S => E) := WithLp.toLp 2 (fun s : S => b s)
  let y := K.starProjection x
  have hmem : y ∈ closure (L.range : Set (PiLp 2 (fun _ : S => E))) :=
    K.starProjection_apply_mem x
  obtain ⟨z, hz, hzy⟩ := mem_closure_iff_seq_limit.mp hmem
  choose v hv using fun n => LinearMap.mem_range.mp (hz n)
  let f (n : ℕ) (g : G) : E := b g - (v n - π g (v n))
  have hf (n : ℕ) : Cocycle π (f n) := by
    intro g h
    simp only [f, hb g h, map_mul, map_sub]
    change b g + π g (b h) - (v n - π g (π h (v n))) = _
    abel
  have hlim (s : S) : Tendsto (fun n => f n s) atTop (𝓝 ((x-y) s)) := by
    have h := ((PiLp.continuous_apply 2 (fun _ : S => E) s).tendsto (x-y)).comp
      ((tendsto_const_nhds (x := x)).sub hzy)
    simp only [Function.comp_def, PiLp.sub_apply, ← hv] at h
    exact h
  obtain ⟨c, hc, hfc⟩ := extendLimit hgen f hf
    (fun s hs => ⟨_, hlim ⟨s,hs⟩⟩)
  have he (s : S) : (x-y) s = c s := tendsto_nhds_unique (hlim s) (hfc s)
  refine ⟨c, hc, harmonic_of_perp hsym hc ?_, ?_⟩
  · intro w
    have horth : x-y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hp := (K.mem_orthogonal _).mp horth (L w)
      (L.range.le_topologicalClosure (LinearMap.mem_range.mpr ⟨w, rfl⟩))
    simp_rw [PiLp.inner_apply, he] at hp
    rw [← Finset.sum_coe_sort S]
    exact hp
  · intro T ε hε
    have ht : ∀ᶠ n in atTop, ∀ g ∈ T, ‖(b-c) g - (v n - π g (v n))‖ < ε := by
      refine (eventually_all_finset T).mpr ?_
      intro g _
      filter_upwards [Metric.tendsto_nhds.mp (hfc g) ε hε] with n hn
      rw [dist_eq_norm] at hn
      rw [Pi.sub_apply, sub_right_comm]
      exact hn
    obtain ⟨n, hn⟩ := ht.exists
    exact ⟨v n, hn⟩

/-- If every harmonic cocycle vanishes, then reduced first cohomology vanishes. -/
theorem almostInner_of_harmonic [CompleteSpace E] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hvan : ∀ c : G → E, Cocycle π c → ∑ s ∈ S, c s = 0 → ∀ g, c g = 0)
    (hb : Cocycle π b) : AlmostInner π b := by
  obtain ⟨c, hc, hsum, ha⟩ := exists_harmonic S hsym hgen hb
  have he : c = 0 := funext (hvan c hc hsum)
  rwa [he, sub_zero] at ha
end GroupBetti.Burnside

/-! The quotient in the topology of pointwise norm convergence. -/

namespace GroupBetti.Burnside
open Filter Topology
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem reducedH1_zero {π : Rep G E} (h : ∀ b, Cocycle π b → AlmostInner π b) :
    Subsingleton (ReducedH1 π) := by
  classical
  have van (x : ReducedH1 π) : x = 0 := by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    let I := Finset G × ℕ
    have approx (i : I) := h b.val b.property i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
    choose v hv using approx
    have lim : Tendsto (fun i => coboundary π (v i)) atTop (𝓝 b) := by
      apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro g
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have l : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n, hn⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds hε))
      apply eventually_atTop.mpr
      refine ⟨({g}, n), fun i hi => ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact lt_trans (hv i g (hi.1 (Finset.mem_singleton_self g))) (hn i.2 hi.2)
    exact mem_closure_of_tendsto lim (Eventually.of_forall fun i => ⟨v i, rfl⟩)
  exact ⟨fun x y => (van x).trans (van y).symm⟩

end GroupBetti.Burnside

end
