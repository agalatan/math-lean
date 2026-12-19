-- group-betti/GroupBetti/RandomOff.lean
import GroupBetti.RandomEnergy
import GroupBetti.RandomEquiv

/-! # Off-diagonal decay for invariant random von Neumann algebras
The conjugates have equal integrated energies. Their pointwise squared
sum is bounded by the squared norm of an orthogonal projection. -/
namespace GroupBetti.MW.VN
open Filter MeasureTheory Fourier Finset
open scoped ENNReal Classical Topology

variable {G Ω : Type*} [Group G] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Subgroup G} (B : RandomVN G P K)

private theorem RandomVN.integrable_sq (w z : G) :
    Integrable (fun ω => ‖prj (B.N ω) w z‖^2) P := by
  apply (integrable_const (1:ℝ)).mono' (B.measurable w z).aestronglyMeasurable
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sum_singleton] using bessel (prj_norm (B.N ω) w) {z}

omit [IsProbabilityMeasure P] in
private theorem RandomVN.same_integral (w z : G) (hwK : w ∈ K) (j : ℕ) :
    (∫ ω, ‖prj (B.N ω) w (orbit w z j)‖^2 ∂P) =
      ∫ ω, ‖prj (B.N ω) w z‖^2 ∂P := by
  have he := integral_map (μ:=P) (B.mp (⟨w^j,K.pow_mem hwK j⟩)).measurable.aemeasurable
    (B.measurable w (orbit w z j)).aestronglyMeasurable
  rw [(B.mp _).map_eq] at he
  rw [he]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  have hw : Fourier.conj (w^j) w = w := ((Commute.refl w).pow_left j).mul_inv_cancel
  have hh := B.prj_equiv ⟨w^j,K.pow_mem hwK j⟩ ω w z
  change prj (B.N (B.T ⟨w^j,K.pow_mem hwK j⟩ ω)) (Fourier.conj (w^j) w) (Fourier.conj (w^j) z) = _ at hh
  rw [hw] at hh
  exact congrArg (fun c : ℂ => ‖c‖^2) hh

theorem RandomVN.integral_bound (w z : G) (hwK : w ∈ K) (m : ℕ) (hm : 0 < m)
    (hi : Set.InjOn (orbit w z) ↑(range m)) :
    (∫ ω, ‖prj (B.N ω) w z‖^2 ∂P) ≤ 1/(m:ℝ) := by
  have h (ω : Ω) : (∑ j ∈ range m, ‖prj (B.N ω) w (orbit w z j)‖^2) ≤ 1 := by
    have hh := bessel (prj_norm (B.N ω) w) ((range m).image (orbit w z))
    rwa [sum_image hi] at hh
  have hi' (j : ℕ) (_ : j ∈ range m) := B.integrable_sq w (orbit w z j)
  have he := integral_mono (integrable_finsetSum _ hi') (integrable_const (1:ℝ)) h
  rw [integral_finsetSum _ hi'] at he
  simp only [B.same_integral w z hwK,sum_const,card_range,nsmul_eq_mul] at he
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa using he

theorem RandomVN.off [K.Normal] {Y : ∀ n, Idx n → G} (hy : Sparse Y)
    (hY : ∀ n i, Y n i ∈ K) (g h l : G)
    (hg : g ≠ 1) (hh : h ≠ 1) (hl : l ≠ 1) (hne : (h,l) ≠ (g,g)) :
    ∀ᵐ ω ∂P, ∀ i : ∀ n, Ed n, Tendsto (fun n =>
      prj (B.N ω) (pair (diffAt Y n (i n)) g g) (pair (diffAt Y n (i n)) h l))
      atTop (𝓝 0) := by
  let w (n) (i : Ed n) := pair (diffAt Y n i) g g
  let z (n) (i : Ed n) := pair (diffAt Y n i) h l
  apply ae_edges (f:=fun n i ω => prj (B.N ω) (w n i) (z n i))
    (fun n i => B.integrable_sq _ _)
  filter_upwards [hy.2 g h l hg hh hl hne] with n hn
  intro i
  have hu : diffAt Y n i ∈ K := K.mul_mem (K.inv_mem (hY _ _)) (hY _ _)
  have hw : w n i ∈ K := by
    have ht := Subgroup.Normal.conj_mem _ (K.inv_mem hu) g
    simpa [w,pair,Fourier.conj,mul_assoc] using K.mul_mem hu ht
  simpa only [Nat.cast_pow] using B.integral_bound (w n i) (z n i) hw (size n^4)
    (by unfold size; positivity) (hn i)

end GroupBetti.MW.VN
