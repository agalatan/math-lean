-- group-betti/GroupBetti/RandomApprox.lean
import GroupBetti.RandomRecurrence

/-! # Simultaneous approximation in recurrent von Neumann subalgebras

A countable basis of the regular Hilbert space suffices uniformly over the
operator ball of every integer radius. For a fixed sample in the resulting
conull set, near minimizers of the distance give a full sequence.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Classical Topology lp

private theorem v_second (G : Type*) [Group G] [Countable G] :
    SecondCountableTopology (V G) := by
  let W := Submodule.span ℂ (Set.range (e : G → V G))
  have hs : IsSeparable (W : Set (V G)) := (Set.countable_range e).isSeparable.span
  have hc : closure (W : Set (V G)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe]
    apply Set.eq_univ_of_forall
    intro v
    exact mem_of_support W.isClosed_topologicalClosure fun x _ =>
      W.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self x))
  have := isSeparable_univ_iff.mp (hc ▸ hs.closure)
  exact UniformSpace.secondCountable_of_separable _

private theorem select_near {X : Type*} [MetricSpace X] (v : X) (U : ℕ → Set X)
    (hu : ∀ n, (U n).Nonempty)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ y ∈ U n, dist y v < ε) :
    ∃ y : ℕ → X, (∀ n, y n ∈ U n) ∧ Tendsto y atTop (𝓝 v) := by
  have hm (n : ℕ) : ∃ y ∈ U n, dist v y < Metric.infDist v (U n) + 1/((n:ℝ)+1) :=
    (Metric.infDist_lt_iff (hu n)).mp (lt_add_of_pos_right _ (by positivity))
  choose y hy hd using hm
  refine ⟨y,hy,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (by positivity : 0 < ε/2)
  filter_upwards [ht,ha (ε/2) (by positivity)] with n hn h
  obtain ⟨x,hx,hx'⟩ := h
  have hlt : Metric.infDist v (U n) < ε/2 :=
    (Metric.infDist_le_dist_of_mem hx).trans_lt ((dist_comm v x).trans_lt hx')
  rw [dist_comm]
  exact (hd n).trans ((add_lt_add hlt hn).trans_eq (add_halves ε))

theorem ed_nonempty (n : ℕ) : Nonempty (Ed n) := by
  have hn : 2 ≤ size n := by
    rw [size,pow_succ]
    have hp : 0 < 2^n := by positivity
    omega
  exact ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩), fun he => Nat.zero_ne_one (congrArg Fin.val he)⟩⟩

variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem RandomVN.approx {K : Subgroup G} (B : RandomVN G P K) (Y : ∀ n, Idx n → K) :
    ∀ᵐ ω ∂P, ∀ a ∈ B.N ω, ∃ (i : ∀ n, Ed n) (A : ℕ → Op G) (C : ℝ),
      (∀ n, InLG (A n) ∧ translate ((diffAt Y n (i n) : K) : G) (A n) ∈ B.N ω ∧ ‖A n‖ ≤ C) ∧
        Tendsto (fun n => vec (A n)) atTop (𝓝 (vec a)) := by
  have := v_second G
  obtain ⟨𝓑,hc,_,hb⟩ := exists_countable_basis (V G)
  let hit (k : ℕ) (U : Set (V G)) := {ω | ∃ a ∈ B.N ω, ‖a‖ ≤ k ∧ vec a ∈ U}
  have HH : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ U ∈ 𝓑, ω ∈ hit k U →
      ∀ᶠ n in atTop, ∃ i : Ed n, B.T (diffAt Y n i)⁻¹ ω ∈ hit k U :=
    ae_all_iff.mpr fun k => (ae_ball_iff hc).mpr fun U hU =>
      B.returns Y (B.hits k U (hb.isOpen hU))
  filter_upwards [HH] with ω hω
  intro a ha
  obtain ⟨k,hk⟩ := exists_nat_ge ‖a‖
  let S (n : ℕ) : Set (V G) := {v | ∃ (i : Ed n) (A : Op G),
    A ∈ B.N (B.T (diffAt Y n i)⁻¹ ω) ∧ ‖A‖ ≤ k ∧ vec A = v}
  have hs (n : ℕ) : (S n).Nonempty :=
    ⟨vec (0 : Op G), Classical.choice (ed_nonempty n), 0,
      (B.N _).zero_mem, by simp, rfl⟩
  have hf (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ v ∈ S n, dist v (vec a) < ε := by
    obtain ⟨U,hU,hu,hsub⟩ := hb.exists_subset_of_mem_open (Metric.mem_ball_self
      (x := vec a) hε) Metric.isOpen_ball
    filter_upwards [hω k U hU ⟨a,ha,hk,hu⟩] with n hn
    obtain ⟨i,A,hA,hk',hu'⟩ := hn
    exact ⟨vec A,⟨i,A,hA,hk',rfl⟩,hsub hu'⟩
  obtain ⟨v,hv,ht⟩ := select_near (vec a) S hs hf
  unfold S at hv
  simp only [Set.mem_ofPred_eq] at hv
  choose i A hA hk' he using hv
  refine ⟨i,A,k,fun n => ⟨standard_groupVN ⊤ _ (B.sub _ (hA n)),?_,hk' n⟩,?_⟩
  · have hh := B.equiv (diffAt Y n (i n)) _ _ (hA n)
    rwa [← B.mul, mul_inv_cancel, B.one] at hh
  · simpa only [he] using ht

end GroupBetti.MW.VN
