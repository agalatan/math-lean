-- group-betti/GroupBetti/OrderBall.lean
import GroupBetti.DictionaryEstimates
import GroupBetti.OrderAlmostSure
import GroupBetti.ChainWordConsequences
import Mathlib.Analysis.PSeries
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Stretched-exponential orders and maxima on word balls
The order event is tested on the FC quotient. All the upper bounds on
failure therefore apply to the original group as well.
-/
noncomputable section
namespace GroupBetti.MW.Order
open Finset Filter Real Overlap MeasureTheory
open scoped ENNReal Classical Topology

variable {G Ω T : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {step : Ω → G} {θ a c : ℝ} {P : OuterMeasure T} {W : ℕ → T → G}

def Stretched (μ : Law Ω) (step : Ω → G) (θ a c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (μ.iid (Fin n)).pr (fun ω =>
    Short (exp (a * (n:ℝ)^θ)) (FC.proj G (endpt step n ω))) ≤ exp (-(c * (n:ℝ)^θ))

theorem stretched (h : LpConclusion μ step θ) (ht : 0 < θ) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ Stretched μ step θ a c := by
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := h
  obtain ⟨a,ha,c,hc,h⟩ := Marking.supply_of_polynomial hr ht {1}
  refine ⟨a,c,ha,hc,?_⟩
  filter_upwards [h] with n hn
  have h1 : (↑(1:ℕ):ℝ) ≤ exp (a*(n:ℝ)^θ) := by
    rw [Nat.cast_one]; exact one_le_exp (by positivity)
  rw [← Law.marginal _ (0 : Fin 1)]
  refine le_trans ?_ (hn 1 _ h1 (Nat.floor_le (exp_pos _).le))
  apply Law.mono
  intro ω hω havoid
  unfold endpt at hω
  rw [map_walk] at hω
  exact ((havoid.ordinary (by simp)).order_gt (0:Fin 1) hω.1).not_ge (Nat.le_floor hω.2)

theorem Stretched.all_times (h : Stretched μ step θ a c) (ht : 0 < θ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (μ.iid (Fin n)).pr (fun ω =>
      Short (exp (a * (n:ℝ)^θ)) (FC.proj G (endpt step n ω))) ≤ C * exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨exp (c*(N:ℝ)^θ),exp_pos _,fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by positivity)))
  apply le_trans ((μ.iid (Fin n)).mono (C:=fun _ => True) (by simp))
  rw [← exp_add]
  simp only [Law.pr,ite_true,Law.total]
  apply one_le_exp
  rw [← sub_eq_add_neg]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (le_of_not_ge hn)) ht.le) hc.le)

theorem Stretched.ae (h : Stretched μ step θ a c) (ht : 0 < θ) (hc : 0 < c)
    (hw : Marginals μ step P W) :
    ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop,
      ¬Short (exp (a * (n:ℝ)^θ)) (FC.proj G (W n x)) := by
  let r (n : ℕ) := (μ.iid (Fin n)).pr (fun ω =>
    Short (exp (a * (n:ℝ)^θ)) (FC.proj G (endpt step n ω)))
  have hpos (n : ℕ) : 0 ≤ r n := Law.nonneg _ _
  have hs : Summable r := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_nat_pow_inv.mpr (by decide : 1 < 2)) ?_
    filter_upwards [h,absorb_stretched 2 zero_le_one ht hc,
      eventually_ge_atTop (1:ℕ)] with n hr hn hn1
    have hnp : (0:ℝ) < n := Nat.cast_pos.mpr hn1
    rw [norm_of_nonneg (hpos n)]
    apply le_trans hr
    rw [one_mul,zero_mul,neg_zero,exp_zero] at hn
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2)
      (exp_pos _).le).trans hn
  let S (n : ℕ) := {x | Short (exp (a*(n:ℝ)^θ)) (FC.proj G (W n x))}
  have hS (n : ℕ) : P (S n) = ENNReal.ofReal (r n) :=
    hw n (fun g => Short (exp (a * (n:ℝ)^θ)) (FC.proj G g))
  have he : (∑' i, P (S i)) ≠ ⊤ := by
    simp only [hS, ← ENNReal.ofReal_tsum_of_nonneg hpos hs]
    exact ENNReal.ofReal_ne_top
  exact ae_eventually_notMem he

omit [Fintype Ω] in
theorem log_bounds {x : G} {b : ℝ} (htor : IsOfFinOrder x)
    (h : ¬Short (exp b) (FC.proj G x)) :
    b < log (orderOf (FC.proj G x)) ∧ log (orderOf (FC.proj G x)) ≤ log (orderOf x) := by
  have hd := orderOf_map_dvd (FC.proj G) x
  have hp := htor.orderOf_pos
  have hf := orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hp)
  have he : exp b < orderOf (FC.proj G x) := lt_of_not_ge fun hh => h ⟨hf,hh⟩
  have hpos := (exp_pos _).trans he
  exact ⟨(lt_log_iff_exp_lt hpos).mpr he,log_le_log hpos (Nat.cast_le.mpr (Nat.le_of_dvd hp hd))⟩

theorem Stretched.ae_log (h : Stretched μ step θ a c) (ht : 0 < θ) (hc : 0 < c)
    (htor : ∀ x : G, IsOfFinOrder x) (hw : Marginals μ step P W) :
    ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, a * (n:ℝ)^θ < log (orderOf (FC.proj G (W n x))) ∧
      log (orderOf (FC.proj G (W n x))) ≤ log (orderOf (W n x)) := by
  filter_upwards [h.ae ht hc hw] with x hx using hx.mono fun _ hn => log_bounds (htor _) hn

/-- A common witness exists at every sufficiently large radius. This version
also applies in groups with elements of infinite order. -/
theorem Stretched.witness [DecidableEq G] (h : Stretched μ step θ a c)
    (hc : 0 < c) (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) :
    ∀ᶠ n : ℕ in atTop, ∃ g ∈ wordBall step n,
      ¬Short (exp (a*(n:ℝ)^θ)) (FC.proj G g) ∧ ¬Short (exp (a*(n:ℝ)^θ)) g := by
  obtain ⟨L,_,hl,hst,_,hm⟩ := actual_metric hg hw
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn1
  have hfail : exp (-(c*(n:ℝ)^θ)) < 1 :=
    exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨ω,hω⟩ := Marking.exists_good
    (E:=fun ω => ¬Short (exp (a*(n:ℝ)^θ)) (FC.proj G (endpt step n ω)))
    (by simpa only [not_not] using hn) hfail
  refine ⟨endpt step n ω,(hm _ _).mp (Marking.walk_length hl hst ω n),hω,?_⟩
  intro hs
  have hd := orderOf_map_dvd (FC.proj G) (endpt step n ω)
  have hp := hs.1.orderOf_pos
  exact hω ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hp),
    (Nat.cast_le.mpr (Nat.le_of_dvd hp hd)).trans hs.2⟩

/-- Both maxima are attained, and both are bounded from below. -/
theorem Stretched.maxima [DecidableEq G] (h : Stretched μ step θ a c)
    (hc : 0 < c) (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (htor : ∀ x : G, IsOfFinOrder x) :
    ∀ᶠ n : ℕ in atTop, ∃ m M : ℕ,
      IsGreatest ((fun g => orderOf (FC.proj G g)) '' wordBall step n) m ∧
      IsGreatest (orderOf '' wordBall step n) M ∧
      a*(n:ℝ)^θ < log m ∧ m ≤ M := by
  obtain ⟨L,_,_,_,hb,he⟩ := actual_metric hg hw
  filter_upwards [h.witness hc hg hw] with n hn
  obtain ⟨g,hg,hp,_⟩ := hn
  obtain ⟨B,hB,_⟩ := hb n
  have hm (x : G) : x ∈ B ↔ x ∈ wordBall step n := (hB x).trans (he x n)
  have hgb := (hm g).mpr hg
  have hne : B.Nonempty := ⟨g,hgb⟩
  obtain ⟨x,hx,hxm⟩ := exists_max_image B (fun g => orderOf (FC.proj G g)) hne
  obtain ⟨y,hy,hym⟩ := exists_max_image B orderOf hne
  refine ⟨_,_,⟨⟨x,(hm x).mp hx,rfl⟩,?_⟩,⟨⟨y,(hm y).mp hy,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hxm z ((hm _).mpr hz)
  · rintro _ ⟨z,hz,rfl⟩
    exact hym z ((hm _).mpr hz)
  · have hd := orderOf_map_dvd (FC.proj G) g
    have hpos := Nat.pos_of_dvd_of_pos hd (htor g).orderOf_pos
    exact (log_bounds (htor g) hp).1.trans_le
      (log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (hxm g hgb)))
  · exact (Nat.le_of_dvd (htor x).orderOf_pos (orderOf_map_dvd (FC.proj G) x)).trans (hym x hx)

omit [Fintype Ω] in
theorem finite_of_virtually_cyclic_torsion [Group.IsVirtuallyCyclic G]
    (htor : ∀ x : G, IsOfFinOrder x) : Finite G := by
  obtain ⟨H,_,_⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor x)
  have h := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m,hm,show x ^ m = 1 from Subtype.ext he⟩)
  rw [orderOf_eq_card_of_forall_mem_zpowers hx] at h
  have hp := Nat.mul_pos h (Subgroup.index_pos (H := H))
  rw [H.card_mul_index] at hp
  exact Nat.finite_of_card_ne_zero hp.ne'

variable [DecidableEq G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The full torsion hypothesis suffices at the endpoint p = 1 as well. -/
theorem torsion_stretched (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) (htor : ∀ x : G, IsOfFinOrder x) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ Stretched μ step (theta G) a c := by
  refine stretched (quantitative hp hne hg hw ?_) (theta_pos G)
  rcases hp.eq_or_lt with he|hlt
  · right
    intro hv
    have : Finite G := finite_of_virtually_cyclic_torsion htor
    have hpt : p ≠ ⊤ := by rintro rfl; simp at he
    have h1 : p = 1 :=
      (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
    have h := (hasLpClass_iff hp).mpr hne
    rw [h1] at h
    obtain ⟨_,_,_,_,_,hi,_⟩ := h.one_tails
    exact hi (Set.toFinite _)
  · exact .inl hlt

theorem beta_stretched [Group.FG G] (h : 0 < Burnside.betaOne G)
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ Stretched μ step 1 a c := by
  obtain ⟨hf,hi,len,B,hl,hs,hb,hr,_⟩ := exponential_of_trace h hg hw
  exact stretched ⟨hf,hi,len,B,hl,hs,hb,hr⟩ zero_lt_one

/-- The order remark in one statement. The same scale works in the
one-time estimate, for every coupling, and in every sufficiently large
word ball. The exponent is one in the nonamenable case and 1/3 otherwise. -/
theorem torsion_orders (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) (htor : ∀ x : G, IsOfFinOrder x) :
    ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, (μ.iid (Fin n)).pr (fun ω =>
        Short (exp (a * (n:ℝ)^(theta G))) (FC.proj G (endpt step n ω))) ≤
          C * exp (-(c * (n:ℝ)^(theta G)))) ∧
      (∀ (P : OuterMeasure T) (W : ℕ → T → G), Marginals μ step P W →
        ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, a * (n:ℝ)^(theta G) < log (orderOf (FC.proj G (W n x))) ∧
          log (orderOf (FC.proj G (W n x))) ≤ log (orderOf (W n x))) ∧
      (∀ᶠ n : ℕ in atTop, ∃ m M : ℕ,
        IsGreatest ((fun g => orderOf (FC.proj G g)) '' wordBall step n) m ∧
        IsGreatest (orderOf '' wordBall step n) M ∧
        a*(n:ℝ)^(theta G) < log m ∧ m ≤ M) := by
  obtain ⟨a,c,ha,hc,h⟩ := torsion_stretched hp hne hg hw htor
  obtain ⟨C,hC,hb⟩ := h.all_times (theta_pos G) hc
  exact ⟨a,c,C,ha,hc,hC,hb,fun _ _ => h.ae_log (theta_pos G) hc htor,
    h.maxima hc hg hw htor⟩

/-- Under positive first Betti number the lower bound is exponential,
allowing infinite-order witnesses. -/
theorem beta_witness [Group.FG G] (h : 0 < Burnside.betaOne G)
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ g ∈ wordBall step n,
      ¬Short (exp (a*n)) (FC.proj G g) ∧ ¬Short (exp (a*n)) g := by
  obtain ⟨a,c,ha,hc,hs⟩ := beta_stretched h hg hw
  exact ⟨a,ha,by simpa only [Real.rpow_one] using hs.witness hc hg hw⟩

theorem beta_maxima [Group.FG G] (h : 0 < Burnside.betaOne G)
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) (htor : ∀ x : G, IsOfFinOrder x) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ M : ℕ,
      IsGreatest (orderOf '' wordBall step n) M ∧ exp (a*n) < M := by
  obtain ⟨a,c,ha,hc,hs⟩ := beta_stretched h hg hw
  refine ⟨a,ha,?_⟩
  filter_upwards [hs.maxima hc hg hw htor] with n hn
  obtain ⟨m,M,_,hM,hl,hmm⟩ := hn
  rw [Real.rpow_one] at hl
  obtain ⟨g,_,he⟩ := hM.1
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (he ▸ (htor g).orderOf_pos)
  refine ⟨M,hM,(lt_log_iff_exp_lt hp).mp ?_⟩
  by_cases hm : m = 0
  · rw [hm,Nat.cast_zero,log_zero] at hl
    exact (hl.not_ge (by positivity)).elim
  exact hl.trans_le (log_le_log (by positivity) (Nat.cast_le.mpr hmm))

end GroupBetti.MW.Order

namespace GroupBetti.MW.Order
open Subgroup

/-- A finitely generated nilpotent torsion group is finite. Quotienting by
its centre reduces the class. The centre then has finite index and inherits
finite generation by Schreier, so the abelian structure theorem applies. -/
theorem finite_of_nilpotent_torsion {G : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] (htor : IsMulTorsion G) : Finite G := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun H _ _ => Group.FG H → IsMulTorsion H → Finite H) G ?_ ?_ inferInstance htor
  · intro H _ _ _ _
    infer_instance
  · intro H _ _ ih hfg h
    have hq : Finite (H ⧸ center H) := ih inferInstance (IsMulTorsion.of_surjective
      (f := QuotientGroup.mk' (center H)) QuotientGroup.mk_surjective h)
    have hi : (center H).FiniteIndex := finiteIndex_iff_finite_quotient.mpr hq
    let : CommGroup (center H) := { (inferInstance : Group (center H)) with
      mul_comm := fun x y => Subtype.ext ((mem_center_iff.mp y.property) x) }
    exact (finite_iff_finite_and_finiteIndex (center H)).mpr
      ⟨CommGroup.finite_of_fg_isMulTorsion _ (h.subgroup (center H)),hi⟩

theorem finite_of_virtually_nilpotent_torsion {G : Type*} [Group G] [Group.FG G]
    (hv : Group.IsVirtuallyNilpotent G) (htor : IsMulTorsion G) : Finite G := by
  obtain ⟨H,_,hi⟩ := hv
  exact (finite_iff_finite_and_finiteIndex H).mpr
    ⟨finite_of_nilpotent_torsion (htor.subgroup H),hi⟩

end GroupBetti.MW.Order
