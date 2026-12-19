-- group-betti/GroupBetti/Inclusion.lean
import GroupBetti.Persistence
import Mathlib.LinearAlgebra.Pi

/-! # The inclusion on reduced cohomology, with the original representatives -/
noncomputable section
namespace GroupBetti.MW
open HeatTransfer
open scoped ENNReal Classical
variable {G : Type*} [Group G] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private theorem le_exponent (hp : 1 ≤ p.toReal) (hq : p.toReal < q.toReal) : p ≤ q :=
  (ENNReal.toReal_le_toReal (ENNReal.toReal_pos_iff.mp (zero_lt_one.trans_le hp)).2.ne
    (ENNReal.toReal_pos_iff.mp (zero_lt_one.trans (hp.trans_lt hq))).2.ne).mp hq.le

omit [Group G] [Fact (1 ≤ q)] in
private theorem inclusion_bound (hp : 1 ≤ p.toReal) (hq : p.toReal < q.toReal)
    (v : Seq G p) :
    ‖(⟨v,(lp.memℓp v).of_exponent_ge (le_exponent hp hq)⟩ : Seq G q)‖ ≤ ‖v‖ := by
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := hp0.trans hq
  have hpow (x : ℝ) (hx : 0 ≤ x) :
      x ^ q.toReal = x ^ p.toReal * x ^ (q.toReal - p.toReal) :=
    Real.rpow_of_add_eq hx hq0.ne' (by ring)
  apply lp.norm_le_of_forall_sum_le hq0 (norm_nonneg _)
  intro A
  change (∑ x ∈ A, ‖v x‖ ^ q.toReal) ≤ ‖v‖ ^ q.toReal
  rw [hpow _ (norm_nonneg v)]
  have hs : (∑ x ∈ A, ‖v x‖ ^ p.toReal) ≤ ‖v‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hp0 v]
    exact ((lp.memℓp v).summable hp0).sum_le_tsum A (fun x _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ ‖v‖ ^ (q.toReal - p.toReal)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [hpow _ (norm_nonneg (v x))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
    (lp.norm_apply_le_norm (ENNReal.toReal_pos_iff.mp hp0).1.ne' v x)
    (sub_nonneg.mpr hq.le)) (by positivity)

/-- Restrict Mathlib's coordinate inclusion to the cocycle submodules. -/
def includeCocycle (G : Type*) [Group G] (hp : 1 ≤ p.toReal) (hq : p.toReal < q.toReal) :
    lpCocycles G p →ₗ[ℝ] lpCocycles G q :=
  ((lp.linearMapOfLE ℝ (fun _ : G => ℝ) (le_exponent hp hq)).compLeft G).restrict
    (p := lpCocycles G p) (q := lpCocycles G q) (by
      intro c hc
      apply (mem_lpCocycles _).mpr
      exact (mem_lpCocycles c).mp hc)

private theorem include_zero (hp : 1 ≤ p.toReal) (hq : p.toReal < q.toReal)
    (c : lpCocycles G p) (h : (Submodule.Quotient.mk c : ReducedLp G p) = 0) :
    (Submodule.Quotient.mk (includeCocycle G hp hq c) : ReducedLp G q) = 0 := by
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := hp0.trans hq
  apply (lp_class_zero_iff hq0 _).mpr
  intro S ε hε
  obtain ⟨v,hv,hv'⟩ := (lp_class_zero_iff hp0 _).mp h S ε hε
  refine ⟨v,hv.of_exponent_ge (le_exponent hp hq),fun g hg => ?_⟩
  let z : Seq G p := c.val g - (lpCoboundary G p ⟨v,hv⟩).val g
  have he : ‖z‖ < ε := by
    apply (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp0).mp
    rw [lp.norm_rpow_eq_tsum hp0]
    exact hv' g hg
  have ht := Real.rpow_lt_rpow (norm_nonneg _) ((inclusion_bound hp hq z).trans_lt he) hq0
  rw [lp.norm_rpow_eq_tsum hq0] at ht
  exact ht

/-- The natural linear map from the quotient by the closed coboundaries. -/
def includeReduced (G : Type*) [Group G] (hp : 1 ≤ p.toReal) (hq : p.toReal < q.toReal) :
    ReducedLp G p →ₗ[ℝ] ReducedLp G q :=
  Submodule.mapQ _ _ (includeCocycle G hp hq) (by
    intro c hc
    change includeCocycle G hp hq c ∈ (LinearMap.range (lpCoboundary G q)).topologicalClosure
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (include_zero hp hq c ((Submodule.Quotient.mk_eq_zero _).mpr hc)))

theorem includeReduced_mk (hp : 1 ≤ p.toReal) (hq : p.toReal < q.toReal)
    (c : lpCocycles G p) :
    includeReduced G hp hq (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (includeCocycle G hp hq c) := rfl

/-- The same finite expansion witness works for every pair of exponents. -/
theorem includeReduced_injective [DecidableEq G] (hp : 1 ≤ p.toReal)
    (hq : p.toReal < q.toReal) (he : Nonamenable G) :
    Function.Injective (includeReduced G hp hq) := by
  obtain ⟨_,hs⟩ := he
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [includeReduced_mk,lp_class_zero_iff ((zero_lt_one.trans_le hp).trans hq)] at hz
  exact (lp_class_zero_iff (zero_lt_one.trans_le hp) _).mpr
    (lp_trivial_of_larger hp hq hs (fun g => (c.val g).property) hz)

theorem includeReduced_injective_le_two (hp : 1 ≤ p.toReal) (h2 : p.toReal ≤ 2)
    (hq : p.toReal < q.toReal) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    Function.Injective (includeReduced G hp hq) := by
  rcases subsingleton_or_nontrivial (ReducedLp G p) with h | h
  · exact fun _ _ _ => h.elim _ _
  exact includeReduced_injective hp hq (expansion_le_two hp h2 h hn)

end GroupBetti.MW
