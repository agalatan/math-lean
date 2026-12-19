-- group-betti/GroupBetti/RandomMoments.lean
import GroupBetti.RandomBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.PSeries

/-! # Almost sure freeness under arbitrary coupling across times
Only the one-time joint laws are prescribed. A single event of full measure
works for every complex group-ring element, without a separability argument.
-/
noncomputable section
namespace GroupBetti.MW
open Filter MeasureTheory Overlap Real
open scoped ENNReal Classical Topology

variable {G Ω Λ : Type*} [Group G] [Fintype Ω] [MeasurableSpace Λ]
  {P : Measure Λ} {μ : Law Ω} {step : Ω → G} {len : G → ℕ}
  {θ : ℝ} {B k : ℕ} {X : Λ → ℕ → Fin k → G}

/-- At each time the k endpoints have the joint independent walk law. -/
def Coupled (P : Measure Λ) (μ : Law Ω) (step : Ω → G)
    (X : Λ → ℕ → Fin k → G) : Prop :=
  ∀ (n : ℕ) (D : (Fin k → G) → Prop),
    P {x | D (X x n)} =
      ENNReal.ofReal (((μ.iid (Fin n)).iid (Fin k)).pr
        (fun ω => D (fun i => walk step (ω i) n)))

theorem Coupled.ae_eventually (hx : Coupled P μ step X)
    (D : ℕ → (Fin k → G) → Prop) {c : ℝ} (hc : 0 < c) (ht : 0 < θ)
    (hr : ∀ᶠ n in atTop, ((μ.iid (Fin n)).iid (Fin k)).pr
      (fun ω => ¬D n (fun i => walk step (ω i) n)) ≤ exp (-(c * (n:ℝ)^θ))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop, D n (X x n) := by
  let r (n : ℕ) := ((μ.iid (Fin n)).iid (Fin k)).pr
    (fun ω => ¬D n (fun i => walk step (ω i) n))
  have hpos (n : ℕ) : 0 ≤ r n := Law.nonneg _ _
  have hs : Summable r := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_nat_pow_inv.mpr (by decide : 1 < 2)) ?_
    filter_upwards [hr,absorb_stretched 2 zero_le_one ht hc,
      eventually_ge_atTop (1:ℕ)] with n h hn hn1
    have hnp : (0:ℝ) < n := Nat.cast_pos.mpr hn1
    rw [norm_of_nonneg (hpos n)]
    apply le_trans h
    rw [one_mul,zero_mul,neg_zero,exp_zero] at hn
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2)
      (exp_pos _).le).trans hn
  let S (n : ℕ) := {x | ¬D n (X x n)}
  have hS (n : ℕ) : P (S n) = ENNReal.ofReal (r n) := hx n (fun Y => ¬D n Y)
  have he : (∑' i, P (S i)) ≠ ⊤ := by
    simp only [hS, ← ENNReal.ofReal_tsum_of_nonneg hpos hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem he] with x hx'
  exact hx'.mono (fun n hn => not_not.mp hn)


/-- Almost sure simultaneous avoidance on balls of radius proportional to n^θ.
The same event controls the entire k-tuple and all mixed equations. -/
theorem ae_balls (h : PolynomialRisk μ step len θ) (ht : 0 < θ)
    (hB : 1 ≤ B) (hb : Balls len B) (hl : Length len)
    (hs : ∀ i, len (step i) ≤ 1) (hx : Coupled P μ step X) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      Avoid (X ω n) {g | len g ≤ ⌊a * (n:ℝ)^θ⌋₊} ⌊a * (n:ℝ)^θ⌋₊ ∧
        ∀ i, len (X ω n i) ≤ n := by
  obtain ⟨C,R,d,hC,hR,hr⟩ := h
  obtain ⟨a,ha,c,hc,h⟩ := scale_stretched d hC.le hR
    (show (1:ℝ) ≤ B by exact_mod_cast hB) ht
  let T (n : ℕ) := ⌊a * (n:ℝ)^θ⌋₊
  let D (n : ℕ) (Y : Fin k → G) :=
    Avoid Y {g | len g ≤ T n} (T n) ∧ ∀ i, len (Y i) ≤ n
  refine ⟨a,ha,hx.ae_eventually D hc ht ?_⟩
  have t : Tendsto (fun n : ℕ => (n:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr,h,t.eventually (eventually_ge_atTop ((k:ℝ)/a))] with n hn h' hk
  have hk' : (k:ℝ) ≤ a * (n:ℝ)^θ := by
    rw [mul_comm]; exact (div_le_iff₀ ha).mp hk
  have ht' : (T n:ℝ) ≤ a * (n:ℝ)^θ := Nat.floor_le (by positivity)
  have he : a * (n:ℝ)^θ ≤ exp (a * (n:ℝ)^θ) := by
    linarith [add_one_le_exp (a * (n:ℝ)^θ)]
  obtain ⟨A,hA,hA'⟩ := hb (T n)
  refine le_trans ?_ ((hn k (T n) (T n) A (fun x hx' => (hA x).mp hx')).trans
    (h' _ _ _ _ (hk'.trans he) (ht'.trans he) (by exact_mod_cast hA') ht'))
  apply Law.mono
  intro ω hω hgood
  apply hω
  exact ⟨hgood.mono (fun x hx' => (hA x).mpr hx') le_rfl,
    fun i => Marking.walk_length hl hs (ω i) n⟩


/-- Eventual avoidance gives eventual exact trace on every element
of the free product. -/
theorem ae_separates (h : PolynomialRisk μ step len θ) (ht : 0 < θ)
    (hB : 1 ≤ B) (hb : Balls len B) (hl : Length len)
    (hs : ∀ i, len (step i) ≤ 1) (hx : Coupled P μ step X) :
    ∀ᵐ ω ∂P, Mixed.Separates (X ω) := by
  obtain ⟨a,ha,hgood⟩ := ae_balls h ht hB hb hl hs hx
  filter_upwards [hgood] with ω hω
  intro u hu
  obtain ⟨m,hm⟩ := Mixed.exists_cost len u
  obtain ⟨A,_,_,hA,havoid⟩ := hm.dictionary hl.one hl.mul hu
  have t : Tendsto (fun n : ℕ => (n:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  filter_upwards [hω,t.eventually (eventually_ge_atTop ((m:ℝ)/a))] with n hn hmn
  have hle : m ≤ ⌊a * (n:ℝ)^θ⌋₊ := by
    apply Nat.le_floor
    rw [mul_comm]; exact (div_le_iff₀ ha).mp hmn
  exact havoid _ (hn.1.mono (fun g hg => (hA g hg).trans hle) hle)


/-- Almost surely all group-ring moments agree eventually with the canonical
free product trace. The cutoff may depend on the polynomial and moment. -/
theorem ae_moments (h : PolynomialRisk μ step len θ) (ht : 0 < θ)
    (hB : 1 ≤ B) (hb : Balls len B) (hl : Length len)
    (hs : ∀ i, len (step i) ≤ 1) (hx : Coupled P μ step X) :
    ∀ᵐ ω ∂P, ∀ (A : MonoidAlgebra ℂ (Mixed.FP G (Fin k))) (j : ℕ),
      ∀ᶠ n in atTop, ((Mixed.push ℂ (X ω n) A)^j).coeff 1 = (A^j).coeff 1 := by
  filter_upwards [ae_separates h ht hB hb hl hs hx] with ω hω
  exact hω.moments

end GroupBetti.MW
