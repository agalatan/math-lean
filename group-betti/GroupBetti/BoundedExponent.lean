-- group-betti/GroupBetti/BoundedExponent.lean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.IsLUB

/-! # First cohomology of groups of bounded exponent
Regular and mixing coefficients, including the free Burnside quotient.
-/
noncomputable section

/-! ## BurnsideCocycles/Base.lean -/
section
namespace Burnside
open Filter
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Rep (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  G →* (E ≃ₗᵢ[ℝ] E)
def Cocycle (π : Rep G E) (b : G → E) : Prop :=
  ∀ g h : G, b (g * h) = b g + π g (b h)
def Mixing (π : Rep G E) : Prop :=
  ∀ v w : E, Tendsto (fun g : G => ⟪π g v, w⟫) cofinite (nhds 0)
def Proper (b : G → E) : Prop :=
  ∀ C : ℝ, {g : G | ‖b g‖ ≤ C}.Finite
def IsInner (π : Rep G E) (b : G → E) : Prop :=
  ∃ v : E, ∀ g : G, b g = v - π g v
end Burnside
end

/-! ## BurnsideCocycles/Reduced.lean -/
section
/-!
The reduced cohomology criterion for a symmetric finite generating set.
We construct a harmonic representative for each class by Hilbert projection.
Only the values on the generators are projected. The limits on all other
elements follow from the cocycle equations.
-/


namespace Burnside
open Filter
open scoped RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E} {S : Finset G}

/-- A cocycle is almost inner when it can be approximated uniformly on each
finite set by a coboundary. -/
def AlmostInner (π : Rep G E) (b : G → E) : Prop :=
  ∀ K : Finset G, ∀ ε : ℝ, 0 < ε → ∃ v : E, ∀ g ∈ K, ‖b g - (v - π g v)‖ < ε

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
end Burnside
end

/-! ## BurnsideCocycles/Cohomology.lean -/
section
/-! The quotient in the topology of pointwise norm convergence. -/

namespace Burnside
open Filter Topology
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear space of crossed homomorphisms, with the subspace topology from E^G. -/
def cocycles (π : Rep G E) : Submodule ℝ (G → E) where
  carrier := {b | Cocycle π b}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro b c (hb : Cocycle π b) (hc : Cocycle π c) g h
    simp only [Pi.add_apply, hb g h, hc g h, map_add]
    abel
  smul_mem' := by
    intro r b (hb : Cocycle π b) g h
    simp only [Pi.smul_apply, hb g h, smul_add, map_smul]

/-- The linear coboundary map with the fixed-point sign convention. -/
def coboundary (π : Rep G E) : E →ₗ[ℝ] cocycles π where
  toFun v := ⟨fun g => v - π g v, by
    intro g h
    dsimp only
    rw [map_mul, map_sub]
    change v - π g (π h v) = _
    abel⟩
  map_add' v w := by
    apply Subtype.ext
    funext g
    change v + w - π g (v + w) = (v - π g v) + (w - π g w)
    rw [map_add]
    abel
  map_smul' r v := by
    apply Subtype.ext
    funext g
    change r • v - π g (r • v) = r • (v - π g v)
    rw [map_smul, smul_sub]

abbrev ReducedH1 (π : Rep G E) :=
  (cocycles π) ⧸ (LinearMap.range (coboundary π)).topologicalClosure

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

end Burnside
end

/-! ## BurnsideCocycles/Cyclic.lean -/
section
namespace Burnside
open Finset
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

theorem rep_mul (π : Rep G E) (g h : G) (v : E) :
    π (g*h) v = π g (π h v) := by
  rw [map_mul]
  rfl

theorem cocycle_one (hb : Cocycle π b) : b 1 = 0 := by
  simpa using hb 1 1

theorem cocycle_pow_sum (hb : Cocycle π b) (g : G) (n : ℕ) :
    b (g^n) = ∑ i ∈ range n, π (g^i) (b g) := by
  induction n with
  | zero => simp [cocycle_one hb]
  | succ n ih => rw [pow_succ, hb, ih, sum_range_succ]

theorem cyclic_sum (hb : Cocycle π b) {g : G} {m : ℕ} (hm : g ^ m = 1) :
    (∑ i ∈ range m, π (g^i) (b g)) = 0 := by
  rw [← cocycle_pow_sum hb, hm, cocycle_one hb]

/-- Rotate the second part of the sum by one index. -/
theorem split_sum (hb : Cocycle π b) (u v : G) {m : ℕ} (hm : (u*v⁻¹)^m = 1) :
    (∑ i ∈ range m, π ((u*v⁻¹)^i) (b u - b v)) = 0 := by
  let g := u*v⁻¹
  have huv : b u = b g + π g (b v) := by
    rw [← hb, show g*v=u by simp [g]]
  have aux (n : ℕ) :
      (∑ i ∈ range n, π (g^i) (b u - b v)) = b (g^n) + π (g^n) (b v) - b v := by
    induction n with
    | zero => simp [cocycle_one hb]
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, hb, rep_mul, huv, map_sub, map_add]
      abel
  change (∑ i ∈ range m, π (g^i) (b u - b v)) = 0
  change g^m = 1 at hm
  rw [aux, hm, cocycle_one hb]
  simp
end Burnside
end

/-! ## BurnsideCocycles/Rectangle.lean -/
section
/-! Conditional averaging of a cyclic identity, with variable period. -/

namespace Burnside
open Finset Filter
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E} {A : Finset G} {p : G → ℝ}

def mask (π : Rep G E) (ξ : E) (r : G → ℕ) (i : ℕ) (w : G) : E :=
  if i < r w then π ((w ^ i)⁻¹) ξ else 0

lemma mask_sum (ξ : E) (r : G → ℕ) (w : G) (v : E) {m : ℕ} (hm : r w ≤ m)
    (hid : ∑ i ∈ range (r w), π (w^i) v = 0) :
    ∑ i ∈ range m, ⟪v, mask π ξ r i w⟫ = 0 := by
  rw [← sum_subset (range_mono hm) (by
    intro i _ hi
    simp [mask, show ¬i < r w by simpa using hi])]
  have hh : ⟪∑ i ∈ range (r w), π (w^i) v, ξ⟫ = 0 := by rw [hid, inner_zero_left]
  rw [sum_inner] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro i hi
  rw [mask, ite_eq_left (mem_range.mp hi), ← (π (w^i)).inner_map_map v, ← rep_mul, mul_inv_cancel]
  simp

omit [Group G] in
private lemma avg_bound (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (f : G → E) (z : G → G → E) {B D : ℝ}
    (hf : ∀ u ∈ A, ‖f u‖ ≤ B) (_hD : 0 ≤ D)
    (hz : ∀ u ∈ A, ‖∑ v ∈ A, p v • z u v‖ ≤ D) :
    |∑ u ∈ A, ∑ v ∈ A, p u * p v * ⟪f u, z u v⟫| ≤ B * D := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ A, p u * (B * D) := by
      refine sum_le_sum fun u hu => ?_
      simp_rw [mul_assoc, ← mul_sum, ← real_inner_smul_right, ← inner_sum]
      rw [abs_mul, abs_of_nonneg (hp u hu)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hf u hu) (hz u hu) (norm_nonneg _) ((norm_nonneg _).trans (hf u hu)))) (hp u hu)
    _ = _ := by rw [← sum_mul, ht, one_mul]

def term (A : Finset G) (p : G → ℝ) (b : G → E) (a : G) (z : G → G → E) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ A, p u * p v * ⟪b (a*u) - b v, z u v⟫

lemma term_bound (hb : Cocycle π b) (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) (a : G) (z : G → G → E) {L D : ℝ}
    (hL : ∀ u ∈ A, ‖b u‖ ≤ L) (hD : 0 ≤ D)
    (hrow : ∀ u ∈ A, ‖∑ v ∈ A, p v • z u v‖ ≤ D)
    (hcol : ∀ v ∈ A, ‖∑ u ∈ A, p u • z u v‖ ≤ D) :
    |term A p b a z| ≤ (‖b a‖ + 2 * L) * D := by
  have up : ∀ u ∈ A, ‖b (a*u)‖ ≤ ‖b a‖ + L := by
    intro u hu
    rw [hb]
    apply (norm_add_le _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact add_le_add le_rfl (hL u hu)
  have col := avg_bound hp ht b (fun v u => z u v) hL hD hcol
  rw [sum_comm] at col
  conv at col =>
    lhs; arg 1; arg 2; ext u; arg 2; ext v; lhs; rw [mul_comm]
  unfold term
  simp only [inner_sub_left, mul_sub, sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add (avg_bound hp ht _ _ up hD hrow) col).trans ?_)
  exact le_of_eq (by ring)

lemma term_const (hb : Cocycle π b) (ht : ∑ g ∈ A, p g = 1)
    (hz : ∑ g ∈ A, p g • b g = 0) (a : G) (ξ : E) :
    term A p b a (fun _ _ => ξ) = ⟪b a, ξ⟫ := by
  have hb' : (∑ u ∈ A, p u • b (a*u)) = b a := by
    simp_rw [hb a, smul_add, sum_add_distrib, ← sum_smul, ht, one_smul,
      ← map_smul, ← map_sum, hz, map_zero, add_zero]
  have hv : (∑ u ∈ A, p u * ⟪b u, ξ⟫) = 0 := by
    rw [show (∑ u ∈ A, p u * ⟪b u, ξ⟫) = ⟪∑ u ∈ A, p u • b u, ξ⟫ by
      simp only [sum_inner, real_inner_smul_left], hz, inner_zero_left]
  unfold term
  simp_rw [inner_sub_left, mul_assoc, mul_sub, sum_sub_distrib,
    ← mul_sum, ← sum_mul, hv, ht, one_mul]
  simp only [sub_zero, ← real_inner_smul_left, ← sum_inner, hb']

/-- Each marginal can be averaged against the independent variable. -/
theorem rectangle_bound (hb : Cocycle π b) (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) (hz : ∑ g ∈ A, p g • b g = 0)
    (a : G) (ξ : E) {L D : ℝ} (hL : ∀ u ∈ A, ‖b u‖ ≤ L)
    (hL0 : 0 ≤ L) (hD : 0 ≤ D) {m : ℕ} (hm : 0 < m)
    (r : G → ℕ) (hr : ∀ w, 0 < r w) (hle : ∀ w, r w ≤ m)
    (hid : ∀ x y, ∑ i ∈ range (r (x*y⁻¹)), π ((x*y⁻¹)^i) (b x - b y) = 0)
    (hrow : ∀ i, 0 < i → i < m → ∀ u ∈ A,
      ‖∑ v ∈ A, p v • mask π ξ r i (a*u*v⁻¹)‖ ≤ D)
    (hcol : ∀ i, 0 < i → i < m → ∀ v ∈ A,
      ‖∑ u ∈ A, p u • mask π ξ r i (a*u*v⁻¹)‖ ≤ D) :
    |⟪b a, ξ⟫| ≤ (m : ℝ) * ((‖b a‖ + 2 * L) * D) := by
  let z := fun i u v => mask π ξ r i (a*u*v⁻¹)
  let T := fun i => term A p b a (z i)
  have he : T 0 = ⟪b a, ξ⟫ := by
    have eq : z 0 = fun _ _ => ξ := by funext u v; simp [z, mask, hr]; rfl
    exact (congrArg (term A p b a) eq).trans (term_const hb ht hz a ξ)
  have hs : ∑ i ∈ range m, T i = 0 := by
    unfold T term
    rw [sum_comm]
    apply sum_eq_zero
    intro u _
    rw [sum_comm]
    apply sum_eq_zero
    intro v _
    rw [← mul_sum, mask_sum ξ r _ _ (hle _) (hid (a*u) v), mul_zero]
  have h0 := sum_erase_add (range m) T (mem_range.mpr hm)
  rw [hs, he] at h0
  rw [← neg_eq_of_add_eq_zero_right h0, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ (range m).erase 0, (‖b a‖ + 2 * L) * D := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      have hpos := Nat.pos_of_ne_zero hne
      exact term_bound hb hp ht a (z i) hL hD (hrow i hpos (mem_range.mp hi'))
        (hcol i hpos (mem_range.mp hi'))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card (erase_subset 0 (range m))).trans_eq (card_range m)

theorem squeeze_geometric {x B L C t : ℝ} (m : ℕ)
    (ht : 0 ≤ t) (ht' : t < 1)
    (h : ∀ n : ℕ, |x| ≤ (m : ℝ) * ((B + 2 * ((n:ℝ) * L)) * (C * t^n))) :
    x = 0 := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one ht ht'
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 1 ht ht'
  have lim : Tendsto (fun n : ℕ => (m:ℝ) * ((B + 2 * ((n:ℝ) * L)) * (C * t^n)))
      atTop (nhds 0) := by
    have q := (h1.const_mul ((m:ℝ)*B*C)).add (h2.const_mul ((m:ℝ)*2*L*C))
    simp only [pow_one, mul_zero, add_zero] at q
    exact q.congr' (Eventually.of_forall (fun n => by ring))
  exact abs_nonpos_iff.mp (ge_of_tendsto lim (Eventually.of_forall h))
end Burnside
end

/-! ## BurnsideCocycles/Regular.lean -/
section
/-!
The left regular representation, allowing arbitrary multiplicity.
The action is on a concrete space of square-summable functions, even for
uncountable groups. Coefficients vanish at infinity by truncation.
-/


namespace Burnside
open Filter
open scoped ENNReal lp RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem posTwo : 0 < (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat]
  positivity

private def shift (g : G) (v : ℓ²(G, E)) : ℓ²(G, E) :=
  ⟨fun i => v (g⁻¹ * i), by
    refine (memℓp_gen_iff posTwo).mpr ?_
    exact ((Equiv.mulLeft g⁻¹).summable_iff).mpr ((lp.memℓp v).summable posTwo)⟩

omit [InnerProductSpace ℝ E] in
private theorem shift_apply (g : G) (v : ℓ²(G,E)) (i : G) :
    shift g v i = v (g⁻¹ * i) := rfl

private def shiftIso (g : G) : ℓ²(G,E) ≃ₗᵢ[ℝ] ℓ²(G,E) where
  toFun := shift g
  invFun := shift g⁻¹
  left_inv v := by
    apply lp.ext
    funext i
    simp [shift_apply]
  right_inv v := by
    apply lp.ext
    funext i
    simp [shift_apply]
  map_add' v w := by
    apply lp.ext
    funext i
    rfl
  map_smul' c v := by
    apply lp.ext
    funext i
    rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow posTwo, lp.norm_eq_tsum_rpow posTwo v]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal)

/-- Left translation, with values in any real inner product space. -/
def leftRegular (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Rep G ℓ²(G,E) where
  toFun := shiftIso
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext i
    change shift (1 : G) v i = v i
    simp [shift_apply]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext i
    change shift (g*h) v i = shift g (shift h v) i
    simp [shift_apply, mul_assoc]

@[simp] theorem leftRegular_apply (g : G) (v : ℓ²(G,E)) (i : G) :
    leftRegular G E g v i = v (g⁻¹ * i) := rfl

omit [Group G] [InnerProductSpace ℝ E] in
private theorem entries_zero (v : ℓ²(G,E)) : Tendsto (fun i => v i) cofinite (𝓝 0) := by
  classical
  have ht := (lp.hasSum_single ENNReal.ofNat_ne_top v).summable.tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  simpa only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using ht

private theorem trunc_zero (v w : ℓ²(G,E)) (s : Finset G) [DecidableEq G] :
    Tendsto (fun g : G => ⟪leftRegular G E g v, ∑ i ∈ s, lp.single 2 i (w i)⟫)
      cofinite (𝓝 0) := by
  simp_rw [inner_sum, lp.inner_single_right, leftRegular_apply]
  have hi (i : G) : Tendsto (fun g : G => ⟪v (g⁻¹ * i), w i⟫) cofinite (𝓝 0) := by
    have hinj : Function.Injective (fun g : G => g⁻¹ * i) := by
      intro g h he
      exact inv_injective (mul_right_cancel he)
    have h := (entries_zero v).comp hinj.tendsto_cofinite
    simpa only [Function.comp_def, inner_zero_left] using
      h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := w i))
  simpa using tendsto_finsetSum (a := fun _ => (0 : ℝ)) s (fun i _ => hi i)

/-- All coefficients of the regular representation vanish at infinity. -/
theorem leftRegular_mixing (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Mixing (leftRegular G E) := by
  classical
  intro v w
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hh := half_pos hε
  have hlim := lp.hasSum_single ENNReal.ofNat_ne_top w
  have hs : Tendsto (fun s : Finset G => ‖v‖ * ‖w - ∑ i ∈ s, lp.single 2 i (w i)‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := w)).sub hlim).norm.const_mul ‖v‖
  obtain ⟨s, hs⟩ := (hs.eventually (gt_mem_nhds hh)).exists
  filter_upwards [Metric.tendsto_nhds.mp (trunc_zero v w s) _ hh] with g hg
  rw [dist_zero_right] at hg ⊢
  let z : ℓ²(G,E) := ∑ i ∈ s, lp.single 2 i (w i)
  have he : ‖⟪leftRegular G E g v, w-z⟫‖ < ε / 2 :=
    lt_of_le_of_lt (norm_inner_le_norm _ _) (by rwa [LinearIsometryEquiv.norm_map])
  rw [inner_sub_right] at he
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ _) ((add_lt_add he hg).trans_eq (add_halves ε))

/-- The real left regular representation. -/
abbrev regular (G : Type*) [Group G] : Rep G ℓ²(G,ℝ) := leftRegular G ℝ

theorem regular_apply (g : G) (v : ℓ²(G,ℝ)) (i : G) :
    regular G g v i = v (g⁻¹ * i) := rfl

theorem regular_mixing (G : Type*) [Group G] : Mixing (regular G) :=
  leftRegular_mixing G ℝ
end Burnside
end

/-! ## BurnsideCocycles/Atom.lean -/
section
/-! # A norm estimate from the largest mass of a fiber -/

namespace Burnside
open scoped ENNReal lp RealInnerProductSpace
variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma shift_single (g x : G) (v : E) :
    leftRegular G E g (lp.single 2 x v) = lp.single 2 (g * x) v := by
  apply lp.ext
  funext i
  rw [leftRegular_apply]
  by_cases hi : i = g * x
  · rw [hi, inv_mul_cancel_left, lp.single_apply_self, lp.single_apply_self]
  · have hn : g⁻¹ * i ≠ x := fun t => hi (inv_mul_eq_iff_eq_mul.mp t)
    rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hi]

/-- A subprobability average of translates of a point mass has norm controlled
by the square root of the largest fiber mass. -/
theorem atom_bound {A : Finset G} {p : G → ℝ} (f : G → G) (D : G → Prop) [DecidablePred D]
    {R : ℝ} (hR : 0 ≤ R) (hp : ∀ u ∈ A, 0 ≤ p u) (hm : ∑ u ∈ A, p u = 1)
    (hf : ∀ t, (∑ u ∈ A, if D u ∧ f u = t then p u else 0) ≤ R ^ 2)
    (x : G) (v : E) :
    ‖∑ u ∈ A, p u • (if D u then leftRegular G E (f u) (lp.single 2 x v) else 0)‖ ≤ R * ‖v‖ := by
  let w := fun u => if D u then leftRegular G E (f u) (lp.single 2 x v) else 0
  let y := ∑ u ∈ A, p u • w u
  have hat (t : G) : ⟪y, lp.single 2 (t * x) v⟫ ≤ R ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ = (∑ u ∈ A, if D u ∧ f u = t then p u else 0) * ‖v‖ ^ 2 := by
        unfold y
        rw [sum_inner, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        rw [real_inner_smul_left]
        by_cases hd : D u
        · simp only [w, hd, ite_true, shift_single, lp.inner_single_right, true_and]
          by_cases h : f u = t
          · rw [h, lp.single_apply_self, real_inner_self_eq_norm_sq, ite_eq_left rfl]
          · have hn : t * x ≠ f u * x := fun h' => h (mul_right_cancel h'.symm)
            rw [lp.single_apply_ne _ _ _ hn, inner_zero_left, ite_eq_right h, mul_zero, zero_mul]
        · simp [w, hd]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf t) (sq_nonneg _)
  have hy (u : G) : ⟪y, w u⟫ ≤ R ^ 2 * ‖v‖ ^ 2 := by
    unfold w
    split
    · rw [shift_single]
      exact hat (f u)
    · rw [inner_zero_right]
      positivity
  change ‖y‖ ≤ R * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ u ∈ A, p u * ⟪y, w u⟫ := by
      conv_lhs => rhs; unfold y
      simp only [inner_sum, real_inner_smul_right]
    _ ≤ ∑ u ∈ A, p u * (R ^ 2 * ‖v‖ ^ 2) :=
      Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hy u) (hp u hu)
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

end Burnside
end

/-! ## BurnsideCocycles/Moment.lean -/
section
namespace Burnside
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A test coefficient may have its own exponent of summability. -/
def FiniteMoment (π : Rep G E) (ξ : E) : Prop :=
  ∃ q : ℕ, Summable (fun g : G => |⟪π g ξ, ξ⟫| ^ (q + 1))

end Burnside
end

/-! ## BurnsideCocycles/Delta.lean -/
section
/-! # Point masses separate vectors in a multiple of the regular representation. -/

namespace Burnside
open scoped ENNReal lp RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every diagonal coefficient associated with a point mass is supported at one. -/
theorem delta_coefficient [DecidableEq G] (i : G) (v : E) {g : G} (hg : g ≠ 1) :
    ⟪leftRegular G E g (lp.single 2 i v), lp.single 2 i v⟫ = 0 := by
  have hn : g⁻¹ * i ≠ i := fun hi =>
    hg (inv_eq_one.mp (mul_right_cancel (hi.trans (one_mul i).symm)))
  rw [lp.inner_single_right, leftRegular_apply, lp.single_apply_ne _ _ _ hn, inner_zero_left]

theorem delta_summable [DecidableEq G] (i : G) (v : E) :
    Summable (fun g : G => |⟪leftRegular G E g (lp.single 2 i v), lp.single 2 i v⟫|) := by
  apply summable_of_ne_finset_zero (s := {1})
  intro g hg
  rw [delta_coefficient i v (by simpa using hg), abs_zero]

omit [Group G] in
/-- A vector orthogonal to all point masses must vanish. -/
theorem delta_separates [DecidableEq G] {w : ℓ²(G,E)}
    (hw : ∀ (i : G) (v : E), ⟪w, lp.single 2 i v⟫ = 0) : w = 0 := by
  apply lp.ext
  funext i
  have he := hw i (w i)
  rw [lp.inner_single_right, inner_self_eq_zero] at he
  exact he

/-- Finite-moment tests suffice in every multiplicity of the regular representation. -/
theorem regular_total (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ w : ℓ²(G,E), (∀ ξ, FiniteMoment (leftRegular G E) ξ → ⟪w, ξ⟫ = 0) → w = 0 := by
  classical
  intro w hw
  refine delta_separates fun i v => hw (lp.single 2 i v) ⟨0, ?_⟩
  simpa using delta_summable i v

end Burnside
end

/-! ## BurnsideCocycles/PowerAtom.lean -/
section
/-! # Transfer of conjugation atom bounds to translated powers -/

namespace Burnside

variable {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) (p : G → ℝ) (hp : ∀ g ∈ A, 0 ≤ p g)
    {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ h : G, (Set.range (fun z : G => z*h*z⁻¹)).Infinite →
      ∀ t : G, (∑ u ∈ A, if u*h*u⁻¹ = t then p u else 0) ≤ R)

include hp hR hd

/-- On each nonempty fiber of f, commutation places u in a single fiber of
the conjugation action on an infinite conjugacy class. -/
theorem atom_of_commute (a c : G) (f : G → G) (D : G → Prop) [DecidablePred D]
    (hcomm : ∀ u, D u → Commute (a*u*c) (f u)⁻¹)
    (hinf : ∀ u, D u → (Set.range (fun z : G => z*(f u)⁻¹*z⁻¹)).Infinite) :
    ∀ t : G, (∑ u ∈ A, if D u ∧ f u = t then p u else 0) ≤ R := by
  intro t
  by_cases ht : ∃ v, D v ∧ f v = t
  · obtain ⟨v, hv, rfl⟩ := ht
    let m := (f v)⁻¹
    have hc : (Set.range (fun z : G => z*(c*m*c⁻¹)*z⁻¹)).Infinite := by
      apply (hinf v hv).mono
      rintro _ ⟨z, rfl⟩
      exact ⟨z*c⁻¹, by dsimp [m]; group⟩
    refine le_trans ?_ (hd _ hc (a⁻¹*m*a))
    apply Finset.sum_le_sum
    intro u hu
    split
    · next h =>
      have hmu : a*u*c*m = m*(a*u*c) := by
        simpa only [m, h.2] using (hcomm u h.1).eq
      have he : u*(c*m*c⁻¹)*u⁻¹ = a⁻¹*m*a := by
        calc
          _ = a⁻¹*(a*u*c*m)*c⁻¹*u⁻¹ := by group
          _ = _ := by rw [hmu]; group
      rw [ite_eq_left he]
    · split
      · exact hp u hu
      · exact le_rfl
  · have hn (u : G) : ¬ (D u ∧ f u = t) := fun h => ht ⟨u,h⟩
    simpa only [ite_eq_right (hn _), Finset.sum_const_zero] using hR

/-- A power map need not be injective. The whole admissible fiber still
has small mass if the common power has infinite conjugacy class. -/
theorem power_atom (a c : G) (i : ℕ) (D : G → Prop) [DecidablePred D]
    (hinf : ∀ u, D u → (Set.range (fun z : G => z*(a*u*c)^i*z⁻¹)).Infinite) :
    ∀ t : G, (∑ u ∈ A, if D u ∧ ((a*u*c)^i)⁻¹ = t then p u else 0) ≤ R := by
  apply atom_of_commute A p hp hR hd a c (fun u => ((a*u*c)^i)⁻¹) D
  · intro u _
    rw [inv_inv]
    exact (Commute.refl _).pow_right i
  · simpa only [inv_inv] using hinf

/-- The same estimate when the random input appears inverted. -/
theorem power_atom_inv (a c : G) (i : ℕ) (D : G → Prop) [DecidablePred D]
    (hinf : ∀ u, D u → (Set.range (fun z : G => z*(a*u⁻¹*c)^i*z⁻¹)).Infinite) :
    ∀ t : G, (∑ u ∈ A, if D u ∧ ((a*u⁻¹*c)^i)⁻¹ = t then p u else 0) ≤ R := by
  apply atom_of_commute A p hp hR hd c⁻¹ a⁻¹ (fun u => ((a*u⁻¹*c)^i)⁻¹) D
  · intro u _
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using
      ((Commute.refl (a*u⁻¹*c)).pow_right i).inv_left
  · simpa only [inv_inv] using hinf

end Burnside
end

/-! ## BurnsideCocycles/FC.lean -/
section
/-!
Harmonic cocycles on finite conjugacy classes. The sum of the increments on
a finite conjugacy class gives a canonical vector. The coboundary of this
vector is the sum of the linear differences on the cocycle. Taking the mean
over the generating set and using positivity gives two fixed-vector tests.
-/

namespace Burnside
open Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

private theorem fixed_of_sum (π : Rep G E) (D : Finset G) (v : E)
    (hs : ∑ k ∈ D, (v - π k v) = 0) : ∀ k ∈ D, π k v = v := by
  have he (k : G) : ‖π k v - v‖ ^ 2 = 2 * ⟪v - π k v, v⟫ := by
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have hz : ∑ k ∈ D, ‖π k v - v‖ ^ 2 = 0 := by
    simp_rw [he, ← mul_sum, ← sum_inner, hs, inner_zero_left, mul_zero]
  intro k hk
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz k hk
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

private theorem sum_conjugates (hb : Cocycle π b) {h : G}
    (hfin : (Set.range (fun g : G => g*h*g⁻¹)).Finite) (g : G) :
    ∑ k ∈ hfin.toFinset, (b g - π k (b g)) =
      (∑ k ∈ hfin.toFinset, b k) - π g (∑ k ∈ hfin.toFinset, b k) := by
  have perm (g : G) (k : G) (hk : k ∈ hfin.toFinset) : g*k*g⁻¹ ∈ hfin.toFinset := by
    obtain ⟨x, rfl⟩ := hfin.mem_toFinset.mp hk
    exact hfin.mem_toFinset.mpr ⟨g*x, by simp only [mul_inv_rev, mul_assoc]⟩
  have hp : ∑ k ∈ hfin.toFinset, b (g⁻¹*k*g) = ∑ k ∈ hfin.toFinset, b k := by
    apply sum_bij' (fun k _ => g⁻¹*k*g) (fun k _ => g*k*g⁻¹)
    · intro k hk
      simpa only [inv_inv] using perm g⁻¹ k hk
    · exact perm g
    · intro k _
      simp [mul_assoc]
    · intro k _
      simp [mul_assoc]
    · intro k _
      rfl
  have he (k : G) : b g - π k (b g) = b k - π g (b (g⁻¹*k*g)) := by
    have hh := hb g (g⁻¹*k*g)
    rw [← mul_assoc, mul_inv_cancel_left, hb k g] at hh
    exact sub_eq_sub_iff_add_eq_add.mpr hh.symm
  simp_rw [he, sum_sub_distrib, ← map_sum, hp]

/-- Every element with a finite conjugacy class fixes all values of a
harmonic cocycle. No completeness or exponent assumption is needed. -/
theorem harmonic_fc_fixed (S : Finset G) (_hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) {h : G}
    (hfin : (Set.range (fun g : G => g*h*g⁻¹)).Finite) (g : G) : π h (b g) = b g := by
  let u := ∑ k ∈ hfin.toFinset, b k
  have hs : ∑ s ∈ S, (u - π s u) = 0 := by
    unfold u
    simp_rw [← sum_conjugates hb hfin]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [sum_sub_distrib, ← map_sum, hh, map_zero, sub_self]
  have hfix : π g u = u := by
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs' => exact fixed_of_sum π S u hs s hs'
    | one => simp
    | mul x y _ _ hx hy => rw [rep_mul, hy, hx]
    | inv x _ hx =>
      apply (π x).injective
      rw [← rep_mul, mul_inv_cancel, hx]
      simp
  refine fixed_of_sum π hfin.toFinset (b g) ?_ h (hfin.mem_toFinset.mpr ⟨1, by simp⟩)
  rw [sum_conjugates hb hfin]
  exact sub_eq_zero.mpr hfix.symm

/-- A torsion element with finite conjugacy class is killed by the cocycle. -/
theorem harmonic_fc_zero (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) {h : G}
    (hfin : (Set.range (fun g : G => g*h*g⁻¹)).Finite)
    {m : ℕ} (hm : 0 < m) (hp : h^m = 1) : b h = 0 := by
  have he (i : ℕ) : π (h^i) (b h) = b h := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', rep_mul, ih, harmonic_fc_fixed S hsym hgen hb hh hfin h]
  have hz := cyclic_sum hb hp
  simp_rw [he, sum_const, card_range] at hz
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by positivity)

end Burnside
end

/-! ## BurnsideCocycles/FCPeriod.lean -/
section
/-!
The first positive power with finite conjugacy class. This permits stopping
the harmonic cyclic sum before the group power becomes the identity.
-/

namespace Burnside
open Finset
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

private def returnsFC (w : G) (i : ℕ) : Prop :=
  0 < i ∧ (Set.range (fun g : G => g * w^i * g⁻¹)).Finite

/-- Least positive index with finite conjugacy class, or zero if none exists. -/
def r (w : G) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, returnsFC w i then Nat.find h else 0

private theorem returns_of_pow {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) :
    returnsFC w m := by
  refine ⟨hm, ?_⟩
  apply (Set.finite_singleton (1 : G)).subset
  rintro _ ⟨x, rfl⟩
  simp [hp]

private theorem r_spec {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) :
    returnsFC w (r w) := by
  classical
  have hex : ∃ i : ℕ, returnsFC w i := ⟨m, returns_of_pow hm hp⟩
  rw [r, dite_eq_left hex]
  exact Nat.find_spec hex

theorem r_positive {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) : 0 < r w :=
  (r_spec hm hp).1

theorem r_le {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) : r w ≤ m := by
  classical
  have hex : ∃ i : ℕ, returnsFC w i := ⟨m, returns_of_pow hm hp⟩
  rw [r, dite_eq_left hex]
  exact Nat.find_min' hex (returns_of_pow hm hp)

theorem r_finite {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) :
    (Set.range (fun g : G => g * w^(r w) * g⁻¹)).Finite :=
  (r_spec hm hp).2

theorem r_infinite {w : G} {i : ℕ} (hi : 0 < i) (hlt : i < r w) :
    (Set.range (fun g : G => g * w^i * g⁻¹)).Infinite := by
  classical
  intro hf
  have hex : ∃ j : ℕ, returnsFC w j := ⟨i, hi, hf⟩
  rw [r, dite_eq_left hex] at hlt
  exact Nat.find_min hex hlt ⟨hi,hf⟩

theorem conj_class_infinite (s h : G)
    (hi : (Set.range (fun z : G => z*h*z⁻¹)).Infinite) :
    (Set.range (fun z : G => z*(s*h*s⁻¹)*z⁻¹)).Infinite := by
  apply hi.mono
  rintro _ ⟨x, rfl⟩
  exact ⟨x*s⁻¹, by simp [mul_assoc]⟩

/-- The positive-index translates in this cyclic sum use powers with infinite
conjugacy class. Completeness and properness of the action play no role. -/
theorem harmonic_split_sum (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0)
    (u v : G) {m : ℕ} (hm : 0 < m) (hp : (u*v⁻¹)^m = 1) :
    (∑ i ∈ range (r (u*v⁻¹)), π ((u*v⁻¹)^i) (b u - b v)) = 0 := by
  let g := u*v⁻¹
  have huv : b u = b g + π g (b v) := by
    rw [← hb, show g*v=u by simp [g]]
  have aux (n : ℕ) :
      (∑ i ∈ range n, π (g^i) (b u - b v)) = b (g^n) + π (g^n) (b v) - b v := by
    induction n with
    | zero => simp [cocycle_one hb]
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, hb, rep_mul, huv, map_sub, map_add]
      abel
  change (∑ i ∈ range (r g), π (g^i) (b u - b v)) = 0
  change g^m = 1 at hp
  have he : (g^(r g))^m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hp, one_pow]
  have hf := r_finite hm hp
  rw [aux, harmonic_fc_fixed S hsym hgen hb hh hf v,
    harmonic_fc_zero S hsym hgen hb hh hf hm he, zero_add, sub_self]

end Burnside
end

/-! ## BurnsideCocycles/Kernel.lean -/
section
namespace Burnside
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

def walk (S : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ s ∈ S, f (s⁻¹ * y)) / S.card

def deltaOne (y : G) : ℝ := if y = 1 then 1 else 0

def Expands (S : Finset G) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G, (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ)

theorem walk_support (S : Finset G) (n : ℕ) :
    Function.support ((walk S)^[n] (deltaOne (G := G))) ⊆ ↑(S ^ n) := by
  induction n with
  | zero =>
    simp [Function.support, deltaOne]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    intro y hy
    by_contra hn
    have hz (s : G) (hs : s ∈ S) : ((walk S)^[n] deltaOne) (s⁻¹ * y) = 0 := by
      by_contra h
      have hh := Finset.mul_mem_mul hs (Finset.mem_coe.mp (ih h))
      exact hn (Finset.mem_coe.mpr (by simpa only [mul_inv_cancel_left] using hh))
    exact hy (by rw [walk, Finset.sum_eq_zero hz, zero_div])

end Burnside
end

/-! ## BurnsideCocycles/Walk.lean -/
section
/-! Finite distributions with zero cocycle mean from the left random walk. -/


namespace Burnside

open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

/-- Disintegrate a walk by its first step, with a vector-valued test function. -/
theorem walk_expectation_succ (S : Finset G) (n : ℕ)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : G → V) :
    (∑ y ∈ S ^ (n + 1), ((walk S)^[n + 1] deltaOne) y • f y) =
      (S.card : ℝ)⁻¹ • ∑ s ∈ S, ∑ z ∈ S ^ n, ((walk S)^[n] deltaOne) z • f (s * z) := by
  rw [Function.iterate_succ_apply', pow_succ']
  simp only [walk, div_eq_inv_mul, mul_smul, Finset.sum_smul]
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hi : (S ^ n).image (fun x => s * x) ⊆ S * S ^ n :=
    Finset.image_subset_iff.mpr fun _ hz => Finset.mul_mem_mul hs hz
  rw [← Finset.sum_subset hi, Finset.sum_image (mul_right_injective s).injOn]
  · simp
  · intro y _ hnot
    have hz : ((walk S)^[n] deltaOne) (s⁻¹ * y) = 0 := by
      by_contra hn
      exact hnot (Finset.mem_image.mpr
        ⟨_, Finset.mem_coe.mp (walk_support S n hn), mul_inv_cancel_left s y⟩)
    rw [hz, zero_smul]

theorem walk_total (hS : S.Nonempty) (n : ℕ) :
    (∑ y ∈ S ^ n, ((walk S)^[n] deltaOne) y) = 1 := by
  induction n with
  | zero => simp [deltaOne]
  | succ n ih =>
    have h : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    simpa [smul_eq_mul, ih, h.ne'] using walk_expectation_succ S n (fun _ => (1 : ℝ))

theorem walk_nonnegative (S : Finset G) (n : ℕ) (g : G) :
    0 ≤ ((walk S)^[n] deltaOne) g := by
  induction n generalizing g with
  | zero =>
    simp only [Function.iterate_zero_apply, deltaOne]
    split <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', walk]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => ih _) (Nat.cast_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E}

omit [DecidableEq G] in
private theorem cocycle_at_one (hb : Cocycle π b) : b 1 = 0 := by
  have h := hb 1 1
  simpa using h

theorem walk_mean (hb : Cocycle π b) (hS : S.Nonempty) (hmean : ∑ s ∈ S, b s = 0)
    (n : ℕ) : (∑ y ∈ S ^ n, ((walk S)^[n] deltaOne) y • b y) = 0 := by
  induction n with
  | zero => simp [deltaOne, ite_smul, cocycle_at_one hb]
  | succ n ih =>
    rw [walk_expectation_succ]
    have hs (s : G) :
        (∑ z ∈ S ^ n, ((walk S)^[n] deltaOne) z • b (s * z)) = b s := by
      simp only [hb s, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, walk_total hS,
        one_smul, ← LinearIsometryEquiv.map_smul, ← map_sum, ih, map_zero, add_zero]
    simp only [hs, hmean, smul_zero]

theorem norm_le_length (hb : Cocycle π b) {L : ℝ} (hL : ∀ s ∈ S, ‖b s‖ ≤ L)
    (n : ℕ) : ∀ y ∈ S ^ n, ‖b y‖ ≤ (n : ℝ) * L := by
  induction n with
  | zero => simp [cocycle_at_one hb]
  | succ n ih =>
    rw [pow_succ']
    intro y hy
    obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_mul.mp hy
    rw [hb]
    apply (norm_add_le _ _).trans
    rw [LinearIsometryEquiv.norm_map, Nat.cast_succ, add_mul, one_mul, add_comm _ L]
    exact add_le_add (hL s hs) (ih z hz)

/-- Harmonic cocycles admit centered finite samples with exponentially small
collision probability and at most linear norm growth. -/
theorem diffuse_of_heat (hb : Cocycle π b) (h1 : (1 : G) ∈ S)
    (hmean : ∑ s ∈ S, b s = 0) {ρ : ℝ}
    (hd : ∀ n : ℕ, (∑ᶠ y : G, (((walk S)^[n] deltaOne) y)^2) ≤ ρ^n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∃ (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) ∧ (∑ g ∈ A, p g) = 1 ∧ (∑ g ∈ A, p g ^2) ≤ ρ^n ∧
      (∑ g ∈ A, p g • b g) = 0 ∧ (∀ g ∈ A, ‖b g‖ ≤ (n : ℝ) * L) := by
  have hS : S.Nonempty := ⟨1, h1⟩
  obtain ⟨s, _, hs⟩ := S.exists_max_image (fun x => ‖b x‖) hS
  refine ⟨‖b s‖, norm_nonneg _, fun n => ⟨S ^ n, (walk S)^[n] deltaOne,
    fun g _ => walk_nonnegative S n g, walk_total hS n, ?_,
    walk_mean hb hS hmean n, norm_le_length hb hs n⟩⟩
  have h := hd n
  rwa [finsum_eq_sum_of_support_subset _ (s := S ^ n)
    (by rw [Function.support_pow _ (by decide : 2 ≠ 0)]; exact walk_support _ _)] at h

end Burnside
end

/-! ## BurnsideCocycles/Heat.lean -/
section
namespace Burnside
open scoped Pointwise
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

/-- Lift vertex expansion to a bound comparing nonnegative functions by
subtracting the smallest value on the source until it is exhausted. -/
theorem layer_bound {c : ℝ} (he : ∀ A : Finset G,
    c * (A.card : ℝ) ≤ ((S * A).card : ℝ)) (A : Finset G) (f g : G → ℝ)
    (hf : ∀ x ∈ A, 0 ≤ f x) (hfg : ∀ s ∈ S, ∀ x ∈ A, f x ≤ g (s * x)) :
    c * (∑ x ∈ A, f x) ≤ ∑ y ∈ S * A, g y := by
  induction A using Finset.strongInductionOn generalizing f g with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hempty|ha
    · simp [hempty]
    obtain ⟨x, hx, hmin⟩ := A.exists_min_image f ha
    have hh := ih (A.erase x) (erase_ssubset hx)
      (fun z => f z - f x) (fun z => g z - f x)
      (fun z hz => sub_nonneg.mpr (hmin z (mem_of_mem_erase hz)))
      (fun s hs z hz => sub_le_sub_right (hfg s hs z (mem_of_mem_erase hz)) _)
    have hg : ∀ z ∈ S * A, 0 ≤ g z - f x := by
      intro z hz
      obtain ⟨s, hs, y, hy, rfl⟩ := Finset.mem_mul.mp hz
      exact sub_nonneg.mpr ((hmin y hy).trans (hfg s hs y hy))
    have hh' := hh.trans (sum_le_sum_of_subset_of_nonneg
      (Finset.mul_subset_mul_left (erase_subset x A)) (fun z hz _ => hg z hz))
    rw [sum_erase_eq_sub hx, sub_self, sub_zero, sum_sub_distrib,
      sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh'
    have hvol := mul_le_mul_of_nonneg_right (he A) (hf x hx)
    linarith

omit [DecidableEq G] in
/-- The pointwise, scalar version of the variance bound. -/
private theorem variance_upper {δ : ℝ} (hd : 0 < δ)
    (f : G → ℝ) {s : G} (hs : s ∈ S) (x : G) :
    δ * (f x)^2 ≤ (δ + δ^2) * (walk S f (s * x))^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * (s * x)) - walk S f (s * x))^2 := by
  let m := walk S f (s * x)
  have he : (f x - m)^2 ≤ ∑ r ∈ S, (f (r⁻¹ * (s * x)) - m)^2 := by
    simpa only [inv_mul_cancel_left] using
      (single_le_sum (f := fun r => (f (r⁻¹ * (s * x)) - m)^2)
        (fun _ _ => sq_nonneg _) hs)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + δ by linarith)
  change δ * (f x)^2 ≤ (δ + δ^2) * m^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * (s * x)) - m)^2
  linarith [sq_nonneg (f x - (1+δ) * m)]

omit [DecidableEq G] in
/-- Expand the square around the mean. -/
private theorem variance (hs : S.Nonempty) (f : G → ℝ) (y : G) :
    ∑ r ∈ S, (f (r⁻¹ * y) - walk S f y)^2 =
      (∑ r ∈ S, (f (r⁻¹ * y))^2) - (S.card : ℝ) * (walk S f y)^2 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  let m := walk S f y
  have hmean : (∑ r ∈ S, f (r⁻¹ * y)) = m * (S.card : ℝ) := by
    exact (div_mul_cancel₀ _ hc).symm
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_const, nsmul_eq_mul, hmean]
  dsimp [m]
  ring

private theorem translate_sq_sum (f : G → ℝ) {A : Finset G}
    (hf : Function.support f ⊆ ↑A) {s : G} (hs : s ∈ S) :
    ∑ y ∈ S * A, (f (s⁻¹ * y))^2 = ∑ x ∈ A, (f x)^2 := by
  have hsub : A.image (fun x => s * x) ⊆ S * A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mul_mem_mul hs hx
  rw [← sum_subset hsub, Finset.sum_image]
  · simp only [inv_mul_cancel_left]
  · exact (mul_right_injective s).injOn
  · intro y _ hny
    have hz : f (s⁻¹ * y) = 0 := by
      by_contra hn
      exact hny (Finset.mem_image.mpr ⟨s⁻¹ * y, hf hn, mul_inv_cancel_left s y⟩)
    simp [hz]

private theorem total_variance (hs : S.Nonempty) (f : G → ℝ) {A : Finset G}
    (hf : Function.support f ⊆ ↑A) :
    (∑ y ∈ S * A, ∑ r ∈ S, (f (r⁻¹ * y) - walk S f y)^2) =
      (S.card : ℝ) * ((∑ x ∈ A, (f x)^2) - ∑ y ∈ S * A, (walk S f y)^2) := by
  simp only [variance hs f, sum_sub_distrib, ← mul_sum]
  rw [sum_comm]
  have h : (∑ r ∈ S, ∑ y ∈ S * A, (f (r⁻¹ * y))^2) =
      ∑ _ ∈ S, ∑ x ∈ A, (f x)^2 := by
    exact sum_congr rfl fun _ hr => translate_sq_sum f hf hr
  rw [h, sum_const, nsmul_eq_mul, mul_sub]

theorem energy_step (hs : S.Nonempty) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (f : G → ℝ) {A : Finset G} (hf : Function.support f ⊆ ↑A) :
    ∑ y ∈ S * A, (walk S f y)^2 ≤
      (1 - δ^2 / ((1+δ) * S.card)) * (∑ x ∈ A, (f x)^2) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hv := total_variance hs f hf
  have hvp : 0 ≤ (∑ x ∈ A, (f x)^2) - ∑ y ∈ S * A, (walk S f y)^2 := by
    apply nonneg_of_mul_nonneg_right _ hc
    rw [← hv]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound := layer_bound he A (fun x => δ * (f x)^2)
    (fun y => (δ + δ^2) * (walk S f y)^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * y) - walk S f y)^2)
    (fun _ _ => mul_nonneg hd.le (sq_nonneg _))
    (fun _ h _ _ => variance_upper hd f h _)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hv] at bound
  have hz := mul_nonneg (show 0 ≤ δ + δ^2 by positivity) hvp
  rw [sub_mul, one_mul, ← mul_div_right_comm, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

/-- Exponential decay of the collision probability of the walk under
vertex expansion. No symmetry of the step set is needed. -/
theorem heat_decay (h1 : (1 : G) ∈ S) (he : Expands S) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      (∑ᶠ y : G, (((walk S)^[n] deltaOne) y)^2) ≤ ρ^n := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ) := by
    rwa [show 1+2*δ = 1+ε by dsimp [δ]; ring]
  let ρ := max 0 (1 - δ^2 / ((1+δ) * (S.card : ℝ)))
  have hs : S.Nonempty := ⟨1, h1⟩
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hr : 0 ≤ ρ := le_max_left _ _
  have hr' : ρ < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
  refine ⟨ρ, hr, hr', fun n => ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := S^n)]
  · induction n with
    | zero =>
      simp [deltaOne]
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', pow_succ' ρ n]
      refine (energy_step hs hd he' _ (walk_support S n)).trans ?_
      exact mul_le_mul (le_max_right _ _) ih (Finset.sum_nonneg fun _ _ => sq_nonneg _) hr
  · intro y hy
    apply walk_support S n
    exact fun h => hy (by simp [h])

end Burnside
end

/-! ## BurnsideCocycles/Orbit.lean -/
section
namespace Burnside
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

def conjWalk (S : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ s ∈ S, f (s⁻¹*y*s))/S.card

def deltaAt (h y : G) : ℝ := if y = h then 1 else 0

def conjSet (S A : Finset G) : Finset G :=
  S.biUnion fun s => A.image fun g => s*g*s⁻¹

def ConjExpands (S : Finset G) (P : G → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G, (∀ a ∈ A, P a) →
    (1+ε) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ)

end Burnside
end

/-! ## BurnsideCocycles/Bridge.lean -/
section
/-! Pushforward of the group walk under the conjugation action. -/

namespace Burnside

open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

omit [DecidableEq G] in
private theorem conj_iff (s u h t : G) :
    (s * u) * h * (s * u)⁻¹ = t ↔ u * h * u⁻¹ = s⁻¹ * t * s := by
  constructor
  · intro he
    rw [← he]
    simp [mul_assoc]
  · intro he
    rw [show (s * u) * h * (s * u)⁻¹ = s * (u * h * u⁻¹) * s⁻¹ by simp [mul_assoc], he]
    simp [mul_assoc]

/-- Equality of the conjugation-walk atom and the total mass of a centralizer coset. -/
theorem walk_conjugation (S : Finset G) (n : ℕ) (h t : G) :
    (∑ u ∈ S^n, if u*h*u⁻¹=t then ((walk S)^[n] deltaOne) u else 0) =
      ((conjWalk S)^[n] (deltaAt h)) t := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero]
    change (∑ u ∈ ({1} : Finset G), _) = _
    simp [deltaOne, deltaAt, eq_comm]
  | succ n ih =>
    have hv := walk_expectation_succ S n (fun u => if u*h*u⁻¹=t then (1:ℝ) else 0)
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, conj_iff] at hv
    rw [hv, Function.iterate_succ_apply', conjWalk, div_eq_inv_mul]
    simp_rw [ih]

private theorem conjugation_support (S : Finset G) (n : ℕ) (h : G) :
    Function.support (fun y => (((conjWalk S)^[n] (deltaAt h)) y)^2) ⊆
      ↑((S^n).image (fun u => u*h*u⁻¹)) := by
  rw [Function.support_pow _ (by decide : 2 ≠ 0)]
  intro t ht
  by_contra hn
  apply ht
  rw [← walk_conjugation]
  exact sum_eq_zero fun u hu => ite_eq_right (fun he =>
    hn (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, he⟩)))


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E}

/-- A centered law of linearly bounded displacements, assigning exponentially
small mass to every coset of an infinite-index centralizer. -/
theorem diffuse_of_conj_heat (hb : Cocycle π b) (h1 : (1:G) ∈ S)
    (hmean : ∑ s ∈ S, b s = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hd : ∀ h : G, (Set.range (fun z : G => z*h*z⁻¹)).Infinite → ∀ n : ℕ,
      (∑ᶠ y : G, (((conjWalk S)^[n] (deltaAt h)) y)^2) ≤ ρ^n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∃ (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) ∧ (∑ g ∈ A, p g) = 1 ∧
      (∀ h : G, (Set.range (fun z : G => z*h*z⁻¹)).Infinite → ∀ t : G,
        ∑ u ∈ A, (if u*h*u⁻¹=t then p u else 0) ≤ r^n) ∧
      (∑ g ∈ A, p g • b g) = 0 ∧ (∀ g ∈ A, ‖b g‖ ≤ (n:ℝ) * L) := by
  have hS : S.Nonempty := ⟨1, h1⟩
  obtain ⟨s, _, hs⟩ := S.exists_max_image (fun x => ‖b x‖) hS
  have hlt : Real.sqrt ρ < 1 := (Real.sqrt_lt hρ zero_le_one).mpr (by simpa using hr)
  refine ⟨Real.sqrt ρ, Real.sqrt_nonneg _, hlt, ‖b s‖, norm_nonneg _, fun n =>
    ⟨S ^ n, (walk S)^[n] deltaOne, fun g _ => walk_nonnegative S n g, walk_total hS n, ?_,
      walk_mean hb hS hmean n, norm_le_length hb hs n⟩⟩
  intro h hh t
  have ht : 0 ≤ ∑ u ∈ S^n, (if u*h*u⁻¹=t then ((walk S)^[n] deltaOne) u else 0) :=
    sum_nonneg fun u _ => by split <;> first | exact walk_nonnegative S n u | exact le_rfl
  apply (sq_le_sq₀ ht (by positivity)).mp
  rw [walk_conjugation, pow_right_comm, Real.sq_sqrt hρ]
  let F := (S^n).image (fun u => u*h*u⁻¹)
  have hc := hd h hh n
  have hsub : Function.support (fun y => (((conjWalk S)^[n] (deltaAt h)) y)^2) ⊆
      ↑(insert t F) :=
    (conjugation_support S n h).trans (Finset.coe_subset.mpr (Finset.subset_insert t F))
  rw [finsum_eq_sum_of_support_subset _ hsub] at hc
  exact (single_le_sum (f := fun y => (((conjWalk S)^[n] (deltaAt h)) y)^2)
    (fun y _ => sq_nonneg _) (mem_insert_self t F)).trans hc

end Burnside
end

/-! ## BurnsideCocycles/ConjExpand.lean -/
section
/-! # A proper regular cocycle transfers expansion to conjugation

Normalize the cocycle outside its zero set. Translation of a normalized vector
is close to the vector indexed by the corresponding conjugate. For a finite
set of indices, the sum of the pointwise squared norms is a nonnegative
scalar density. Its expansion under left translation forces expansion of the
indices under conjugation, up to a finite exceptional set.
-/


namespace Burnside
open scoped Pointwise lp ENNReal Topology
open Finset Filter
variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset G}

private def direction (v : E) := ‖v‖⁻¹ • v

private theorem norm_direction {v : E} (hv : 0 < ‖v‖) : ‖direction v‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hv.ne']

private theorem norm_direction_le (v : E) : ‖direction v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv, direction]
  · exact (norm_direction (norm_pos_iff.mpr hv)).le

private theorem scale_direction (v : E) : ‖v‖ • direction v = v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v

omit [DecidableEq G] in
private theorem direction_approx {π : Rep G E} {b : G → E} (hb : Cocycle π b)
    (s g : G) : ‖b g‖ * ‖π s (direction (b g)) - direction (b (s*g*s⁻¹))‖ ≤ 4 * ‖b s‖ := by
  let h := s*g*s⁻¹
  have he : π s (b g) - b h = π h (b s) - b s := by
    have hh := hb h s
    rw [show h * s = s * g by simp [h], hb s g] at hh
    calc
      _ = b s + π s (b g) - b h - b s := by abel
      _ = _ := by rw [hh]; abel
  have hb' : ‖π s (b g) - b h‖ ≤ 2 * ‖b s‖ := by
    rw [he, two_mul]
    simpa using norm_sub_le (π h (b s)) (b s)
  have he' : ‖b g‖ • (π s (direction (b g)) - direction (b h)) =
      π s (b g) - b h + (‖b h‖ - ‖b g‖) • direction (b h) := by
    rw [smul_sub, ← map_smul, scale_direction, sub_smul, scale_direction]
    abel
  have hn := abs_norm_sub_norm_le (b h) (π s (b g))
  rw [(π s).norm_map, norm_sub_rev] at hn
  change ‖b g‖ * ‖π s (direction (b g)) - direction (b h)‖ ≤ _
  rw [← Real.norm_of_nonneg (norm_nonneg (b g)), ← norm_smul, he']
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  have hbd := mul_le_mul_of_nonneg_left (norm_direction_le (b h)) (abs_nonneg (‖b h‖ - ‖b g‖))
  linarith

omit [Group G] [DecidableEq G] [InnerProductSpace ℝ E] in
private theorem density_sum (A : Finset G) (v : G → ℓ²(G,E)) :
    HasSum (fun x => ∑ g ∈ A, ‖v g x‖^2) (∑ g ∈ A, ‖v g‖^2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
  apply hasSum_sum (f := fun g x => ‖v g x‖^2)
  intro g _
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm hp (v g)

omit [InnerProductSpace ℝ E] in
private theorem density_point {δ : ℝ} (hd : 0 < δ) (A : Finset G) (u : G → ℓ²(G,E))
    (s : G) (hs : s ∈ S) (x : G) :
    δ * (∑ g ∈ A, ‖u g x‖^2) ≤
      (δ+δ^2) * (∑ h ∈ conjSet S A, ‖u h (s*x)‖^2) +
      (1+δ) * ∑ r ∈ S, ∑ g ∈ A, ‖u g (r⁻¹*(s*x)) - u (r*g*r⁻¹) (s*x)‖^2 := by
  let h := fun g => s*g*s⁻¹
  have hs' : A.image h ⊆ conjSet S A := subset_biUnion_of_mem (fun s => A.image fun g => s*g*s⁻¹) hs
  have hmain : ∑ g ∈ A, ‖u (h g) (s*x)‖^2 ≤
      ∑ t ∈ conjSet S A, ‖u t (s*x)‖^2 := by
    have hi : Function.Injective h := fun _ _ he => mul_left_cancel (mul_right_cancel he)
    rw [← sum_image (f := fun t => ‖u t (s*x)‖^2) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => sq_nonneg _)
  have herror := single_le_sum
    (f := fun r => ∑ g ∈ A, ‖u g (r⁻¹*(s*x)) - u (r*g*r⁻¹) (s*x)‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hs
  rw [inv_mul_cancel_left] at herror
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity))
    (mul_le_mul_of_nonneg_left herror (by positivity)))
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro g _
  change δ * ‖u g x‖^2 ≤ (δ+δ^2)*‖u (h g) (s*x)‖^2 +
    (1+δ)*‖u g x-u (h g) (s*x)‖^2
  have hp := sq_le_sq.mpr ((abs_norm_sub_norm_le (u g x) (u (h g) (s*x))).trans
    (le_abs_self _))
  linarith [sq_nonneg (‖u g x‖ - (1+δ)*‖u (h g) (s*x)‖),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+δ by positivity)]

/-- Transfer a scalar expansion bound to the index set, with a penalty
for the equivariance defect of the family. -/
private theorem density_bound {δ : ℝ} (hd : 0 < δ)
    (he : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ))
    (A : Finset G) (u : G → ℓ²(G,E)) :
    (1+3*δ) * (δ * ∑ g ∈ A, ‖u g‖^2) ≤
      (δ+δ^2) * (∑ h ∈ conjSet S A, ‖u h‖^2) +
      (1+δ) * ∑ s ∈ S, ∑ g ∈ A, ‖leftRegular G E s (u g) - u (s*g*s⁻¹)‖^2 := by
  let d := fun (s g : G) => leftRegular G E s (u g) - u (s*g*s⁻¹)
  let f := fun x => δ * ∑ g ∈ A, ‖u g x‖^2
  let F := fun x => (δ+δ^2) * (∑ h ∈ conjSet S A, ‖u h x‖^2) +
      (1+δ) * ∑ s ∈ S, ∑ g ∈ A, ‖d s g x‖^2
  have hf : HasSum f (δ * ∑ g ∈ A, ‖u g‖^2) := (density_sum A u).mul_left δ
  have hd' : HasSum (fun x => ∑ s ∈ S, ∑ g ∈ A, ‖d s g x‖^2)
      (∑ s ∈ S, ∑ g ∈ A, ‖d s g‖^2) :=
    hasSum_sum (f := fun s x => ∑ g ∈ A, ‖d s g x‖^2) (fun s _ => density_sum A (d s))
  have hF := ((density_sum (conjSet S A) u).mul_left (δ+δ^2)).add (hd'.mul_left (1+δ))
  have ht : Tendsto (fun B : Finset G => (1+3*δ) * ∑ x ∈ B, f x)
      atTop (𝓝 ((1+3*δ) * (δ * ∑ g ∈ A, ‖u g‖^2))) :=
    (show Tendsto (fun B : Finset G => ∑ x ∈ B, f x) atTop
      (𝓝 (δ * ∑ g ∈ A, ‖u g‖^2)) from hf).const_mul _
  refine le_of_tendsto ht (Eventually.of_forall fun B => ?_)
  refine (layer_bound he B f F (fun _ _ => by unfold f; positivity)
    (fun s hs x _ => density_point hd A u s hs x)).trans ?_
  exact hF.summable.sum_le_tsum (S * B) (fun x _ => by dsimp; positivity) |>.trans_eq hF.tsum_eq

private theorem density_expansion {δ : ℝ} (hd : 0 < δ)
    (he : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ))
    (A : Finset G) (u : G → ℓ²(G,E))
    (hu : ∀ g, ‖u g‖ ≤ 1) (hu' : ∀ g ∈ A, ‖u g‖ = 1)
    {t : ℝ} (ht : (1+δ)*S.card*t^2 = δ^2)
    (ha : ∀ s ∈ S, ∀ g ∈ A, ‖leftRegular G E s (u g) - u (s*g*s⁻¹)‖ ≤ t) :
    (1+δ/(1+δ)) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ) := by
  have hmain : (∑ h ∈ conjSet S A, ‖u h‖^2) ≤ ((conjSet S A).card : ℝ) := by
    simpa using sum_le_card_nsmul (conjSet S A) (fun h => ‖u h‖^2) 1
      (fun h _ => pow_le_one₀ (norm_nonneg _) (hu h))
  have herror : (∑ s ∈ S, ∑ g ∈ A, ‖leftRegular G E s (u g) - u (s*g*s⁻¹)‖^2) ≤
      ∑ _ ∈ S, ∑ _ ∈ A, t^2 :=
    sum_le_sum fun s hs => sum_le_sum fun g hg =>
      pow_le_pow_left₀ (norm_nonneg _) (ha s hs g hg) _
  have hb := (density_bound hd he A u).trans (add_le_add
    (mul_le_mul_of_nonneg_left hmain (by positivity))
    (mul_le_mul_of_nonneg_left herror (by positivity)))
  rw [sum_congr rfl (fun g hg => show ‖u g‖^2 = (1:ℝ) by rw [hu' g hg, one_pow])] at hb
  simp only [sum_const, nsmul_eq_mul, mul_one] at hb
  have hx := congrArg (fun y : ℝ => y * A.card) ht
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hd
  linarith

/-- Conjugation expands outside a bounded cocycle sublevel set. -/
theorem cocycle_conj_off (h1 : 1 ∈ S) (he : Expands S)
    {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b) :
    ∃ C : ℝ, 0 < C ∧ ConjExpands S (fun g => C < ‖b g‖) := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ) := by
    rwa [show 1+3*δ = 1+ε by dsimp [δ]; ring]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨1, h1⟩)
  let t := Real.sqrt (δ^2/((1+δ)*S.card))
  have ht : 0 < t := by unfold t; positivity
  have ht' : (1+δ)*S.card*t^2 = δ^2 := by
    rw [show t^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ δ^2/((1+δ)*S.card)),
      mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r, _, hr⟩ := S.exists_max_image (fun s => ‖b s‖) ⟨1,h1⟩
  let C := 4 * ‖b r‖ / t
  refine ⟨C + 1, by unfold C; positivity, δ/(1+δ), by positivity, fun A hA => ?_⟩
  have ha (g : G) (hg : g ∈ A) : C < ‖b g‖ := by linarith [hA g hg]
  have hg' (g : G) (hg : g ∈ A) : 0 < ‖b g‖ :=
    lt_of_le_of_lt (by unfold C; positivity) (ha g hg)
  refine density_expansion hd he' A (fun g => direction (b g))
    (fun g => norm_direction_le _) (fun g hg => norm_direction (hg' g hg)) ht' ?_
  intro s hs g hg
  apply le_of_mul_le_mul_left _ (hg' g hg)
  exact (direction_approx hb s g).trans ((mul_le_mul_of_nonneg_left (hr s hs)
    (by norm_num : (0:ℝ) ≤ 4)).trans ((div_lt_iff₀ ht).mp (ha g hg)).le)

/-- Conjugation expands away from a fixed finite set. -/
theorem proper_conj_off (h1 : 1 ∈ S) (he : Expands S)
    {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b) (hp : Proper b) :
    ∃ K : Finset G, ConjExpands S (fun g => g ∉ K) := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ) := by
    rwa [show 1+3*δ = 1+ε by dsimp [δ]; ring]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨1, h1⟩)
  let t := Real.sqrt (δ^2/((1+δ)*S.card))
  have ht : 0 < t := by unfold t; positivity
  have ht' : (1+δ)*S.card*t^2 = δ^2 := by
    rw [show t^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ δ^2/((1+δ)*S.card)),
      mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r, _, hr⟩ := S.exists_max_image (fun s => ‖b s‖) ⟨1,h1⟩
  let C := 4 * ‖b r‖ / t
  let K := (hp C).toFinset
  refine ⟨K, δ/(1+δ), by positivity, fun A hA => ?_⟩
  have ha (g : G) (hg : g ∈ A) : C < ‖b g‖ := by
    by_contra! h
    exact hA g hg ((hp C).mem_toFinset.mpr h)
  have hg' (g : G) (hg : g ∈ A) : 0 < ‖b g‖ :=
    lt_of_le_of_lt (by unfold C; positivity) (ha g hg)
  refine density_expansion hd he' A (fun g => direction (b g))
    (fun g => norm_direction_le _) (fun g hg => norm_direction (hg' g hg)) ht' ?_
  intro s hs g hg
  apply le_of_mul_le_mul_left _ (hg' g hg)
  exact (direction_approx hb s g).trans ((mul_le_mul_of_nonneg_left (hr s hs)
    (by norm_num : (0:ℝ) ≤ 4)).trans ((div_lt_iff₀ ht).mp (ha g hg)).le)

/-- A finite nonempty subset of infinite conjugacy classes strictly grows
under a symmetric generating set containing the identity. -/
theorem conjSet_grows (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (A : Finset G) (ha : A.Nonempty)
    (hi : ∀ g ∈ A, (Set.range fun s : G => s*g*s⁻¹).Infinite) :
    A.card < (conjSet S A).card := by
  have hsub : A ⊆ conjSet S A := by
    intro g hg
    exact mem_biUnion.mpr ⟨1, h1, mem_image.mpr ⟨g, hg, by simp⟩⟩
  by_contra! hn
  have he := eq_of_subset_of_card_le hsub hn
  have hstep (s : G) (hs : s ∈ S) (x : G) (hx : x ∈ A) : s*x*s⁻¹ ∈ A := by
    rw [he]
    exact mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hall (s : G) (hs : s ∈ Subgroup.closure (S : Set G)) :
      ∀ x ∈ A, s*x*s⁻¹ ∈ A ∧ s⁻¹*x*s ∈ A := by
    induction hs using Subgroup.closure_induction with
    | mem g hg =>
      intro x hx
      exact ⟨hstep g hg x hx, by simpa using hstep g⁻¹ (hsym g hg) x hx⟩
    | one => simp
    | mul u v _ _ hu hv =>
      intro x hx
      constructor
      · simpa only [mul_inv_rev, mul_assoc] using (hu _ (hv x hx).1).1
      · simpa only [mul_inv_rev, mul_assoc] using (hv _ (hu x hx).2).2
    | inv g _ hg =>
      intro x hx
      simpa only [inv_inv] using And.symm (hg x hx)
  obtain ⟨g, hg⟩ := ha
  apply hi g hg
  apply (finite_toSet A).subset
  rintro _ ⟨s, rfl⟩
  exact (hall s (by rw [hgen]; exact Subgroup.mem_top _) g hg).1

/-- The finite exceptional set can be discarded on all infinite conjugacy
orbits at once. The proof uses strict growth to absorb its contribution. -/
theorem proper_conj_expands (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (he : Expands S) {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b)
    (hp : Proper b) :
    ConjExpands S (fun g => (Set.range fun s : G => s*g*s⁻¹).Infinite) := by
  obtain ⟨K, δ, hd, hx⟩ := proper_conj_off h1 he hb hp
  refine ⟨δ / (1 + (1+δ) * K.card), by positivity, fun A hA => ?_⟩
  rcases A.eq_empty_or_nonempty with h|ha
  · rw [h, card_empty, Nat.cast_zero, mul_zero]; positivity
  have high : (A.card : ℝ) + 1 ≤ (conjSet S A).card := by
    exact_mod_cast conjSet_grows h1 hsym hgen A ha hA
  have hsub : conjSet S (A \ K) ⊆ conjSet S A := by
    intro x h
    obtain ⟨s, hs, hmem⟩ := mem_biUnion.mp h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hmem
    exact mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨y, (mem_sdiff.mp hy).1, rfl⟩⟩
  have h1' : (1+δ) * ((A \ K).card : ℝ) ≤ (conjSet S A).card :=
    (hx _ fun g hg => (mem_sdiff.mp hg).2).trans (Nat.cast_le.mpr (card_le_card hsub))
  have hcard : (A.card : ℝ) ≤ (A \ K).card + (K.card : ℝ) := by
    exact_mod_cast (show A.card ≤ (A \ K).card + K.card from card_le_card_sdiff_add_card)
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have h' := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 1+δ)
  have h'' := mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ (1+δ)*(K.card : ℝ))
  linarith

end Burnside
end

/-! ## BurnsideCocycles/OrbitHeat.lean -/
section
namespace Burnside
open scoped Pointwise
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

theorem mem_conjSet {A : Finset G} {y : G} :
    y ∈ conjSet S A ↔ ∃ s ∈ S, ∃ x ∈ A, s*x*s⁻¹ = y := by
  simp [conjSet]

theorem conjSet_mono {A B : Finset G} (h : A ⊆ B) : conjSet S A ⊆ conjSet S B := by
  intro y hy
  obtain ⟨s, hs, x, hx, rfl⟩ := mem_conjSet.mp hy
  exact mem_conjSet.mpr ⟨s, hs, x, h hx, rfl⟩

theorem conj_walk_support (S : Finset G) (h : G) (n : ℕ) :
    Function.support ((conjWalk S)^[n] (deltaAt h)) ⊆ ↑((conjSet S)^[n] {h}) := by
  induction n with
  | zero => simp [Function.support, deltaAt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro y hy
    by_contra hn
    have hz (s : G) (hs : s ∈ S) : ((conjWalk S)^[n] (deltaAt h)) (s⁻¹*y*s) = 0 := by
      by_contra h'
      exact hn (mem_conjSet.mpr ⟨s, hs, _, ih h', by simp [mul_assoc]⟩)
    exact hy (by rw [conjWalk, Finset.sum_eq_zero hz, zero_div])

variable {P : G → Prop}

private theorem iterate_mem (hinv : ∀ s ∈ S, ∀ h : G, P h → P (s*h*s⁻¹))
    {h : G} (hh : P h) (n : ℕ) : ∀ a ∈ (conjSet S)^[n] {h}, P a := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro y hy
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_conjSet.mp hy
    exact hinv s hs x (ih x hx)

/-- Lift vertex expansion to a bound comparing nonnegative functions by
subtracting the smallest value on the source until it is exhausted. -/
theorem conj_layer_bound {c : ℝ} (he : ∀ A : Finset G, (∀ a ∈ A, P a) →
    c * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ)) (A : Finset G) (hA : ∀ a ∈ A, P a) (f g : G → ℝ)
    (hf : ∀ x ∈ A, 0 ≤ f x) (hfg : ∀ s ∈ S, ∀ x ∈ A, f x ≤ g (s * x * s⁻¹)) :
    c * (∑ x ∈ A, f x) ≤ ∑ y ∈ conjSet S A, g y := by
  induction A using Finset.strongInductionOn generalizing f g with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hempty|ha
    · have heq : conjSet S ∅ = ∅ := by ext y; simp [mem_conjSet]
      simp [hempty, heq]
    obtain ⟨x, hx, hmin⟩ := A.exists_min_image f ha
    have hh := ih (A.erase x) (erase_ssubset hx) (fun z hz => hA z (mem_of_mem_erase hz))
      (fun z => f z - f x) (fun z => g z - f x)
      (fun z hz => sub_nonneg.mpr (hmin z (mem_of_mem_erase hz)))
      (fun s hs z hz => sub_le_sub_right (hfg s hs z (mem_of_mem_erase hz)) _)
    have hg : ∀ z ∈ conjSet S A, 0 ≤ g z - f x := by
      intro z hz
      obtain ⟨s, hs, y, hy, rfl⟩ := mem_conjSet.mp hz
      exact sub_nonneg.mpr ((hmin y hy).trans (hfg s hs y hy))
    have hh' := hh.trans (sum_le_sum_of_subset_of_nonneg
      (conjSet_mono (erase_subset x A)) (fun z hz _ => hg z hz))
    rw [sum_erase_eq_sub hx, sub_self, sub_zero, sum_sub_distrib,
      sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh'
    have hvol := mul_le_mul_of_nonneg_right (he A hA) (hf x hx)
    linarith

omit [DecidableEq G] in
/-- The pointwise, scalar version of the conj_variance bound. -/
private theorem conj_variance_upper {δ : ℝ} (hd : 0 < δ)
    (f : G → ℝ) {s : G} (hs : s ∈ S) (x : G) :
    δ * (f x)^2 ≤ (δ + δ^2) * (conjWalk S f (s * x * s⁻¹))^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * (s * x * s⁻¹) * r) - conjWalk S f (s * x * s⁻¹))^2 := by
  let m := conjWalk S f (s * x * s⁻¹)
  have he : (f x - m)^2 ≤ ∑ r ∈ S, (f (r⁻¹ * (s * x * s⁻¹) * r) - m)^2 := by
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      (single_le_sum (f := fun r => (f (r⁻¹ * (s * x * s⁻¹) * r) - m)^2)
        (fun _ _ => sq_nonneg _) hs)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + δ by linarith)
  change δ * (f x)^2 ≤ (δ + δ^2) * m^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * (s * x * s⁻¹) * r) - m)^2
  linarith [sq_nonneg (f x - (1+δ) * m)]

omit [DecidableEq G] in
/-- Expand the square around the mean. -/
private theorem conj_variance (hs : S.Nonempty) (f : G → ℝ) (y : G) :
    ∑ r ∈ S, (f (r⁻¹ * y * r) - conjWalk S f y)^2 =
      (∑ r ∈ S, (f (r⁻¹ * y * r))^2) - (S.card : ℝ) * (conjWalk S f y)^2 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  let m := conjWalk S f y
  have hmean : (∑ r ∈ S, f (r⁻¹ * y * r)) = m * (S.card : ℝ) := by
    exact (div_mul_cancel₀ _ hc).symm
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_const, nsmul_eq_mul, hmean]
  dsimp [m]
  ring

private theorem conj_translate_sq_sum (f : G → ℝ) {A : Finset G}
    (hf : Function.support f ⊆ ↑A) {s : G} (hs : s ∈ S) :
    ∑ y ∈ conjSet S A, (f (s⁻¹ * y * s))^2 = ∑ x ∈ A, (f x)^2 := by
  have hsub : A.image (fun x => s * x * s⁻¹) ⊆ conjSet S A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact mem_conjSet.mpr ⟨s, hs, x, hx, rfl⟩
  rw [← sum_subset hsub, Finset.sum_image]
  · simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  · exact fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h)
  · intro y _ hny
    have hz : f (s⁻¹ * y * s) = 0 := by
      by_contra hn
      exact hny (Finset.mem_image.mpr ⟨s⁻¹ * y * s, hf hn, by simp [mul_assoc]⟩)
    simp [hz]

private theorem conj_total_variance (hs : S.Nonempty) (f : G → ℝ) {A : Finset G}
    (hf : Function.support f ⊆ ↑A) :
    (∑ y ∈ conjSet S A, ∑ r ∈ S, (f (r⁻¹ * y * r) - conjWalk S f y)^2) =
      (S.card : ℝ) * ((∑ x ∈ A, (f x)^2) - ∑ y ∈ conjSet S A, (conjWalk S f y)^2) := by
  simp only [conj_variance hs f, sum_sub_distrib, ← mul_sum]
  rw [sum_comm]
  have h : (∑ r ∈ S, ∑ y ∈ conjSet S A, (f (r⁻¹ * y * r))^2) =
      ∑ _ ∈ S, ∑ x ∈ A, (f x)^2 := by
    exact sum_congr rfl fun _ hr => conj_translate_sq_sum f hf hr
  rw [h, sum_const, nsmul_eq_mul, mul_sub]

theorem conj_energy_step (hs : S.Nonempty) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ A : Finset G, (∀ a ∈ A, P a) → (1+2*δ) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ))
    (f : G → ℝ) {A : Finset G} (hA : ∀ a ∈ A, P a) (hf : Function.support f ⊆ ↑A) :
    ∑ y ∈ conjSet S A, (conjWalk S f y)^2 ≤
      (1 - δ^2 / ((1+δ) * S.card)) * (∑ x ∈ A, (f x)^2) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hv := conj_total_variance hs f hf
  have hvp : 0 ≤ (∑ x ∈ A, (f x)^2) - ∑ y ∈ conjSet S A, (conjWalk S f y)^2 := by
    apply nonneg_of_mul_nonneg_right _ hc
    rw [← hv]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound := conj_layer_bound he A hA (fun x => δ * (f x)^2)
    (fun y => (δ + δ^2) * (conjWalk S f y)^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * y * r) - conjWalk S f y)^2)
    (fun _ _ => mul_nonneg hd.le (sq_nonneg _))
    (fun _ h _ _ => conj_variance_upper hd f h _)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hv] at bound
  have hz := mul_nonneg (show 0 ≤ δ + δ^2 by positivity) hvp
  rw [sub_mul, one_mul, ← mul_div_right_comm, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

/-- Exponential decay of the collision probability of the walk under
vertex expansion. No symmetry of the step set is needed. -/
theorem conj_heat_decay (h1 : (1 : G) ∈ S) (he : ConjExpands S P)
    (hinv : ∀ s ∈ S, ∀ h : G, P h → P (s*h*s⁻¹)) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ h : G, P h → ∀ n : ℕ,
      (∑ᶠ y : G, (((conjWalk S)^[n] (deltaAt h)) y)^2) ≤ ρ^n := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ A : Finset G, (∀ a ∈ A, P a) → (1+2*δ) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ) := by
    rwa [show 1+2*δ = 1+ε by dsimp [δ]; ring]
  let ρ := max 0 (1 - δ^2 / ((1+δ) * (S.card : ℝ)))
  have hs : S.Nonempty := ⟨1, h1⟩
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hr : 0 ≤ ρ := le_max_left _ _
  have hr' : ρ < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
  refine ⟨ρ, hr, hr', fun h hh n => ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := (conjSet S)^[n] {h})]
  · induction n with
    | zero =>
      simp [deltaAt]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ' ρ n]
      refine (conj_energy_step hs hd he' _ (iterate_mem hinv hh n) (conj_walk_support S h n)).trans ?_
      exact mul_le_mul (le_max_right _ _) ih (Finset.sum_nonneg fun _ _ => sq_nonneg _) hr
  · intro y hy
    apply conj_walk_support S h n
    exact fun h => hy (by simp [h])

end Burnside
end

/-! ## BurnsideCocycles/Rank.lean -/
section
/-! # A rank bound for matrices with prescribed diagonal and bounded columns -/

namespace Burnside

open Module

private theorem sum_sq_euclidean {I : Type*} [Fintype I] (x : EuclideanSpace ℝ I) :
    (∑ i, (x i)^2) = ‖x‖^2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- Evaluate each column at its own coordinate in an orthonormal basis of the
column space. Summing the resulting Cauchy–Schwarz bounds counts each basis
vector once. -/
private theorem diagonal_basis {I : Type*} [Fintype I]
    (V : Submodule ℝ (EuclideanSpace ℝ I)) (x : I → V)
    {c C : ℝ} (hd : ∀ i, (x i).val i = c) (hs : ∀ i, ‖x i‖^2 ≤ C) :
    c^2 * (Fintype.card I : ℝ) ≤ C * finrank ℝ V := by
  let e := stdOrthonormalBasis ℝ V
  have he (k : Fin (finrank ℝ V)) : ∑ i, ((e k).val i)^2 = 1 := by
    rw [sum_sq_euclidean, Submodule.norm_coe, e.orthonormal.norm_eq_one, one_pow]
  have hi (i : I) : c^2 ≤ C * ∑ k, ((e k).val i)^2 := by
    let L : V →ₗ[ℝ] ℝ :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : I => ℝ) i).toLinearMap.comp V.subtype
    have hc : (∑ k, e.repr (x i) k * (e k).val i) = c := by
      have h := congrArg L (e.sum_repr (x i))
      simp only [map_sum, map_smul, smul_eq_mul] at h
      exact h.trans (hd i)
    rw [← hc]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [sum_sq_euclidean, LinearIsometryEquiv.norm_map]
    exact hs i
  calc
    _ = ∑ _ : I, c^2 := by simp [mul_comm]
    _ ≤ ∑ i : I, C * ∑ k, ((e k).val i)^2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = C * finrank ℝ V := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp [he]

/-- A lower bound on the dimension of the span of the columns restricted to
a finite square. No sign hypothesis on the common diagonal is necessary. -/
theorem diagonal_rank {G : Type*} (A : G → G → ℝ) (E : Finset G) {c C : ℝ}
    (hd : ∀ i ∈ E, A i i = c)
    (hs : ∀ j ∈ E, ∑ i ∈ E, (A i j)^2 ≤ C) :
    c^2 * (E.card : ℝ) ≤ C * finrank ℝ
      (Submodule.span ℝ (Set.range (fun j : E => (fun i : E => A i j)))) := by
  let col : E → E → ℝ := fun j i => A i j
  let S := Submodule.span ℝ (Set.range col)
  let e : (E → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ E := (WithLp.linearEquiv 2 ℝ (E → ℝ)).symm
  let V := Submodule.map e.toLinearMap S
  let x : E → V := fun j => ⟨e (col j),
    Submodule.mem_map.mpr ⟨col j, Submodule.subset_span (Set.mem_range_self _), rfl⟩⟩
  have hdim : finrank ℝ S = finrank ℝ V := (e.submoduleMap S).finrank_eq
  change c^2 * (E.card : ℝ) ≤ C * finrank ℝ S
  rw [hdim, ← Fintype.card_coe]
  refine diagonal_basis V x (fun i => hd i i.property) ?_
  intro j
  rw [← Submodule.norm_coe, ← sum_sq_euclidean]
  have h := hs j j.property
  rw [Finset.sum_subtype E (p := fun i => i ∈ E) (fun _ => Iff.rfl)] at h
  exact h

end Burnside
end

/-! ## BurnsideCocycles/Folner.lean -/
section
/-! # Harmonic functions of finite energy on a group without uniform expansion

The values on the outer boundary of a finite set determine all first differences
inside it. Comparing this upper rank bound with the diagonal lower bound for
translates of a single first difference gives an explicit expansion coefficient.
-/

namespace Burnside
open scoped Pointwise
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

/-- A harmonic function vanishing on the outer boundary has zero first
differences on the set itself. No connectivity of the finite set is needed. -/
theorem boundary_gradient (S E : Finset G)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : G → ℝ) (hf : ∀ x, (∑ s ∈ S, f (s⁻¹ * x)) = (S.card : ℝ) * f x)
    (hzero : ∀ x ∈ ((S * E) \ E), f x = 0) :
    ∀ x ∈ E, ∀ s ∈ S, f (s⁻¹ * x) = f x := by
  have hsub : E ⊆ S * E := fun x hx => mem_mul.mpr ⟨1, h1, x, hx, one_mul x⟩
  have hnorm (s : G) (hs : s ∈ S) :
      ∑ x ∈ E, f (s⁻¹ * x) ^ 2 ≤ ∑ x ∈ E, f x ^ 2 := by
    have hsub' : E.image (fun x => s⁻¹ * x) ⊆ S * E := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_mul.mpr ⟨_, hsym s hs, x, hx, rfl⟩
    calc
      _ = ∑ x ∈ E.image (fun x => s⁻¹ * x), f x ^ 2 :=
        (sum_image (f := fun x => f x ^ 2)
          (fun _ _ _ _ h => mul_left_cancel h)).symm
      _ ≤ ∑ x ∈ S * E, f x ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub' (fun x _ _ => sq_nonneg _)
      _ = _ := (sum_subset hsub fun y hy hn => by
        rw [hzero y (mem_sdiff.mpr ⟨hy, hn⟩)]
        norm_num).symm
  have hlocal (x : G) :
      (∑ s ∈ S, (f (s⁻¹ * x) - f x) ^ 2) =
      (∑ s ∈ S, (f (s⁻¹ * x) ^ 2 - f x ^ 2)) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, hf, sum_const, nsmul_eq_mul]
    ring
  have htotal : (∑ x ∈ E, ∑ s ∈ S, (f (s⁻¹ * x) - f x) ^ 2) ≤ 0 := by
    simp_rw [hlocal]
    rw [sum_comm]
    apply sum_nonpos
    intro s hs
    rw [sum_sub_distrib]
    exact sub_nonpos.mpr (hnorm s hs)
  have heq := le_antisymm htotal
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  intro x hx s hs
  have hxzero := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp heq x hx
  have hszero := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hxzero s hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hszero)

/-- Rank of the first differences of any family of harmonic functions on a
finite set is at most the size of its outer boundary. -/
theorem boundary_rank (S E : Finset G)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : E → G → ℝ) (hf : ∀ j x, (∑ s ∈ S, f j (s⁻¹ * x)) = (S.card : ℝ) * f j x)
    (s : G) (hs : s ∈ S) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range
      (fun j : E => (fun i : E => f j (s⁻¹ * i) - f j i)))) ≤ ((S * E) \ E).card := by
  let D := (S * E) \ E
  let F : (E → ℝ) →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun w x => ∑ j : E, w j * f j x
      map_add' := by
        intro u v
        ext x
        simp [add_mul, sum_add_distrib]
      map_smul' := by
        intro c u
        ext x
        simp [mul_assoc, mul_sum] }
  have hF (w : E → ℝ) (x : G) :
      (∑ t ∈ S, F w (t⁻¹ * x)) = (S.card : ℝ) * F w x := by
    change (∑ t ∈ S, ∑ j : E, w j * f j (t⁻¹ * x)) =
      (S.card : ℝ) * ∑ j : E, w j * f j x
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, hf]
    ring
  let B : (E → ℝ) →ₗ[ℝ] (D → ℝ) :=
    { toFun := fun w x => F w x
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let L : (E → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun w i => F w (s⁻¹ * i) - F w i
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp [mul_sub] }
  have hker : LinearMap.ker B ≤ LinearMap.ker L := by
    intro w hw
    have hBw := LinearMap.mem_ker.mp hw
    have hz : ∀ x ∈ D, F w x = 0 := fun x hx => congrFun hBw ⟨x, hx⟩
    apply LinearMap.mem_ker.mpr
    ext x
    exact sub_eq_zero.mpr (boundary_gradient S E h1 hsym (F w) (hF w) hz x x.property s hs)
  have hr : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (LinearMap.range B) := by
    have hi := Submodule.finrank_mono hker
    have hL := LinearMap.finrank_range_add_finrank_ker L
    have hB := LinearMap.finrank_range_add_finrank_ker B
    omega
  have hr' : Module.finrank ℝ (LinearMap.range B) ≤ D.card := by
    simpa [Module.finrank_pi] using Submodule.finrank_mono
      (show LinearMap.range B ≤ ⊤ from le_top)
  refine le_trans (Submodule.finrank_mono ?_) (hr.trans hr')
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine ⟨fun i : E => if i = j then 1 else 0, ?_⟩
  ext i
  simp [L, F]

/-- The diagonal of the translate matrix forces a quantitative lower bound
on the boundary size whenever a first difference of a harmonic function
is nonzero and square summable. -/
theorem gradient_expansion (S E : Finset G)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : G → ℝ) (hf : ∀ x, (∑ s ∈ S, f (s⁻¹ * x)) = (S.card : ℝ) * f x)
    (s : G) (hs : s ∈ S) (z : G) {C : ℝ}
    (hb : ∀ A : Finset G, ∑ x ∈ A, (f (s⁻¹ * x) - f x)^2 ≤ C) :
    (f (s⁻¹ * z) - f z)^2 * E.card ≤ C * (((S * E).card : ℝ) - E.card) := by
  let F : G → G → ℝ := fun j x => f (x * (j⁻¹ * z))
  let A : G → G → ℝ := fun i j => F j (s⁻¹ * i) - F j i
  have ha (i : G) (_ : i ∈ E) : A i i = f (s⁻¹ * z) - f z := by
    simp [A, F, mul_assoc]
  have hb' (j : G) (_ : j ∈ E) : ∑ i ∈ E, (A i j)^2 ≤ C := by
    have hh := hb (E.image fun i => i * (j⁻¹ * z))
    rw [sum_image (fun _ _ _ _ h => mul_right_cancel h)] at hh
    simpa [A, F, mul_assoc] using hh
  have hh (j : E) (x : G) :
      ∑ t ∈ S, F j (t⁻¹ * x) = (S.card : ℝ) * F j x := by
    simpa only [F, mul_assoc] using hf (x * ((j : G)⁻¹ * z))
  have hr := boundary_rank S E h1 hsym (fun j => F j) hh s hs
  have hsub : E ⊆ S * E := fun x hx => mem_mul.mpr ⟨1, h1, x, hx, one_mul x⟩
  have hc : 0 ≤ C := by simpa using hb ∅
  refine (diagonal_rank A E ha hb').trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← Nat.cast_sub (card_le_card hsub), ← card_sdiff_of_subset hsub]
  exact_mod_cast hr

/-- Absence of uniform expansion forces every harmonic function with
square-summable first differences to be constant. -/
theorem folner_constant (S : Finset G) (h1 : 1 ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hno : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G,
      (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (f : G → ℝ) (hf : ∀ x, (∑ s ∈ S, f (s⁻¹ * x)) = (S.card : ℝ) * f x)
    (hb : ∀ s ∈ S, ∃ C : ℝ, ∀ A : Finset G, ∑ x ∈ A, (f (s⁻¹*x)-f x)^2 ≤ C) :
    ∀ x : G, f x = f 1 := by
  have hstep (s : G) (hs : s ∈ S) (z : G) : f (s⁻¹ * z) = f z := by
    by_contra hn
    obtain ⟨C, hC⟩ := hb s hs
    have hpos : 0 < (f (s⁻¹ * z) - f z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    have hc : 0 < C := hpos.trans_le (by simpa using hC {z})
    apply hno
    refine ⟨_, div_pos hpos hc, fun E => ?_⟩
    rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hc, mul_comm _ C]
    exact gradient_expansion S E h1 hsym f hf s hs z hC
  have hinv (g : G) (hg : g ∈ Subgroup.closure (S : Set G)) :
      ∀ z, f (g * z) = f z := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      intro z
      simpa using hstep _ (hsym g hg) z
    | one => simp
    | mul x y _ _ hx hy =>
      intro z
      rw [mul_assoc, hx, hy]
    | inv g _ hg =>
      intro z
      simpa using (hg (g⁻¹ * z)).symm
  intro x
  simpa using hinv x (by rw [hgen]; exact Subgroup.mem_top _) 1

end Burnside
end

/-! ## BurnsideCocycles/FolnerRegular.lean -/
section
/-! # The finite-boundary argument applied to regular cocycles -/

namespace Burnside
open scoped Pointwise lp ENNReal RealInnerProductSpace
variable {G E : Type*} [Group G] [DecidableEq G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq G] [Group G] [InnerProductSpace ℝ E] in
theorem lp_sum_sq_le (v : ℓ²(G,E)) (A : Finset G) :
    ∑ i ∈ A, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
  have h := (lp.memℓp v).summable hp
  have hs := h.sum_le_tsum A (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [← lp.norm_rpow_eq_tsum hp] at hs
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

/-- Without uniform expansion, every harmonic cocycle in a regular
representation, with arbitrary multiplicity, is identically zero. -/
theorem folner_leftRegular (S : Finset G) (h1 : 1 ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hno : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G,
      (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (b : G → ℓ²(G,E)) (hb : Cocycle (leftRegular G E) b)
    (hh : ∑ s ∈ S, b s = 0) : ∀ a : G, b a = 0 := by
  have test (v : E) (g x : G) : ⟪b g x, v⟫ = 0 := by
    let f : G → ℝ := fun y => ⟪b y⁻¹ 1, v⟫
    have hdiff (s y : G) : f (s⁻¹ * y) - f y = ⟪b s y, v⟫ := by
      simp only [f, mul_inv_rev, inv_inv, hb y⁻¹ s, lp.coeFn_add, Pi.add_apply,
                 leftRegular_apply, mul_one, inner_add_left, add_sub_cancel_left]
    have hf (y : G) : ∑ s ∈ S, f (s⁻¹ * y) = (S.card : ℝ) * f y := by
      have hy : ∑ s ∈ S, b s y = 0 := by
        have h := congrArg (fun z : ℓ²(G,E) => z y) hh
        simpa only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_zero, Pi.zero_apply] using h
      have hm : ∑ s ∈ S, (f (s⁻¹ * y) - f y) = 0 := by
        simp_rw [hdiff]
        rw [← sum_inner, hy, inner_zero_left]
      rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_eq_zero] at hm
    have he (s : G) (_ : s ∈ S) : ∃ C : ℝ, ∀ A : Finset G,
        ∑ y ∈ A, (f (s⁻¹*y)-f y)^2 ≤ C := by
      refine ⟨‖b s‖ ^ 2 * ‖v‖ ^ 2, fun A => ?_⟩
      calc
        _ ≤ ∑ y ∈ A, ‖b s y‖ ^ 2 * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [hdiff, ← mul_pow, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (lp_sum_sq_le _ _) (sq_nonneg _)
    have h := folner_constant S h1 hsym hgen hno f hf he
    rw [← hdiff g x, h, h x, sub_self]
  intro a
  apply lp.ext
  funext x
  exact inner_self_eq_zero.mp (test (b a x) a x)

theorem folner_regular (S : Finset G) (h1 : 1 ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hno : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G,
      (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (b : G → ℓ²(G,ℝ)) (hb : Cocycle (regular G) b)
    (hh : ∑ s ∈ S, b s = 0) : ∀ a : G, b a = 0 :=
  folner_leftRegular S h1 hsym hgen hno b hb hh

end Burnside
end

/-! ## BurnsideCocycles/Gap.lean -/
section
/-! Spectral gap and closedness of regular coboundaries from vertex expansion. -/


namespace Burnside
open scoped ENNReal lp Topology Pointwise
open Filter Finset

variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset G}

omit [Group G] [DecidableEq G] in
private theorem norm_sq_fin (f : ℓ²(G,E)) (A : Finset G) (hf : ∀ i ∉ A, f i = 0) :
    ‖f‖ ^ 2 = ∑ i ∈ A, ‖f i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_eq_sum (s := A)]
  · simp only [real_inner_self_eq_norm_sq]
  · intro i hi
    simp [hf i hi]

private theorem mean_energy (hs : S.Nonempty) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (f : ℓ²(G,E)) (A : Finset G) (hf : ∀ i ∉ A, f i = 0) :
    ‖(S.card : ℝ)⁻¹ • ∑ s ∈ S, leftRegular G E s f‖ ^ 2 ≤
      (1 - δ^2 / ((1+δ) * S.card)) * ‖f‖ ^ 2 := by
  have hoff : ∀ y ∉ S * A, ∀ s ∈ S, f (s⁻¹ * y) = 0 := by
    intro y hy s hs
    exact hf _ (fun h => hy (by simpa only [mul_inv_cancel_left] using mul_mem_mul hs h))
  rw [norm_sq_fin f A hf, norm_sq_fin _ (S * A)]
  · refine le_trans ?_ (energy_step hs hd he (fun i => ‖f i‖) (A := A) ?_)
    · refine sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simp only [walk, lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, Finset.sum_apply,
        leftRegular_apply, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    · intro i hi
      by_contra hn
      exact hi (by simp [hf i hn])
  · intro y hy
    simp only [lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, Finset.sum_apply,
      leftRegular_apply, Finset.sum_eq_zero (hoff y hy), smul_zero]

/-- Uniform displacement bound for all multiplicities of the left regular
representation. Finite support is removed by Hilbert-space approximation. -/
theorem regular_gap (hs : S.Nonempty) (hexp : Expands S) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ f : ℓ²(G,E), κ * ‖f‖ ≤ ∑ s ∈ S, ‖f - leftRegular G E s f‖ := by
  obtain ⟨ε, hε, he⟩ := hexp
  let δ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ) := by
    rwa [show 1+2*δ = 1+ε by dsimp [δ]; ring]
  let ρ := max 0 (1 - δ^2 / ((1+δ) * (S.card : ℝ)))
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hr : 0 ≤ ρ := le_max_left _ _
  have hr' : ρ < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
  have hsqrt : Real.sqrt ρ < 1 := (Real.sqrt_lt hr zero_le_one).mpr (by simpa using hr')
  refine ⟨S.card * (1 - Real.sqrt ρ), mul_pos hc (sub_pos.mpr hsqrt), fun f => ?_⟩
  let M := fun v : ℓ²(G,E) => (S.card : ℝ)⁻¹ • ∑ s ∈ S, leftRegular G E s v
  let u := fun A : Finset G => ∑ i ∈ A, lp.single (E := fun _ => E) 2 i (f i)
  have hu : Tendsto u atTop (𝓝 f) := lp.hasSum_single ENNReal.ofNat_ne_top f
  have hm : Tendsto (fun A => M (u A)) atTop (𝓝 (M f)) := by
    exact (tendsto_finsetSum S (fun s _ =>
      ((leftRegular G E s).continuous.tendsto f).comp hu)).const_smul _
  have hb : ‖M f‖ ^ 2 ≤ ρ * ‖f‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto' (hm.norm.pow 2) ((hu.norm.pow 2).const_mul ρ) (fun A => ?_)
    refine (mean_energy hs hd he' (u A) A ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    intro i hi
    dsimp [u]
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [lp.single_apply, Pi.single_eq_of_ne (show i ≠ j by rintro rfl; exact hi hj)]
  have hnorm := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_mul hr, Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hmove : (S.card : ℝ) • (f - M f) = ∑ s ∈ S, (f - leftRegular G E s f) := by
    rw [smul_sub, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [M]
    rw [smul_inv_smul₀ hc.ne']
  have htri := norm_sum_le S (fun s => f - leftRegular G E s f)
  rw [← hmove, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at htri
  apply le_trans _ htri
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith [norm_le_norm_sub_add f (M f)]

omit [DecidableEq G] in
/-- Uniform displacement on a finite set upgrades all almost inner cocycles to
inner ones. The approximants are indexed by finite tests and accuracy. -/
theorem inner_of_gap [CompleteSpace E] {π : Rep G E} {b : G → E}
    (hgap : ∃ κ : ℝ, 0 < κ ∧ ∀ f : E, κ * ‖f‖ ≤ ∑ s ∈ S, ‖f - π s f‖)
    (ha : AlmostInner π b) : IsInner π b := by
  classical
  obtain ⟨κ, hκ, hgap⟩ := hgap
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv using fun i : Finset G × ℕ => ha i.1 (δ i.2) (by dsimp [δ]; positivity)
  have hvC : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    have ht : Tendsto (fun n => (S.card : ℝ) * (δ n + δ n)) atTop (𝓝 0) := by
      simpa using (hd.add hd).const_mul (S.card : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (mul_pos hκ hε)))
    refine ⟨(S, N), fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ hκ.le
    refine (hgap _).trans_lt ?_
    have hstep (s : G) (hs : s ∈ S) :
        ‖(v i - v j) - π s (v i - v j)‖ ≤ δ i.2 + δ j.2 := by
      have h := norm_sub_le (b s - (v i - π s (v i))) (b s - (v j - π s (v j)))
      rw [← norm_neg, map_sub, show -(v i - v j - (π s (v i) - π s (v j))) =
        (b s - (v i - π s (v i))) - (b s - (v j - π s (v j))) by abel]
      exact h.trans (add_le_add (hv i s (hi.1 hs)).le (hv j s (hj.1 hs)).le)
    refine (Finset.sum_le_sum hstep).trans_lt ?_
    rw [sum_const, nsmul_eq_mul]
    linarith [hN i.2 hi.2, hN j.2 hj.2]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hvC
  refine ⟨p, fun g => ?_⟩
  have hb : Tendsto (fun i => v i - π g (v i)) atTop (𝓝 (b g)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hε))
    refine eventually_atTop.2 ⟨({g}, N), fun i hi => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (hv i g (hi.1 (Finset.mem_singleton_self g))).trans (hN i.2 hi.2)
  exact tendsto_nhds_unique hb (hp.sub (((π g).continuous.tendsto p).comp hp))

/-- Expansion closes the space of coboundaries for every Hilbert multiplicity. -/
theorem expanding_inner [CompleteSpace E] (he : Expands S)
    {b : G → ℓ²(G,E)} (ha : AlmostInner (leftRegular G E) b) :
    IsInner (leftRegular G E) b := by
  have hs : S.Nonempty := by
    by_contra hn
    obtain ⟨ε, hε, h⟩ := he
    have hz := h {1}
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hz
    linarith
  exact inner_of_gap (regular_gap hs he) ha

end Burnside
end

/-! ## BurnsideCocycles/Fixed.lean -/
section
/-! # The bounded-orbit fixed point theorem in a real Hilbert space

The parallelogram law forces a minimizing sequence of centers for enclosing
balls to be Cauchy. The unique minimizing center is fixed by the action.
-/

namespace Burnside
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonempty bounded family has a unique center at its least squared radius. -/
theorem enclosing_center [CompleteSpace E] {ι : Type*} (i₀ : ι) (f : ι → E) {C : ℝ}
    (h : ∀ i, ‖f i‖ ≤ C) :
    ∃ r : ℝ, r ≤ C ^ 2 ∧ ∃! v : E, ∀ i, ‖v - f i‖ ^ 2 ≤ r := by
  let S : Set ℝ := {r | ∃ v : E, ∀ i, ‖v - f i‖ ^ 2 ≤ r}
  have hC : 0 ≤ C := (norm_nonneg _).trans (h i₀)
  have hc : C ^ 2 ∈ S := by
    refine ⟨0, fun i => ?_⟩
    rw [zero_sub, norm_neg]
    exact (sq_le_sq₀ (norm_nonneg _) hC).2 (h i)
  have hl : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨v, hv⟩
    exact (sq_nonneg _).trans (hv i₀)
  have gap (v w : E) (r s : ℝ)
      (hv : ∀ i, ‖v - f i‖ ^ 2 ≤ r) (hw : ∀ i, ‖w - f i‖ ^ 2 ≤ s) :
      ‖v - w‖ ^ 2 ≤ 2 * r + 2 * s - 4 * sInf S := by
    have hm : (2 * r + 2 * s - ‖v - w‖ ^ 2) / 4 ∈ S := by
      refine ⟨(1 / 2 : ℝ) • (v + w), fun i => ?_⟩
      have hp := parallelogram_law_with_norm ℝ (v - f i) (w - f i)
      rw [show v - f i + (w - f i) =
              (2 : ℝ) • ((1 / 2 : ℝ) • (v + w) - f i) by module,
          sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp
      linarith [hv i, hw i]
    linarith [csInf_le hl hm]
  obtain ⟨r, _, hr, hS⟩ := exists_seq_tendsto_sInf (Set.nonempty_of_mem hc) hl
  change ∀ n, ∃ v : E, ∀ i, ‖v - f i‖ ^ 2 ≤ r n at hS
  choose v hv using hS
  have hcau : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have he : sInf S < sInf S + ε ^ 2 / 4 := lt_add_of_pos_right _ (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds he))
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    linarith [gap _ _ _ _ (hv n) (hv m), hN n hn, hN m hm]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  have hx' (i : ι) : ‖x - f i‖ ^ 2 ≤ sInf S :=
    le_of_tendsto_of_tendsto' ((hx.sub tendsto_const_nhds).norm.pow 2) hr (fun n => hv n i)
  refine ⟨sInf S, csInf_le hl hc, x, hx', fun y hy => ?_⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith [gap y x _ _ hy hx', sq_nonneg ‖y - x‖]

variable {G : Type*} [Group G] [CompleteSpace E] {π : Rep G E} {b : G → E}

/-- An affine isometric action with bounded orbit of zero has a fixed point
within the same radius of zero. -/
theorem bounded_inner_radius (hb : Cocycle π b) {C : ℝ} (h : ∀ g, ‖b g‖ ≤ C) :
    ∃ v : E, ‖v‖ ≤ C ∧ ∀ g, b g = v - π g v := by
  obtain ⟨r, hr, v, hv, hu⟩ := enclosing_center (1 : G) b h
  have h1 : b 1 = 0 := by
    have he := hb 1 1
    simp at he
    exact he
  refine ⟨v, ?_, fun g => ?_⟩
  · have hv1 := (hv 1).trans hr
    rw [h1, sub_zero] at hv1
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (h 1))).1 hv1
  · apply eq_sub_iff_add_eq.mpr
    apply hu
    intro i
    obtain ⟨j, rfl⟩ := (Group.mulLeft_bijective g).surjective i
    rw [hb g j, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hv j

/-- Bounded cocycles in a real Hilbert space are inner. -/
theorem bounded_inner (hb : Cocycle π b) {C : ℝ} (h : ∀ g, ‖b g‖ ≤ C) : IsInner π b := by
  obtain ⟨v, _, hv⟩ := bounded_inner_radius hb h
  exact ⟨v, hv⟩

end Burnside
end

/-! ## BurnsideCocycles/BoundedProper.lean -/
section
namespace Burnside
open Filter Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

theorem cofinite_commute (hb : Cocycle π b) (hmix : Mixing π) {C : ℝ} (hc : 0 ≤ C)
    (v : E) (hv : 2*C < ‖v‖) (h : G) (hh : ⟪π h v, v⟫ < 0) :
    ∀ᶠ g : G in cofinite, ‖b g - v‖ ≤ C → h*g ≠ g*h := by
  let z := b h + π h v - v
  have large : (2*C)^2 < ‖z‖^2 + ‖b h‖^2 := by
    have hpar : 0 ≤ ‖z + b h‖^2 := sq_nonneg _
    rw [norm_add_sq_real] at hpar
    have hdiff := norm_sub_sq_real z (b h)
    rw [show z - b h = π h v - v by unfold z; abel, norm_sub_sq_real,
        LinearIsometryEquiv.norm_map] at hdiff
    nlinarith [sq_lt_sq₀ (by positivity : 0 ≤ 2*C) (norm_nonneg v) |>.mpr hv]
  have lt : 0 < (‖z‖^2 + ‖b h‖^2 - (2*C)^2)/2 := by linarith
  filter_upwards [(hmix (b h) z).eventually_lt_const lt] with g hg hC hcomm
  have eq : π g (b h) - z = π h (b g - v) - (b g - v) := by
    have step := hb h g
    rw [hcomm, hb] at step
    unfold z
    rw [map_sub]
    calc
      _ = (b g + π g (b h)) - (b h + π h v) - (b g - v) := by abel
      _ = _ := by rw [step]; abel
  have bd : ‖π g (b h) - z‖ ≤ 2*C := by
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith
  have sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bd
  rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map] at sq
  linarith

theorem cofinite_angles (hb : Cocycle π b) (hmix : Mixing π) {C : ℝ} (hc : 0 ≤ C)
    (v : E) (hv : 2*C < ‖v‖) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : G in cofinite, ‖b g - v‖ ≤ C → ∀ i : ℕ, -ε ≤ ⟪π (g^i) v, v⟫ := by
  have bad : {h : G | ¬ -ε < ⟪π h v, v⟫}.Finite :=
    eventually_cofinite.mp ((hmix v v).eventually_const_lt (neg_lt_zero.mpr he))
  have hall : ∀ᶠ g : G in cofinite, ∀ h ∈ {h : G | ¬ -ε < ⟪π h v, v⟫},
      ‖b g - v‖ ≤ C → h * g ≠ g * h :=
    bad.eventually_all.mpr fun h hh =>
      cofinite_commute hb hmix hc v hv h ((le_of_not_gt hh).trans_lt (neg_lt_zero.mpr he))
  filter_upwards [hall] with g hg hC i
  exact le_of_not_gt fun hlt =>
    hg (g^i) (not_lt.mpr hlt.le) hC (Commute.refl g |>.pow_left i)

theorem cyclic_error (hb : Cocycle π b) {g : G} {m : ℕ} (hm : g ^ m = 1)
    {C : ℝ} {v : E} (hC : ‖b g - v‖ ≤ C) :
    (∑ i ∈ range m, ⟪π (g^i) v, v⟫) ≤ (m : ℝ) * C * ‖v‖ := by
  have hnorm : ‖∑ i ∈ range m, π (g^i) v‖ ≤ (m : ℝ) * C := by
    have eq : (∑ i ∈ range m, π (g^i) (v - b g)) = ∑ i ∈ range m, π (g^i) v := by
      simp only [map_sub, sum_sub_distrib, cyclic_sum hb hm, sub_zero]
    rw [← eq]
    refine (norm_sum_le _ _).trans ?_
    have q := (range m).sum_le_card_nsmul (fun i => ‖π (g^i) (v - b g)‖) C
      (fun i _ => by rw [LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hC)
    simpa [nsmul_eq_mul] using q
  rw [← sum_inner]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))

theorem bounded_of_infinite_ball (hb : Cocycle π b) (hmix : Mixing π)
    {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) {C : ℝ}
    (hi : {d : G | ‖b d‖ ≤ C}.Infinite) (a : G) :
    ‖b a‖ ≤ max 2 (m : ℝ) * C := by
  obtain ⟨d,hd⟩ := hi.nonempty
  have hc : 0 ≤ C := (norm_nonneg _).trans hd
  by_contra! h
  have hv : 2*C < ‖b a‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hc) h
  have hbig : (m : ℝ)*C < ‖b a‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hc) h
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hgap : 0 < ‖b a‖^2 - (m:ℝ)*C*‖b a‖ := by
    nlinarith [mul_lt_mul_of_pos_right hbig (by linarith : 0 < ‖b a‖)]
  let ε := (‖b a‖^2 - (m:ℝ)*C*‖b a‖) / (2*m)
  have he : 0 < ε := div_pos hgap (by positivity)
  have inf : {g : G | ‖b g - b a‖ ≤ C}.Infinite := by
    refine (hi.image (f := fun d => a*d) (mul_right_injective a).injOn).mono ?_
    rintro _ ⟨u,hu,rfl⟩
    change ‖b (a*u) - b a‖ ≤ C
    simpa [hb a u] using (show ‖b u‖ ≤ C from hu)
  obtain ⟨g, hg, ha⟩ := (inf.frequently_cofinite.and_eventually
    (cofinite_angles hb hmix hc (b a) hv he)).exists
  have hlim := cyclic_error hb (hexp g) (show ‖b g - b a‖ ≤ C from hg)
  have hsum := Finset.single_le_sum (s := range m)
    (f := fun i => ⟪π (g^i) (b a), b a⟫ + ε)
    (fun i _ => by linarith [ha hg i]) (mem_range.mpr hm)
  simp only [pow_zero, map_one, show (1 : E ≃ₗᵢ[ℝ] E) (b a) = b a from rfl, real_inner_self_eq_norm_sq,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have heq : ε * (2*(m:ℝ)) = ‖b a‖^2 - (m:ℝ)*C*‖b a‖ :=
    div_mul_cancel₀ _ (by positivity)
  linarith

theorem bounded_or_proper [CompleteSpace E] {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (hmix : Mixing π) (hb : Cocycle π b) :
    IsInner π b ∨ Proper b := by
  by_cases hp : Proper b
  · exact Or.inr hp
  unfold Proper at hp
  push Not at hp
  obtain ⟨C,hC⟩ := hp
  exact Or.inl (bounded_inner hb (bounded_of_infinite_ball hb hmix hm hexp hC))
end Burnside
end

/-! ## BurnsideCocycles/Powers.lean -/
section
/-! # Prime power-map bijections and symmetric generating sets -/

namespace Burnside

/-- A common power inverse works on the whole group. No commutativity is used. -/
theorem bijective_pow_coprime {G : Type*} [Group G] {p i : ℕ} (hp : 1 < p)
    (hexp : ∀ g : G, g ^ p = 1) (hi : i.Coprime p) :
    Function.Bijective (fun g : G => g ^ i) := by
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hi hp
  have inv (g : G) : (g ^ i) ^ m = g := by
    rw [← pow_mul, pow_eq_pow_mod (i * m) (hexp g), hm, pow_one]
  refine ⟨Function.LeftInverse.injective (g := fun g : G => g ^ m) inv, ?_⟩
  intro g
  exact ⟨g ^ m, by simpa only [← pow_mul, Nat.mul_comm m i] using inv g⟩

theorem injective_pow_prime {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ g : G, g ^ p = 1) {i : ℕ} (hi : 0 < i) (hip : i < p) :
    Function.Injective (fun g : G => g ^ i) :=
  (bijective_pow_coprime hp.one_lt hexp
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hip)).symm).injective

/-- Every finitely generated group admits a symmetric set of steps with a loop. -/
theorem exists_symmetric_generators (G : Type*) [Group G] [Group.FG G] :
    ∃ S : Finset G, 1 ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (↑S : Set G) = ⊤ := by
  classical
  obtain ⟨_, T, _, ht⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  let S := insert 1 (T ∪ T.image Inv.inv)
  refine ⟨S, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rw [inv_one]; exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp hs with hs | hs
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv hs)
    obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_union_left _ (by simpa using ht')
  · apply top_unique
    rw [← ht]
    exact Subgroup.closure_mono (fun _ hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))

end Burnside
end

/-! ## BurnsideCocycles/Harmonic.lean -/
section
/-!
A harmonic cocycle in the closure of the coboundaries must be zero.
This identifies the harmonic representative from Reduced.lean uniquely.
-/


namespace Burnside
open Filter
open scoped RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b c : G → E} {S : Finset G}

theorem AlmostInner.sub (hb : AlmostInner π b) (hc : AlmostInner π c) :
    AlmostInner π (b-c) := by
  intro K ε hε
  obtain ⟨v, hv⟩ := hb K (ε/2) (half_pos hε)
  obtain ⟨w, hw⟩ := hc K (ε/2) (half_pos hε)
  refine ⟨v-w, fun g hg => ?_⟩
  rw [Pi.sub_apply, map_sub,
    show b g - c g - (v - w - (π g v - π g w)) =
       (b g - (v - π g v)) - (c g - (w - π g w)) by abel]
  exact lt_of_le_of_lt (norm_sub_le _ _) ((add_lt_add (hv g hg) (hw g hg)).trans_eq (add_halves ε))

private theorem inv_val (hb : Cocycle π b) (g : G) : b g⁻¹ = -(π g⁻¹ (b g)) := by
  have h1 := hb 1 1
  simp at h1
  exact eq_neg_of_add_eq_zero_left (by rw [← hb, inv_mul_cancel, h1])

/-- Orthogonality to every coboundary follows from harmonicity. -/
theorem harmonic_orthogonal (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hb : Cocycle π b) (h : ∑ s ∈ S, b s = 0) (v : E) :
    ∑ s ∈ S, ⟪v - π s v, b s⟫ = 0 := by
  have hi (s : G) : ⟪π s v, b s⟫ = -⟪v, b s⁻¹⟫ := by
    rw [inv_val hb, inner_neg_right, neg_neg, LinearIsometryEquiv.inner_map_eq_flip]
    rw [map_inv]
    rfl
  have hperm : ∑ s ∈ S, ⟪v, b s⁻¹⟫ = ∑ s ∈ S, ⟪v, b s⟫ :=
    Finset.sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) hsym hsym
      (fun s _ => inv_inv s) (fun s _ => inv_inv s) (fun _ _ => rfl)
  simp_rw [inner_sub_left, hi, sub_neg_eq_add, Finset.sum_add_distrib, hperm, ← inner_sum,
    h, inner_zero_right, add_zero]

/-- A harmonic cocycle in the closure of the coboundaries is zero. -/
theorem harmonic_almostInner_zero (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (h : ∑ s ∈ S, b s = 0) (ha : AlmostInner π b) :
    ∀ g, b g = 0 := by
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v hv using fun n => ha S (u n) (hu n)
  have he (s : G) (hs : s ∈ S) :
      Tendsto (fun n => v n - π s (v n)) atTop (𝓝 (b s)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => norm_nonneg _) (fun n => ?_)
    rw [norm_sub_rev]
    exact (hv n s hs).le
  have hz : ∑ s ∈ S, ⟪b s, b s⟫ = 0 := by
    have hh := tendsto_finsetSum S (fun s hs =>
      (he s hs).inner (𝕜 := ℝ) (tendsto_const_nhds (x := b s)))
    simp_rw [harmonic_orthogonal hsym hb h] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp hz
  intro g
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hs => exact inner_self_eq_zero.mp (hzero g hs)
  | one => simpa using hb 1 1
  | mul x y _ _ hx hy => rw [hb, hx, hy, map_zero, add_zero]
  | inv x _ hx => rw [inv_val hb, hx, map_zero, neg_zero]

/-- Exactly one harmonic cocycle in each reduced cohomology class. -/
theorem existsUnique_harmonic [CompleteSpace E] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) :
    ∃! c : G → E, Cocycle π c ∧ ∑ s ∈ S, c s = 0 ∧ AlmostInner π (b-c) := by
  obtain ⟨c, hc, hsc, hac⟩ := exists_harmonic S hsym hgen hb
  refine ⟨c, ⟨hc, hsc, hac⟩, ?_⟩
  rintro d ⟨hd, hsd, had⟩
  have hdc : Cocycle π (d-c) := by
    intro g k
    simp only [Pi.sub_apply, hd g k, hc g k, map_sub]
    abel
  have hsa : ∑ s ∈ S, (d-c) s = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsd, hsc, sub_self]
  have ha := hac.sub had
  rw [sub_sub_sub_cancel_left] at ha
  exact sub_eq_zero.mp (funext (harmonic_almostInner_zero S hsym hgen hdc hsa ha))

end Burnside
end

/-! ## BurnsideCocycles/Restriction.lean -/
section
/-! # Restriction to finitely generated subgroups

A harmonic cocycle in the restriction of the regular representation is
harmonic on every orbit. Applying reduced vanishing on each orbit and
then taking harmonic representatives avoids any choice of coset representatives.
-/


namespace Burnside

open scoped ENNReal lp
universe u v
variable {G : Type u} [Group G] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restrict a square-summable vector to one orbit Ht. -/
private def orbitMap (H : Subgroup G) (t : G) : ℓ²(G,E) →ₗ[ℝ] ℓ²(H,E) where
  toFun x := ⟨fun i => x (i.val * t), by
    have hpos : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
    refine (memℓp_gen_iff hpos).mpr ?_
    have hi : Function.Injective (fun i : H => i.val * t) :=
      fun _ _ he => Subtype.ext (mul_right_cancel he)
    exact ((lp.memℓp x).summable hpos).comp_injective hi⟩
  map_add' _ _ := by apply lp.ext; rfl
  map_smul' _ _ := by apply lp.ext; rfl

variable [CompleteSpace E]

/-- Reduced vanishing for the regular representation on a finitely generated
subgroup implies reduced vanishing for the restriction of the whole group's
regular representation to that subgroup. -/
theorem almostInner_restrict (H : Subgroup G) [Group.FG H]
    (hH : ∀ c : H → ℓ²(H,E), Cocycle (leftRegular H E) c → AlmostInner (leftRegular H E) c)
    {b : H → ℓ²(G,E)} (hb : Cocycle ((leftRegular G E).comp H.subtype) b) :
    AlmostInner ((leftRegular G E).comp H.subtype) b := by
  obtain ⟨S, _, hsym, hgen⟩ := exists_symmetric_generators H
  refine almostInner_of_harmonic S hsym hgen ?_ hb
  intro c hc hsum g
  apply lp.ext
  funext t
  let L : ℓ²(G,E) →ₗ[ℝ] ℓ²(H,E) := orbitMap H t
  have hc' : Cocycle (leftRegular H E) (fun x => L (c x)) := by
    intro x y
    dsimp only
    rw [hc, map_add]
    congr 1
    apply lp.ext
    funext j
    change c y ((x : G)⁻¹ * ((j : G) * t)) = c y (((x : G)⁻¹ * (j : G)) * t)
    rw [mul_assoc]
  have hs : ∑ x ∈ S, L (c x) = 0 := by rw [← map_sum, hsum, map_zero]
  have hz := harmonic_almostInner_zero S hsym hgen hc' hs (hH _ hc') g
  have ht := congrArg (fun z : ℓ²(H,E) => z 1) hz
  change c g (1 * t) = 0 at ht
  rw [one_mul] at ht
  exact ht

/-- A local-to-global principle for reduced regular cohomology. Neither the
ambient group nor the multiplicity space is assumed countable. -/
theorem almostInner_of_fg_subgroups
    (hloc : ∀ H : Subgroup G, Group.FG H → ∀ c : H → ℓ²(H,E),
      Cocycle (leftRegular H E) c → AlmostInner (leftRegular H E) c)
    {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b) :
    AlmostInner (leftRegular G E) b := by
  classical
  intro T ε hε
  let H := Subgroup.closure (↑T : Set G)
  have hfg : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr
    ((Subgroup.fg_iff H).mpr ⟨↑T, rfl, T.finite_toSet⟩)
  let c : H → ℓ²(G,E) := fun x => b x.val
  have hc : Cocycle ((leftRegular G E).comp H.subtype) c :=
    fun x y => hb x.val y.val
  let liftT : T → H := fun x => ⟨x.val, Subgroup.subset_closure x.property⟩
  obtain ⟨v, hv⟩ := almostInner_restrict H (hloc H hfg) hc
    (T.attach.image liftT) ε hε
  refine ⟨v, fun g hg => ?_⟩
  exact hv (liftT ⟨g, hg⟩) (Finset.mem_image_of_mem _ (T.mem_attach _))

/-- The restriction principle for a law of bounded exponent. -/
theorem almostInner_of_exponent_fg {p : ℕ}
    (hfg : ∀ (H : Type u) [Group H] [Group.FG H], (∀ h : H, h ^ p = 1) →
      ∀ c : H → ℓ²(H,E), Cocycle (leftRegular H E) c → AlmostInner (leftRegular H E) c)
    (hexp : ∀ g : G, g ^ p = 1) {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b) :
    AlmostInner (leftRegular G E) b := by
  refine almostInner_of_fg_subgroups ?_ hb
  intro H hH
  exact hfg H (fun x => Subtype.ext (by rw [Subgroup.coe_pow, hexp]; rfl))

end Burnside
end

/-! ## BurnsideCocycles/Vanishing.lean -/
section
/-! Vanishing of reduced first cohomology for regular Hilbert coefficients. -/

namespace Burnside
open Finset
open scoped lp RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : G → ℓ²(G,E)} {m : ℕ}

section Local
variable [DecidableEq G] {S : Finset G}

/-- Expansion and properness force each coordinate of a harmonic cocycle to vanish. -/
theorem coordinate_zero (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (he : Expands S) (hb : Cocycle (leftRegular G E) b)
    (hh : ∑ s ∈ S, b s = 0) (hproper : Proper b)
    (a x : G) (v : E) : ⟪b a, lp.single 2 x v⟫ = 0 := by
  have hc := proper_conj_expands h1 hsym hgen he hb hproper
  obtain ⟨ρ,hρ,hr,hd⟩ := conj_heat_decay h1 hc (fun s _ h => conj_class_infinite s h)
  obtain ⟨t, ht, ht', L, hL, hw⟩ := diffuse_of_conj_heat hb h1 hh hρ hr hd
  refine squeeze_geometric (B := ‖b a‖) (L := 2*L) (C := ‖v‖) m ht ht' ?_
  intro n
  obtain ⟨A,p,hp,hp1,hsmall,hz,hlen⟩ := hw (2*n)
  have bd : ∀ u ∈ A, ‖b u‖ ≤ (n:ℝ)*(2*L) := by
    intro u hu
    refine (hlen u hu).trans_eq ?_
    push_cast
    ring
  have hpw (h : G) (hi : (Set.range (fun z : G => z*h*z⁻¹)).Infinite) (y : G) :
      ∑ u ∈ A, (if u*h*u⁻¹=y then p u else 0) ≤ (t^n)^2 := by
    rw [← pow_mul, Nat.mul_comm]
    exact hsmall h hi y
  refine rectangle_bound hb hp hp1 hz a (lp.single 2 x v) bd (by positivity)
    (by positivity) hm r (fun w => r_positive hm (hexp w)) (fun w => r_le hm (hexp w))
    (fun u w => harmonic_split_sum S hsym hgen hb hh u w hm (hexp _)) ?_ ?_
  · intro i hi _ u _
    let D := fun z : G => i < r (a*u*z⁻¹*1)
    have hat := power_atom_inv A p hp (sq_nonneg (t^n)) hpw (a*u) 1 i D
      (fun z h => r_infinite hi h)
    have k := atom_bound (fun z => (((a*u)*z⁻¹*1)^i)⁻¹) D (show 0 ≤ t^n by positivity)
      hp hp1 hat x v
    simpa only [D, mul_one, mask, mul_comm (t^n)] using k
  · intro i hi _ y _
    let D := fun z : G => i < r (a*z*y⁻¹)
    have hat := power_atom A p hp (sq_nonneg (t^n)) hpw a y⁻¹ i D
      (fun z h => r_infinite hi h)
    have k := atom_bound (fun z => ((a*z*y⁻¹)^i)⁻¹) D (show 0 ≤ t^n by positivity)
      hp hp1 hat x v
    simpa only [D, mask, mul_comm (t^n)] using k

theorem harmonic_regular_zero [CompleteSpace E] (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle (leftRegular G E) b) (hh : ∑ s ∈ S, b s = 0) :
    ∀ a : G, b a = 0 := by
  by_cases he : Expands S
  · rcases bounded_or_proper hm hexp (leftRegular_mixing G E) hb with ⟨v,hv⟩|hp
    · refine harmonic_almostInner_zero S hsym hgen hb hh ?_
      intro K ε hε
      exact ⟨v, fun g _ => by simpa [hv] using hε⟩
    · exact fun a => delta_separates (coordinate_zero hm hexp h1 hsym hgen he hb hh hp a)
  · exact folner_leftRegular S h1 hsym hgen he b hb hh

theorem regular_inner_of_expands [CompleteSpace E] (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S)
    (hb : Cocycle (leftRegular G E) b) : IsInner (leftRegular G E) b := by
  apply expanding_inner he
  exact almostInner_of_harmonic S hsym hgen
    (fun _ => harmonic_regular_zero hm hexp h1 hsym hgen) hb

end Local

/-- No cardinality, generation, amenability, or prime-exponent assumption. -/
theorem regular_almostInner [CompleteSpace E] (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (hb : Cocycle (leftRegular G E) b) :
    AlmostInner (leftRegular G E) b := by
  classical
  refine almostInner_of_exponent_fg ?_ hexp hb
  intro H _ _ hpow c hc
  obtain ⟨S,h1,hsym,hgen⟩ := exists_symmetric_generators H
  exact almostInner_of_harmonic S hsym hgen
    (fun _ => harmonic_regular_zero hm hpow h1 hsym hgen) hc

end Burnside
end

/-! ## BurnsideCocycles/FreeBurnside.lean -/
section
/-! # The ordinary free Burnside group
The defining subgroup uses all powers of words in the free group.
No finiteness or residual finiteness enters the definition or its universal property.
-/

namespace Burnside

/-- All defining relators as a normal subgroup of the free group. -/
abbrev powerRelations (r p : ℕ) : Subgroup (FreeGroup (Fin r)) :=
  Subgroup.normalClosure (Set.range (fun w : FreeGroup (Fin r) => w ^ p))

/-- The free Burnside group of rank r and exponent dividing p. -/
abbrev FreeBurnside (r p : ℕ) := FreeGroup (Fin r) ⧸ powerRelations r p

namespace FreeBurnside

/-- The images of the free generators. -/
def gen (r p : ℕ) (i : Fin r) : FreeBurnside r p :=
  QuotientGroup.mk' (powerRelations r p) (FreeGroup.of i)

theorem pow_eq_one (r p : ℕ) (g : FreeBurnside r p) : g ^ p = 1 := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (powerRelations r p) g
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := powerRelations r p) _).mpr
    (Subgroup.subset_normalClosure (Set.mem_range_self w))

theorem closure_gen (r p : ℕ) :
    Subgroup.closure (Set.range (gen r p)) = ⊤ := by
  apply top_unique
  intro g hg
  clear hg
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (powerRelations r p) g
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Subgroup.one_mem _
  | of i => exact Subgroup.subset_closure (Set.mem_range_self (f := gen r p) i)
  | inv_of i h => rw [map_inv]; exact Subgroup.inv_mem _ h
  | mul u v hu hv => rw [map_mul]; exact Subgroup.mul_mem _ hu hv

/-- Every assignment of the generators to a group of exponent dividing p
extends uniquely to a homomorphism. -/
theorem universal (r p : ℕ) {G : Type*} [Group G] (hp : ∀ g : G, g ^ p = 1)
    (f : Fin r → G) : ∃! φ : FreeBurnside r p →* G, ∀ i, φ (gen r p i) = f i := by
  have hk : powerRelations r p ≤ (FreeGroup.lift f).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, hp]
  refine ⟨QuotientGroup.lift (powerRelations r p) (FreeGroup.lift f) hk, ?_, ?_⟩
  · intro i
    exact FreeGroup.lift_apply_of
  · intro ψ hψ
    apply MonoidHom.ext
    intro g
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (powerRelations r p) g
    exact FreeGroup.lift_unique (f := f) (ψ.comp (QuotientGroup.mk' (powerRelations r p))) hψ

private theorem cyclic_power (p : ℕ) (g : Multiplicative (ZMod p)) : g ^ p = 1 := by
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
  rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

/-- Every named generator has order exactly p. -/
theorem orderOf_gen (r p : ℕ) (i : Fin r) : orderOf (gen r p i) = p := by
  obtain ⟨φ, hφ, _⟩ := universal r p (cyclic_power p)
    (fun _ => Multiplicative.ofAdd (1 : ZMod p))
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (pow_eq_one r p _)) ?_
  have hd := orderOf_map_dvd φ (gen r p i)
  rwa [hφ, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at hd

/-- In positive rank the exponent of the quotient is exactly p. -/
theorem exponent_eq (r p : ℕ) (hr : 0 < r) : Monoid.exponent (FreeBurnside r p) = p := by
  refine Nat.dvd_antisymm
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (pow_eq_one r p)) ?_
  have hd := Monoid.order_dvd_exponent (gen r p ⟨0, hr⟩)
  rwa [orderOf_gen] at hd

/-- A symmetric finite generating set containing the identity. -/
theorem exists_generators (r p : ℕ) :
    ∃ S : Finset (FreeBurnside r p), 1 ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
      Subgroup.closure (↑S : Set (FreeBurnside r p)) = ⊤ :=
  exists_symmetric_generators _

end FreeBurnside
end Burnside
end

/-! ## BurnsideCocycles/Trace.lean -/
section
/-! The harmonic projection formula for the first ℓ²-Betti number. -/

namespace Burnside
open scoped lp RealInnerProductSpace
variable {G : Type*} [Group G]

abbrev EdgeSpace (S : Finset G) := PiLp 2 (fun _ : S => ℓ²(G,ℝ))

/-- Generator tuples of regular harmonic cocycles. -/
def harmonicTuples (S : Finset G) : Set (EdgeSpace S) :=
  {z | ∃ b : G → ℓ²(G,ℝ), Cocycle (regular G) b ∧ (∑ s ∈ S, b s) = 0 ∧
    z = WithLp.toLp 2 (fun s : S => b s)}

/-- The projection uses the closed linear span, even for an arbitrary finite set. -/
def harmonicProjection (S : Finset G) : EdgeSpace S →L[ℝ] EdgeSpace S :=
  let V := Submodule.span ℝ (harmonicTuples S)
  have : CompleteSpace V.topologicalClosure :=
    V.isClosed_topologicalClosure.completeSpace_coe
  V.topologicalClosure.starProjection

/-- The diagonal trace at the identity, with one summand per generator.
For a symmetric generating set this is the harmonic formula for β₁⁽²⁾. -/
def harmonicTrace (S : Finset G) : ℝ := by
  classical
  exact ∑ s : S,
    let e : EdgeSpace S := WithLp.toLp 2 (fun t : S =>
      if t = s then lp.single 2 (1 : G) (1 : ℝ) else 0)
    ⟪harmonicProjection S e, e⟫

theorem harmonicProjection_zero {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (S : Finset G) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    harmonicProjection S = 0 := by
  classical
  have hsub : Submodule.span ℝ (harmonicTuples S) ≤ (⊥ : Submodule ℝ (EdgeSpace S)) := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨b, hb, hh, rfl⟩
    have hz : b = 0 := funext (harmonic_regular_zero hm hexp h1 hsym hgen hb hh)
    rw [SetLike.mem_coe, Submodule.mem_bot]
    ext s
    simp [hz]
  have hzero := bot_unique hsub
  ext1 x
  have hmem : harmonicProjection S x ∈ (Submodule.span ℝ (harmonicTuples S)).topologicalClosure := by
    unfold harmonicProjection
    exact Submodule.starProjection_apply_mem _ _
  rw [hzero] at hmem
  change harmonicProjection S x ∈ closure ((⊥ : Submodule ℝ (EdgeSpace S)) : Set (EdgeSpace S)) at hmem
  simpa using hmem

theorem harmonicTrace_zero {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (S : Finset G) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : harmonicTrace S = 0 := by
  classical
  simp [harmonicTrace, harmonicProjection_zero hm hexp S h1 hsym hgen]

/-- A choice of the generator set is internal to the definition. -/
def betaOne (G : Type*) [Group G] [Group.FG G] : ℝ :=
  harmonicTrace (exists_symmetric_generators G).choose

theorem betaOne_zero [Group.FG G] {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) :
    betaOne G = 0 := by
  obtain ⟨h1,hs,hg⟩ := (exists_symmetric_generators G).choose_spec
  exact harmonicTrace_zero hm hexp _ h1 hs hg

theorem betaOne_free (d m : ℕ) (hm : 0 < m) : betaOne (FreeBurnside d m) = 0 :=
  betaOne_zero hm (FreeBurnside.pow_eq_one d m)

theorem betaOne_B25 : betaOne (FreeBurnside 2 5) = 0 :=
  betaOne_free 2 5 (by decide)

end Burnside
end

/-! ## BurnsideCocycles/Decay.lean -/
section
/-! Exponential norm decay for diffuse averages of a summable diagonal test vector. -/

namespace Burnside
open Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E}

private theorem scalar_cut {p x ε : ℝ} {q : ℕ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hε : 0 ≤ ε) (hc : p ≤ ε ^ (q + 1)) :
    p * x ≤ p * ε + ε * x ^ (q + 1) := by
  rcases le_total x ε with h|h
  · exact (mul_le_mul_of_nonneg_left h hp).trans (le_add_of_nonneg_right (by positivity))
  · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε h q) hε
    rw [pow_succ'] at hc
    exact (mul_le_mul_of_nonneg_right (hc.trans h') hx).trans (by
      rw [mul_assoc, ← pow_succ]
      exact le_add_of_nonneg_left (by positivity))

omit [Group G] in
private theorem mean_le {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) {f : G → ℝ} {C : ℝ} (hf : ∀ g ∈ A, f g ≤ C) :
    ∑ g ∈ A, p g * f g ≤ C := by
  calc
    _ ≤ ∑ g ∈ A, p g * C :=
      sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hf g hg) (hp g hg)
    _ = _ := by rw [← sum_mul, ht, one_mul]

private theorem diagonal_bound {ξ : E} {q : ℕ} {M t : ℝ}
    (hm : ∀ F : Finset G, ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M)
    {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (hc : ∀ g ∈ A, p g ≤ (t^2)^(q+1)) {u : G → G} (hu : Function.Injective u) :
    (∑ g ∈ A, p g * ⟪π (u g) ξ, ξ⟫) ≤ (1+M) * t^2 := by
  classical
  have hh := hm (A.image u)
  rw [sum_image hu.injOn] at hh
  calc
    _ ≤ ∑ g ∈ A, (p g * t^2 + t^2 * |⟪π (u g) ξ, ξ⟫| ^ (q + 1)) :=
      sum_le_sum fun g hg => (mul_le_mul_of_nonneg_left (le_abs_self _) (hp g hg)).trans
        (scalar_cut (hp g hg) (abs_nonneg _) (sq_nonneg _) (hc g hg))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ht, ← mul_sum, add_mul, mul_comm M]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

private theorem test_bound {ξ : E} {q : ℕ} {M t : ℝ}
    (hm : ∀ F : Finset G, ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M)
    {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (ht0 : 0 ≤ t) (hc : ∀ g ∈ A, p g ≤ (t^2)^(q+1)) {u : G → G}
    (hu : Function.Injective u) :
    ‖∑ g ∈ A, p g • π (u g) ξ‖ ≤ Real.sqrt (1+M) * t := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hm0 : 0 ≤ M := by simpa using hm ∅
  rw [mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq]
  simp only [inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, ← mul_sum]
  refine mean_le hp ht fun h _ => ?_
  have hi : Function.Injective (fun g => (u h)⁻¹ * u g) :=
    (mul_right_injective (u h)⁻¹).comp hu
  have he (g : G) : ⟪π (u g) ξ, π (u h) ξ⟫ = ⟪π ((u h)⁻¹ * u g) ξ, ξ⟫ := by
    rw [← (π (u h)⁻¹).inner_map_map (π (u g) ξ) (π (u h) ξ), ← rep_mul, ← rep_mul]
    simp
  simp_rw [he]
  exact diagonal_bound hm hp ht hc hi


/-- The diagonal coefficient hypothesis gives a bound uniform over injective
transformations of a probability distribution with exponentially small collisions. -/
theorem moment_decay {ξ : E} (hξ : FiniteMoment π ξ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ) (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) → (∑ g ∈ A, p g) = 1 → (∑ g ∈ A, p g ^2) ≤ ρ^n →
      ∀ f : G → G, Function.Injective f → ‖∑ g ∈ A, p g • π (f g) ξ‖ ≤ C * r^n := by
  obtain ⟨q, hq⟩ := hξ
  let M := ∑' g : G, |⟪π g ξ, ξ⟫| ^ (q + 1)
  have hm (F : Finset G) : ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M :=
    hq.sum_le_tsum F (fun _ _ => by positivity)
  let d := 2 * ((q+1) * 2)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  obtain ⟨r, hrange, hroot⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (f := fun t : ℝ => t^d) (continuous_id.pow d).continuousOn
    (show ρ ∈ Set.Icc ((0:ℝ)^d) (1^d) by simpa [hd] using And.intro hρ hr.le)
  change r^d = ρ at hroot
  have hr0 : 0 ≤ r := hrange.1
  have hr1 : r < 1 := hrange.2.lt_of_ne (by
    intro he
    rw [he, one_pow] at hroot
    exact hr.ne hroot.symm)
  refine ⟨Real.sqrt (1 + M), r, Real.sqrt_nonneg _, hr0, hr1,
    fun n A p hp ht hs f hf => test_bound hm hp ht (pow_nonneg hr0 n) ?_ hf⟩
  intro g hg
  apply (sq_le_sq₀ (hp g hg) (by positivity)).mp
  have hg' := (single_le_sum (f := fun y => p y ^ 2)
    (fun y _ => sq_nonneg (p y)) hg).trans hs
  rwa [← pow_mul, ← pow_mul, pow_right_comm, hroot]

end Burnside
end

/-! ## BurnsideCocycles/Prime.lean -/
section
/-! No assumption that the representation is regular in this module. -/

namespace Burnside
open Filter Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {π : Rep G E} {b : G → E} {S : Finset G} {m : ℕ}

theorem prime_test_zero (hm : m.Prime) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (he : Expands S) (hb : Cocycle π b)
    (hh : ∑ s ∈ S, b s = 0) (a : G) {ξ : E} (hξ : FiniteMoment π ξ) :
    ⟪b a, ξ⟫ = 0 := by
  obtain ⟨ρ,hρ,hr,hd⟩ := heat_decay h1 he
  obtain ⟨L,hL,hw⟩ := diffuse_of_heat hb h1 hh hd
  obtain ⟨C,t,hC,ht,ht',hdec⟩ := moment_decay hξ hρ hr
  refine squeeze_geometric (B := ‖b a‖) (L := L) (C := C) m ht ht' ?_
  intro n
  obtain ⟨A,p,hp,hp1,hsmall,hz,hlen⟩ := hw n
  have hc := hdec n A p hp hp1 hsmall
  refine rectangle_bound hb hp hp1 hz a ξ hlen (by positivity)
    (by positivity) hm.pos (fun _ => m) (fun _ => hm.pos) (fun _ => le_rfl)
    (fun u w => split_sum hb u w (hexp _)) ?_ ?_
  · intro i hi hlt u _
    simp only [mask, ite_eq_left hlt]
    refine hc (fun z => ((a*u*z⁻¹)^i)⁻¹) ?_
    intro z y h
    exact inv_injective (mul_left_cancel (injective_pow_prime hm hexp hi hlt
      (inv_injective h)))
  · intro i hi hlt y _
    simp only [mask, ite_eq_left hlt]
    refine hc (fun u => ((a*u*y⁻¹)^i)⁻¹) ?_
    intro u v h
    exact mul_left_cancel (mul_right_cancel (injective_pow_prime hm hexp hi hlt
      (inv_injective h)))

/-- The diagonal tests can use different positive integer moments. -/
theorem prime_almostInner [CompleteSpace E] (hm : m.Prime)
    (hexp : ∀ g : G, g ^ m = 1) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S)
    (htotal : ∀ w : E, (∀ ξ, FiniteMoment π ξ → ⟪w, ξ⟫ = 0) → w = 0)
    (hb : Cocycle π b) : AlmostInner π b :=
  almostInner_of_harmonic S hsym hgen
    (fun _ hc hh a => htotal _ fun _ => prime_test_zero hm hexp h1 he hc hh a) hb

end Burnside
end

/-! ## BurnsideCocycles/Transfer.lean -/
section
/-!
Scalar coefficient transfer. A single vector whose mixed coefficients with the
generator increments of a harmonic cocycle are square summable yields a harmonic
regular cocycle on the same group. This requires no uniform operator norm.
-/

namespace Burnside
open scoped ENNReal lp RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E} {S : Finset G}

private theorem move_coeff (π : Rep G E) (x g : G) (ξ v : E) :
    ⟪π x ξ, π g v⟫ = ⟪π (g⁻¹ * x) ξ, v⟫ := by
  rw [← (π g⁻¹).inner_map_map (π x ξ) (π g v), map_mul, map_inv]
  change ⟪(π g).symm (π x ξ), (π g).symm (π g v)⟫ = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

private theorem coeff_shift (g : G) {ξ v : E}
    (h : Memℓp (fun x => ⟪π x ξ, v⟫) 2) :
    Memℓp (fun x => ⟪π x ξ, π g v⟫) 2 := by
  simp_rw [move_coeff]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
  exact (memℓp_gen_iff hp).mpr
    ((Equiv.mulLeft g⁻¹).summable_iff.mpr (h.summable hp))

private theorem coeff_propagate (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x => ⟪π x ξ, b s⟫) 2)
    (g : G) : Memℓp (fun x => ⟪π x ξ, b g⟫) 2 := by
  have h1 := hb 1 1
  simp at h1
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hs => exact hξ g hs
  | one =>
    simp_rw [h1, inner_zero_right]
    exact zero_mem_ℓp'
  | mul g h _ _ hg hh =>
    simp_rw [hb g h, inner_add_right]
    exact hg.add (coeff_shift g hh)
  | inv g _ hg =>
    have hi : b g⁻¹ = -(π g⁻¹ (b g)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hb, inv_mul_cancel, h1])
    simp_rw [hi, inner_neg_right]
    exact (coeff_shift g⁻¹ hg).neg

/-- A square-summable row against the generator increments annihilates the
entire harmonic cocycle, whenever all regular harmonic cocycles vanish. -/
theorem harmonic_coeff_zero (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hreg : ∀ c : G → ℓ²(G,ℝ), Cocycle (regular G) c →
      ∑ s ∈ S, c s = 0 → ∀ g, c g = 0)
    (hb : Cocycle π b) (hs : ∑ s ∈ S, b s = 0) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x => ⟪π x ξ, b s⟫) 2) :
    ∀ g x : G, ⟪π x ξ, b g⟫ = 0 := by
  let c : G → ℓ²(G,ℝ) := fun g =>
    ⟨fun x => ⟪π x ξ, b g⟫, coeff_propagate hgen hb hξ g⟩
  have hc : Cocycle (regular G) c := by
    intro g h
    apply lp.ext
    funext x
    change ⟪π x ξ, b (g*h)⟫ = ⟪π x ξ, b g⟫ + ⟪π (g⁻¹*x) ξ, b h⟫
    rw [hb, inner_add_right, move_coeff]
  have hm : ∑ s ∈ S, c s = 0 := by
    apply lp.ext
    funext x
    rw [lp.coeFn_sum, Finset.sum_apply]
    change ∑ s ∈ S, ⟪π x ξ, b s⟫ = (0 : ℝ)
    rw [← inner_sum, hs, inner_zero_right]
  exact fun g x => congrArg (fun z : ℓ²(G,ℝ) => z x) (hreg c hc hm g)

end Burnside
end

/-! ## BurnsideCocycles/Radius.lean -/
section
/-! # The norm at infinity of an inner cocycle with mixing linear part -/
namespace Burnside

open Filter
open scoped Topology RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E} {v : E}

/-- The exact norm at infinity is determined by the distance to the fixed point. -/
theorem inner_norm_tendsto (hm : Mixing π) (hv : ∀ g, b g = v - π g v) :
    Tendsto (fun g => ‖b g‖) cofinite (𝓝 (Real.sqrt 2 * ‖v‖)) := by
  have ht : Tendsto (fun g => ‖b g‖ ^ 2) cofinite (𝓝 (2 * ‖v‖ ^ 2)) := by
    have hc : Tendsto (fun _ : G => ‖v‖ ^ 2) cofinite (𝓝 (‖v‖ ^ 2)) := tendsto_const_nhds
    have hf := (hc.sub ((hm v v).const_mul 2)).add hc
    rw [show ‖v‖ ^ 2 - 2 * (0 : ℝ) + ‖v‖ ^ 2 = 2 * ‖v‖ ^ 2 by ring] at hf
    apply hf.congr'
    exact Eventually.of_forall fun g => by
      dsimp
      rw [hv, norm_sub_sq_real, real_inner_comm (π g v) v, LinearIsometryEquiv.norm_map]
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg _)]
    using ht.sqrt

/-- An affine isometric action with mixing linear part on an infinite group
has at most one fixed point. -/
theorem inner_unique [Infinite G] (hm : Mixing π) (hv : ∀ g, b g = v - π g v)
    {w : E} (hw : ∀ g, b g = w - π g w) : v = w := by
  have hd (g : G) : (0 : E) = (v - w) - π g (v - w) := by
    rw [map_sub]
    calc
      0 = (v - π g v) - (w - π g w) := by rw [← hv, ← hw, sub_self]
      _ = _ := by abel
  have ht := inner_norm_tendsto (b := fun _ => 0) hm hd
  exact sub_eq_zero.mp (by simpa using ht)

/-- If infinitely many displacements have norm at most C, a fixed point in
a mixing action lies within radius C divided by the square root of two. -/
theorem inner_radius (hm : Mixing π) (hv : ∀ g, b g = v - π g v)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) : Real.sqrt 2 * ‖v‖ ≤ C := by
  by_contra! h
  have hf := eventually_cofinite.mp ((inner_norm_tendsto hm hv).eventually_const_lt h)
  exact hC (hf.subset fun g hg => not_lt_of_ge hg)

/-- The global displacement bound from just one infinite sublevel set. -/
theorem inner_uniform (hm : Mixing π) (hi : IsInner π b)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) (g : G) :
    ‖b g‖ ≤ Real.sqrt 2 * C := by
  obtain ⟨v, hv⟩ := hi
  rw [hv]
  calc
    ‖v - π g v‖ ≤ ‖v‖ + ‖π g v‖ := norm_sub_le _ _
    _ = Real.sqrt 2 * (Real.sqrt 2 * ‖v‖) := by
      rw [LinearIsometryEquiv.norm_map, ← mul_assoc, Real.mul_self_sqrt (by norm_num), two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (inner_radius hm hv hC) (Real.sqrt_nonneg _)

end Burnside
end

/-! ## BurnsideCocycles/Golden.lean -/
section
/-! # Exact order-five energy comparisons, by real squares

For an orbit of a vector or an affine point under an isometry of order five,
there are only two squared edge lengths. Completing a square using three
consecutive edges gives the golden-ratio estimates, without spectral theory.
-/

namespace Burnside
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E} {g : G}

private lemma three_edges (x y z : E) (D F : ℝ)
    (hx : ‖x‖ ^ 2 = D) (hy : ‖y‖ ^ 2 = D) (hz : ‖z‖ ^ 2 = D)
    (hxy : ‖x + y‖ ^ 2 = F) (hyz : ‖y + z‖ ^ 2 = F)
    (hxyz : ‖x + y + z‖ ^ 2 = F) (a : ℝ) :
    0 ≤ (1 + 2 * a) * F + (a ^ 2 - 2 * a) * D := by
  have he : ⟪x + y + z, y⟫ = F - D := by
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm y z]
    rw [norm_add_sq_real] at hxy hyz
    linarith
  have hs := sq_nonneg ‖x + y + z + a • y‖
  rw [norm_add_sq_real, hxyz, real_inner_smul_right, he, norm_smul, mul_pow, hy,
    Real.norm_eq_abs, sq_abs] at hs
  linarith

/-- Energy comparison between a displacement and the displacement by its square. -/
theorem golden_energy (hb : Cocycle π b) (hg : g ^ 5 = 1) :
    (3 - Real.sqrt 5) / 2 * ‖b g‖ ^ 2 ≤ ‖b (g ^ 2)‖ ^ 2 ∧
    ‖b (g ^ 2)‖ ^ 2 ≤ (3 + Real.sqrt 5) / 2 * ‖b g‖ ^ 2 := by
  let x := b g
  let y := π g x
  let z := π g y
  have he : x + y = b (g ^ 2) := by rw [pow_two, hb]
  have hf : y + z = π g (b (g ^ 2)) := by rw [← he, map_add]
  have ht : x + y + z = b (g ^ 3) := by
    rw [he, pow_succ g 2, hb, pow_two, map_mul]
    rfl
  have h1 : b 1 = 0 := by
    have hu := hb 1 1
    simp at hu
    exact hu
  have h3 : b (g ^ 3) = -π (g ^ 3) (b (g ^ 2)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hb, ← pow_add, hg, h1]
  have h := three_edges x y z (‖x‖ ^ 2) (‖b (g ^ 2)‖ ^ 2) rfl
    (by simp [y]) (by simp [z, y]) (by rw [he]) (by rw [hf, LinearIsometryEquiv.norm_map])
    (by rw [ht, h3, norm_neg, LinearIsometryEquiv.norm_map])
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  change (3 - Real.sqrt 5) / 2 * ‖x‖ ^ 2 ≤ ‖b (g ^ 2)‖ ^ 2 ∧
    ‖b (g ^ 2)‖ ^ 2 ≤ (3 + Real.sqrt 5) / 2 * ‖x‖ ^ 2
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith [h ((-1 + Real.sqrt 5) / 2), congrArg (· * ‖x‖ ^ 2) hs]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith [h ((-1 - Real.sqrt 5) / 2), congrArg (· * ‖x‖ ^ 2) hs]

private lemma three_vertices (x y z : E) (D F : ℝ)
    (hy : ‖y‖ = ‖x‖) (hz : ‖z‖ = ‖x‖)
    (hxy : ‖x - y‖ ^ 2 = D) (hyz : ‖y - z‖ ^ 2 = D)
    (hxz : ‖x - z‖ ^ 2 = F) (a : ℝ) :
    2 * a * D + F ≤ (2 + a) ^ 2 * ‖x‖ ^ 2 := by
  have he : ⟪x + z, y⟫ = 2 * ‖x‖ ^ 2 - D := by
    rw [inner_add_left, real_inner_comm y z]
    rw [norm_sub_sq_real, hy] at hxy
    rw [norm_sub_sq_real, hy, hz] at hyz
    linarith
  have hs := sq_nonneg ‖x + z + a • y‖
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, he, norm_smul, mul_pow, hy,
    Real.norm_eq_abs, sq_abs, hz] at hs
  rw [norm_sub_sq_real, hz] at hxz
  linarith

/-- Optimal upper bound for a single order-five isometry in terms of its center. -/
theorem golden_point (π : Rep G E) (v : E) (hg : g ^ 5 = 1) :
    ‖v - π g v‖ ^ 2 ≤ (5 + Real.sqrt 5) / 2 * ‖v‖ ^ 2 := by
  let c := fun s : G => v - π s v
  have hc : Cocycle π c := by
    intro s t
    dsimp [c]
    rw [map_mul, map_sub]
    change v - π s (π t v) = _
    abel
  have h := (golden_energy hc hg).1
  dsimp only [c] at h
  have he : ‖π g v - π (g ^ 2) v‖ = ‖v - π g v‖ := by
    rw [pow_two, map_mul]
    change ‖π g v - π g (π g v)‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have htri := three_vertices v (π g v) (π (g ^ 2) v) (‖v - π g v‖ ^ 2)
    (‖v - π (g ^ 2) v‖ ^ 2) (by simp) (by simp) rfl (by rw [he]) rfl
    ((1 + Real.sqrt 5) / 2)
  have hp : 0 < (5 + Real.sqrt 5) / 2 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

/-- The order-five uniform estimate for a mixing coboundary with an infinite sublevel set. -/
theorem golden_uniform (hm : Mixing π) (hi : IsInner π b)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) (hg : g ^ 5 = 1) :
    4 * ‖b g‖ ^ 2 ≤ (5 + Real.sqrt 5) * C ^ 2 := by
  obtain ⟨v, hv⟩ := hi
  have hr := inner_radius hm hv hC
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hs
  rw [hv]
  linarith [golden_point π v hg, mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 5 + Real.sqrt 5)]

end Burnside
end

/-! ## BurnsideCocycles/Sharp.lean -/
section
/-! # Attainment of the order-five radius bound

The regular representation supplies an extremizer on every infinite group
containing an element of order five. Its translating vector is supported on
four powers of this element, so the limiting radius is attained cofinitely.
-/


namespace Burnside
open Filter
open scoped ENNReal lp RealInnerProductSpace
variable {G : Type*} [Group G]

private def atom [DecidableEq G] (g : G) : ℓ²(G,ℝ) := lp.single 2 g 1

private lemma translate_atom [DecidableEq G] (h g : G) :
    regular G h (atom g) = atom (h * g) := by
  apply lp.ext
  funext i
  rw [regular_apply]
  by_cases hi : i = h * g
  · rw [hi, inv_mul_cancel_left]
    simp [atom]
  · have hn : h⁻¹ * i ≠ g := fun t => hi (inv_mul_eq_iff_eq_mul.mp t)
    simp only [atom, lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hi]

private lemma off_support [DecidableEq G] (g : G) (q : ℝ) :
    let v := atom (1 : G) - q • atom g + q • atom (g ^ 2) - atom (g ^ 3)
    ∀ᶠ h : G in cofinite, ⟪regular G h v, v⟫ = 0 := by
  intro v
  have he : ∀ᶠ i : G in cofinite, v i = 0 := by
    filter_upwards [eventually_cofinite_ne 1, eventually_cofinite_ne g,
      eventually_cofinite_ne (g ^ 2), eventually_cofinite_ne (g ^ 3)] with i h₀ h₁ h₂ h₃
    change atom (1 : G) i - q * atom g i + q * atom (g ^ 2) i - atom (g ^ 3) i = 0
    simp [atom, Pi.single_eq_of_ne, h₀, h₁, h₂, h₃]
  have hf (i : G) : ∀ᶠ h : G in cofinite, ⟪regular G h v, atom i⟫ = 0 := by
    have hi : Function.Injective (fun h : G => h⁻¹ * i) := fun _ _ ht =>
      inv_injective (mul_right_cancel ht)
    filter_upwards [hi.tendsto_cofinite.eventually he] with h hh
    rw [atom, lp.inner_single_right, regular_apply, hh, inner_zero_left]
  filter_upwards [hf 1, hf g, hf (g ^ 2), hf (g ^ 3)] with h h₀ h₁ h₂ h₃
  change ⟪regular G h v, atom (1 : G) - q • atom g + q • atom (g ^ 2) - atom (g ^ 3)⟫ = 0
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h₀, h₁, h₂, h₃]
  ring

private lemma extremal_vector [DecidableEq G] {g : G} (hg : g ^ 5 = 1) (hne : g ≠ 1) :
    let q := (1 + Real.sqrt 5) / 2
    let v := atom (1 : G) - q • atom g + q • atom (g ^ 2) - atom (g ^ 3)
    v ≠ 0 ∧ v + q • (regular G g v) + regular G g (regular G g v) = 0 := by
  intro q v
  constructor
  · let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hg' := orderOf_eq_prime hg hne
    have h₂ : (1 : G) ≠ g ^ 2 :=
      (pow_ne_one_of_lt_orderOf (by decide : 2 ≠ 0) (by rw [hg']; decide)).symm
    have h₃ : (1 : G) ≠ g ^ 3 :=
      (pow_ne_one_of_lt_orderOf (by decide : 3 ≠ 0) (by rw [hg']; decide)).symm
    have h : v 1 = 1 := by
      change atom (1 : G) 1 - q * atom g 1 + q * atom (g ^ 2) 1 - atom (g ^ 3) 1 = 1
      simp [atom, Pi.single_eq_of_ne, hne.symm, h₂, h₃]
    intro hv
    simp [hv] at h
  · have hq : q ^ 2 - q - 1 = 0 := by
      unfold q
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have ht (i : ℕ) : regular G g (atom (g ^ i)) = atom (g ^ (i + 1)) := by
      rw [translate_atom, pow_succ']
    have hv : regular G g v = atom g - q • atom (g ^ 2) + q • atom (g ^ 3) - atom (g ^ 4) := by
      unfold v
      rw [map_sub, map_add, map_sub, map_smul, map_smul,
        ht 2, ht 3, translate_atom g g, translate_atom g 1, mul_one, pow_two]
    have hw : regular G g (regular G g v) =
        atom (g ^ 2) - q • atom (g ^ 3) + q • atom (g ^ 4) - atom (1 : G) := by
      rw [hv, map_sub, map_add, map_sub, map_smul, map_smul,
        ht 2, ht 3, ht 4, hg, translate_atom g g, pow_two]
    rw [hw, hv]
    unfold v
    calc
      _ = (q ^ 2 - q - 1) • (atom (g ^ 3) - atom (g ^ 2)) := by module
      _ = 0 := by rw [hq, zero_smul]

private lemma displacement_cocycle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : Rep G E) (x : E) : Cocycle π (fun s => x - π s x) := by
  intro s t
  change x - π (s * t) x = x - π s x + π s (x - π t x)
  rw [map_mul, map_sub]
  change x - π s (π t x) = _
  abel

/-- Equality in the order-five global estimate. The sublevel set may even be cofinite. -/
theorem golden_sharp [Infinite G] {g : G} (hg : g ^ 5 = 1) (hne : g ≠ 1) :
    ∃ (b : G → ℓ²(G,ℝ)) (C : ℝ), 0 < C ∧ Mixing (regular G) ∧ Cocycle (regular G) b ∧
      (∀ᶠ h in cofinite, ‖b h‖ = C) ∧ {h | ‖b h‖ ≤ C}.Infinite ∧
      4 * ‖b g‖ ^ 2 = (5 + Real.sqrt 5) * C ^ 2 := by
  classical
  let q := (1 + Real.sqrt 5) / 2
  let v := atom (1 : G) - q • atom g + q • atom (g ^ 2) - atom (g ^ 3)
  let U := regular G g
  let b := fun h : G => v - regular G h v
  let C := Real.sqrt 2 * ‖v‖
  have hx : v ≠ 0 ∧ v + q • U v + U (U v) = 0 := extremal_vector hg hne
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hx.1
  have hC : 0 < C := by unfold C; positivity
  have hsq : C ^ 2 = 2 * ‖v‖ ^ 2 := by
    unfold C
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have he : ∀ᶠ h in cofinite, ‖b h‖ = C := by
    have hs : ∀ᶠ h in cofinite, ⟪regular G h v, v⟫ = 0 := off_support g q
    filter_upwards [hs] with h hh
    apply (sq_eq_sq₀ (norm_nonneg _) hC.le).mp
    unfold b
    rw [norm_sub_sq_real, real_inner_comm (regular G h v) v, hh, LinearIsometryEquiv.norm_map,
      hsq]
    ring
  refine ⟨b, C, hC, regular_mixing G, ?_, he, ?_, ?_⟩
  · exact displacement_cocycle (regular G) v
  · exact Set.infinite_of_finite_compl (eventually_cofinite.mp (he.mono fun _ h => h.le))
  · have h : ⟪v + q • U v + U (U v), U v⟫ = 0 := by rw [hx.2, inner_zero_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, U.inner_map_map, real_inner_comm v (U v)] at h
    change 4 * ‖v - U v‖ ^ 2 = _
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, hsq]
    unfold q at h
    linarith only [h]

end Burnside
end

/-! ## BurnsideCocycles/SharpExample.lean -/
section
/-! # The bound is attained on the countable direct sum of groups of order five. -/

namespace Burnside
open Filter
open scoped lp

/-- A concrete infinite example independent of the order of the free Burnside group. -/
abbrev FiveSum := Multiplicative (ℕ →₀ ZMod 5)

theorem fiveSum_pow (g : FiveSum) : g ^ 5 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  ext i
  rw [Finsupp.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Finsupp.zero_apply]

theorem golden_sharp_example :
    Countable FiveSum ∧ Infinite FiveSum ∧ (∀ g : FiveSum, g ^ 5 = 1) ∧
    ∃ (g : FiveSum) (b : FiveSum → ℓ²(FiveSum,ℝ)) (C : ℝ), 0 < C ∧
      Mixing (regular FiveSum) ∧ Cocycle (regular FiveSum) b ∧
      (∀ᶠ h in cofinite, ‖b h‖ = C) ∧ {h | ‖b h‖ ≤ C}.Infinite ∧
      4 * ‖b g‖ ^ 2 = (5 + Real.sqrt 5) * C ^ 2 := by
  let f : ℕ → FiveSum := fun n => Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 5))
  have hi : Function.Injective f :=
    Multiplicative.ofAdd.injective.comp (Finsupp.single_left_injective (by decide : (1 : ZMod 5) ≠ 0))
  have : Infinite FiveSum := Infinite.of_injective f hi
  have hc : Countable FiveSum := Multiplicative.toAdd.injective.countable
  refine ⟨hc, this, fiveSum_pow, f 0, golden_sharp (fiveSum_pow (f 0)) ?_⟩
  change Finsupp.single (0 : ℕ) (1 : ZMod 5) ≠ 0
  exact Finsupp.single_ne_zero.mpr (by decide)

end Burnside
end

/-! ## BurnsideCocycles.lean -/
section
/-! # Main theorems and specializations to the ordinary free Burnside group -/

namespace Burnside
open scoped lp RealInnerProductSpace Pointwise
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {π : Rep G E} {b : G → E} {m : ℕ}

/-- The actual quotient of cocycles by the closure of coboundaries is zero. -/
theorem regular_reduced_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) :
    Subsingleton (ReducedH1 (leftRegular G E)) :=
  reducedH1_zero fun _ hb => regular_almostInner hm hexp hb

/-- Scalar regular theorem with the approximation condition written out. -/
theorem regular_approximation (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (c : G → ℓ²(G,ℝ)) (hc : ∀ g h : G, c (g*h) = c g + regular G g (c h)) :
    ∀ K : Finset G, ∀ ε : ℝ, 0 < ε → ∃ v : ℓ²(G,ℝ), ∀ g ∈ K,
      ‖c g - (v - regular G g v)‖ < ε :=
  regular_almostInner (E := ℝ) hm hexp (b := c) hc

/-- The order-five constant is attained in golden_sharp_example. -/
theorem sharp_five (hexp : ∀ g : G, g ^ 5 = 1) (hmix : Mixing π) (hb : Cocycle π b)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) :
    IsInner π b ∧ ∀ g, 4 * ‖b g‖ ^ 2 ≤ (5 + Real.sqrt 5) * C ^ 2 := by
  have hi := bounded_inner hb (bounded_of_infinite_ball hb hmix (by decide : 0 < 5) hexp hC)
  exact ⟨hi, fun g => golden_uniform hmix hi hC (hexp g)⟩

theorem regular_reduced_B25 :
    Subsingleton (ReducedH1 (regular (FreeBurnside 2 5))) :=
  regular_reduced_zero ℝ (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5)

theorem mixing_B25 {π : Rep (FreeBurnside 2 5) E} {c : FreeBurnside 2 5 → E}
    (hmix : Mixing π) (hc : Cocycle π c) : IsInner π c ∨ Proper c :=
  bounded_or_proper (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5) hmix hc

theorem prime_reduced_zero [DecidableEq G] {S : Finset G}
    (hm : m.Prime) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S)
    (htotal : ∀ w : E, (∀ ξ, FiniteMoment π ξ → ⟪w, ξ⟫ = 0) → w = 0) :
    Subsingleton (ReducedH1 π) :=
  reducedH1_zero fun _ hb => prime_almostInner hm hexp h1 hsym hgen he htotal hb

omit [CompleteSpace E] in
theorem square_row_zero [DecidableEq G] {S : Finset G}
    (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x => ⟪π x ξ, b s⟫) 2) :
    ∀ g x : G, ⟪π x ξ, b g⟫ = 0 :=
  harmonic_coeff_zero S hgen (fun _ => harmonic_regular_zero hm hexp h1 hsym hgen) hb hh hξ

/-- No symmetry or generation hypothesis on the expanding finite set. -/
theorem regular_inner_of_finite_expansion [DecidableEq G] {S : Finset G}
    (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) (he : Expands S)
    {c : G → ℓ²(G,E)} (hc : Cocycle (leftRegular G E) c) :
    IsInner (leftRegular G E) c :=
  expanding_inner he (regular_almostInner hm hexp hc)

/-- The complex-valued left regular representation, viewed as a real isometry.
The cocycle law and the topology of approximation do not change under realification. -/
theorem complex_regular_zero (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) :
    Subsingleton (ReducedH1 (leftRegular G ℂ)) :=
  regular_reduced_zero ℂ hm hexp

/-- Either a given regular cocycle has a fixed point, or every finite test
admits nonempty finite sets with arbitrarily small relative growth. -/
theorem regular_fixed_or_folner [DecidableEq G]
    (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) {c : G → ℓ²(G,E)}
    (hc : Cocycle (leftRegular G E) c) :
    IsInner (leftRegular G E) c ∨
      ∀ S : Finset G, ∀ ε : ℝ, 0 < ε → ∃ A : Finset G, A.Nonempty ∧
        ((S * A).card : ℝ) < (1 + ε) * (A.card : ℝ) := by
  by_cases hi : IsInner (leftRegular G E) c
  · exact Or.inl hi
  refine Or.inr fun S ε hε => ?_
  have hn : ¬Expands S := fun he => hi (regular_inner_of_finite_expansion hm hexp he hc)
  unfold Expands at hn
  push Not at hn
  obtain ⟨A,hA⟩ := hn ε hε
  refine ⟨A, ?_, hA⟩
  by_contra ha
  rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.card_empty, Nat.cast_zero, mul_zero] at hA
  exact (Nat.cast_nonneg _).not_gt hA

end Burnside
end
end
