-- group-betti/GroupBetti/Order.lean
import GroupBetti.VisiblePower
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Multiplicity of the nonidentity powers of a short-period element
The convention in mathlib is orderOf = 0 for elements of infinite order.
We explicitly exclude these in the exceptional event. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {K r σ C : ℝ}

/-- The real cutoff avoids any rounding convention for exponential rates. -/
def Short (K : ℝ) (w : G) : Prop := IsOfFinOrder w ∧ (orderOf w : ℝ) ≤ K

def powers (K : ℝ) (w : G) : Finset G :=
  if Short K w then ((range (orderOf w)).erase 0).image (fun i => w^i) else ∅

theorem powers_card (hK : 0 ≤ K) (w : G) : ((powers K w).card : ℝ) ≤ K := by
  by_cases h : Short K w
  · rw [powers, ite_eq_left h]
    refine le_trans (Nat.cast_le.mpr card_image_le) ?_
    exact le_trans (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (by simpa using h.2)
  · simpa [powers,h] using hK

theorem powers_mem {w h : G} (hh : h ∈ powers K w) : h ≠ 1 ∧ Commute w h := by
  unfold powers at hh
  split at hh
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    obtain ⟨hi,hlt⟩ := mem_erase.mp hi
    exact ⟨pow_ne_one_of_lt_orderOf hi (mem_range.mp hlt),(Commute.refl w).pow_right i⟩
  · simp at hh

def Atoms (μ : Law Ω) (X : Ω → G) (σ : ℝ) : Prop :=
  ∀ a z : G, a ≠ 1 → μ.pr (fun ω => X ω * a * (X ω)⁻¹ = z) ≤ σ

private theorem commutes {x y h : G} (hc : Commute (x * y⁻¹) h) :
    x * (y⁻¹ * h * y) * x⁻¹ = h := by
  change x*y⁻¹*h = h*(x*y⁻¹) at hc
  calc
    _ = (x*y⁻¹*h) * y * x⁻¹ := by group
    _ = h := by rw [hc]; group

theorem Atoms.power (μ : Law Ω) (X : Ω → G) (ha : Atoms μ X σ) (hs : 0 ≤ σ)
    (y : G) (W : Ω → G) (hw : ∀ ω, W ω = X ω*y⁻¹ ∨ W ω = y*(X ω)⁻¹) (h : G) :
    μ.pr (fun ω => h ∈ powers K (W ω)) ≤ σ := by
  by_cases hh : h = 1
  · have hm (ω) : h ∉ powers K (W ω) := fun he => (powers_mem he).1 hh
    simpa [Law.pr,hm] using hs
  have hn : y⁻¹*h*y ≠ 1 := by
    intro e
    exact hh (by simpa [mul_assoc] using congrArg (fun z => y*z*y⁻¹) e)
  apply le_trans _ (ha _ h hn)
  apply μ.mono
  intro ω hω
  apply commutes
  have hc := (powers_mem hω).2
  rcases hw ω with e | e
  · rwa [e] at hc
  · rw [e] at hc
    simpa only [mul_inv_rev, inv_inv] using hc.inv_left

/-- Exact telescope of the regular cocycle over a full period. -/
theorem telescope (f : G → ℝ) (u v x : G) (w : G) (hw : w = u*v⁻¹) :
    ∑ i ∈ range (orderOf w), (signal f u ((w^i)⁻¹*x) - signal f v ((w^i)⁻¹*x)) = 0 := by
  let L (i : ℕ) := f (v⁻¹ * ((w^i)⁻¹*x))
  have hs (i : ℕ) : signal f u ((w^i)⁻¹*x) - signal f v ((w^i)⁻¹*x) = L (i+1) - L i := by
    have e : v⁻¹ * ((w^(i+1))⁻¹*x) = u⁻¹ * ((w^i)⁻¹*x) := by
      rw [pow_succ, mul_inv_rev,show w⁻¹ = v*u⁻¹ by simp [hw]]
      simp [mul_assoc]
    simp only [signal,L,e]
    ring
  simp only [hs,sum_range_sub]
  simp [L,pow_orderOf_eq_one]

theorem isolate (f : G → ℝ) (u v x : G) (w : G) (hw : w = u*v⁻¹) :
    (if Short K w then |signal f u x - signal f v x| else 0) ≤
      (∑ h ∈ powers K w, |signal f u (h⁻¹*x)|) +
        ∑ h ∈ powers K w, |signal f v (h⁻¹*x)| := by
  by_cases hs : Short K w
  · let d (h : G) := signal f u (h⁻¹*x) - signal f v (h⁻¹*x)
    have hi : Set.InjOn (fun i => w^i) ↑((range (orderOf w)).erase (0:ℕ)) :=
      pow_injOn_Iio_orderOf.mono (fun _ hm => mem_range.mp (mem_erase.mp hm).2)
    have he : ∑ h ∈ powers K w, d h = -(signal f u x - signal f v x) := by
      rw [powers,ite_eq_left hs,sum_image hi,sum_erase_eq_sub (mem_range.mpr hs.1.orderOf_pos)]
      unfold d
      rw [telescope f u v x w hw]
      simp
    rw [ite_eq_left hs, ← abs_neg, ← he, ← sum_add_distrib]
    exact (abs_sum_le_sum_abs d _).trans (sum_le_sum (fun _ _ => abs_sub _ _))
  · simp [powers,hs]

omit [Group G] in
/-- Expected multiplicities expressed by the probabilities of membership. -/
theorem weighted (μ : Law Ω) (H : Ω → Finset G) (a : G → ℝ) :
    (∑ ω, μ.w ω * ∑ h ∈ H ω, a h) =
      ∑ h ∈ univ.biUnion H, μ.pr (fun ω => h ∈ H ω) * a h := by
  simp only [Law.pr,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := univ.biUnion H)]
  apply sum_congr rfl
  intro ω _
  have hs : H ω ⊆ univ.biUnion H := fun _ h => mem_biUnion.mpr ⟨ω,mem_univ _,h⟩
  rw [sum_ite_mem,inter_eq_right.mpr hs,mul_sum]

omit [Group G] in
/-- The expected sum of a function over a random set of cardinality at most K.
Each multiplicity costs σ, with a single power of K saved before taking the
rth root. The two finite Jensen estimates also work at r=1. -/
theorem multiplicity (μ : Law Ω) (H : Ω → Finset G)
    (hr : 1 ≤ r) (hs : 0 ≤ σ) (hK : 0 ≤ K) (hcard : ∀ ω, ((H ω).card : ℝ) ≤ K)
    (hpr : ∀ h, μ.pr (fun ω => h ∈ H ω) ≤ σ) (a : G → ℝ)
    (ha : ∀ E : Finset G, ∑ h ∈ E, |a h|^r ≤ C) :
    (∑ ω, μ.w ω * ∑ h ∈ H ω, |a h|)^r ≤ K^(r-1) * (σ*C) := by
  apply (rpow_arith_mean_le_arith_mean_rpow univ μ.w
    (fun ω => ∑ h ∈ H ω, |a h|) (fun x _ => μ.pos x) μ.total
    (fun ω _ => sum_nonneg (fun _ _ => abs_nonneg _)) hr).trans
  calc
    _ ≤ K^(r-1) * (∑ ω, μ.w ω * ∑ h ∈ H ω, |a h|^r) := by
      rw [mul_sum]
      apply sum_le_sum
      intro ω _
      rw [mul_left_comm (K^(r-1))]
      apply mul_le_mul_of_nonneg_left _ (μ.pos ω)
      exact (rpow_sum_le_const_mul_sum_rpow (H ω) a hr).trans
        (mul_le_mul_of_nonneg_right (rpow_le_rpow (Nat.cast_nonneg _) (hcard ω)
          (sub_nonneg.mpr hr)) (sum_nonneg (fun _ _ => rpow_nonneg (abs_nonneg _) _)))
    _ ≤ _ := by
      rw [weighted μ H (fun x => |a x|^r)]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hK _)
      apply le_trans _ (mul_le_mul_of_nonneg_left (ha (univ.biUnion H)) hs)
      rw [mul_sum]
      exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hpr h)
        (rpow_nonneg (abs_nonneg _) _)

end
end GroupBetti.MW.Order
