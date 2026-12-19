-- Burnside5/Tools/Affine.lean
import Mathlib.Algebra.GroupWithZero.Action.Basic

/-! Affine edge identities. The convention for the commutator is x⁻¹ y⁻¹ x y.
The action on points is v ↦ f g + g • v. No order or metric assumptions are needed. -/
namespace Burnside.Affine

variable {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]

def Cocycle (f : G → V) : Prop := ∀ g h : G, f (g * h) = f g + g • f h

variable {f : G → V} {x y : G} {w : V}

theorem shift (hf : Cocycle f) (w : V) :
    Cocycle (fun g : G => f g - (w - g • w)) := by
  intro g h
  change f (g * h) - (w - (g * h) • w) =
    f g - (w - g • w) + g • (f h - (w - h • w))
  rw [hf g h, mul_smul, smul_sub, smul_sub, sub_add_sub_comm, sub_add_sub_cancel]

theorem conjugate_iff_fixed (hf : Cocycle f) (hx : f x = 0) :
    f (y⁻¹ * x * y) = 0 ↔ x • f y = f y := by
  have eq : y * (y⁻¹ * x * y) = x * y := by rw [← mul_assoc, mul_inv_cancel_left]
  have h := congrArg f eq
  rw [hf y, hf x, hx, zero_add] at h
  rw [← h, add_eq_left]
  constructor
  · intro h'
    rw [h', smul_zero]
  · intro h'
    have h'' := congrArg (fun u : V => y⁻¹ • u) h'
    simpa only [inv_smul_smul, smul_zero] using h''

theorem commutator_iff_conjugate (hf : Cocycle f) (hx : f x = 0) :
    f (x⁻¹ * y⁻¹ * x * y) = 0 ↔ f (y⁻¹ * x * y) = 0 := by
  have eq : x * (x⁻¹ * y⁻¹ * x * y) = y⁻¹ * x * y := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_left]
  have h := congrArg f eq
  rw [hf x, hx, zero_add] at h
  rw [← h]
  constructor
  · intro h'
    rw [h', smul_zero]
  · intro h'
    have h'' := congrArg (fun u : V => x⁻¹ • u) h'
    simpa only [inv_smul_smul, smul_zero] using h''

theorem inverse_zero_iff (hf : Cocycle f) (g : G) : f g⁻¹ = 0 ↔ f g = 0 := by
  have h := hf 1 1
  rw [one_mul, one_smul] at h
  have h1 : f 1 = 0 := add_eq_left.mp h.symm
  have t := hf g g⁻¹
  rw [mul_inv_cancel, h1] at t
  constructor
  · intro e
    simpa only [e, smul_zero, add_zero] using t.symm
  · intro e
    rw [e, zero_add] at t
    have h' := congrArg (fun u : V => g⁻¹ • u) t.symm
    simpa only [inv_smul_smul, smul_zero] using h'

/-- The extra edge hypotheses are equivalent to both affine endpoints being
fixed by the commutator. -/
theorem edge_iff_commutator (hf : Cocycle f) (hx : f x = 0) (hy : f y = w - y • w) :
    (f (y⁻¹ * x * y) = 0 ∧ f (x⁻¹ * y * x) = w - (x⁻¹ * y * x) • w) ↔
    (f (x⁻¹ * y⁻¹ * x * y) = 0 ∧ (x⁻¹ * y⁻¹ * x * y) • w = w) := by
  let c : G → V := fun g => f g - (w - g • w)
  have hc : Cocycle c := shift hf w
  have cy : c y = 0 := sub_eq_zero.mpr hy
  have id : (x⁻¹ * y⁻¹ * x * y)⁻¹ = y⁻¹ * x⁻¹ * y * x := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  have eq : c (x⁻¹ * y⁻¹ * x * y) = 0 ↔ c (x⁻¹ * y * x) = 0 := by
    rw [← inverse_zero_iff hc, id]
    exact commutator_iff_conjugate hc cy
  rw [← commutator_iff_conjugate hf hx]
  refine and_congr_right (fun h => ?_)
  rw [← sub_eq_zero, ← eq]
  change f (x⁻¹ * y⁻¹ * x * y) - (w - (x⁻¹ * y⁻¹ * x * y) • w) = 0 ↔ _
  rw [h, zero_sub, neg_sub, sub_eq_zero]

/-- These are exactly the two vanishing mixed differences. -/
theorem edge_iff_mixed (hf : Cocycle f) (hx : f x = 0) (hy : f y = w - y • w) :
    (f (y⁻¹ * x * y) = 0 ∧ f (x⁻¹ * y * x) = w - (x⁻¹ * y * x) • w) ↔
    (x • (y • w - w) - (y • w - w) = 0 ∧
     y • (x • w - w) - (x • w - w) = 0) := by
  let c : G → V := fun g => f g - (w - g • w)
  have hc : Cocycle c := shift hf w
  have cy : c y = 0 := sub_eq_zero.mpr hy
  have cx : c x = x • w - w := by simp only [c, hx, zero_sub, neg_sub]
  rw [conjugate_iff_fixed hf hx, hy, ← sub_eq_zero (a := f (x⁻¹ * y * x))]
  change (_ ∧ c (x⁻¹ * y * x) = 0) ↔ _
  rw [conjugate_iff_fixed hc cy, cx, sub_eq_zero, sub_eq_zero,
    ← neg_sub (y • w) w, smul_neg, neg_inj]

theorem edge (hf : Cocycle f) (hx : f x = 0) (hy : f y = w - y • w)
    (hxy : f (y⁻¹ * x * y) = 0) (hyx : f (x⁻¹ * y * x) = w - (x⁻¹ * y * x) • w) :
    x • f y = f y ∧
    x • (y • w - w) - (y • w - w) = 0 ∧
    y • (x • w - w) - (x • w - w) = 0 ∧
    f (x⁻¹ * y⁻¹ * x * y) = 0 ∧
    (x⁻¹ * y⁻¹ * x * y) • w = w := by
  obtain ⟨a,b⟩ := (edge_iff_mixed hf hx hy).mp ⟨hxy,hyx⟩
  exact ⟨(conjugate_iff_fixed hf hx).mp hxy, a, b,
         (edge_iff_commutator hf hx hy).mp ⟨hxy,hyx⟩⟩

#print axioms edge
#print axioms edge_iff_commutator
#print axioms edge_iff_mixed
end Burnside.Affine
