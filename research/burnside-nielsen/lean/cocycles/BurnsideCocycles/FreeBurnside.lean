-- BurnsideCocycles/FreeBurnside.lean
import BurnsideCocycles.Powers
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.ZMod.Basic

/-! # The ordinary free Burnside group
The defining subgroup uses all powers of words in the free group.
No finiteness or residual finiteness enters the definition or its universal property.
-/
noncomputable section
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
