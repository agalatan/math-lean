import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
codex-2f29. Nonabelian tests for based powers.

G may be either J or the preimage of <b>. The hypotheses that build the
label action and compute its value on the short powers are external.
-/
namespace Wheel125.MixedLifts

variable {G T : Type*} [Group G] [Group T]

/-- In a group of exponent dividing five, a conjugator inverting x centralizes x. -/
theorem inverse_conjugate (five : ∀ t : T, t ^ 5 = 1) (y x : T)
    (h : y * x⁻¹ * y⁻¹ = x) : x = 1 := by
  have inv : y * x * y⁻¹ = x⁻¹ := by
    simpa [mul_assoc] using congrArg Inv.inv h
  have c : Commute (y ^ 2) x := by
    show y ^ 2 * x = x * y ^ 2
    calc
      _ = y * (y * x * y⁻¹) * y⁻¹ * y ^ 2 := by
        simp only [sq, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      _ = _ := by rw [inv, h]
  have d := c.pow_left 3
  rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, five, one_mul] at d
  rw [d.eq, mul_inv_cancel_right] at inv
  have x2 : x ^ 2 = 1 := by
    rw [sq]
    exact (congrArg (fun t => t * x) inv).trans (inv_mul_cancel x)
  calc
    x = x ^ 2 * (x ^ 2) * x := by rw [x2, one_mul, one_mul]
    _ = x ^ 5 := by group
    _ = 1 := five x

def accepted (S : Set G) (f : G →* T) : Set G :=
  {z | z ∈ S ∨ (∃ w, z = w ^ 5) ∨ ∃ e : G ≃* G, (∀ a, f (e a) = f a) ∧
       ∃ k : G, e z = k * z⁻¹ * k⁻¹}

theorem killed (S : Set G) (five : ∀ t : T, t ^ 5 = 1) (f : G →* T)
    (short : ∀ x ∈ S, f x = 1) :
    Subgroup.normalClosure (accepted S f) ≤ f.ker := by
  apply Subgroup.normalClosure_le_normal
  intro z hz
  change f z = 1
  rcases hz with hz | ⟨w,rfl⟩ | ⟨e,he,k,h⟩
  · exact short z hz
  · rw [map_pow, five]
  · have eq := he z
    rw [h, map_mul, map_mul, map_inv, map_inv] at eq
    exact inverse_conjugate five (f k) (f z) eq

/-- A section on the tested generators remains injective after all three families. -/
theorem section_injective (S : Set G) (five : ∀ t : T, t ^ 5 = 1) (f : G →* T)
    (short : ∀ x ∈ S, f x = 1) (r : T → G) (split : ∀ t, f (r t) = t) :
    Function.Injective (fun t => QuotientGroup.mk' (Subgroup.normalClosure
      (accepted S f)) (r t)) := by
  let p := QuotientGroup.lift _ f (killed S five f short)
  intro x y he
  have h : f (r x) = f (r y) := congrArg p he
  rwa [split, split] at h

open Filter

/-- Uniform lifting from a directed union, for a finite collection of tests.
Take G = J, generators the Schreier generators, N n the imposed fifth powers
through radius n, and W i any pair or triple of additional comparison words. -/
theorem uniform_stage {ι : Type*} [Finite ι] (generators : Finset G)
    (gen : Subgroup.closure (generators : Set G) = ⊤)
    (N : ℕ → Subgroup G) (mono : Monotone N)
    (W : ι → Set G)
    (limit : ∀ i, Subgroup.normalClosure (W i) ⊔ (⨆ n, N n) = ⊤) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ i, Subgroup.normalClosure (W i) ⊔ N n = ⊤ := by
  apply eventually_atTop.1
  apply eventually_all.2
  intro i
  let A (n : ℕ) := Subgroup.normalClosure (W i) ⊔ N n
  have grow : Monotone A := fun _ _ h => sup_le_sup_left (mono h) _
  have top : (⨆ n, A n) = ⊤ := by
    apply top_unique
    rw [← limit i]
    exact sup_le (le_sup_left.trans (le_iSup A 0))
      (iSup_le fun n => le_sup_right.trans (le_iSup A n))
  have mem : ∀ᶠ n in atTop, ∀ g ∈ generators, g ∈ A n := by
    apply (eventually_all_finset generators).2
    intro g _
    have h : g ∈ ⨆ n, A n := by rw [top]; exact Subgroup.mem_top g
    obtain ⟨k, hk⟩ := (Subgroup.mem_iSup_of_directed grow.directed_le).mp h
    exact (eventually_ge_atTop k).mono fun n hn => grow hn hk
  apply mem.mono
  intro n hn
  apply top_unique
  rw [← gen]
  exact (Subgroup.closure_le _).mpr fun g hg => hn g hg

#print axioms uniform_stage

#print axioms inverse_conjugate
#print axioms killed
#print axioms section_injective
end Wheel125.MixedLifts
