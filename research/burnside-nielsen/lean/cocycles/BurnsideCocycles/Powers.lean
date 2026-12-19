-- BurnsideCocycles/Powers.lean
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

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
