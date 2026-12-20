import RadiusThree

/-! Any nonzero rescaling of the six-syllable comparison forces finiteness. -/
namespace Burnside5.Burnside.RadiusThree
open Subgroup Engel
variable {G : Type*} [Group G]

theorem finite_of_hit (h : Five G) {a d : G} (e : hit a d) :
    Finite (closure ({a,d} : Set G)) := by
  have co := (hit_iff a d).mp e
  have t : d*a = cj (a*d) a := by unfold cj; group
  rw [t] at co
  have f := Fibonacci.finite_pair h co
  let L := closure ({a*d,a} : Set G)
  have ha : a ∈ L := subset_closure (by simp)
  have hv : a*d ∈ L := subset_closure (by simp)
  have hd : d ∈ L := by simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem ha) hv
  have le : closure ({a,d} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha,hd⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

private theorem extract (h : Five G) (L : Subgroup G) {a : G} {n : ℕ}
    (hn : 1 ≤ n ∧ n ≤ 4) (ha : a^n ∈ L) : a ∈ L := by
  have t : ∃ k l : ℕ, n * k = 5 * l + 1 := by
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨1,0,rfl⟩
    · exact ⟨3,1,rfl⟩
    · exact ⟨2,1,rfl⟩
    · exact ⟨4,3,rfl⟩
  obtain ⟨k,l,he⟩ := t
  have u := L.pow_mem ha k
  rw [← pow_mul,he,pow_add,pow_mul,h,one_pow,one_mul,pow_one] at u
  exact u

theorem marked_pair (h : Five G) (x y : G) :
    Finite (closure ({seq y x 2,seq y x 3} : Set G)) ↔
      Finite (closure ({x,y} : Set G)) := by
  have t : closure ({seq y x 3,seq y x 2} : Set G) =
      closure ({seq y x 2,cj (seq y x 2) x} : Set G) := Fibonacci.stage_succ (seq y x 2) x 0
  rw [Set.pair_comm (seq y x 2),t,Single.adjacent h,Engel.iterate h,Set.pair_comm y x]

theorem one_power_suffices (h : Five G) (x y : G) {i j : ℕ}
    (hi : 1 ≤ i ∧ i ≤ 4) (hj : 1 ≤ j ∧ j ≤ 4)
    (e : hit ((seq y x 2)^i) ((seq y x 3)^j)) :
    Finite (closure ({x,y} : Set G)) := by
  have f := finite_of_hit h e
  let L := closure ({(seq y x 2)^i,(seq y x 3)^j} : Set G)
  have le : closure ({seq y x 2,seq y x 3} : Set G) ≤ L := by
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    exact ⟨extract h L hi (subset_closure (by simp)),extract h L hj (subset_closure (by simp))⟩
  apply (marked_pair h x y).mp
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

#print axioms one_power_suffices
end Burnside5.Burnside.RadiusThree
