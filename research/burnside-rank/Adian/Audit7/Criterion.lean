import Audit7.Shear

namespace Wheel125.Mirror
open BurnsideFrontier Subgroup

variable {G : Type*} [Group G]

theorem descend (five : IsExponentFive G) (u y : G)
    (h : Finite (closure ({u⁻¹*cj u y,y} : Set G))) :
    Finite (closure ({u,y} : Set G)) := by
  rw [Set.pair_comm]
  apply (exponent_five_adjacent_finite_iff five y u).mp
  let L := closure ({u⁻¹*cj u y,y} : Set G)
  have a : y ∈ L := subset_closure (by simp)
  have b : u⁻¹*cj u y ∈ L := subset_closure (by simp)
  have c : u⁻¹*y*u ∈ L := by
    have d := L.mul_mem a (L.inv_mem b)
    rwa [show y * (u⁻¹*cj u y)⁻¹ = u⁻¹*y*u by unfold cj; group] at d
  have le : closure ({y,u⁻¹*y*u} : Set G) ≤ L := by
    rw [closure_le, Set.pair_subset_iff]
    exact ⟨a,c⟩
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

theorem finite_at (five : IsExponentFive G) (x y : G) (n : ℕ)
    (h : Finite (closure ({E x y n,y} : Set G))) :
    Finite (closure ({x,y} : Set G)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (descend five _ _ h)

theorem same_pair (five : IsExponentFive G) {x y : G} {n i : ℕ}
    (h : probe (y⁻¹*x) y (n+1) i = probe x y (n+1) i) :
    Finite (closure ({x,y} : Set G)) := by
  have a := same five h
  have good : Finite (closure ({x⁻¹,y⁻¹} : Set G)) := by
    apply finite_at five _ _ (n+1+1)
    rw [a]
    exact exponent_five_commute_adjacent_finite five (Commute.one_left _)
  let L := closure ({x⁻¹,y⁻¹} : Set G)
  have hx : x⁻¹ ∈ L := subset_closure (by simp)
  have hy : y⁻¹ ∈ L := subset_closure (by simp)
  have le : closure ({x,y} : Set G) ≤ L := by
    rw [closure_le, Set.pair_subset_iff]
    exact ⟨by simpa using L.inv_mem hx, by simpa using L.inv_mem hy⟩
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

theorem in_lower (x y : G) (n : ℕ) :
    E x y n ∈ lowerCentralSeries (⊤ : Subgroup G) n := by
  induction n with
  | zero => rw [lowerCentralSeries_zero]; exact mem_top _
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    have a := commutator_mem_commutator
      (((⊤ : Subgroup G).lowerCentralSeries n).inv_mem ih)
      (mem_top (y⁻¹))
    rw [commutatorElement_def, inv_inv,inv_inv] at a
    simpa only [E,cj,mul_assoc] using a

theorem finite_to_zero (five : IsExponentFive G) [Finite G] :
    ∃ n : ℕ, ∀ x y : G, E x y (n+1) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pg : IsPGroup 5 G := fun g => ⟨1,by rw [pow_one]; exact five g⟩
  obtain ⟨n,hn⟩ := nilpotent_iff_lowerCentralSeries.mp pg.isNilpotent
  refine ⟨n,fun x y => ?_⟩
  have a := in_lower x y n
  rw [hn,mem_bot] at a
  simp [E,a,cj]

theorem ordinary {n i : ℕ}
    (h : probe b25A b25B (n+1) i = 1) : Finite Burnside25 := by
  let f := burnside25Lift burnside25_exponent_five (b25B⁻¹*b25A) b25B
  have a := congrArg f h
  rw [mapProbe,map_one] at a
  simp only [f,burnside25Lift_a,burnside25Lift_b] at a
  have fin := same_pair burnside25_exponent_five (a.trans h.symm)
  rw [burnside25_closure_ab] at fin
  exact Finite.of_injective (fun x : Burnside25 => (⟨x,Subgroup.mem_top x⟩ : (⊤ : Subgroup Burnside25)))
    (fun _ _ hxy => congrArg Subtype.val hxy)

theorem criterion (i : ℕ) :
    Finite Burnside25 ↔ ∃ n : ℕ, probe b25A b25B (n+1) i = 1 := by
  constructor
  · intro h
    obtain ⟨n,a⟩ := finite_to_zero burnside25_exponent_five
    refine ⟨n,?_⟩
    simp [probe,entry,a,cj,mid]
  · rintro ⟨n,hn⟩
    exact ordinary hn

#print axioms same_pair
#print axioms ordinary
#print axioms criterion
end Wheel125.Mirror
