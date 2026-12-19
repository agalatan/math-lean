-- codex-2f29. Three conjugates and the lower central series.
import Multiplier
import Mathlib.GroupTheory.Nilpotent

namespace ThreeShifts
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- A nonzero power multiplying a conjugate to another conjugate
forces the original element into every term of the lower central series. -/
theorem descend (five : ∀ u : G, u^5 = 1) (a b d : G) (i : ℕ)
    (hi : 1 ≤ i ∧ i ≤ 4) (eq : a^i * cj a b = cj a d) (n : ℕ) :
    a ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero => exact mem_top _
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    apply extract five hi
    have e : a^i = ⁅a, d⁻¹⁆⁻¹ * ⁅a, b⁻¹⁆ := by
      calc
        _ = cj a d * (cj a b)⁻¹ := by rw [← eq, mul_inv_cancel_right]
        _ = _ := by unfold cj; rw [commutatorElement_def,commutatorElement_def]; group
    rw [e]
    exact mul_mem (inv_mem (commutator_mem_commutator ih (mem_top _)))
      (commutator_mem_commutator ih (mem_top _))

/-- No finite image of the ambient group can retain the first vertex. -/
theorem finite_image (five : ∀ u : G, u^5 = 1) (a b d : G) (i : ℕ)
    (hi : 1 ≤ i ∧ i ≤ 4) (eq : a^i * cj a b = cj a d)
    {F : Type*} [Group F] [Finite F] (f : G →* F) : f a = 1 := by
  let g := f.rangeRestrict
  have hf (x : f.range) : x^5 = 1 := by
    obtain ⟨y, rfl⟩ := f.rangeRestrict_surjective x
    rw [← map_pow,five,map_one]
  have pg : IsPGroup 5 f.range := by
    intro x
    exact ⟨1,by rw [pow_one]; exact hf x⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Group.IsNilpotent f.range := pg.isNilpotent
  have ee : (g a)^i * cj (g a) (g b) = cj (g a) (g d) := by
    simpa only [cj, map_mul, map_inv, map_pow] using congrArg g eq
  have en := descend hf (g a) (g b) (g d) i hi ee (Group.nilpotencyClass f.range)
  rw [lowerCentralSeries_nilpotencyClass, mem_bot] at en
  exact congrArg Subtype.val en

/-- It suffices that a, b and d lie in one finite subgroup. -/
theorem finite_triangle (five : ∀ u : G, u^5 = 1) (a b d : G) (i : ℕ)
    (hi : 1 ≤ i ∧ i ≤ 4) (eq : a^i * cj a b = cj a d)
    (M : Subgroup G) [Finite M] (ha : a ∈ M) (hb : b ∈ M) (hd : d ∈ M) : a = 1 := by
  have e : (⟨a, ha⟩ : M)^i * cj (⟨a, ha⟩ : M) ⟨b,hb⟩ = cj (⟨a,ha⟩ : M) ⟨d,hd⟩ :=
    Subtype.ext eq
  have h := finite_image (G := M) (fun u => Subtype.ext (five u.val))
    _ _ _ i hi e (MonoidHom.id M)
  exact congrArg Subtype.val h

/-- Only adjacency, a finite partner block at a and finiteness of
the indicated conjugate pair are needed in this step. -/
theorem exclude (five : ∀ u : G, u^5 = 1)
    (adj : ∀ u g : G, Small u (cj u g) → Small u g)
    (a t : G) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 4)
    (block : ∃ M : Subgroup G, Finite M ∧ a ∈ M ∧ ∀ z, Small a z → z ∈ M)
    (ht : IsConj a t) (hu : IsConj a (a^i*t))
    (small : Small a t) : a = 1 := by
  obtain ⟨b,hb⟩ := isConj_iff.mp ht
  obtain ⟨d,hd⟩ := isConj_iff.mp hu
  have eb : cj a b⁻¹ = t := by simp only [cj,inv_inv,hb]
  have ed : cj a d⁻¹ = a^i*t := by simp only [cj,inv_inv,hd]
  obtain ⟨M,fin,am,inside⟩ := block
  have fb := adj a b⁻¹ (by rwa [eb])
  have fd : Small a d⁻¹ := by
    apply adj
    rw [ed]
    let L := closure ({a,t} : Set G)
    have ha : a ∈ L := subset_closure (by simp)
    have ht' : t ∈ L := subset_closure (by simp)
    have le : closure ({a,a^i*t} : Set G) ≤ L :=
      (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha,L.mul_mem (L.pow_mem ha i) ht'⟩)
    let : Finite L := small
    exact Finite.of_injective _ (inclusion_injective le)
  exact finite_triangle five a b⁻¹ d⁻¹ i hi (by rw [eb,ed]) M am
    (inside _ fb) (inside _ fd)

#print axioms descend
#print axioms finite_image
#print axioms finite_triangle
#print axioms exclude
end ThreeShifts
