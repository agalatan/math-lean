import Algebra

namespace IntegralWalk
noncomputable section
open Polynomial
abbrev NZ := {i : ℤ // i ≠ 0}
variable {R : Type*} [Ring R] [Algebra ℤ R]
def blocks (u v : R) : List (NZ × NZ) → R
  | [] => 1
  | (a,b) :: w => blocks u v w * (1 + (a.val : R) * v) * (1 + (b.val : R) * u)

theorem transfer (u v : R) (hu : u*u = 0) (hv : v*v = 0) (w : List (NZ × NZ)) :
    ∃ f g : Polynomial ℤ, f.natDegree = w.length + 1 ∧ g.natDegree ≤ w.length + 1 ∧
    u * blocks u v w * v = aeval (u*v) f ∧ u * blocks u v w * (u*v) = aeval (u*v) g := by
  induction w with
  | nil =>
    exact ⟨Polynomial.X,0,by simp, by simp, by simp [blocks],by simp [blocks,← mul_assoc,hu]⟩
  | cons p w ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨f,g,hf,hg,ef,eg⟩ := ih
    let d := g + f * Polynomial.X * Polynomial.C a.val
    have ddeg : d.natDegree = w.length + 2 := by
      have udeg : (f * Polynomial.X * Polynomial.C a.val).natDegree = w.length + 2 := by
        rw [natDegree_mul_C a.property, natDegree_mul_X (fun h => by simp [h] at hf), hf]
      unfold d
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega : g.natDegree <
        (f * Polynomial.X * Polynomial.C a.val).natDegree), udeg]
    refine ⟨f + d * Polynomial.C b.val, d, ?_, ?_, ?_, ?_⟩
    · have h : (d * Polynomial.C b.val).natDegree = w.length + 2 := by
        rw [natDegree_mul_C b.property, ddeg]
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega : f.natDegree <
        (d * Polynomial.C b.val).natDegree), h, List.length_cons]
    · rw [List.length_cons]; omega
    · simp only [blocks, d, map_add, map_mul, aeval_C, aeval_X, ← ef, ← eg,
        add_mul, mul_add, mul_one, mul_assoc, hv, mul_zero, add_zero]
      have h (z : ℤ) : algebraMap ℤ R z = z := by simp
      rw [h, h, Int.cast_comm b.val (u*v), ← mul_assoc v (u*v), ← mul_assoc (a.val : R),
        Int.cast_comm a.val (v * (u * v))]
      simp only [mul_assoc]
    · have h (z : ℤ) : algebraMap ℤ R z = z := by simp
      have hh : u * (u * v) = 0 := by rw [← mul_assoc, hu, zero_mul]
      simp only [blocks, d, map_add, map_mul, aeval_C, aeval_X, ← ef, ← eg,
        add_mul, mul_add, mul_one, mul_assoc, hh, mul_zero, add_zero]
      rw [h, Int.cast_comm a.val (v * (u*v))]
      simp only [mul_assoc]

theorem reduced (u v : R) (hu : u*u = 0) (hv : v*v = 0)
    (ht : Transcendental ℤ (u*v)) (w : List (NZ × NZ)) (hw : w ≠ []) :
    blocks u v w ≠ 1 := by
  intro e
  obtain ⟨f,_,hf,_,ef,_⟩ := transfer u v hu hv w
  have eq : f = Polynomial.X := by
    apply sub_eq_zero.mp
    apply (transcendental_iff.mp ht)
    rw [map_sub, aeval_X, ← ef, e, mul_one, sub_self]
  rw [eq,natDegree_X] at hf
  exact hw (List.length_eq_zero_iff.mp (by omega))


/-- Every nonempty cyclically reduced mixed word in the two norm transvections
is nontrivial. Integers in the list are the exponents of the two units. -/
theorem integral_pair {G : Type*} [Group G] (a b : G)
    (a5 : a^5 = 1) (b5 : b^5 = 1)
    (inf : ¬Finite (Subgroup.closure ({a,b} : Set G)))
    (w : List (NZ × NZ)) (hw : w ≠ []) :
    blocks (X (norm a) (norm b)) (Y (norm a) (norm b)) w ≠ 1 := by
  obtain ⟨hu,hv,_⟩ := identities _ _ (norm_sq a a5) (norm_sq b b5)
  exact reduced _ _ hu hv (product a b a5 b5 inf) w hw

#print axioms integral_pair

#print axioms reduced
end
end IntegralWalk
