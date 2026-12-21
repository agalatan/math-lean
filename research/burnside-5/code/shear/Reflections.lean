-- codex-8e3d, #319
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Simple

/-!
Two changes of conjugator for the single forward equation.
Right conjugation and the commutator convention agree with ShiftOrbits.md.
The final implication takes the index and external centralizer inputs explicitly.
-/
namespace BurnsideReflections

variable {G : Type*} [Group G]

def cj (x y : G) : G := y⁻¹ * x * y
def cm (x y : G) : G := x⁻¹ * cj x y
def bracket (m n : G) : G := cm m ((cj m n)^2)
def step (m n : G) : G := (n⁻¹)^2 * m
def forward (m n : G) : G := cm (bracket m n) (step m n)
def change (m n : G) : G := m * (cj m n)^2
def third (m n : G) : G := cj (step m n) (n^3)

private theorem cj_one_iff (x y : G) : cj x y = 1 ↔ x = 1 := by
  rw [cj, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right]

private theorem fixed_iff (x y : G) : cm x y = 1 ↔ cj x y = x := by
  rw [cm, inv_mul_eq_one, eq_comm]

private theorem bring_back (x y z : G) :
    cm (cj x z⁻¹) y = 1 ↔ cm x (cj y z) = 1 := by
  rw [← cj_one_iff (cm (cj x z⁻¹) y) z]
  have e : cj (cm (cj x z⁻¹) y) z = cm x (cj y z) := by
    simp only [cj, cm]
    group
  rw [e]

private theorem shifted_bracket (m n b : G) (hb : b * m = m * b) :
    bracket m⁻¹ (b * n) = cj (bracket m n) (change m n)⁻¹ := by
  have p : cj m⁻¹ (b * n) = (cj m n)⁻¹ := by
    have e : b⁻¹ * m⁻¹ * b = m⁻¹ := by
      calc
        _ = (b⁻¹ * m * b)⁻¹ := by group
        _ = m⁻¹ := by rw [mul_assoc, ← hb, inv_mul_cancel_left]
    calc
      _ = n⁻¹ * (b⁻¹ * m⁻¹ * b) * n := by unfold cj; group
      _ = _ := by rw [e]; unfold cj; group
  rw [bracket, p]
  simp only [bracket, change, cj, cm, pow_two]
  group

/-- Only the original second mark needs fifth power one in the change of step. -/
theorem first_conjugator (m n : G) (hn : n^5 = 1) :
    cj (step m⁻¹ (m⁻¹ * n)) (change m n) =
      cj (cj (step m n) (third m n)) (step m n * bracket m n) := by
  have e : (n^3)⁻¹ = n^2 := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, hn]
  have c : n⁻¹ * change m n = step m n * third m n * step m n * bracket m n := by
    rw [third, cj, e]
    simp only [change, step, bracket, cj, cm, pow_two]
    group
  have p : step m⁻¹ (m⁻¹ * n) = cj (step m n) n⁻¹ := by
    simp only [step, cj, pow_two]
    group
  rw [p]
  calc
    _ = cj (step m n) (n⁻¹ * change m n) := by unfold cj; group
    _ = _ := by rw [c]; unfold cj; group

/-- Under the forward equation the first reflection tests an adjacent conjugate. -/
theorem first_iff (m n : G) (hn : n^5 = 1) (hi : forward m n = 1) :
    forward m⁻¹ (m⁻¹ * n) = 1 ↔
      cm (bracket m n) (cj (step m n) (third m n)) = 1 := by
  have h := (fixed_iff _ _).mp (show cm (bracket m n) (step m n) = 1 from hi)
  have f : cj (bracket m n) (step m n * bracket m n)⁻¹ = bracket m n := by
    have h' : (step m n)⁻¹ * bracket m n * step m n = bracket m n := h
    calc
      _ = step m n * bracket m n * (step m n)⁻¹ := by unfold cj; group
      _ = step m n * ((step m n)⁻¹ * bracket m n * step m n) * (step m n)⁻¹ :=
        by rw [h']
      _ = _ := by group
  rw [forward, shifted_bracket m n m⁻¹ (by group), bring_back, first_conjugator m n hn,
      ← bring_back, f]

/-- The second reflection is another commutation with the original bracket. -/
theorem second_iff (m n : G) :
    forward m⁻¹ ((m⁻¹)^2 * n) = 1 ↔
      cm (bracket m n) (cj (((n⁻¹ * m^2)^2) * m⁻¹) (change m n)) = 1 := by
  have e : step m⁻¹ ((m⁻¹)^2 * n) = (n⁻¹ * m^2)^2 * m⁻¹ := by
    simp only [step, mul_inv_rev, inv_pow, inv_inv]
  rw [forward, shifted_bracket m n ((m⁻¹)^2) (by group), bring_back, e]

open Subgroup

/-- An infinite simple subgroup lies in every subgroup of finite index. -/
theorem simple_le (T D : Subgroup G) [Infinite T] [IsSimpleGroup T] [D.FiniteIndex] :
    T ≤ D := by
  have h : (D.normalCore.subgroupOf T).FiniteIndex := inferInstance
  rcases Subgroup.Normal.eq_bot_or_eq_top (D.normalCore.subgroupOf T) with e | e
  · rw [e] at h
    have : Finite T := finiteIndex_bot_iff.mp h
    exact False.elim (not_finite T)
  · exact (subgroupOf_eq_top.mp e).trans D.normalCore_le

/-- A nontrivial subgroup of an infinite simple subgroup cannot have a
finite-index normalizer unless it equals the simple subgroup. -/
theorem normalizer_eq (T H D : Subgroup G) [Infinite T] [IsSimpleGroup T] [D.FiniteIndex]
    (hne : H ≠ ⊥) (hsub : H ≤ T) (hnorm : D ≤ normalizer H) : H = T := by
  have h : (H.subgroupOf T).Normal :=
    (normal_subgroupOf_iff_le_normalizer hsub).mpr ((simple_le T D).trans hnorm)
  have hs := Subgroup.isSimpleGroup_iff.mp (inferInstance : IsSimpleGroup T)
  exact (hs.2 H hsub h).resolve_left hne

/-- In the simple section the first reflection kills the bracket. The coset
bound enters via hindex. The external centralizer inclusion enters via hcentral.
The subgroup H stands for the finite residual of the pair step, third. -/
theorem bracket_one (m n : G) (hn : n^5 = 1) (hi : forward m n = 1)
    (hr : forward m⁻¹ (m⁻¹ * n) = 1) (T H : Subgroup G) [Infinite T] [IsSimpleGroup T]
    (ht : centralizer (T : Set G) = ⊥) (hne : H ≠ ⊥) (hsub : H ≤ T)
    (hg : step m n ∈ normalizer H) (hd : third m n ∈ normalizer H)
    (hcentral : ∀ z, cm z (step m n) = 1 → cm z (cj (step m n) (third m n)) = 1 →
      z ∈ centralizer (H : Set G))
    (hindex : (closure {step m n, third m n, bracket m n}).FiniteIndex) :
    bracket m n = 1 := by
  have hA := hcentral (bracket m n) hi ((first_iff m n hn hi).mp hr)
  have he : H = T := by
    refine normalizer_eq T H (closure {step m n, third m n, bracket m n}) hne hsub ?_
    apply (closure_le _).mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hg, hd, centralizer_le_normalizer _ hA⟩
  rw [he, ht] at hA
  exact mem_bot.mp hA

private theorem central_iff (z x : G) :
    x ∈ centralizer ({z} : Set G) ↔ cm z x = 1 := by
  rw [fixed_iff, cj, mul_assoc, inv_mul_eq_iff_eq_mul, mem_centralizer_iff]
  simp

/-- The two loop families in the second coset calculation. The fifth-power law
lets the replay take just five consecutive exponents in each family. -/
def loops (m n : G) : Set G :=
  let g := step m n
  let h := cj (((n⁻¹ * m^2)^2) * m⁻¹) (change m n)
  {x | ∃ w, (w = bracket m n ∨ w = g⁻¹ * h) ∧ ∃ i : ℤ, x = cj w (g^i)}

/-- Both loop families, hence their entire subgroup, centralize the bracket. -/
theorem loops_centralize (m n : G) (hi : forward m n = 1)
    (hr : forward m⁻¹ ((m⁻¹)^2 * n) = 1) :
    closure (loops m n) ≤ centralizer ({bracket m n} : Set G) := by
  let B := centralizer ({bracket m n} : Set G)
  have hg : step m n ∈ B := (central_iff _ _).mpr hi
  have hh := (central_iff _ _).mpr ((second_iff m n).mp hr)
  apply (closure_le _).mpr
  rintro x ⟨w, hw, i, rfl⟩
  have h : w ∈ B := by
    rcases hw with rfl | rfl
    · exact (central_iff _ _).mpr (by unfold cm cj; group)
    · exact B.mul_mem (B.inv_mem hg) hh
  have hp := B.zpow_mem hg i
  exact B.mul_mem (B.mul_mem (B.inv_mem hp) h) hp

/-- The first reflection follows once the bracket commutes with the difference
between the step and its adjacent conjugate. In class four this is automatic. -/
theorem difference_iff (m n : G) (hn : n^5 = 1) (hi : forward m n = 1) :
    forward m⁻¹ (m⁻¹ * n) = 1 ↔
      cm (bracket m n) (cm (step m n) (third m n)) = 1 := by
  rw [first_iff m n hn hi, ← central_iff, ← central_iff]
  let B := centralizer ({bracket m n} : Set G)
  have hg : step m n ∈ B := (central_iff _ _).mpr hi
  constructor
  · intro h
    exact B.mul_mem (B.inv_mem hg) h
  · intro h
    have e := B.mul_mem hg h
    simpa only [cm, mul_inv_cancel_left] using e

#print axioms loops_centralize
#print axioms difference_iff
#print axioms first_conjugator
#print axioms first_iff
#print axioms second_iff
#print axioms simple_le
#print axioms normalizer_eq
#print axioms bracket_one

end BurnsideReflections
