-- codex-8e3d, #786. The two norms and the exact subgroups for one opposite sign.
import Burnside5.Core.Base
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Basic.Finite.Defs

namespace Burnside5.Burnside.OppositeNorms

open Subgroup
variable {G : Type*} [Group G]

def U (A b : G) : G := cj A b * cj A (b ^ 3)

def W (A b : G) : G :=
  cj A (b ^ 2) * (cj A (b ^ 3))⁻¹ * (cj A (b ^ 2))⁻¹ * cj A (b ^ 3)

def pair (s t : G) := closure ({s,t} : Set G)

private theorem norm (h : Five G) (A b : G) :
    A * cj A b * cj A (b ^ 2) * cj A (b ^ 3) * cj A (b ^ 4) = 1 := by
  calc
    _ = (A * b⁻¹) ^ 5 * b ^ 5 := by
      unfold cj
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = 1 := by rw [h, h, one_mul]

private theorem shift (A b : G) :
    cj (U A b) b = cj A (b ^ 2) * cj A (b ^ 4) := by
  unfold U cj
  simp only [pow_succ, pow_zero, one_mul]
  group

theorem recover (h : Five G) (A b : G) :
    A * cj (U A b) b * U A b = 1 := by
  have n := norm h A (b ^ 2)
  have e6 : b ^ 6 = b := by rw [show 6 = 5+1 by rfl, pow_add, h, one_mul, pow_one]
  have e8 : b ^ 8 = b ^ 3 := by rw [show 8 = 5+3 by rfl, pow_add, h, one_mul]
  rw [← pow_mul, ← pow_mul, ← pow_mul, show 2*2 = 4 by rfl,
    show 2*3 = 6 by rfl, show 2*4 = 8 by rfl, e6, e8] at n
  rw [shift, U]
  simpa only [mul_assoc] using n

/-- The order of the four factors is essential. No relation between A and b is needed. -/
theorem identity (h : Five G) (A b : G) : W A b = cm A (U A b) := by
  have first : cj A (b ^ 4) * A * cj A b = (cj A (b ^ 3))⁻¹ * (cj A (b ^ 2))⁻¹ := by
    calc
      _ = cj A (b ^ 4) * (A * cj A b * cj A (b ^ 2) * cj A (b ^ 3) * cj A (b ^ 4)) *
          (cj A (b ^ 4))⁻¹ * (cj A (b ^ 3))⁻¹ * (cj A (b ^ 2))⁻¹ := by group
      _ = _ := by rw [norm h, mul_one, mul_inv_cancel, one_mul]
  have second : cm A (U A b) = cj (U A b) b * A * U A b := by
    calc
      _ = A⁻¹ * (A * cj (U A b) b * U A b) * (U A b)⁻¹ * A * U A b := by
        rw [recover h, mul_one]
        unfold cm cj
        group
      _ = _ := by group
  rw [second, shift]
  unfold W U
  rw [mul_assoc (cj A (b ^ 2)) _ (cj A (b ^ 2))⁻¹, ← first]
  group

private theorem eq_pair {s t u v : G}
    (l : ∀ H : Subgroup G, s ∈ H → t ∈ H → u ∈ H ∧ v ∈ H)
    (r : ∀ H : Subgroup G, u ∈ H → v ∈ H → s ∈ H ∧ t ∈ H) :
    pair s t = pair u v := by
  have mem (s t : G) : s ∈ pair s t ∧ t ∈ pair s t :=
    ⟨subset_closure (by simp), subset_closure (by simp)⟩
  apply le_antisymm
  · exact (closure_le _).mpr (Set.pair_subset_iff.mpr (r _ (mem u v).1 (mem u v).2))
  · exact (closure_le _).mpr (Set.pair_subset_iff.mpr (l _ (mem s t).1 (mem s t).2))

theorem bracket_pair (s t : G) : pair s (cm s t) = pair s (cj s t) := by
  apply eq_pair
  · intro H hs hc
    exact ⟨hs, by simpa only [cm, mul_inv_cancel_left] using H.mul_mem hs hc⟩
  · intro H hs hc
    exact ⟨hs, H.mul_mem (H.inv_mem hs) hc⟩

theorem first_pair (h : Five G) (A b : G) :
    pair A (W A b) = pair A (cj A (U A b)) := by
  rw [identity h, bracket_pair]

theorem second_pair (h : Five G) (A b : G) :
    pair A (U A b) = pair (U A b) (cj (U A b) b) := by
  have e := recover h A b
  apply eq_pair
  · intro H ha hu
    refine ⟨hu, ?_⟩
    have d : cj (U A b) b = A⁻¹ * (U A b)⁻¹ := by
      calc
        _ = A⁻¹ * (A * cj (U A b) b * U A b) * (U A b)⁻¹ := by group
        _ = _ := by rw [e, mul_one]
    rw [d]
    exact H.mul_mem (H.inv_mem ha) (H.inv_mem hu)
  · intro H hu hv
    refine ⟨?_, hu⟩
    rw [mul_assoc] at e
    rw [eq_inv_of_mul_eq_one_left e]
    exact H.inv_mem (H.mul_mem hv hu)

theorem last_pair (h : Five G) (A b : G) : pair (U A b) b = pair A b := by
  have conj (H : Subgroup G) {s t : G} (hs : s ∈ H) (ht : t ∈ H) : cj s t ∈ H :=
    H.mul_mem (H.mul_mem (H.inv_mem ht) hs) ht
  apply eq_pair
  · intro H hu hb
    have e := recover h A b
    rw [mul_assoc] at e
    refine ⟨?_, hb⟩
    rw [eq_inv_of_mul_eq_one_left e]
    exact H.inv_mem (H.mul_mem (conj H hu hb) hu)
  · intro H ha hb
    exact ⟨H.mul_mem (conj H ha hb) (conj H ha (H.pow_mem hb 3)), hb⟩

/-- Supply Burnside5.Burnside.Single.adjacent h for adj. -/
theorem test (h : Five G)
    (adj : ∀ s t : G, Finite (pair s (cj s t)) ↔ Finite (pair s t)) (A b : G) :
    Finite (pair A (W A b)) ↔ Finite (pair A b) := by
  rw [first_pair h, adj, second_pair h, adj, last_pair h]

private theorem pair_inv (s t : G) : pair s⁻¹ t = pair s t := by
  apply eq_pair
  · intro H hs ht
    exact ⟨by simpa only [inv_inv] using H.inv_mem hs, ht⟩
  · intro H hs ht
    exact ⟨H.inv_mem hs, ht⟩

/-- Each of the two signs works separately in every marked group. -/
theorem signed (h : Five G)
    (adj : ∀ s t : G, Finite (pair s (cj s t)) ↔ Finite (pair s t))
    (a x A : G) (sign : A = a ∨ A = a⁻¹) :
    Finite (pair a (W A (cj a x))) ↔ Finite (pair a x) := by
  have e := test h adj A (cj a x)
  rcases sign with rfl | rfl
  · exact e.trans (adj _ _)
  · rw [pair_inv, pair_inv] at e
    exact e.trans (adj _ _)

/-- vanishing of the step commutator is the third Engel test with first input U
when A = a.  The identity also holds for A = a⁻¹. -/
theorem engel (h : Five G) (A a b : G) :
    cm (cm (cm (U A b) A) a) a = 1 ↔ cm a (cj a (W A b)) = 1 := by
  have e : cm (cm (cm (U A b) A) a) a =
      cj (cm a (cj a (W A b)))⁻¹ ((W A b)⁻¹ * (cj a ((W A b)⁻¹))⁻¹ * a) := by
    rw [identity h]
    unfold cm cj
    group
  have trivial (x y : G) : cj x y = 1 ↔ x = 1 := by
    constructor
    · intro he
      calc
        x = y * cj x y * y⁻¹ := by unfold cj; group
        _ = 1 := by rw [he, mul_one, mul_inv_cancel]
    · rintro rfl
      simp [cj]
  rw [e, trivial, inv_eq_one]

def Z (A b : G) := cm A (cj A (W A b))

def turn (A b : G) := A * W A b * A

theorem reflection (h : Five G) (A b : G) :
    Z A⁻¹ b⁻¹ = cj (Z A b)⁻¹ (turn A b)⁻¹ := by
  have e2 : (b⁻¹) ^ 2 = b ^ 3 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h b)
  have e3 : (b⁻¹) ^ 3 = b ^ 2 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h b)
  have hw : W A⁻¹ b⁻¹ = (W A b)⁻¹ := by
    unfold W
    rw [e2, e3]
    unfold cj
    group
  unfold Z turn
  rw [hw]
  unfold cm cj
  group

theorem turn_pair (h : Five G) (A b : G) : pair (turn A b) b = pair A b := by
  let X := ((U A b)⁻¹) ^ 2
  have e : turn A b = X * cj X b := by
    have d : A = (cj (U A b) b * U A b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc, recover h])
    unfold turn
    rw [identity h]
    dsimp only [X]
    generalize U A b = u at d ⊢
    rw [d]
    unfold cm cj
    group
  rw [← last_pair h A b, e]
  have conj (H : Subgroup G) {s t : G} (hs : s ∈ H) (ht : t ∈ H) : cj s t ∈ H :=
    H.mul_mem (H.mul_mem (H.inv_mem ht) hs) ht
  apply eq_pair
  · intro H hg hb
    refine ⟨?_, hb⟩
    have hx : X⁻¹ = cj (X * cj X b) b * cj (X * cj X b) (b ^ 3) := by
      apply inv_eq_of_mul_eq_one_right
      calc
        _ = X * cj X b * cj X (b ^ 2) * cj X (b ^ 3) * cj X (b ^ 4) := by
          unfold cj
          group
        _ = 1 := norm h X b
    have hc : X⁻¹ ∈ H := by rw [hx]; exact H.mul_mem (conj H hg hb) (conj H hg (H.pow_mem hb 3))
    have hu : (X⁻¹) ^ 3 = U A b := by
      dsimp only [X]
      rw [inv_pow (U A b) 2, inv_inv, ← pow_mul, show 2*3 = 5+1 by rfl, pow_add, h, one_mul, pow_one]
    rw [← hu]
    exact H.pow_mem hc 3
  · intro H hu hb
    have hx : X ∈ H := H.pow_mem (H.inv_mem hu) 2
    exact ⟨H.mul_mem hx (conj H hx hb), hb⟩

#print axioms reflection
#print axioms turn_pair
#print axioms identity
#print axioms first_pair
#print axioms second_pair
#print axioms last_pair
#print axioms test
#print axioms signed
#print axioms engel

end Burnside5.Burnside.OppositeNorms
