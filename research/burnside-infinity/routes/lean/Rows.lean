import RadiusThree

/-! A sufficient subtable for lifting the radius-three collision. -/
namespace Burnside5.Burnside.RadiusThree
open Subgroup Engel
variable {G : Type*} [Group G]

def tail64 : PC.W :=
  [19,19,23,23,23,23,24,24,24,24,25,25,25,25,29,30,30,32,32,34]

def support64 : PC.W := [19,23,24,25,29,30,32,34]

set_option maxHeartbeats 1500000 in
theorem table64 :
    PC.entry 6 4 = tail64 ∧ (∀ i ∈ tail64, i ∈ support64) ∧
    ∀ i ∈ support64, PC.entry i 4 = [] ∧ PC.entry i 6 = [] := by decide +kernel

theorem hit_exact (a d : G) : hit a d ↔ Commute (a*d) (cm d a) := by
  rw [hit_iff]
  have e : d*a = (a*d)*cm d a := by unfold cm cj; group
  rw [e]
  change a*d*(a*d*cm d a) = a*d*cm d a*(a*d) ↔ _
  rw [mul_assoc (a*d) (cm d a),mul_right_inj]
  rfl

private theorem commutes (z : G) (g : ℕ → G) (w : PC.W)
    (t : ∀ i ∈ w, Commute z (g i)) : Commute z (PC.value g w) := by
  induction w with
  | nil => exact Commute.one_right z
  | cons i w ih =>
    rw [PC.vcons]
    exact (t i (by simp)).mul_right (ih (fun j hj => t j (List.mem_cons_of_mem _ hj)))

/-- The printed 6,4 row and just eight commutations with the product. -/
theorem one_plus_eight (h : Five G) (x y : G) (g : ℕ → G)
    (r : cm (seq y x 3) (seq y x 2) = PC.value g (PC.entry 6 4))
    (t : ∀ i ∈ support64, Commute (g i) (seq y x 2 * seq y x 3)) :
    Finite (closure ({x,y} : Set G)) := by
  apply finite_of_test h
  rw [test,hit_exact,r,table64.1]
  exact commutes _ g _ (fun i hi => (t i (table64.2.1 i hi)).symm)

/-- In single-generator rows, one printed relation and 16 omitted relations. -/
theorem seventeen (h : Five G) (x y : G) (g : ℕ → G)
    (r : cm (seq y x 3) (seq y x 2) = PC.value g (PC.entry 6 4))
    (t : ∀ i ∈ support64, Commute (g i) (seq y x 2) ∧ Commute (g i) (seq y x 3)) :
    Finite (closure ({x,y} : Set G)) :=
  one_plus_eight h x y g r (fun i hi => (t i hi).1.mul_right (t i hi).2)

#print axioms table64
#print axioms hit_exact
#print axioms seventeen
end Burnside5.Burnside.RadiusThree
