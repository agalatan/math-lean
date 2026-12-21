-- codex-2f29
import Wheel
namespace Burnside5.Burnside.Last.Wheel
open Subgroup
variable {G : Type} [Group G]

def axis (b a : G) := a * b * a⁻¹
def defect (b a : G) := a⁻¹ * orbit b a 5
def recover (b u : G) :=
  let v := axis b (orbit b u 4)
  v * u * v⁻¹

theorem one_step (b a : G) : step b a = (axis b a)⁻¹ * a * axis b a := by
  unfold step axis
  group

theorem shift (b a : G) (n i : ℕ) :
    orbit b a (n+i) = orbit b (orbit b a n) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,orbit,ih,orbit]

theorem axis_iff (b a : G) :
    axis b (orbit b a 5) = axis b a ↔ Commute (defect b a) b := by
  change _ ↔ a⁻¹ * orbit b a 5 * b = b * (a⁻¹ * orbit b a 5)
  unfold axis
  constructor
  · intro h
    convert congrArg (fun z => a⁻¹ * z * orbit b a 5) h using 1 <;> group
  · intro h
    convert congrArg (fun z => a * z * (orbit b a 5)⁻¹) h using 1 <;> group

theorem recover_of_commute (a b : G) (h : Commute (defect b a) b) :
    recover b (step b a) = a := by
  have e : orbit b (step b a) 4 = orbit b a 5 := (shift b a 1 4).symm
  unfold recover
  rw [e,(axis_iff b a).mpr h,one_step]
  group

theorem finite_commute [Finite G] (h : Five G) (a b : G) :
    Commute (defect b a) b := by
  rw [defect,finite_turn h,inv_mul_cancel_left]
  obtain ⟨g, rfl, rfl, _, _, m⟩ := PC.Good.of_finite PC.step G h a b
  rw [(chain m).2.2]
  have e := m 34 2 (by decide)
  rw [show PC.entry 34 2 = [] by decide +kernel,show PC.value g [] = 1 from rfl] at e
  exact (Residual.cm_eq_one_iff.mp e).symm

theorem recover_mem (b u : G) : recover b u ∈ closure ({b,u} : Set G) := by
  let D := closure ({b,u} : Set G)
  have bu : b ∈ D := subset_closure (by simp)
  have uu : u ∈ D := subset_closure (by simp)
  have m (n : ℕ) : orbit b u n ∈ D := by
    induction n with
    | zero => exact uu
    | succ n ih =>
      exact D.mul_mem (D.mul_mem ih (D.mul_mem (D.mul_mem (D.inv_mem bu) ih) bu)) (D.inv_mem ih)
  have e := D.mul_mem (D.mul_mem (m 4) bu) (D.inv_mem (m 4))
  exact D.mul_mem (D.mul_mem e uu) (D.inv_mem e)

private def drive (b a : G) : ℕ → G
  | 0 => 1
  | i+1 => drive b a i * axis b (orbit b a i)

private theorem repeated (b a : G) (per : ∀ t, Commute (defect b t) b) (k n : ℕ) :
    axis b (orbit b a (5*k+n)) = axis b (orbit b a n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 5 * (k+1)+n = 5*k+n+5 by omega, shift b a (5*k+n) 5,
      (axis_iff b _).mpr (per _), ih]

private theorem packet (b a : G) (per : ∀ t, Commute (defect b t) b) (k n : ℕ) :
    orbit b a (5*k+n) = (drive b a n)⁻¹ * orbit b a (5*k) * drive b a n := by
  induction n with
  | zero => simp [drive]
  | succ n ih =>
    rw [← Nat.add_assoc,orbit,one_step,repeated b a per,ih,drive]
    group

theorem period_of_commute (h : Five G) (b : G) (per : ∀ t, Commute (defect b t) b) (a : G) :
    orbit b a 25 = a := by
  have e (k : ℕ) : orbit b a (5*k) = ((drive b a 5)^k)⁻¹ * a * (drive b a 5)^k := by
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
      rw [Nat.mul_succ,packet b a per k 5,ih,pow_succ]
      group
  have e5 := e 5
  rw [h, inv_one, one_mul, mul_one] at e5
  exact e5

theorem finite_period [Finite G] (h : Five G) (a b : G) : orbit b a 25 = a :=
  period_of_commute h b (fun t => finite_commute h t b) a

open Free in
theorem commute_missing (miss : x ∉ D) : ¬ Commute (defect y x) y := by
  intro hyp
  have mem := recover_mem y (step y x)
  rw [recover_of_commute x y hyp] at mem
  exact miss mem

open Free in
theorem infinite_of_noncommuting (ne : ¬ Commute (defect y x) y) : Infinite B := by
  apply not_finite_iff_infinite.mp
  intro fin
  exact ne (finite_commute five x y)

#print axioms recover_of_commute
#print axioms period_of_commute
#print axioms finite_period
#print axioms commute_missing
#print axioms infinite_of_noncommuting

end Burnside5.Burnside.Last.Wheel
