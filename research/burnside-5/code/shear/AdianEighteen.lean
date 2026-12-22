-- codex-8e3d, #593
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

/-! The two 18-block word comparisons, outside the project build.
The finite-partner arguments are on paper. -/
namespace AdianEighteen

variable {G : Type*} [Group G]

def cj (x y : G) := y⁻¹ * x * y
def bracket (x y : G) := x⁻¹ * cj x y
def hit (u v : G) : Prop :=
  let p := u * v
  let q := v * u
  let r := u^2 * v^2
  r * p * q * p * q * p * r = q * p * r * p * r * p * q

def base (u v : G) := v * u^2 * v
def block (u v : G) := u^2 * v^2 * (u * v)
def mark (d t : G) := (cj d t)^2 * cj d (t^3) * d^2
def step (d t : G) := (d^2)⁻¹ * t^3

theorem crossing (u v : G) :
    hit u v ↔ Commute (block u v * base u v) (base u v * block u v) := by
  unfold hit block base Commute SemiconjBy
  rw [← mul_left_inj (u * v)]
  simp only [pow_two, mul_assoc]

theorem six (five : ∀ g : G, g^5 = 1) (u : G) : u^6 = u := by
  rw [pow_succ, five, one_mul]

theorem first (five : ∀ g : G, g^5 = 1) (u v : G) :
    block u v * base u v = mark (base u v) v := by
  calc
    _ = u^2 * v^2 * u^4 * v^5 * u^2 * v^2 * u^2 * v := by
      rw [five, mul_one, mul_assoc (u^2 * v^2), ← pow_add, six five]
      simp only [block, base, pow_two, mul_assoc]
    _ = _ := by
      simp only [base, mark, cj, pow_succ, pow_zero]
      group

theorem second (five : ∀ g : G, g^5 = 1) (u v : G) :
    cj (base v u * block v u) ((v * u)⁻¹ * v) = mark (base u v) v := by
  rw [← first five]
  simp only [cj, base, block, pow_succ, pow_zero]
  group

theorem moved (u v : G) :
    cj (base v u) ((v * u)⁻¹ * v) = cj (base u v) v := by
  simp only [base, cj, pow_succ, pow_zero]
  group

theorem alternating (five : ∀ g : G, g^5 = 1) (d t : G) :
    bracket (step d t) (cj (step d t) (d^2)) = mark d t := by
  calc
    _ = (cj d (t^6))^2 * cj (d^5)⁻¹ (t^3) * cj d (t^3) * d^2 := by
      simp only [bracket, step, cj, pow_succ, pow_zero]
      group
      simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
    _ = _ := by rw [six five, five]; simp [mark, cj]

theorem recover (five : ∀ g : G, g^5 = 1) (u v : G) :
    (v⁻¹ * base u v * v⁻¹)^3 = u ∧
    ((base u v)^2 * step (base u v) v)^2 = v ∧
    ((base u v)^2)^3 = base u v := by
  have eq (z : G) : (z^2)^3 = z := by rw [← pow_mul]; exact six five z
  refine ⟨?_, ?_, eq _⟩
  · simp only [base, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right]
    exact eq _
  · rw [step, mul_inv_cancel_left, ← pow_mul]
    exact six five _

theorem transport (x y g : G) : Commute (cj x g) (cj y g) ↔ Commute x y := by
  have move (a b : G) : cj a g * cj b g = cj (a*b) g := by unfold cj; group
  unfold Commute SemiconjBy
  rw [move, move]
  simp only [cj, mul_left_inj, mul_right_inj]

theorem comparisons (five : ∀ g : G, g^5 = 1) (u v : G) :
    let d := base u v
    let m := mark d v
    (hit u v ↔ Commute m (cj m d)) ∧
    (hit v u ↔ Commute m (cj m (cj d v))) := by
  dsimp only
  constructor
  · rw [crossing, ← first five, ← transport _ _ (base u v)]
    have e : cj (base u v * block u v) (base u v) = block u v * base u v := by
      unfold cj
      group
    rw [e, commute_iff_eq, commute_iff_eq, eq_comm]
  · have e : block v u * base v u = cj (base v u * block v u) (base v u) := by
      unfold cj
      group
    have move (x y g : G) : cj (cj x y) g = cj (cj x g) (cj y g) := by
      unfold cj
      group
    rw [crossing, ← transport _ _ ((v * u)⁻¹ * v), e, move, second five, moved,
        commute_iff_eq, commute_iff_eq, eq_comm]

def entry (a s : G) := cj a (s^2) * ((cj a s)^2)⁻¹ * a

theorem row (a s : G) :
    entry a s = bracket (a⁻¹ * s) (cj (a⁻¹ * s) a) := by
  simp only [entry, bracket, cj, pow_two]
  group

theorem shear (a s : G) (k : ℕ) :
    cj a (a^k * s) = cj a s ∧
    cj a ((a^k * s)^2) = cj (cj a (s^2)) ((cj a s)^k) := by
  have act (x y z : G) : cj x (y*z) = cj (cj x y) z := by unfold cj; group
  have fix : cj a (a^k * s) = cj a s := by
    rw [act]
    have h : cj a (a^k) = a := by
      rw [cj, mul_assoc, (Commute.self_pow a k).eq, inv_mul_cancel_left]
    rw [h]
  refine ⟨fix, ?_⟩
  have lift : (cj a s)^k = cj (a^k) s := by
    clear fix
    induction k with
    | zero => simp [cj]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ]
      unfold cj
      group
  rw [lift, pow_two, act, fix, pow_two, act a s s, ← act (cj a s) s (cj (a^k) s)]
  have e : s * cj (a^k) s = a^k * s := by unfold cj; group
  rw [e]

#print axioms row
#print axioms shear
#print axioms comparisons
#print axioms crossing
#print axioms first
#print axioms second
#print axioms moved
#print axioms alternating
#print axioms recover

end AdianEighteen
