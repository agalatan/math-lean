-- Stars.lean
import Mathlib.Tactic.Group

/-! Two opposite star products in a group. No nilpotence hypotheses. -/
namespace OppositeStars
variable {G : Type*} [Group G]
def comm (x y : G) := x⁻¹ * y⁻¹ * x * y
def act (x y : G) := y⁻¹ * x * y
def triple (x y z : G) := comm (comm x y) z

theorem positive (o a b c d : G) (hp : o * a * b * c * d = 1) :
    o * b * d * a * c =
    (act (comm a b) (c*d))⁻¹ * (comm c d)⁻¹ * (act (comm a d) c)⁻¹ := by
  calc
    _ = (o * a * b * c * d) *
      ((act (comm a b) (c*d))⁻¹ * (comm c d)⁻¹ * (act (comm a d) c)⁻¹) := by
        unfold act comm
        group
    _ = _ := by rw [hp, one_mul]

theorem negative (o a b c d : G) (hm : o * d * c * b * a = 1) :
    o * c * a * d * b =
    comm a b * act (comm c d) (a*b) * act (comm a d) b := by
  calc
    _ = (o * d * c * b * a) *
      (comm a b * act (comm c d) (a*b) * act (comm a d) b) := by
        unfold act comm
        group
    _ = _ := by rw [hm, one_mul]

def connector (a b c d : G) := comm a b * act (comm c d) (a*b)

theorem product (o a b c d : G) (hp : o * a * b * c * d = 1) (hm : o * d * c * b * a = 1) :
    (o * b * d * a * c) * (o * c * a * d * b) =
    (triple a b (c*d))⁻¹ * act (triple c d (b*a)) (comm a b) *
    act (triple a d (b * (connector a b c d)⁻¹ * c⁻¹)) (c * connector a b c d) := by
  rw [positive o a b c d hp, negative o a b c d hm]
  unfold triple connector act comm
  group

def row (v t : G) (i : ℕ) := t^i * v * (t^i)⁻¹

private theorem expand (v t : G) (h : t^5 = 1) :
    (v*t)^5 = v * row v t 1 * row v t 2 * row v t 3 * row v t 4 := by
  calc
    _ = v * row v t 1 * row v t 2 * row v t 3 * row v t 4 * t^5 := by
      unfold row
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = _ := by rw [h, mul_one]

theorem posPow (v t : G) (h : t^5 = 1) (i : ℕ) :
    (v*t^i)^5 = v * row v t ((i*1)%5) * row v t ((i*2)%5) *
      row v t ((i*3)%5) * row v t ((i*4)%5) := by
  have ho : (t^i)^5 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
  have hr (k : ℕ) : row v (t^i) k = row v t ((i*k)%5) := by
    have hex : t^(i*k) = t^((i*k)%5) := by
      calc
        _ = t^((i*k)%5 + 5*((i*k)/5)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    unfold row
    rw [← pow_mul, hex]
  rw [expand _ _ ho, hr, hr, hr, hr]

theorem fifth_product (v t : G) (ht : t^5 = 1)
    (hp : (v*t)^5 = 1) (hm : (v*t^4)^5 = 1) :
    let a := row v t 1
    let b := row v t 2
    let c := row v t 3
    let d := row v t 4
    (v*t^2)^5 * (v*t^3)^5 =
    (triple a b (c*d))⁻¹ * act (triple c d (b*a)) (comm a b) *
    act (triple a d (b * (connector a b c d)⁻¹ * c⁻¹)) (c * connector a b c d) := by
  dsimp only
  rw [expand _ _ ht] at hp
  rw [posPow _ _ ht 4] at hm
  rw [posPow _ _ ht 2,posPow _ _ ht 3]
  exact product _ _ _ _ _ hp hm

#print axioms fifth_product
end OppositeStars
