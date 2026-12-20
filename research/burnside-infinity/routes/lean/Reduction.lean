import Mathlib.Tactic.Group

/-!
A reduction of the HWW commutator using just the relation `(ba)^5 = 1`.
Upper case in word descriptions denotes an inverse letter.
-/

namespace HWWReduction

variable {G : Type*} [Group G] (a b : G)

/-- HWW commutator convention. -/
def c (x y : G) : G := x⁻¹ * y⁻¹ * x * y

private def p2 := c (c b a) b
private def p3 := c (p2 a b) b
private def p4 := c (p3 a b) a
private def p5 := c (p4 a b) b
private def p6 := c (p5 a b) a
private def p7 := c (p6 a b) b

def x28 := c (p7 a b) b
def x34 := c (c (c (x28 a b) a) a) a

/-- The suffix after BABAB in the freely reduced word for x28. -/
def q : G :=
  let v := (p2 a b)⁻¹ * b⁻¹ * p2 a b
  let r4 := (p3 a b)⁻¹ * a⁻¹ * v
  let r5 := (p4 a b)⁻¹ * b⁻¹ * r4
  let r6 := (p5 a b)⁻¹ * a⁻¹ * r5
  let r7 := (p6 a b)⁻¹ * b⁻¹ * r6
  r7⁻¹ * b⁻¹ * p7 a b * b

private theorem extend (g : G) {p u v : G} (h : p = u * v) :
    c p g = (p⁻¹ * g⁻¹ * u) * (v * g) := by
  unfold c
  rw [h]
  simp only [mul_assoc]

theorem prefix_x28 : x28 a b = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * q a b := by
  have h3 : p3 a b = ((p2 a b)⁻¹ * b⁻¹ * p2 a b) * b := rfl
  have h7 := extend b (extend a (extend b (extend a h3)))
  change p7 a b = _ at h7
  unfold x28 q c
  rw [h7]
  simp only [mul_inv_rev, mul_assoc]
  rfl

/-- Replace the six letters ABABAB with baba, leaving off the last a. -/
def r := (x28 a b)⁻¹ * (b * a) ^ 2 * q a b
def s := (r a b)⁻¹ * a⁻¹ * r a b
def t := (s a b)⁻¹ * a⁻¹ * s a b
def core := c a (t a b)

theorem first_step (h : (b * a) ^ 5 = 1) : c (x28 a b) a = r a b * a := by
  have he : a⁻¹ * x28 a b = (b * a) ^ 2 * q a b := by
    calc
      _ = ((b * a) ^ 3)⁻¹ * q a b := by
        rw [prefix_x28]
        simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
      _ = _ := by
        have h3 : ((b * a) ^ 3)⁻¹ = (b * a) ^ 2 := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add]
          exact h
        rw [h3]
  unfold c r
  rw [mul_assoc (x28 a b)⁻¹, he, ← mul_assoc]

private theorem strip (z : G) :
    c a (c (c (z * a) a) a) =
      (a ^ 3)⁻¹ * c a ((z⁻¹ * a⁻¹ * z)⁻¹ * a⁻¹ * (z⁻¹ * a⁻¹ * z)) * a ^ 3 := by
  simp only [c, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc, inv_inv,
    mul_inv_cancel_left]

/-- The substitution in the first step occurs eight times after expansion. -/
theorem reduction (h : (b * a) ^ 5 = 1) :
    c a (x34 a b) = (a ^ 3)⁻¹ * core a b * a ^ 3 := by
  unfold x34
  rw [first_step a b h]
  exact strip a (r a b)

theorem reduction_iff (h : (b * a) ^ 5 = 1) :
    c a (x34 a b) = 1 ↔ core a b = 1 := by
  rw [reduction a b h]
  constructor
  · intro he
    calc
      _ = a ^ 3 * ((a ^ 3)⁻¹ * core a b * a ^ 3) * (a ^ 3)⁻¹ := by group
      _ = _ := by rw [he]; group
  · intro he
    rw [he]
    group

#print axioms reduction_iff

end HWWReduction
