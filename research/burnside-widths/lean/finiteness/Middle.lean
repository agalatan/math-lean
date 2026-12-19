-- Middle.lean
import Mathlib.Tactic.Group

/-! The zero-translation case y² x⁻² y x⁻² y².
All equations work in arbitrary groups of exponent dividing five. -/
namespace Pentagon.Middle

variable {G : Type*} [Group G]

def step (x y : G) : G := y^2 * (x^2)⁻¹ * y * (x^2)⁻¹ * y^2

def mark (x y : G) : G := y^2 * x^2

def turn (b t : G) : G := (t^2)⁻¹ * (b*t)^2

def twist (b t : G) : G := turn b t * b * (turn b t)⁻¹

def pair (x y : G) : G × G := (mark x y, y^2)
def recover (b t : G) : G × G := ((t⁻¹ * b)^3, t^3)

variable (five : ∀ a : G, a^5 = 1)

private theorem sq (t : G) : t ^ (2 : ℤ) = t*t :=
  (zpow_natCast t 2).trans (pow_two t)

include five

private theorem invOne (a : G) : a^4 = a⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← pow_succ, five]

private theorem invTwo (a : G) : a^3 = (a^2)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← pow_add, five]

private theorem powSix (a : G) : a^6 = a := by
  rw [pow_succ, five, one_mul]

theorem recover_pair (x y : G) : recover (mark x y) (y^2) = (x,y) := by
  simp only [mark, recover, inv_mul_cancel_left, ← pow_mul]
  rw [powSix five, powSix five]

theorem pair_recover (b t : G) : pair (recover b t).1 (recover b t).2 = (b,t) := by
  simp only [mark, pair, recover, ← pow_mul]
  rw [powSix five, powSix five, mul_inv_cancel_left]

omit five in
theorem turn_eq (b t : G) :
    turn b t = ((t^2)⁻¹ * b * t^2) * (t⁻¹ * b * t) := by
  unfold turn
  simp only [pow_two]
  group

/-- The two pairs (b,q) and (q,q^(t²)) generate the same subgroup. -/
theorem turn_shift (b t : G) :
    (t^2)⁻¹ * turn b t * t^2 = b⁻¹ * (turn b t)⁻¹ := by
  unfold turn
  calc
    _ = (t^4)⁻¹ * (b*t)^2 * t^2 := by group
    _ = t * ((b*t)^3)⁻¹ * t^2 := by
      rw [invOne five, invTwo five, inv_inv, inv_inv]
    _ = _ := by
      simp only [pow_succ, pow_zero, one_mul]
      group
      simp only [sq, mul_assoc]

private theorem twist_aux (t u : G) :
    t * (t*u*(t^2)⁻¹*u*t)^2 = twist (t*u⁻¹) t := by
  let b := t*u⁻¹
  calc
    _ = t^3 * ((b*t)^2)⁻¹ * t^4 * ((b*t)^2)⁻¹ * t^2 := by
      unfold b
      simp only [pow_two]
      group
      simp only [sq, mul_assoc]
    _ = (t^2)⁻¹ * (b*t)^3 * t⁻¹ * ((b*t)^2)⁻¹ * t^2 := by
      rw [invTwo five t, invOne five t, invTwo five (b*t)]
    _ = _ := by
      change _ = twist b t
      unfold twist turn
      simp only [pow_succ,pow_zero,one_mul]
      group
      simp only [sq, mul_assoc]

/-- In the marking b = y²x², t = y² the step conjugates b by q = t⁻²(bt)². -/
theorem conjugation (x y : G) :
    mark (step x y) y = twist (mark x y) (y^2) := by
  have e : ((y^2)^2)⁻¹ = y := by rw [← pow_mul,invOne five,inv_inv]
  have h := twist_aux five (y^2) ((x^2)⁻¹)
  rw [e, inv_inv] at h
  exact h

omit five in
private theorem displacement_aux (t u : G) :
    let b := t*u⁻¹
    let d := b*(t⁻¹*b*t)⁻¹
    (u^2)⁻¹ * (t*u*(t^2)⁻¹*u*t) = u⁻¹*(d⁻¹*b⁻¹*d*b)*u := by
  dsimp
  group

/-- The displacement is conjugate to an adjacent-pair commutator. -/
theorem displacement (x y : G) :
    let b := mark x y
    let a := (y^2)⁻¹*b*y^2
    x⁻¹ * step x y = x^2 * (a*b⁻¹*a⁻¹*b) * (x^2)⁻¹ := by
  let t := y^2
  let u := (x^2)⁻¹
  let b := mark x y
  let a := t⁻¹*b*t
  have hx : u^2 = x := by
    unfold u
    rw [inv_pow, ← pow_mul, invOne five, inv_inv]
  have hy : (t^2)⁻¹ = y := by
    unfold t
    rw [← pow_mul, invOne five, inv_inv]
  have d : x⁻¹ * step x y = u⁻¹ * (a*b⁻¹*a⁻¹*b) * u := by
    calc
      _ = u⁻¹*((b*a⁻¹)⁻¹*b⁻¹*(b*a⁻¹)*b)*u := by
        simpa only [hx, hy, t, u, b, a, mark, step, inv_inv] using displacement_aux t u
      _ = _ := by group
  simpa only [u, inv_inv] using d

/-- The step fixes x exactly when b commutes with its adjacent conjugate. -/
theorem fixed_iff (x y : G) :
    step x y = x ↔ Commute (mark x y) ((y^2)⁻¹ * mark x y * y^2) := by
  let t := y^2
  let u := (x^2)⁻¹
  let b := mark x y
  let a := t⁻¹*b*t
  have d : x⁻¹ * step x y = u⁻¹ * (a*b⁻¹*a⁻¹*b) * u := by
    simpa only [u, inv_inv] using displacement five x y
  change _ ↔ b*a = a*b
  rw [eq_comm, ← inv_mul_eq_one, d]
  constructor
  · intro h
    calc
      b*a = b*(u*1*u⁻¹)⁻¹*a := by group
      _ = a*b := by rw [←h]; group
  · intro h
    calc
      _ = u⁻¹ * (a*(a*b)⁻¹*b)*u := by group
      _ = 1 := by rw [←h]; group

/-- The same criterion expressed entirely in the new marking. -/
theorem twist_fixed_iff (b t : G) :
    twist b t = b ↔ Commute b (t⁻¹ * b * t) := by
  let x := (recover b t).1
  let y := (recover b t).2
  have eb : mark x y = b := congrArg Prod.fst (pair_recover five b t)
  have et : y^2 = t := congrArg Prod.snd (pair_recover five b t)
  have he := fixed_iff five x y
  rw [eb, et] at he
  rw [← he]
  have hc := conjugation five x y
  rw [eb, et] at hc
  rw [← hc]
  constructor
  · intro hm
    have e := recover_pair five (step x y) y
    rw [hm, ← eb, recover_pair five] at e
    exact (congrArg Prod.fst e).symm
  · intro h
    rw [h, eb]

#print axioms conjugation
#print axioms turn_shift
#print axioms displacement
#print axioms fixed_iff
#print axioms twist_fixed_iff
end Pentagon.Middle
