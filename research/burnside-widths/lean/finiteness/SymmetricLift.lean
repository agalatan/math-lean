-- SymmetricLift.lean
import Middle

/-! A symmetric lift of the zero-translation case and its midpoint product. -/
namespace Pentagon.Middle
open Function
variable {G : Type*} [Group G]

def adjust (b t : G) : G := turn b t * (b^2)⁻¹
def walk (b t z : G) : G := (t^2)⁻¹ * (z*b*z⁻¹*t)^2 * z * (b^2)⁻¹
def raw (b t z : G) : G := (z*b*z⁻¹*t)^2 * z
def start (b t z : G) : G := (z*b*z⁻¹*t)^3
def next (t h : G) : G := (h * (t⁻¹*h*t))^3
def product (t h : G) : ℕ → G
  | 0 => 1
  | n+1 => h * product t (next t h) n

theorem walk_eq (b t z : G) : walk b t z = adjust (z*b*z⁻¹) t * z := by
  unfold walk adjust turn
  simp only [pow_two]
  group

theorem walk_twist (b t z : G) :
    walk b t z * b * (walk b t z)⁻¹ = twist (z*b*z⁻¹) t := by
  rw [walk_eq]
  unfold adjust twist
  simp only [pow_two]
  group

variable (five : ∀ a : G, a^5 = 1)
include five

private theorem toInv (a : G) : a^3 = (a^2)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← pow_add, five]

private theorem toInv1 (a : G) : a^4 = a⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← pow_succ, five]

private theorem sq (a : G) : (a^3)^2 = a := by
  rw [← pow_mul, show (3:ℕ)*2 = 5+1 by rfl, pow_succ, five, one_mul]

theorem adjust_iff (b t : G) : adjust b t = 1 ↔ Commute b t := by
  unfold adjust turn
  constructor
  · intro h
    have e : (b*t)^2 = t^2*b^2 := by
      calc
        _ = t^2 * ((t^2)⁻¹*(b*t)^2*(b^2)⁻¹) * b^2 := by group
        _ = _ := by rw [h]; group
    have j : ((b^2)⁻¹*(t^2)⁻¹)^2 = b*t := by
      rw [← mul_inv_rev, ←e, ← toInv five, sq five]
    have e' : b^2 * (t^2)⁻¹ * (b^2)⁻¹ * t^2 = 1 := by
      rw [← toInv five b, ← toInv five t] at j
      calc
        _ = b⁻¹ * (b^3 * t^3)^2 * t⁻¹ := by
          rw [← toInv five b, ← toInv five t, pow_two (b^3*t^3)]
          group
        _ = _ := by rw [j]; group
    have k : Commute (b^2) (t^2) := by
      change b^2*t^2 = t^2*b^2
      calc
        _ = t^2 * (b^2*(t^2)⁻¹*(b^2)⁻¹*t^2)⁻¹ * b^2 := by group
        _ = _ := by rw [e']; group
    have l := (k.pow_left 3).pow_right 3
    rw [← pow_mul, ← pow_mul, show (2:ℕ)*3 = 5+1 by rfl, pow_succ, pow_succ t,
        five b, five t, one_mul, one_mul] at l
    exact l
  · intro h
    rw [h.mul_pow, h.pow_left 2 |>.pow_right 2 |>.eq]
    group

theorem walk_fixed_iff (b t z : G) :
    walk b t z = z ↔ Commute (z*b*z⁻¹) t := by
  rw [walk_eq, ← adjust_iff five]
  exact ⟨fun h => mul_right_cancel (h.trans (one_mul z).symm),fun h => by rw [h,one_mul]⟩

theorem adjust_swap (b t : G) : adjust t b = (adjust b t)⁻¹ := by
  unfold adjust turn
  rw [mul_inv_rev, mul_inv_rev, ← toInv five (b*t), inv_inv, inv_inv,
      ← toInv five b, ← toInv five t]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem adjust_sign (b t : G) : adjust b⁻¹ t⁻¹ = adjust b t := by
  unfold adjust turn
  rw [← mul_inv_rev, inv_pow, inv_pow, inv_pow, inv_inv, inv_inv, ← toInv five (t*b),
      ← toInv five b, ← toInv five t]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem walk_swap (b t z : G) : walk t b z⁻¹ = (walk b t z)⁻¹ := by
  rw [walk_eq, walk_eq, mul_inv_rev, ← adjust_swap five]
  unfold adjust turn
  simp only [pow_two]
  group

theorem walk_sign (b t z : G) : walk b⁻¹ t⁻¹ z = walk b t z := by
  rw [walk_eq, walk_eq, show z*b⁻¹*z⁻¹ = (z*b*z⁻¹)⁻¹ by group, adjust_sign five]

/-- The midpoint for the group symmetric space, characterized by w u⁻¹ w = v. -/
def mid (u v : G) : G := (v*u⁻¹)^3*u

theorem mid_iff (u v w : G) : w = mid u v ↔ w*u⁻¹*w = v := by
  constructor
  · intro h
    rw [h, mid]
    calc
      _ = ((v*u⁻¹)^3)^2*u := by rw [pow_two ((v*u⁻¹)^3)]; group
      _ = v := by rw [sq five, inv_mul_cancel_right]
  · intro h
    rw [mid, ← h, show w*u⁻¹*w*u⁻¹ = (w*u⁻¹)^2 by rw [pow_two (w*u⁻¹)]; group,
      ← pow_mul, show (2:ℕ)*3 = 5+1 by rfl, pow_succ, five, one_mul, inv_mul_cancel_right]

theorem walk_mid (b t z : G) :
    walk b t z = mid (t^2*z*b^2) ((t^2)⁻¹*z*(b^2)⁻¹) := by
  rw [mid_iff five]
  let k := z*b*z⁻¹*t
  unfold walk
  calc
    _ = (t^2)⁻¹*k^2*(z*(b^4)⁻¹*z⁻¹*(t^4)⁻¹)*k^2*z*(b^2)⁻¹ := by
      change ((t^2)⁻¹*k^2*z*(b^2)⁻¹)*(t^2*z*b^2)⁻¹*((t^2)⁻¹*k^2*z*(b^2)⁻¹) = _
      group
    _ = (t^2)⁻¹*k^2*k*k^2*z*(b^2)⁻¹ := by
      rw [toInv1 five, toInv1 five, inv_inv, inv_inv, ← mul_assoc, ← mul_assoc]
    _ = _ := by
      rw [mul_assoc ((t^2)⁻¹) (k^2) k, mul_assoc ((t^2)⁻¹) (k^2*k) (k^2),
        ← pow_succ, ← pow_add, five, mul_one]

theorem walk_inverse (b t z : G) : walk b⁻¹ t (walk b t z) = z := by
  let w := walk b t z
  have e : w*(t^2*z*b^2)⁻¹*w = (t^2)⁻¹*z*(b^2)⁻¹ :=
    (mid_iff five _ _ _).mp (walk_mid five b t z)
  rw [walk_mid five b⁻¹, eq_comm, mid_iff five]
  change z*(t^2*w*(b⁻¹)^2)⁻¹*z = (t^2)⁻¹*w*((b⁻¹)^2)⁻¹
  calc
    _ = z*b^2*w⁻¹*(w*(t^2*z*b^2)⁻¹*w)*b^2 := by rw [e]; group
    _ = _ := by group

omit five in
private theorem equiv_raw (b t z : G) (n : ℕ) :
    raw b t ((t^2)^n*z*(b^2)^n) = (t^2)^n*raw b t z*(b^2)^n := by
  unfold raw
  simp only [← pow_mul]
  rw [pow_two (_*t),pow_two (_*t)]
  group

omit five in
private theorem equiv_walk (b t z : G) (n : ℕ) :
    (raw b t)^[n] z = (t^2)^n * (walk b t)^[n] z * (b^2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, equiv_raw, iterate_succ_apply',
        pow_succ (t^2), pow_succ' (b^2)]
    unfold walk raw
    group

theorem five_walk (b t z : G) : (walk b t)^[5] z = (raw b t)^[5] z := by
  rw [equiv_walk, five, five, one_mul, mul_one]

private theorem raw_step (b t z : G) : raw b t z = (start b t z)⁻¹*z := by
  rw [raw, start, toInv five, inv_inv]

private theorem next_step (b t z : G) : start b t (raw b t z) = next t (start b t z) := by
  rw [raw_step five]
  let h := start b t z
  have e : z*b*z⁻¹ = h^2*t⁻¹ := by unfold h start; rw [sq five, mul_inv_cancel_right]
  change ((h⁻¹*z)*b*(h⁻¹*z)⁻¹*t)^3 = (h*(t⁻¹*h*t))^3
  congr 1
  calc
    _ = h⁻¹*(z*b*z⁻¹)*h*t := by group
    _ = _ := by rw [e]; group

private theorem raw_product (b t z : G) (n : ℕ) :
    (raw b t)^[n] z = (product t (start b t z) n)⁻¹ * z := by
  induction n generalizing z with
  | zero => simp [product]
  | succ n ih =>
    rw [iterate_succ_apply, ih, next_step five, raw_step five, product, mul_inv_rev, mul_assoc]

theorem walk_product (b t z : G) :
    (walk b t)^[5] z = (product t (start b t z) 5)⁻¹ * z := by
  rw [five_walk five, raw_product five]

theorem universal :
    (∀ b t z : G, (walk b t)^[5] z = z) ↔ (∀ t h : G, product t h 5 = 1) := by
  constructor
  · intro ha t h
    have H := ha (h^2 * t⁻¹) t 1
    rw [walk_product five, start] at H
    simpa only [one_mul, inv_one, mul_one, inv_mul_cancel_right,
      ← pow_mul, show (2:ℕ)*3 = 5+1 by rfl, pow_succ h 5, five h,
      inv_eq_one] using H
  · intro hp b t z
    rw [walk_product five, hp, inv_one, one_mul]

#print axioms walk_fixed_iff
#print axioms walk_mid
#print axioms walk_inverse
#print axioms walk_swap
#print axioms walk_product
#print axioms universal
end Pentagon.Middle
