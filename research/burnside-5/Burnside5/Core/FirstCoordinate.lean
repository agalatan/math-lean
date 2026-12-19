-- burnside-5/Burnside5/Core/FirstCoordinate.lean
import Burnside5.Core.FibonacciOrbit

namespace Burnside5.Burnside.FirstCoordinate

variable {G : Type*} [Group G]

/-- The first coordinate of the proposed fourth return, after two inverse steps. -/
def Equation (x y : G) : Prop :=
  (x * y * x * (y^2)⁻¹)^2 = ((y^2)⁻¹ * ((x^2)⁻¹ * y⁻¹ * (x^2)⁻¹)^2)^2 * y

/-- The single commutation in the new marking. -/
def Test (q v : G) : Prop :=
  Commute (cj q v * q⁻¹) (q * cj q v * (cj q (v^3))⁻¹ * q)

private theorem norm (h : Five G) (x a : G) :
    a * cj a x * cj a (x^2) * cj a (x^3) * cj a (x^4) = 1 := by
  calc
    _ = (a * x⁻¹)^5 * x^5 := by
      unfold cj
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = 1 := by rw [h, h, one_mul]

private theorem stride (h : Five G) (x a : G) :
    a * cj a (x^2) * cj a (x^4) * cj a x * cj a (x^3) = 1 := by
  have p := norm h (x^2) a
  rw [← pow_mul, ← pow_mul, ← pow_mul] at p
  change a * cj a (x^2) * cj a (x^4) * cj a (x^(5+1)) * cj a (x^(5+3)) = 1 at p
  rwa [pow_add, pow_add, h, one_mul, one_mul, pow_one] at p

private theorem pair_iff (h : Five G) (x u v : G) :
    u = v ↔ u * cj u x = v * cj v x := by
  have recov (w : G) : (w * cj w x * (x^2)⁻¹)^3 * x = w := by
    rw [show w * cj w x * (x^2)⁻¹ = (w * x⁻¹)^2 by unfold cj; simp only [pow_two]; group, ← pow_mul]
    change (w * x⁻¹)^(5+1) * x = w
    rw [pow_succ, h, one_mul, inv_mul_cancel_right]
  exact ⟨by rintro rfl; rfl, fun e => (recov u).symm.trans (by rw [e, recov])⟩

private theorem cut {a b : G} (p : a*b = 1) : a = b⁻¹ ∧ b = a⁻¹ :=
  ⟨mul_eq_one_iff_eq_inv.mp p, (mul_eq_one_iff_inv_eq.mp p).symm⟩

private theorem reduce_row {a b c d e : G}
    (n : a*b*c*d*e = 1) (m : a*c*e*b*d = 1) :
    (d * (e*d⁻¹*b⁻¹*a*e⁻¹*c⁻¹) * a⁻¹ * d⁻¹)⁻¹ = c*d*c⁻¹*b*c ∧
    (b*c*b⁻¹*a*b) * (c*d*c⁻¹*b*c) = a⁻¹*(e^2)⁻¹*d⁻¹ := by
  obtain ⟨_, cde⟩ := cut (show a*b*(c*d*e) = 1 by simpa only [mul_assoc] using n)
  obtain ⟨abc, _⟩ := cut (show a*b*c*(d*e) = 1 by simpa only [mul_assoc] using n)
  obtain ⟨ace, _⟩ := cut (show a*c*e*(b*d) = 1 by simpa only [mul_assoc] using m)
  obtain ⟨_, ebd⟩ := cut (show a*c*(e*b*d) = 1 by simpa only [mul_assoc] using m)
  have abcd := (cut n).1
  have bcd : b*c*d = a⁻¹*e⁻¹ := by rw [← abcd]; group
  have bec : b⁻¹*e⁻¹*c⁻¹ = d*a := by rw [(cut m).2]; group
  constructor
  · calc
      _ = d*(a*c*e)*a⁻¹*(b*d)*(d*e)⁻¹ := by group
      _ = (a*b)⁻¹*(b*d)*(a*b*c) := by rw [← abc, ace]; group
      _ = c*d*(e*b*d)*(a*b*c) := by rw [← cde]; group
      _ = _ := by rw [ebd]; group
  · calc
      _ = b*c*b⁻¹*(a*b*c*d)*c⁻¹*b*c := by group
      _ = b*c*(b⁻¹*e⁻¹*c⁻¹)*b*c := by rw [abcd]; group
      _ = (b*c*d)*(a*b*c) := by rw [bec]; group
      _ = _ := by rw [bcd, abc]; group

private theorem compare {a b c d e x : G} (h : Five G)
    (cd : cj c x = d) (ab : cj a x = b) :
    a⁻¹ * (e^2)⁻¹ * d⁻¹ = c^2 * a^2 * (e^2)⁻¹ * d^2 * b^2 ↔
    Commute (c^2 * (a^2)⁻¹) (a⁻¹ * (e^2)⁻¹ * d^2 * x⁻¹) := by
  let Z := c^2 * (a^2)⁻¹
  let T := a⁻¹ * (e^2)⁻¹ * d^2 * x⁻¹
  have p : Z * T * (x * b^2) = c^2 * a^2 * (e^2)⁻¹ * d^2 * b^2 := by
    calc
      _ = c^2 * (a^5)⁻¹ * a^2 * (e^2)⁻¹ * d^2 * b^2 := by unfold Z T; group
      _ = _ := by rw [h, inv_one, mul_one]
  have r : T * Z * (x * b^2) = a⁻¹ * (e^2)⁻¹ * d⁻¹ := by
    calc
      _ = a⁻¹ * (e^2)⁻¹ * d^2 * (cj c x)^2 * ((cj a x)^2)⁻¹ * b^2 := by
        unfold Z T cj
        simp only [pow_two]
        group
      _ = a⁻¹ * (e^2)⁻¹ * d^5 * d⁻¹ := by rw [cd, ab]; group
      _ = _ := by rw [h, mul_one]
  change _ ↔ Z * T = T * Z
  rw [← mul_right_cancel_iff (a := x * b^2) (b := Z * T), p, r, eq_comm]

/-- The first-coordinate equation is equivalent to one commutation in an
invertible marking of the two generators. -/
theorem equation_iff (h : Five G) (x y : G) :
    Equation x y ↔ Test ((y * x^2)^2 * x^2) (x^2) := by
  let a := y * x^2
  let b := cj a x
  let c := cj a (x^2)
  let d := cj a (x^3)
  let e := cj a (x^4)
  have bc : cj b x = c := by unfold b c cj; rw [pow_two]; group
  have cd : cj c x = d := by unfold c d cj; group
  have de : cj d x = e := by unfold d e cj; group
  have ea : cj e x = a := by
    rw [show cj e x = cj a (x^5) by unfold e cj; group, h]; simp [cj]
  obtain ⟨step, prod⟩ := reduce_row (norm h x a) (stride h x a)
  -- Reduce the input to s = r², then compare the products of consecutive translates.
  let s := b*c*b⁻¹*a*b
  let r := c^2*a^2
  have sx : cj s x = c*d*c⁻¹*b*c := by
    calc
      _ = cj b x * cj c x * (cj b x)⁻¹ * cj a x * cj b x := by unfold s cj; group
      _ = _ := by rw [bc, cd]
  have rx : cj (r^2) x = (d^2 * b^2)^2 := by
    rw [Split.cj_sq, show cj r x = (cj c x)^2 * b^2 by
      unfold r b cj; simp only [pow_two]; group, cd]
  have square : r^2 * cj (r^2) x = c^2*a^2*(e^2)⁻¹*d^2*b^2 := by
    have str := stride h x (a^2)⁻¹
    simp only [Split.cj_inv, Split.cj_sq] at str
    have cut2 := (cut (show (a^2)⁻¹ * (c^2)⁻¹ * (e^2)⁻¹ * ((b^2)⁻¹ * (d^2)⁻¹) = 1 by
      simpa only [mul_assoc] using str)).1
    have key : c^2*a^2*d^2*b^2 = (e^2)⁻¹ := by
      rw [mul_inv_rev, inv_inv, inv_inv] at cut2
      rw [mul_assoc (c^2*a^2), ← cut2]; group
    rw [rx, ← key]; unfold r; simp only [pow_two]; group
  have db : d⁻¹*b⁻¹ = (y^2)⁻¹ * x := by
    calc
      _ = (x^5)⁻¹ * (y^2)⁻¹ * x := by unfold d b a cj; rw [pow_two y]; group
      _ = _ := by rw [h, inv_one, one_mul]
  have bd : b⁻¹*d⁻¹ = x⁻¹ * ((x^2)⁻¹ * y⁻¹ * (x^2)⁻¹)^2 := by
    calc
      _ = x⁻¹ * ((x^2)⁻¹ * y⁻¹ * (x^2)⁻¹)^2 * x^5 := by
        unfold b d a cj; rw [pow_two (_ * _)]; group
      _ = _ := by rw [h, mul_one]
  have first : x*y*x*(y^2)⁻¹ = e*d⁻¹*b⁻¹*x⁻¹ := by
    have ex : e = x*y*x := by
      calc
        _ = (x^5)⁻¹ * (x*y*x) * x^5 := by unfold e a cj; group
        _ = _ := by rw [h, inv_one, one_mul, mul_one]
    rw [ex, mul_assoc (x*y*x), db]; group
  have second : (y^2)⁻¹ * ((x^2)⁻¹ * y⁻¹ * (x^2)⁻¹)^2 = d⁻¹ * (b^2)⁻¹ * d⁻¹ := by
    rw [show d⁻¹ * (b^2)⁻¹ * d⁻¹ = d⁻¹*b⁻¹*(b⁻¹*d⁻¹) by rw [pow_two]; group, db, bd]
    group
  have left : (d * ((x*y*x*(y^2)⁻¹)^2*x^2) * a⁻¹ * d⁻¹)⁻¹ = cj s x := by
    rw [first, sx, show (e*d⁻¹*b⁻¹*x⁻¹)^2*x^2 = e*d⁻¹*b⁻¹*a*e⁻¹*c⁻¹ by
      calc
        _ = e*d⁻¹*b⁻¹*cj e x*(cj d x)⁻¹*(cj b x)⁻¹ := by
          rw [pow_two]; unfold cj; group
        _ = _ := by rw [ea, de, bc]]
    exact step
  have right : (d * (((y^2)⁻¹ * ((x^2)⁻¹ * y⁻¹ * (x^2)⁻¹)^2)^2*y*x^2) * a⁻¹ * d⁻¹)⁻¹ =
      cj (r^2) x := by
    rw [second, rx]; unfold a; simp only [pow_two (_ * _)]; group
  have orig : Equation x y ↔ s = r^2 := by
    unfold Equation
    rw [← mul_right_cancel_iff (a := x^2), ← mul_left_cancel_iff (a := d),
      ← mul_right_cancel_iff (a := a⁻¹), ← mul_right_cancel_iff (a := d⁻¹), ← inv_inj, left, right]
    unfold cj
    rw [mul_right_cancel_iff, mul_left_cancel_iff]
  have row : s * cj s x = a⁻¹ * (e^2)⁻¹ * d⁻¹ := by rw [sx]; exact prod
  rw [orig, pair_iff h x, row, square, compare h cd (show cj a x = b from rfl)]
  let q := a^2 * x^2
  have z : cj q (x^2) * q⁻¹ = c^2 * (a^2)⁻¹ := by
    unfold c; rw [← Split.cj_sq]; unfold q cj; group
  have t : q * cj q (x^2) * (cj q ((x^2)^3))⁻¹ * q = a⁻¹ * (e^2)⁻¹ * d^2 * x⁻¹ := by
    calc
      _ = a^5 * a⁻¹ * (x^4)⁻¹ * (a^2)⁻¹ * x^6 * a^2 * x^2 := by
        unfold q cj; group
      _ = _ := by
        rw [h, one_mul, show x^6 = x by rw [pow_succ, h, one_mul]]
        unfold d e
        rw [← Split.cj_sq, ← Split.cj_sq]; unfold cj; group
  change _ ↔ Test q (x^2)
  rw [Test, z, t]

/-- The same criterion using only the translates of indices zero, one and three. -/
theorem test_iff (q v : G) :
    Test q v ↔ (cj q v)^2 * (cj q (v^3))⁻¹ * q^2 =
      q * cj q v * (cj q (v^3))⁻¹ * q * cj q v := by
  let b := cj q v
  let d := cj q (v^3)
  change b*q⁻¹*(q*b*d⁻¹*q) = q*b*d⁻¹*q*(b*q⁻¹) ↔ b^2*d⁻¹*q^2 = q*b*d⁻¹*q*b
  rw [← mul_right_cancel_iff (a := q), pow_two, pow_two]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- The marking can be inverted inside any group of exponent dividing five. -/
theorem inverse_iff (h : Five G) (q v : G) :
    Equation (v^3) ((q * v⁻¹)^3 * v⁻¹) ↔ Test q v := by
  have root (w : G) : (w^3)^2 = w := by
    rw [← pow_mul]; change w^(5+1) = w; rw [pow_succ, h, one_mul]
  rw [equation_iff h, root, inv_mul_cancel_right, root, inv_mul_cancel_right]

/-- Adjacent commutation suffices, without any further hypothesis on the ambient group. -/
theorem test_of_commute (h : Five G) {q v : G} (adj : Commute q (cj q v)) : Test q v := by
  let N := Normalizer.N v q
  have ab := Fibonacci.commuting_row h adj
  have a : q ∈ N := Subgroup.subset_closure (by simp)
  have b : cj q v ∈ N := Subgroup.subset_closure (by simp [Normalizer.b])
  have d : cj q (v^3) ∈ N := Subgroup.subset_closure (by simp [Normalizer.f])
  exact congrArg Subtype.val (ab.is_comm.comm
    (⟨_, N.mul_mem b (N.inv_mem a)⟩ : N)
    (⟨_, N.mul_mem (N.mul_mem (N.mul_mem a b) (N.inv_mem d)) a⟩ : N))

end Burnside5.Burnside.FirstCoordinate
