import J2Orbit

namespace Burnside5.Burnside.J2Orbit
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

private theorem bpow (g : M) (n : ℕ) : (g^n).B = (n : ZMod 5) * g.B := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (0 : ZMod 5) = _ * g.B
    simp
  | succ n ih =>
    rw [pow_succ]
    change (g^n).B + g.B = _
    rw [ih, Nat.cast_succ, add_mul, one_mul]

private theorem diff (g : M) (i j : ℕ)
    (e : g^i * term genA genB 0 = term genA genB 1 * g^i)
    (d : g^j * term genA genB 0 = term genA genB 2 * g^j) :
    j % 5 = (i+i) % 5 := by
  have t0 : term genA genB 0 =
    ⟨0, 0, 0, 1, 4, 0, 1, 4, 2, 0, 0, 4, 1, 4, 0, 0, 1, 1, 4⟩ := by decide +kernel
  have t1 : term genA genB 1 =
    ⟨0, 0, 0, 1, 4, 0, 1, 2, 2, 3, 0, 2, 1, 2, 4, 4, 2, 4, 2⟩ := by decide +kernel
  have t2 : term genA genB 2 =
    ⟨0, 0, 0, 1, 4, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 4, 4, 4, 2⟩ := by decide +kernel
  rw [t0,t1] at e
  rw [t0,t2] at d
  have l := congrArg M.ABB e
  have r := congrArg M.ABB d
  have pm (x y : M) : x*y = prodM x y := rfl
  simp only [pm, prodM, bpow] at l r
  clear e d t0 t1 t2 pm
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add]
  grind only

private theorem reducePow (f : Free.B) (i : ℕ) : f^(i % 5) = f^i := by
  calc
    _ = f^(i % 5 + 5 * (i / 5)) := by rw [pow_add, pow_mul, Free.five, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

/-- Even allowing any order, a cyclic conjugation orbit cannot contain all three terms. -/
theorem noOrbit (f : Free.B) (i j : ℕ)
    (e : f^i * term Free.x Free.y 0 = term Free.x Free.y 1 * f^i)
    (d : f^j * term Free.x Free.y 0 = term Free.x Free.y 2 * f^j) : False := by
  let L := Free.lift expFive genA genB
  have c : j % 5 = (i+i) % 5 := by
    apply diff (L f)
    · simpa only [term, L, map_mul, map_inv, map_pow,
        Free.lift_x, Free.lift_y] using congrArg L e
    · simpa only [term, L, map_mul, map_inv, map_pow,
        Free.lift_x, Free.lift_y] using congrArg L d
  have h : f^j = f^i * f^i := by
    rw [← reducePow f j, c, reducePow, pow_add]
  rw [h, mul_assoc, e, ← mul_assoc, ← mul_assoc] at d
  exact noShift (f^i) e (mul_right_cancel d)

#print axioms noOrbit
end Burnside5.Burnside.J2Orbit
