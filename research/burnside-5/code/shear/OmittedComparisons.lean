-- codex-8e3d, #778. Collect the shear powers and undo each possible product.
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Subgroup.Basic

namespace OmittedComparisons

variable {G : Type*} [Group G]

/-- The shear relation persists at all simultaneous powers. -/
theorem move (a s y : G) (step : a * y = s⁻¹ * a * s) (comm : Commute s y) (i : ℕ) :
    a * y ^ i = (s ^ i)⁻¹ * a * s ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← mul_assoc,ih,mul_assoc _ (s ^ i) y,(comm.pow_left i).eq,
      ← mul_assoc,mul_assoc _ a y,step,pow_succ]
    group

/-- After renormalizing the stride relative to the displacement, put t = s^i,
Y = y^i. Collect the three powers of t. -/
theorem collect (a t Y : G) (step : a * Y = t⁻¹ * a * t) (comm : Commute t Y)
    (n : ℕ) :
    a * (Y⁻¹ * t ^ n * a * Y) = t * a * (t⁻¹ * t ^ n * t⁻¹) * a * t := by
  have neg : a * Y⁻¹ = t * a * t⁻¹ := by
    calc
      _ = t * (t⁻¹ * a * t) * Y⁻¹ * t⁻¹ := by
        rw [← mul_assoc t (t⁻¹ * a) t, mul_assoc (t * (t⁻¹ * a)) t Y⁻¹,
            (comm.inv_right).eq]
        group
      _ = _ := by rw [← step]; group
  calc
    _ = (a * Y⁻¹) * t ^ n * (a * Y) := by group
    _ = _ := by rw [neg,step]; group

variable (exp : ∀ g : G, g ^ 25 = 1)

include exp in
lemma of_square (H : Subgroup G) (u : G) (h : u ^ 2 ∈ H) : u ∈ H := by
  have e : (u ^ 2) ^ 13 = u := by
    calc
      _ = u ^ 25 * u := by group
      _ = _ := by rw [exp,one_mul]
  simpa only [e] using H.pow_mem h 13

include exp in
lemma of_cube (H : Subgroup G) (u : G) (h : u ^ 3 ∈ H) : u ∈ H := by
  have e : (u ^ 3) ^ 17 = u := by
    calc
      _ = (u ^ 25) ^ 2 * u := by group
      _ = _ := by rw [exp,one_pow,one_mul]
  simpa only [e] using H.pow_mem h 17

/-- Only adjacent commutation is needed for the square with middle power -1. -/
lemma double (a t Y : G) (step : a * Y = t⁻¹ * a * t) (comm : Commute t Y) :
    let h := t * a * t⁻¹ * a * t
    h * a⁻¹ * h * a ^ 3 = (t * a ^ 3) ^ 2 := by
  have e : a⁻¹ * t * a = t * Y⁻¹ := by
    calc
      _ = a⁻¹ * t * (a * Y) * Y⁻¹ := by group
      _ = _ := by rw [step]; group
  have c : Commute (a⁻¹ * t * a) t := by
    rw [e]
    exact (Commute.refl t).mul_left (comm.inv_right.symm)
  have f : t⁻¹ * a * t * a⁻¹ * t = a * t * a⁻¹ := by
    calc
      _ = a * (a⁻¹ * t * a)⁻¹ * (t * (a⁻¹ * t * a)) * a⁻¹ := by group
      _ = _ := by rw [← c.eq]; group
  dsimp only
  calc
    _ = t * a * (t⁻¹ * a * t * a⁻¹ * t) * a * t⁻¹ * a * t * a ^ 3 := by group
    _ = _ := by rw [f]; simp only [pow_succ,pow_zero]; group

include exp in
/-- n represents the nonzero stride difference divided by the nonzero
displacement, modulo five. The proof uses no finite quotient. -/
theorem recover (H : Subgroup G) (a t Y : G) (step : a * Y = t⁻¹ * a * t)
    (comm : Commute t Y) (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4)
    (ha : a ∈ H) (hz : Y⁻¹ * t ^ n * a * Y ∈ H) : t ∈ H := by
  have h := H.mul_mem ha hz
  rw [collect a t Y step comm] at h
  rcases hn with rfl | rfl | rfl | rfl
  · rw [show t⁻¹ * t ^ 1 * t⁻¹ = t⁻¹ by group] at h
    have d := H.mul_mem (H.mul_mem (H.mul_mem h (H.inv_mem ha)) h) (H.pow_mem ha 3)
    rw [double a t Y step comm] at d
    have m := of_square exp H _ d
    simpa using H.mul_mem m (H.inv_mem (H.pow_mem ha 3))
  · have d := H.mul_mem h (H.pow_mem ha 2)
    rw [show t * a * (t⁻¹ * t ^ 2 * t⁻¹) * a * t * a ^ 2 = (t * a ^ 2) ^ 2 by
      simp only [pow_succ,pow_zero]; group] at d
    have m := of_square exp H _ d
    simpa using H.mul_mem m (H.inv_mem (H.pow_mem ha 2))
  · have d := H.mul_mem h ha
    rw [show t * a * (t⁻¹ * t ^ 3 * t⁻¹) * a * t * a = (t * a) ^ 3 by
      rw [pow_succ (t * a) 2,sq (t * a)]; group] at d
    have m := of_cube exp H _ d
    simpa using H.mul_mem m (H.inv_mem ha)
  · rw [show t * a * (t⁻¹ * t ^ 4 * t⁻¹) * a * t = (t * a * t) ^ 2 by
      simp only [pow_succ,pow_zero]; group] at h
    have m := H.mul_mem (of_square exp H _ h) ha
    rw [show t * a * t * a = (t * a) ^ 2 by rw [sq]; group] at m
    simpa using H.mul_mem (of_square exp H _ m) (H.inv_mem ha)

end OmittedComparisons

#print axioms OmittedComparisons.move
#print axioms OmittedComparisons.recover
