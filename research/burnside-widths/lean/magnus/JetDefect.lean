-- JetDefect.lean
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Ring.Divisibility.Basic
namespace JetDefect
variable {R : Type*} [CommRing R] [IsDomain R]

def Compatible (a b u v : R) : Prop :=
  a ∣ u ∧ a+b ∣ v ∧ b ∣ v-u

/-- A three-point compatible map can fail polynomial interpolation
exactly when multiplication by a modulo b has a kernel. -/
theorem defect_iff {a b : R} (ha : a ≠ 0) (hc : a+b ≠ 0) :
    (∀ u v : R, Compatible a b u v →
        a*b*(a+b) ∣ (a+b)*u - a*v) ↔
    (∀ z : R, b ∣ a*z → b ∣ z) := by
  constructor
  · intro h z hz
    have hcpt : Compatible a b (a*z) 0 :=
      ⟨dvd_mul_right a z, dvd_zero _, by simpa using dvd_neg.mpr hz⟩
    obtain ⟨w, hw⟩ := h _ _ hcpt
    refine ⟨w, mul_left_cancel₀ (mul_ne_zero ha hc) ?_⟩
    calc
      a*(a+b)*z = (a+b)*(a*z)-a*0 := by ring
      _ = a*b*(a+b)*w := hw
      _ = a*(a+b)*(b*w) := by ring
  · rintro h u v ⟨⟨s,rfl⟩,⟨t,rfl⟩,hdiv⟩
    have hh : b ∣ a*(s-t) := by
      rw [show a*(s-t) = b*t - ((a+b)*t-a*s) by ring]
      exact dvd_sub (dvd_mul_right b t) hdiv
    obtain ⟨w, hw⟩ := h _ hh
    refine ⟨w, ?_⟩
    calc
      (a+b)*(a*s)-a*((a+b)*t) = a*(a+b)*(s-t) := by ring
      _ = a*b*(a+b)*w := by rw [hw]; ring
/-- Exact interpolation by a polynomial in Newton form at 0, a and a+b. -/
theorem interpolate_iff {a b u v : R} (ha : a ≠ 0) (hc : a+b ≠ 0)
    (h : Compatible a b u v) :
    (a*b*(a+b) ∣ (a+b)*u - a*v) ↔
    ∃ s w : R, u = a*s ∧ v = (a+b)*s + (a+b)*b*w := by
  constructor
  · obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, _⟩ := h
    rintro ⟨z, hz⟩
    have hz' : s-t = b*z := by
      apply mul_left_cancel₀ (mul_ne_zero ha hc)
      calc
        a*(a+b)*(s-t) = (a+b)*u-a*v := by rw [hs, ht]; ring
        _ = a*b*(a+b)*z := hz
        _ = a*(a+b)*(b*z) := by ring
    refine ⟨s, -z, hs, ?_⟩
    rw [ht, show t = s-b*z by rw [← hz']; ring]
    ring
  · rintro ⟨s, w, hu, hv⟩
    refine ⟨-w, ?_⟩
    rw [hu, hv]
    ring
end JetDefect
