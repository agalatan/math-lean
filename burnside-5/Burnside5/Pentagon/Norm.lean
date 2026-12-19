-- Burnside5/Pentagon/Norm.lean
import Mathlib.Tactic.Group

/-! Reduction of the J₂ fifth power to two triple commutators.
All identities here concern arbitrary groups. -/
namespace PentagonNorm

variable {G : Type*} [Group G]

def br (a b : G) := a⁻¹ * b⁻¹ * a * b
def byRight (a b : G) := b⁻¹ * a * b

def T (a b v : G) := br (br a b) (b * v)
def U (a b v c d : G) :=
  byRight (br (br c d) (v * c)) ((br c d)⁻¹ * c⁻¹ * (a * b))
def E (a b v : G) := (a * b)^2 * v * br a b

private theorem close (p q v r s : G)
    (h : p * v * q = 1) (k : q * s⁻¹ * v * (p * r⁻¹) = 1) :
    p^2 * v * r * byRight s (v * p) * p⁻¹ * q = 1 := by
  have he : s * p * v * r = v * p := by
    calc
      _ = s * p * v * (q * s⁻¹ * v * (p * r⁻¹)) * r := by rw [k, mul_one]
      _ = s * (p * v * q) * s⁻¹ * v * p := by group
      _ = _ := by rw [h]; group
  unfold byRight
  calc
    _ = p * (s * p * v * r) * p⁻¹ * q := by
      -- simplify using the central cancellation first
      rw [← he]; group
    _ = 1 := by rw [he]; group; exact h

theorem factor (a b v c d : G)
    (h : a * b * v * c * d = 1) (k : d * c * v * b * a = 1) :
    a^2 * b^2 * v^2 * c^2 * d^2 =
      E a b v * (T a b v * (U a b v c d)⁻¹) * (E a b v)⁻¹ := by
  have h₁ : a * b * v * (c * d) = 1 := by rw [← mul_assoc, h]
  have h₂ : c * d * (br c d)⁻¹ * v * (a * b * (br a b)⁻¹) = 1 := by
    rw [← k]; unfold br; group
  have h₃ := close _ _ _ _ _ h₁ h₂
  have h₄ : byRight (br c d) (v * (a * b)) * (a * b)⁻¹ * (c * d)
        = (E a b v)⁻¹ := by
    calc
      _ = (E a b v)⁻¹ * ((a * b)^2 * v * br a b * byRight (br c d) (v * (a * b)) *
        (a * b)⁻¹ * (c * d)) := by unfold E; group
      _ = _ := by rw [h₃, mul_one]
  have hv : v * (c * d) = (a*b)⁻¹ := by
    calc
      _ = (a*b)⁻¹ * (a*b*v*(c*d)) := by group
      _ = _ := by rw [h₁, mul_one]
  rw [← h₄]
  calc
    _ = a^2 * b^2 * v * (v * (c * d)) * d⁻¹ * c * d^2 := by simp only [pow_two]; group
    _ = _ := by
      rw [hv]
      unfold T U E br byRight
      simp only [pow_two]
      group

def orbit (h x : G) (i : ℕ) := h^i * x * (h^i)⁻¹

theorem normProduct (h x : G) (hh : h^5 = 1) :
    (x*h)^5 = x * orbit h x 1 * orbit h x 2 * orbit h x 3 * orbit h x 4 := by
  calc
    _ = x * orbit h x 1 * orbit h x 2 * orbit h x 3 * orbit h x 4 * h^5 := by
      unfold orbit
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = _ := by rw [hh, mul_one]

theorem reduce (h x : G) (hh : h^5 = 1) (hp : (x*h)^5 = 1)
    (hm : (x⁻¹*h)^5 = 1) :
    (x^2*h)^5 = 1 ↔ T x (orbit h x 1) (orbit h x 2)
      = U x (orbit h x 1) (orbit h x 2) (orbit h x 3) (orbit h x 4) := by
  rw [normProduct _ _ hh] at hp hm ⊢
  have invs (i : ℕ) : orbit h x⁻¹ i = (orbit h x i)⁻¹ := by unfold orbit; group
  have sq (i : ℕ) : orbit h (x^2) i = (orbit h x i)^2 := by unfold orbit; rw [pow_two, pow_two]; group
  have rev : orbit h x 4 * orbit h x 3 * orbit h x 2 * orbit h x 1 * x = 1 := by
    calc
      _ = (x⁻¹ * orbit h x⁻¹ 1 * orbit h x⁻¹ 2 * orbit h x⁻¹ 3 * orbit h x⁻¹ 4)⁻¹ := by
        simp only [invs]
        group
      _ = 1 := by rw [hm, inv_one]
  rw [sq, sq, sq, sq, factor _ _ _ _ _ hp rev]
  generalize E x _ _ = e
  generalize T x _ _ = t
  generalize U x _ _ _ _ = u
  constructor
  · intro hn
    calc
      _ = e⁻¹ * (e * (t * u⁻¹) * e⁻¹) * e * u := by group
      _ = u := by rw [hn]; group
  · intro ht
    rw [ht]
    group

#print axioms factor
#print axioms reduce

end PentagonNorm
