-- Burnside5/Directions/QuadraticGrid.lean
import Std

namespace Burnside5

namespace Burnside.QuadraticGrid

abbrev K := Fin 5

def cost : List K → Nat
 | [] => 0
 | x :: v => x.val + cost v

theorem cost_zero (n : Nat) : cost (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, cost, ih]

/-- Successively separate the first coordinate in an affine polynomial. -/
def Affine : Nat → (List K → K) → Prop
 | 0, _ => True
 | n+1, f => Affine n (fun v => f (0::v)) ∧ ∃ a : K,
    ∀ x v, v.length = n → f (x::v) = f (0::v) + x*a

/-- In a quadratic the linear coefficient in the first variable is affine
    in the other variables, and its quadratic coefficient is constant. -/
def Quad : Nat → (List K → K) → Prop
 | 0, _ => True
 | n+1, f => Quad n (fun v => f (0::v)) ∧ ∃ g : List K → K, ∃ d : K,
    Affine n g ∧ ∀ x v, v.length = n → f (x::v) = f (0::v) + x*g v + x*x*d

theorem linear_vanish (n : Nat) (f : List K → K) (h : Affine n f)
    (test : ∀ v, v.length = n → cost v ≤ 1 → f v = 0) :
    ∀ v, v.length = n → f v = 0 := by
  induction n generalizing f with
  | zero =>
    intro v hv
    have := List.length_eq_zero_iff.mp hv
    subst v
    exact test [] rfl (by decide)
  | succ n ih =>
    obtain ⟨hl, a, ha⟩ := h
    have h0 := ih _ hl (fun v hv ht => test (0::v) (by simp [hv]) (by simpa [cost] using ht))
    let w : List K := List.replicate n 0
    have hw : w.length = n := by simp [w]
    have h1 := test (1::w) (by simp [hw]) (by simp [w,cost,cost_zero])
    rw [ha 1 w hw, h0 w hw] at h1
    have az : a = 0 := (by decide : ∀ b : K, 0 + 1*b = 0 → b=0) a h1
    intro v hv
    cases v with
    | nil => simp at hv
    | cons x v =>
      have he : v.length = n := by simpa using hv
      rw [ha x v he, h0 v he, az]
      exact (by decide : ∀ b : K, 0 + b*0 = 0) x

theorem two_points : ∀ a d : K,
    0 + 1*a + 1*1*d = 0 → 0 + 2*a + 2*2*d = 0 → d=0 := by decide

/-- Vanishing on 0, each unit vector and all sums of two unit vectors
    suffices in every dimension. The two units may coincide. -/
theorem quadratic_vanish (n : Nat) (f : List K → K) (h : Quad n f)
    (test : ∀ v, v.length = n → cost v ≤ 2 → f v = 0) :
    ∀ v, v.length = n → f v = 0 := by
  induction n generalizing f with
  | zero =>
    intro v hv
    have := List.length_eq_zero_iff.mp hv
    subst v
    exact test [] rfl (by decide)
  | succ n ih =>
    obtain ⟨hl, g, d, hg, ha⟩ := h
    have h0 := ih _ hl (fun v hv ht => test (0::v) (by simp [hv]) (by simpa [cost] using ht))
    let w : List K := List.replicate n 0
    have hw : w.length = n := by simp [w]
    have h1 := test (1::w) (by simp [hw]) (by simp [w,cost,cost_zero])
    have h2 := test (2::w) (by simp [hw]) (by simp [w,cost,cost_zero])
    rw [ha 1 w hw, h0 w hw] at h1
    rw [ha 2 w hw, h0 w hw] at h2
    have dz := two_points _ _ h1 h2
    have gz : ∀ v, v.length = n → g v = 0 := by
      apply linear_vanish n g hg
      intro v hv ht
      have hh := test (1::v) (by simp [hv]) (by change 1 + cost v ≤ 2; omega)
      rw [ha 1 v hv, h0 v hv, dz] at hh
      exact (by decide : ∀ b : K, 0 + 1*b + 1*1*0 = 0 → b=0) _ hh
    intro v hv
    cases v with
    | nil => simp at hv
    | cons x v =>
      have he : v.length = n := by simpa using hv
      rw [ha x v he, h0 v he, dz, gz v he]
      exact (by decide : ∀ b : K, 0 + b*0 + b*b*0 = 0) x

end Burnside.QuadraticGrid

end Burnside5
