-- codex-8e3d, #145. Local word calculations for TEN.md.
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Commute.Basic

namespace BurnsideTen
variable {G : Type*} [Group G]

def cj (a b : G) := b⁻¹ * a * b
def cm (a b : G) := a⁻¹ * cj a b
def A (m n : G) := cm m ((cj m n)^2)
def B (m n : G) := cm (cj m (n^2))⁻¹ ((cj m n)^2)⁻¹
def g (m n : G) := (n^2)⁻¹ * m
def U (a b c d : G) := cj c b * a^2 * d

theorem ten (a b c d e : G)
    (h : Commute (a⁻¹*d⁻¹*a⁻¹*e*d*b) a) :
    (a⁻¹*d⁻¹*a⁻¹*e*d*b) * (a*c*a*b⁻¹*c⁻¹*e⁻¹) = 1 ↔
      e*d*b*c*a = a*d*e*c*b := by
  have he : a*c*a*b⁻¹*c⁻¹*e⁻¹ = a*(c*a*b⁻¹*c⁻¹*e⁻¹) := by group
  rw [he, ← mul_assoc, h.eq]
  constructor
  · intro w
    have hh := congrArg (fun z ↦ a*d*z*e*c*b) w
    convert hh using 1 <;> group
  · intro w
    have hh := congrArg (fun z ↦ d⁻¹*a⁻¹*z*b⁻¹*c⁻¹*e⁻¹) w
    convert hh using 1 <;> group

theorem forward (a b c d e : G) (norm : e*d*c*b*a = 1) :
    Commute (a⁻¹*d⁻¹*a⁻¹*e*d*b) a ↔ Commute a (U a b c d) := by
  have he : e*d = (c*b*a)⁻¹ := by
    have w := congrArg (fun z ↦ z*(c*b*a)⁻¹) norm
    convert w using 1 <;> group
  have idn : (a⁻¹*d⁻¹*a⁻¹*e*d*b)⁻¹ = U a b c d * a := by
    rw [mul_assoc (a⁻¹*d⁻¹*a⁻¹) e d, he]
    unfold U cj
    group
  have eq : ∀ x : G, Commute x a ↔ Commute x⁻¹ a := fun x ↦
    ⟨fun h ↦ h.inv_left, fun h ↦ by simpa using h.inv_left⟩
  rw [eq, idn]
  unfold Commute SemiconjBy
  constructor
  · intro w
    have z := congrArg (fun x ↦ x*a⁻¹) w.symm
    convert z using 1 <;> group
  · intro w
    rw [← mul_assoc a, w]

def shift (a n : G) := n*a*n*a^2

theorem factors (a n h k : G)
    (ha : Commute a h) (hd : Commute (cj a (n⁻¹^2)) k)
    (he : cj a n⁻¹ = h⁻¹*k) :
    cj a (h * shift a n) = cj (cj a (n^2)) (cj a n * a^2) ∧
    cj a (h * shift a n)⁻¹ = cj a (n⁻¹^2) := by
  constructor
  · have hh : h⁻¹*a*h=a := by rw [mul_assoc, ha.eq, inv_mul_cancel_left]
    unfold cj shift
    calc
      _ = (n*a*n*a^2)⁻¹ * (h⁻¹*a*h) * (n*a*n*a^2) := by group
      _ = _ := by rw [hh]; group
  · calc
      _ = cj (cj a (n⁻¹^2)) ((cj a n⁻¹)⁻¹*h⁻¹) := by unfold cj shift; group
      _ = cj (cj a (n⁻¹^2)) k⁻¹ := by rw [he]; congr 1; group
      _ = _ := by unfold cj at hd ⊢; rw [inv_inv, ← hd.eq, mul_inv_cancel_right]

theorem recover (a n : G) (five : (n*a)^5 = 1) :
    (shift a n * a⁻¹)^3 * a⁻¹ = n := by
  calc
    _ = (n*a)^5*n := by unfold shift; simp only [pow_succ,pow_zero]; group
    _ = n := by rw [five,one_mul]

theorem centered (a b c d : G) (h : Commute a (U a b c d)) :
    Commute a (cj c (b*a^2)*d) := by
  have w : cj c (b*a^2)*d = (a^2)⁻¹*U a b c d := by unfold U cj; group
  rw [w]
  exact ((Commute.refl a).pow_right 2).inv_right.mul_right h

theorem swappedA (m n : G) :
    A m n = (cj n m)⁻¹ * cj n (m^3) * (cj n (m^2))⁻¹ * n := by
  simp only [A,cm,cj,pow_succ,pow_zero]
  group
  simp [pow_two, mul_assoc]

theorem swappedB (m n : G) :
    B m n = (n^2)⁻¹ * cj n m⁻¹ * (cj n (m⁻¹^3))⁻¹ * cj n (m⁻¹^2) * n := by
  simp only [B,cm,cj,pow_succ,pow_zero]
  group

theorem swappedI (m n : G) (five : (cj n m)^5 = 1) :
    cm (A m n) (g m n) =
    n⁻¹ * cj n (m^2) * (cj n (m^3))⁻¹ * ((cj n m)^2)⁻¹ *
    (cj n (m^2))⁻¹ * cj n (m^4) * (cj n (m^3))⁻¹ * (cj n m)⁻¹ := by
  have h : ((cj n m)^2)⁻¹ = (cj n m)^3 := by
    calc
      _ = ((cj n m)^2)⁻¹ * (cj n m)^5 := by rw [five,mul_one]
      _ = _ := by group
  rw [h,swappedA]
  simp only [cm,cj,g,pow_succ,pow_zero]
  group
  simp [pow_succ, mul_assoc]

theorem six (a b c : G) :
    cm (a*b⁻¹)⁻¹ (b*c⁻¹) = a*b⁻¹*c*a⁻¹*b*c⁻¹ := by
  unfold cm cj
  group

theorem adjacent (m n : G) :
    n*(cj n m)⁻¹ = (cj m n⁻¹)⁻¹*m := by unfold cj; group

#print axioms ten
#print axioms forward
#print axioms factors
#print axioms recover
#print axioms centered
#print axioms swappedA
#print axioms swappedB
#print axioms swappedI
#print axioms six
#print axioms adjacent
end BurnsideTen
