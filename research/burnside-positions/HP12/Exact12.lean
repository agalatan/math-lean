-- codex-2f29
import Petresco

/-! Exact compressed expansion of the ordered twelfth Hall–Petresco coefficient.
All identities in this file hold in the ordinary free group before taking any quotient.
The count calculations use a second interpretation of the same expression. -/

namespace Burnside5.Burnside.Exact12
open Petresco
variable {G : Type*} [Group G]

/-- Row n runs from conjugating word y up to yⁿ. -/
def row (x y : G) : ℕ → G
  | 0 => 1
  | n+1 => row x y n * cj (cm x y) (y^(n+1))

/-- Each new row shifts all earlier conjugating words by appending xy. -/
def triangle (x y : G) : ℕ → G
  | 0 => 1
  | n+1 => cj (triangle x y n) (x*y) * row x y n

theorem row_eq (x y : G) (n : ℕ) : row x y n = cj (cm x (y^n)) y := by
  induction n with
  | zero => simp [row, cj, cm]
  | succ n ih =>
    rw [row, ih, pow_succ]
    unfold cm cj
    group

theorem triangle_eq (x y : G) (n : ℕ) :
    triangle x y n = ((x*y)^n)⁻¹ * (x^n * y^n) := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [triangle, ih, row_eq, pow_succ, pow_succ, pow_succ]
    unfold cm cj
    group

theorem swap_triangle (x y : G) (n : ℕ) :
    triangle y x (n+1) = cj (triangle x y (n+1) * cm (y^(n+1)) (x^n)) x := by
  have aux : (y*x)^(n+1) = cj ((x*y)^(n+1)) x := by
    have e : y*x = x⁻¹ * (x*y) * (x⁻¹)⁻¹ := by group
    unfold cj
    rw [e, conj_pow, inv_inv]
  rw [triangle_eq, triangle_eq, aux, pow_succ x]
  unfold cm cj
  group

def tailTerms (x y : G) (m : ℕ) : ℕ → G
  | 0 => 1
  | i+1 => tailTerms x y m i * coeff (powers x y) (i+2) ^ m.choose (i+2)

theorem split_terms (x y : G) (m n : ℕ) :
    terms (coeff (powers x y)) m (n+2) = (x*y)^m * tailTerms x y m n := by
  induction n with
  | zero =>
    obtain ⟨h0,h1⟩ := initial x y
    simp [terms,tailTerms,h0,h1]
  | succ n ih => rw [Nat.succ_add, terms, ih, tailTerms, mul_assoc]

theorem step (x y : G) (n : ℕ) : coeff (powers x y) (n+2) =
    (tailTerms x y (n+2) n)⁻¹ * triangle x y (n+2) := by
  have h := expand (powers x y) (n+2)
  rw [terms, Nat.choose_self, pow_one, split_terms] at h
  rw [triangle_eq, ← powers, ← h, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left]

section Program
variable {A : Type*} [Mul A] [Inv A] [Pow A ℕ]

def c2 (d : ℕ → A) : A :=
  d 2

def c3 (d : ℕ → A) : A :=
  (c2 d ^ (3 : ℕ))⁻¹ * d 3

def c4 (d : ℕ → A) : A :=
  (c2 d ^ (6 : ℕ) * c3 d ^ (4 : ℕ))⁻¹ * d 4

def c5 (d : ℕ → A) : A :=
  (c2 d ^ (10 : ℕ) * c3 d ^ (10 : ℕ) * c4 d ^ (5 : ℕ))⁻¹ * d 5

def c6 (d : ℕ → A) : A :=
  (c2 d ^ (15 : ℕ) * c3 d ^ (20 : ℕ) * c4 d ^ (15 : ℕ) * c5 d ^ (6 : ℕ))⁻¹ *
    d 6

def c7 (d : ℕ → A) : A :=
  (c2 d ^ (21 : ℕ) * c3 d ^ (35 : ℕ) * c4 d ^ (35 : ℕ) * c5 d ^ (21 : ℕ) *
    c6 d ^ (7 : ℕ))⁻¹ * d 7

def c8 (d : ℕ → A) : A :=
  (c2 d ^ (28 : ℕ) * c3 d ^ (56 : ℕ) * c4 d ^ (70 : ℕ) * c5 d ^ (56 : ℕ) *
    c6 d ^ (28 : ℕ) * c7 d ^ (8 : ℕ))⁻¹ * d 8

def c9 (d : ℕ → A) : A :=
  (c2 d ^ (36 : ℕ) * c3 d ^ (84 : ℕ) * c4 d ^ (126 : ℕ) * c5 d ^ (126 : ℕ) *
    c6 d ^ (84 : ℕ) * c7 d ^ (36 : ℕ) * c8 d ^ (9 : ℕ))⁻¹ * d 9

def c10 (d : ℕ → A) : A :=
  (c2 d ^ (45 : ℕ) * c3 d ^ (120 : ℕ) * c4 d ^ (210 : ℕ) * c5 d ^ (252 : ℕ) *
    c6 d ^ (210 : ℕ) * c7 d ^ (120 : ℕ) * c8 d ^ (45 : ℕ) * c9 d ^ (10 : ℕ))⁻¹ *
    d 10

def c11 (d : ℕ → A) : A :=
  (c2 d ^ (55 : ℕ) * c3 d ^ (165 : ℕ) * c4 d ^ (330 : ℕ) * c5 d ^ (462 : ℕ) *
    c6 d ^ (462 : ℕ) * c7 d ^ (330 : ℕ) * c8 d ^ (165 : ℕ) * c9 d ^ (55 : ℕ) *
    c10 d ^ (11 : ℕ))⁻¹ * d 11

def c12 (d : ℕ → A) : A :=
  (c2 d ^ (66 : ℕ) * c3 d ^ (220 : ℕ) * c4 d ^ (495 : ℕ) * c5 d ^ (792 : ℕ) *
    c6 d ^ (924 : ℕ) * c7 d ^ (792 : ℕ) * c8 d ^ (495 : ℕ) * c9 d ^ (220 : ℕ) *
    c10 d ^ (66 : ℕ) * c11 d ^ (12 : ℕ))⁻¹ * d 12


end Program

section Exact
variable (x y : G)

theorem c2_eq : c2 (triangle x y) = coeff (powers x y) 2 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, step x y 0, c2]
  simp only [tailTerms, inv_one, one_mul]

theorem c3_eq : c3 (triangle x y) = coeff (powers x y) 3 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, step x y 1, c3]
  simp only [tailTerms, one_mul, c2_eq]
  rfl

theorem c4_eq : c4 (triangle x y) = coeff (powers x y) 4 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, step x y 2, c4]
  simp only [tailTerms, one_mul, c2_eq, c3_eq]
  rfl

theorem c5_eq : c5 (triangle x y) = coeff (powers x y) 5 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, step x y 3, c5]
  simp only [tailTerms, one_mul, c2_eq, c3_eq, c4_eq]
  rfl

theorem c6_eq : c6 (triangle x y) = coeff (powers x y) 6 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, step x y 4, c6]
  simp only [tailTerms, one_mul, c2_eq, c3_eq, c4_eq, c5_eq]
  rfl

theorem c7_eq : c7 (triangle x y) = coeff (powers x y) 7 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, step x y 5, c7]
  simp only [tailTerms, one_mul, c2_eq, c3_eq, c4_eq, c5_eq, c6_eq]
  rfl

theorem c8_eq : c8 (triangle x y) = coeff (powers x y) 8 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, step x y 6, c8]
  simp only [tailTerms, one_mul, c2_eq, c3_eq, c4_eq, c5_eq, c6_eq,
    c7_eq]
  rfl

theorem c9_eq : c9 (triangle x y) = coeff (powers x y) 9 := by
  rw [show (9 : ℕ) = 7 + 2 from rfl, step x y 7, c9]
  simp only [tailTerms, one_mul, c2_eq, c3_eq, c4_eq, c5_eq, c6_eq,
    c7_eq, c8_eq]
  rfl

theorem c10_eq : c10 (triangle x y) = coeff (powers x y) 10 := by
  rw [show (10 : ℕ) = 8 + 2 from rfl, step x y 8, c10]
  simp only [tailTerms, one_mul, c2_eq, c3_eq, c4_eq, c5_eq, c6_eq,
    c7_eq, c8_eq, c9_eq]
  rfl

theorem c11_eq : c11 (triangle x y) = coeff (powers x y) 11 := by
  rw [show (11 : ℕ) = 9 + 2 from rfl, step x y 9, c11]
  simp only [tailTerms, one_mul, c2_eq, c3_eq, c4_eq, c5_eq, c6_eq,
    c7_eq, c8_eq, c9_eq, c10_eq]
  rfl

theorem c12_eq : c12 (triangle x y) = coeff (powers x y) 12 := by
  rw [show (12 : ℕ) = 10 + 2 from rfl, step x y 10, c12]
  simp only [tailTerms, one_mul, c2_eq, c3_eq, c4_eq, c5_eq, c6_eq,
    c7_eq, c8_eq, c9_eq, c10_eq, c11_eq]
  rfl

end Exact

theorem combined (x y : G) :
    tailTerms y x 12 10 * c12 (triangle y x) =
      cj (tailTerms x y 12 10 * c12 (triangle x y) * cm (y^12) (x^11)) x := by
  rw [c12_eq, c12_eq, show (12 : ℕ) = 10 + 2 from rfl, step x y 10, step y x 10,
    mul_inv_cancel_left, mul_inv_cancel_left]
  exact swap_triangle x y 11

/-- Count a concatenation by addition, inverse by the same count, power by scaling. -/
structure Cost where
  n : ℕ

instance : Mul Cost := ⟨fun a b ↦ ⟨a.n + b.n⟩⟩
instance : Inv Cost := ⟨fun a ↦ a⟩
instance : Pow Cost ℕ := ⟨fun a k ↦ ⟨a.n * k⟩⟩

/-- Row i has i conjugates of the simple commutator, so a triangle has n choose 2. -/
theorem conjugates : (c12 (fun i ↦ Cost.mk (i.choose 2))).n = 13496678316 := by
  decide +kernel

/-- Cost of the alternative spelling using (xy)⁻ⁱ xⁱ yⁱ before free reduction. -/
theorem raw : (c12 (fun i ↦ Cost.mk (4*i))).n = 77886363504 := by
  decide +kernel

#print axioms row_eq
#print axioms triangle_eq
#print axioms swap_triangle
#print axioms c12_eq
#print axioms combined
#print axioms conjugates
#print axioms raw

end Burnside5.Burnside.Exact12
