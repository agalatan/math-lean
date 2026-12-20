import Mathlib.GroupTheory.FreeGroup.Basic

/-! Two ways to test the 42-letter J₂ in a group of exponent five. -/
namespace J2Square
variable {G : Type*} [Group G]

theorem recover (exp5 : ∀ g : G, g ^ 5 = 1) (g : G) : (g ^ 2) ^ 3 = g := by
  rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, exp5, one_mul]

theorem square_test (exp5 : ∀ g : G, g ^ 5 = 1) (g : G) : g ^ 2 = 1 ↔ g = 1 := by
  constructor
  · intro h
    exact (recover exp5 g).symm.trans (by rw [h, one_pow])
  · rintro rfl
    exact one_pow _

theorem two_rotations (exp5 : ∀ g : G, g ^ 5 = 1) (u v : G) :
    (u * v) * (v * u) = 1 ↔ u * v = 1 := by
  have E : (u * v) * (v * u) = 1 ↔ u ^ 2 * v ^ 2 = 1 := by
    rw [pow_two, pow_two, mul_assoc u u, mul_eq_one_comm (a := u) (b := u * (v * v))]
    simp only [mul_assoc]
  rw [E, mul_eq_one_iff_eq_inv, mul_eq_one_iff_eq_inv, ← inv_pow]
  constructor
  · intro h
    exact (recover exp5 u).symm.trans ((congrArg (fun z : G => z ^ 3) h).trans (recover exp5 v⁻¹))
  · exact fun h => congrArg (fun z : G => z ^ 2) h

def word := "aabABABaBBabAbABababABBABaBabAABabbabAbbAB".toList
def short := "bAbABababABBABaBabAABabbabAbbABaabABABBaabABABaBBabAbABababABBABaBabAABabbab".toList
def front := "aabABAB".toList
def middle := "aBBabAbABababABBABaBabAABabbabAbbA".toList
def back := "B".toList

theorem spellings : word.length = 42 ∧ short.length = 76 ∧
    word = front ++ (middle ++ back) ∧
    (middle ++ (back ++ front)) ++ ((back ++ front) ++ middle) =
      "aBBa".toList ++ (short ++ "AbbA".toList) := by decide +kernel

variable (a b : G)
def letter (c : Char) := if c = 'a' then a else if c = 'b' then b else
  if c = 'A' then a⁻¹ else b⁻¹

def val (w : List Char) := (w.map (letter a b)).prod

theorem cat (x y : List Char) : val a b (x ++ y) = val a b x * val a b y := by
  simp [val]

theorem shortened_test (exp5 : ∀ g : G, g ^ 5 = 1) :
    val a b short = 1 ↔ val a b word = 1 := by
  have inv : val a b "AbbA".toList = (val a b "aBBa".toList)⁻¹ := by
    change val a b ['A','b','b','A'] = (val a b ['a','B','B','a'])⁻¹
    simp [val, letter, mul_inv_rev, mul_assoc]
  have h := congrArg (val a b) spellings.2.2.2
  simp only [cat, inv] at h
  have c := two_rotations exp5 (val a b middle) (val a b back * val a b front)
  have cancel (x y : G) : x * y = x ↔ y = 1 := by
    constructor
    · exact fun eq => mul_left_cancel (eq.trans (mul_one x).symm)
    · exact fun eq => by rw [eq, mul_one]
  rw [h, ← mul_assoc, mul_inv_eq_one, cancel] at c
  rw [c, spellings.2.2.1, cat, cat, mul_eq_one_comm (a := val a b front), mul_assoc]
#print axioms shortened_test
#print axioms square_test
end J2Square
