import Extra42
/-! Mixed products of five conjugates. The five slopes give three lists up to
cyclic rotation, inversion and generator changes. Three of the slopes hold
universally. This file makes no unconditional claim for slopes 1 and 2. -/
namespace Burnside5.Burnside.Moves.Mixed
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {G : Type*} [Group G]

def w0 : W := digits [1,1,1,1,3,4,1,4,1,1,4,2,4,4,1,2,1,1,4,4,4,4,2,1,4,1,4,4,1,3,1,1,4,3,4,4] false
def w1 : W := digits [1,1,1,1,1,2,4,1,4,3,1,2,1,2,3,3,1,3,1,2,4,4,4,3,1,4,1,2,4,3,4,3,3,3,1,3] false
def w2 : W := digits [1,1,1,1,1,3,4,2,4,2,2,3,4,3,4,2,1,4,1,3,4,4,4,2,1,3,1,3,2,3,4,2,1,4] false
def w3 : W := digits [1,1,1,1,1,1,2,1,4,4,1,1,4,3,4,4,4,4,1,1,2,1,4,4,2,4,1,1,4,1,4,3] false
def w4 : W := digits [1,1,1,1,2,1,4,4,1,1,4,4,1,1,3,1,4,1,4,4,1,3,1,1,4,3,4,4] false
def w5 : W := digits [1,1,1,1,1,2,4,1,4,3,1,2,1,2,2,2,4,3,1,2,4,3,1,2,4,3,1,3] false
def w6 : W := digits [1,1,1,1,1,1,1,2,4,1,4,3,1,2,1,2,1,2,1,3,4,2] false
def w7 : W := digits [1,1,1,1,1,1,1,3,4,2,4,2,4,2,4,3] false
def w8 : W := digits [1,1,1,1,1,1,1,1,1,1] false
private theorem law9 (_h : Five G) : law G [] := nil_law G
private theorem law8 (h : Five G) : law G w8 := by
  apply undo_power h _ 0 2
  apply unred h 0
  have e := normalized h (law9 h) [(false,1)] [(true,1)] false 0
  exact (show _ from e)

private theorem law7 (h : Five G) : law G w7 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law8 h) [(false,4)] [(true,2)] false 0
  exact (show _ from e)

private theorem law6 (h : Five G) : law G w6 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law7 h) [(false,4)] [(true,1)] false 2
  exact (show _ from e)

private theorem law5 (h : Five G) : law G w5 := by
  apply undo_power h _ 15 4
  apply unred h 1
  have e := normalized h (law6 h) [(false,1)] [(true,1)] false 17
  exact (show _ from e)

private theorem law4 (h : Five G) : law G w4 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law5 h) [(false,1)] [(true,2)] true 27
  exact (show _ from e)

private theorem law3 (h : Five G) : law G w3 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law4 h) [(true,1)] [(false,4)] false 5
  exact (show _ from e)

private theorem law2 (h : Five G) : law G w2 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law3 h) [(true,3)] [(false,1)] true 24
  exact (show _ from e)

private theorem law1 (h : Five G) : law G w1 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law2 h) [(false,4)] [(true,1)] false 32
  exact (show _ from e)

private theorem law0 (h : Five G) : law G w0 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law1 h) [(false,1)] [(true,2)] true 35
  exact (show _ from e)


def piece (m k : ℕ) : W :=
  [(false,1),(true,1),(false,4),(true,m+4*k),(false,4),(true,4),(false,1),(true,k)]
def row (m : ℕ) : W := piece m 4 ++ piece m 2 ++ piece m 0 ++ piece m 3 ++ piece m 1

def factor (x y : G) (m k : ℕ) :=
  x*y*x⁻¹*y^m * cj (x⁻¹*y⁻¹*x) (y^k)

def product (x y : G) (m : ℕ) :=
  factor x y m 4 * factor x y m 2 * factor x y m 0 * factor x y m 3 * factor x y m 1

theorem read_row (h : Five G) (x y : G) (m : ℕ) : val x y (row m) = product x y m := by
  have inv4 (a : G) : a^4 = a⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact h a
  have p (k : ℕ) : val x y (piece m k) = factor x y m k := by
    simp only [piece,val,Bool.false_eq_true,↓reduceIte,pow_one,pow_add,pow_mul,inv4,
      inv_pow,factor,cj,mul_one,mul_assoc]
  simp only [row,app,p,product]

def candidate : W := digits [1,1,1,1,4,2,4,4,1,4,1,1,4,4,4,4,1,2,1,1,4,1,4,4,2,1,4,3,4,4,1,3,1,1,3,4] false
-- 0 111141441411434412113421424413114444 36
theorem at0 (h : Five G) : law G (row 0) := by
  apply unred h 0
  exact normalized h (show law G Moves.w0 from extra42 h) [(false,1)] [(true,1)] false 2

-- 1 111142441411444412114144214344131134 36
theorem at1 (h : Five G) (t : law G candidate) : law G (row 1) := by
  apply unred h 0
  exact normalized h t [(false,1)] [(true,1)] false 2

theorem back1 (h : Five G) (t : law G (row 1)) : law G candidate := by
  apply unred h 0
  exact normalized h t [(false,1)] [(true,4)] true 15

-- 2 111142441411444412114144214344131134 36
theorem at2 (h : Five G) (t : law G candidate) : law G (row 2) := by
  apply unred h 0
  exact normalized h t [(false,4)] [(true,4)] false 14

theorem back2 (h : Five G) (t : law G (row 2)) : law G candidate := by
  apply unred h 0
  exact normalized h t [(false,4)] [(true,4)] false 22

-- 3 111141441411434412113421424413114444 36
theorem at3 (h : Five G) : law G (row 3) := by
  apply unred h 0
  exact normalized h (show law G Moves.w0 from extra42 h) [(false,4)] [(true,1)] true 27

-- 4 111134141142441211444421414413114344 36
theorem at4 (h : Five G) : law G (row 4) := by
  apply unred h 0
  exact normalized h (law0 h) [(false,1)] [(true,1)] false 2

theorem three (h : Five G) (x y : G) :
    product x y 0 = 1 ∧ product x y 3 = 1 ∧ product x y 4 = 1 := by
  simp only [← read_row h]
  exact ⟨at0 h x y,at3 h x y,at4 h x y⟩

theorem remaining (h : Five G) :
    (∀ x y : G, product x y 1 = 1) ↔ (∀ x y : G, product x y 2 = 1) := by
  simp only [← read_row h]
  exact ⟨fun t => at2 h (back1 h t),fun t => at1 h (back2 h t)⟩

#print axioms three
#print axioms remaining
end Burnside5.Burnside.Moves.Mixed
