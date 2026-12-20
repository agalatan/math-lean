import Burnside5.Core.Free
import FiveCommutators
import Mathlib.Data.ZMod.Basic

/-! A class-six obstruction to a single conjugator for the first two transitions in J₂.
The coordinates are coefficients up to length four on contiguous factors of
BAABBB and BBBAAB. The last three are the differences of coefficients
for the two prefixes of length five, the suffixes and the six-letter words.
The proof checks associativity, exponent five and the obstruction directly. -/

namespace Burnside5.Burnside.J2Orbit
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

@[ext] structure M where
  A : ZMod 5
  B : ZMod 5
  AA : ZMod 5
  AB : ZMod 5
  BA : ZMod 5
  BB : ZMod 5
  AAB : ZMod 5
  ABB : ZMod 5
  BAA : ZMod 5
  BBA : ZMod 5
  BBB : ZMod 5
  AABB : ZMod 5
  ABBB : ZMod 5
  BAAB : ZMod 5
  BBAA : ZMod 5
  BBBA : ZMod 5
  pre : ZMod 5
  suf : ZMod 5
  top : ZMod 5
  deriving DecidableEq

def unitM : M := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def prodM (x y : M) : M := {
  A := x.A + y.A
  B := x.B + y.B
  AA := x.AA + y.AA + x.A * y.A
  AB := x.AB + y.AB + x.A * y.B
  BA := x.BA + y.BA + x.B * y.A
  BB := x.BB + y.BB + x.B * y.B
  AAB := x.AAB + y.AAB + x.A * y.AB + x.AA * y.B
  ABB := x.ABB + y.ABB + x.A * y.BB + x.AB * y.B
  BAA := x.BAA + y.BAA + x.B * y.AA + x.BA * y.A
  BBA := x.BBA + y.BBA + x.B * y.BA + x.BB * y.A
  BBB := x.BBB + y.BBB + x.B * y.BB + x.BB * y.B
  AABB := x.AABB + y.AABB + x.A * y.ABB + x.AA * y.BB + x.AAB * y.B
  ABBB := x.ABBB + y.ABBB + x.A * y.BBB + x.AB * y.BB + x.ABB * y.B
  BAAB := x.BAAB + y.BAAB + x.B * y.AAB + x.BA * y.AB + x.BAA * y.B
  BBAA := x.BBAA + y.BBAA + x.B * y.BAA + x.BB * y.AA + x.BBA * y.A
  BBBA := x.BBBA + y.BBBA + x.B * y.BBA + x.BB * y.BA + x.BBB * y.A
  pre := x.pre + y.pre
    + (x.B * y.AABB + x.BA * y.ABB + x.BAA * y.BB + x.BAAB * y.B)
    - (x.B * y.BBAA + x.BB * y.BAA + x.BBB * y.AA + x.BBBA * y.A)
  suf := x.suf + y.suf
    + (x.A * y.ABBB + x.AA * y.BBB + x.AAB * y.BB + x.AABB * y.B)
    - (x.B * y.BAAB + x.BB * y.AAB + x.BBA * y.AB + x.BBAA * y.B)
  top := x.top + y.top + x.B * y.suf + x.pre * y.B
    + (x.BA * y.ABBB + x.BAA * y.BBB + x.BAAB * y.BB)
    - (x.BB * y.BAAB + x.BBB * y.AAB + x.BBBA * y.AB)
}

instance : One M := ⟨unitM⟩
instance : Mul M := ⟨prodM⟩
private theorem oneM : (1:M) = unitM := rfl
private theorem mulM (x y : M) : x*y = prodM x y := rfl
private theorem pow5 (x : M) : x*x*x*x*x = 1 := by
  ext <;> simp only [mulM, prodM, oneM, unitM] <;> grind only

instance : Group M where
  mul_assoc x y z := by
    ext <;> simp only [mulM, prodM] <;> grind only
  one_mul x := by ext <;> simp [mulM, prodM, oneM, unitM]
  mul_one x := by ext <;> simp [mulM, prodM, oneM, unitM]
  inv x := x*x*x*x
  inv_mul_cancel := pow5

theorem expFive : Five M := by
  intro x
  simpa only [pow_succ,pow_zero,one_mul] using pow5 x

variable {G : Type*} [Group G]

/-- Conjugate of the left commutator by b^(-i) a b^(3i). -/
def term (a b : G) (i : ℕ) : G :=
  let g := (b^i)⁻¹ * a * (b^3)^i
  g * (a*b*a⁻¹*b⁻¹) * g⁻¹

def genA : M := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def genB : M := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private theorem eval0 : term genA genB 0 =
    ⟨0, 0, 0, 1, 4, 0, 1, 4, 2, 0, 0, 4, 1, 4, 0, 0, 1, 1, 4⟩ := by decide +kernel
private theorem eval1 : term genA genB 1 =
    ⟨0, 0, 0, 1, 4, 0, 1, 2, 2, 3, 0, 2, 1, 2, 4, 4, 2, 4, 2⟩ := by decide +kernel
private theorem eval2 : term genA genB 2 =
    ⟨0, 0, 0, 1, 4, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 4, 4, 4, 2⟩ := by decide +kernel

theorem impossible (f : M)
    (e : f * term genA genB 0 = term genA genB 1 * f)
    (g : f * term genA genB 1 = term genA genB 2 * f) : False := by
  rw [eval0,eval1] at e
  rw [eval1,eval2] at g
  have i := congrArg M.ABB e
  have j := congrArg M.ABBB e
  have k := congrArg M.top e
  have l := congrArg M.top g
  simp only [mulM, prodM] at i j k l
  clear e g
  grind only

/-- No element of B(2,5) conjugates term zero to one and one to two simultaneously. -/
theorem noShift (f : Free.B)
    (e : f * term Free.x Free.y 0 = term Free.x Free.y 1 * f)
    (g : f * term Free.x Free.y 1 = term Free.x Free.y 2 * f) : False := by
  let L := Free.lift expFive genA genB
  apply impossible (L f)
  · simpa only [term, L, map_mul, map_inv, map_pow,
      Free.lift_x, Free.lift_y] using congrArg L e
  · simpa only [term, L, map_mul, map_inv, map_pow,
      Free.lift_x, Free.lift_y] using congrArg L g

#print axioms expFive
#print axioms noShift
end Burnside5.Burnside.J2Orbit
