import Burnside5.Core.Free
import Mathlib.Data.ZMod.Basic

/-! A small exponent-five group built from the two-sided derivatives of
YXYXYYYX − YXYYYXYX − YYXYXYYX + YYXYYXYX in the dual tensor algebra.
Each field is named by a pivot word. The laws are checked algebraically. -/
namespace Burnside5.Burnside.J2Grid
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

@[ext] structure M where
  X : ZMod 5
  Y : ZMod 5
  XY : ZMod 5
  YX : ZMod 5
  YY : ZMod 5
  XYX : ZMod 5
  XYY : ZMod 5
  YXY : ZMod 5
  YYX : ZMod 5
  YYY : ZMod 5
  XYXY : ZMod 5
  XYYX : ZMod 5
  XYYY : ZMod 5
  YXYX : ZMod 5
  YXYY : ZMod 5
  YYXY : ZMod 5
  YYYX : ZMod 5
  XYYXY : ZMod 5
  XYYYX : ZMod 5
  YXYXY : ZMod 5
  YXYYX : ZMod 5
  YYXYX : ZMod 5
  YYXYY : ZMod 5
  YYYXY : ZMod 5
  XYYXYX : ZMod 5
  YXYYXY : ZMod 5
  YYXYYX : ZMod 5
  YYYXYX : ZMod 5
  YXYYXYX : ZMod 5
  YYXYYXY : ZMod 5
  YYXYYXYX : ZMod 5
  deriving DecidableEq
def unitM : M := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def prodM (x y : M) : M := {
  X := x.X + y.X
  Y := x.Y + y.Y
  XY := x.XY + y.XY + x.X * y.Y
  YX := x.YX + y.YX + x.Y * y.X
  YY := x.YY + y.YY + x.Y * y.Y
  XYX := x.XYX + y.XYX + x.X * y.YX + x.XY * y.X
  XYY := x.XYY + y.XYY + x.X * y.YY + x.XY * y.Y
  YXY := x.YXY + y.YXY + x.Y * y.XY + x.YX * y.Y
  YYX := x.YYX + y.YYX + x.Y * y.YX + x.YY * y.X
  YYY := x.YYY + y.YYY + x.Y * y.YY + x.YY * y.Y
  XYXY := x.XYXY + y.XYXY + x.X * y.YXY + x.XY * y.XY + x.XYX * y.Y
  XYYX := x.XYYX + y.XYYX + x.X * y.YYX + x.XY * y.YX + x.XYY * y.X
  XYYY := x.XYYY + y.XYYY + x.X * y.YYY + x.XY * y.YY + x.XYY * y.Y
  YXYX := x.YXYX + y.YXYX + x.Y * y.XYX + x.YX * y.YX + x.YXY * y.X
  YXYY := x.YXYY + y.YXYY + x.Y * y.XYY + x.YX * y.YY + x.YXY * y.Y
  YYXY := x.YYXY + y.YYXY + x.Y * y.YXY + x.YY * y.XY + x.YYX * y.Y
  YYYX := x.YYYX + y.YYYX + x.Y * y.YYX + x.YY * y.YX + x.YYY * y.X
  XYYXY := x.XYYXY + y.XYYXY - x.X * y.YXYY + x.X * y.YYXY - x.XY * y.XYY + x.XY * y.YXY - x.XYX * y.YY + x.XYY * y.XY - x.XYXY * y.Y + x.XYYX * y.Y
  XYYYX := x.XYYYX + y.XYYYX - x.X * y.YXYY + x.X * y.YYYX - x.XY * y.XYY + x.XY * y.YYX - x.XYX * y.YY + x.XYY * y.YX - x.XYXY * y.Y + x.XYYY * y.X
  YXYXY := x.YXYXY + y.YXYXY - x.X * y.YXYY + x.Y * y.XYXY - x.XY * y.XYY + x.YX * y.YXY - x.XYX * y.YY + x.YXY * y.XY - x.XYXY * y.Y + x.YXYX * y.Y
  YXYYX := x.YXYYX + y.YXYYX - x.X * y.YXYY + x.Y * y.XYYX - x.XY * y.XYY + x.YX * y.YYX - x.XYX * y.YY + x.YXY * y.YX - x.XYXY * y.Y + x.YXYY * y.X
  YYXYX := x.YYXYX + y.YYXYX - x.X * y.YXYY + x.Y * y.YXYX - x.XY * y.XYY + x.YY * y.XYX - x.XYX * y.YY + x.YYX * y.YX - x.XYXY * y.Y + x.YYXY * y.X
  YYXYY := x.YYXYY + y.YYXYY - x.Y * y.XYYY + x.Y * y.YXYY - x.YX * y.YYY + x.YY * y.XYY - x.YXY * y.YY + x.YYX * y.YY - x.YXYY * y.Y + x.YYXY * y.Y
  YYYXY := x.YYYXY + y.YYYXY - x.Y * y.XYYY + x.Y * y.YYXY - x.YX * y.YYY + x.YY * y.YXY - x.YXY * y.YY + x.YYY * y.XY - x.YXYY * y.Y + x.YYYX * y.Y
  XYYXYX := x.XYYXYX + y.XYYXYX - x.X * y.YXYYX + x.X * y.YYXYX - x.XY * y.XYYX + x.XY * y.YXYX - x.XYX * y.YYX + x.XYY * y.XYX - x.XYXY * y.YX + x.XYYX * y.YX + x.XYYXY * y.X
  YXYYXY := x.YXYYXY + y.YXYYXY - x.X * y.YYYXY + x.Y * y.XYYXY + x.XY * y.XYYY - x.XY * y.YYXY - x.YX * y.YXYY + x.YX * y.YYXY + x.XYX * y.YYY - x.XYY * y.YXY - x.YXY * y.XYY + x.YXY * y.YXY + x.XYXY * y.YY - x.XYYY * y.XY - x.YXYX * y.YY + x.YXYY * y.XY - x.XYYYX * y.Y - x.YXYXY * y.Y + x.YXYYX * y.Y
  YYXYYX := x.YYXYYX + y.YYXYYX - x.Y * y.XYYYX - x.Y * y.YXYXY + x.Y * y.YXYYX + x.YX * y.YXYY - x.YX * y.YYYX - x.YY * y.XYXY + x.YY * y.XYYX + x.YXY * y.XYY - x.YXY * y.YYX - x.YYX * y.YXY + x.YYX * y.YYX + x.YXYX * y.YY - x.YXYY * y.YX - x.YYXY * y.XY + x.YYXY * y.YX + x.YXYXY * y.Y - x.YYXYX * y.Y + x.YYXYY * y.X
  YYYXYX := x.YYYXYX + y.YYYXYX - x.Y * y.XYYYX + x.Y * y.YYXYX - x.YX * y.YYYX + x.YY * y.YXYX - x.YXY * y.YYX + x.YYY * y.XYX - x.YXYY * y.YX + x.YYYX * y.YX + x.YYYXY * y.X
  YXYYXYX := x.YXYYXYX + y.YXYYXYX - x.X * y.YYYXYX + x.Y * y.XYYXYX + x.XY * y.XYYYX - x.XY * y.YYXYX - x.YX * y.YXYYX + x.YX * y.YYXYX + x.XYX * y.YYYX - x.XYY * y.YXYX - x.YXY * y.XYYX + x.YXY * y.YXYX + x.XYXY * y.YYX - x.XYYY * y.XYX - x.YXYX * y.YYX + x.YXYY * y.XYX - x.XYYYX * y.YX - x.YXYXY * y.YX + x.YXYYX * y.YX + x.YXYYXY * y.X
  YYXYYXY := x.YYXYYXY + y.YYXYYXY + x.Y * y.YXYYXY - x.YX * y.YYYXY + x.YY * y.XYYXY + x.YXY * y.XYYY - x.YXY * y.YYXY - x.YYX * y.YXYY + x.YYX * y.YYXY + x.YXYX * y.YYY - x.YXYY * y.YXY - x.YYXY * y.XYY + x.YYXY * y.YXY + x.YXYXY * y.YY - x.YYXYX * y.YY + x.YYXYY * y.XY + x.YYXYYX * y.Y
  YYXYYXYX := x.YYXYYXYX + y.YYXYYXYX + x.Y * y.YXYYXYX - x.YX * y.YYYXYX + x.YY * y.XYYXYX + x.YXY * y.XYYYX - x.YXY * y.YYXYX - x.YYX * y.YXYYX + x.YYX * y.YYXYX + x.YXYX * y.YYYX - x.YXYY * y.YXYX - x.YYXY * y.XYYX + x.YYXY * y.YXYX + x.YXYXY * y.YYX - x.YYXYX * y.YYX + x.YYXYY * y.XYX + x.YYXYYX * y.YX + x.YYXYYXY * y.X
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

def genA : M := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def genB : M := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
#print axioms expFive
end Burnside5.Burnside.J2Grid
