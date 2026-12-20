-- codex-2f29. An exponent-five marker for the proper prefixes of W.
import Burnside5.Core.FortyTwo
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

namespace Fifth.Marker
open Burnside5.Burnside Free
abbrev F := ZMod 5

@[ext] structure H where
  t : F
  a : F
  b : F
  c : F
deriving DecidableEq

def bin (s : F) := 3 * s * (s-1)
def times (v w : H) : H :=
  ⟨v.t+w.t, v.a+w.a, v.b+w.b+v.t*w.a, v.c+w.c+v.t*w.b+bin v.t*w.a⟩
def unit : H := ⟨0,0,0,0⟩

instance : Group H where
  one := unit
  mul := times
  inv v := times ⟨-v.t,0,0,0⟩ ⟨0,-v.a,-v.b,-v.c⟩
  mul_assoc v w z := by
    change times (times v w) z = times v (times w z)
    ext <;> simp only [times,bin] <;> grind
  mul_one v := by
    change times v unit = v
    ext <;> simp [times,bin,unit]
  one_mul v := by
    change times unit v = v
    ext <;> simp [times,bin,unit]
  inv_mul_cancel v := by
    change times (times ⟨-v.t,0,0,0⟩ ⟨0,-v.a,-v.b,-v.c⟩) v = unit
    ext <;> simp only [times,bin,unit] <;> grind

theorem law : Five H := by
  intro v
  rw [show (5:ℕ) = 4+1 by rfl,pow_succ,pow_succ,pow_succ,pow_succ,pow_one]
  change times (times (times (times v v) v) v) v = unit
  ext <;> simp only [times,bin,unit] <;> grind

def a : H := ⟨1,0,0,0⟩
def b : H := ⟨0,1,0,0⟩
def mark : B →* H := lift law a b
def shift (v : H) (r : Char) : H :=
  if r = 'x' then ⟨v.t+1,v.a,v.b,v.c⟩ else
  if r = 'y' then ⟨v.t,v.a+1,v.b+v.t,v.c+bin v.t⟩ else
  if r = 'X' then ⟨v.t-1,v.a,v.b,v.c⟩ else
                    ⟨v.t,v.a-1,v.b-v.t,v.c-bin v.t⟩

theorem advance (v : H) (r : Char) :
    v * Short.letter a b r = shift v r := by
  have ea : a⁻¹ = (⟨-1,0,0,0⟩ : H) := by decide +kernel
  have eb : b⁻¹ = (⟨0,-1,0,0⟩ : H) := by decide +kernel
  have p (s t : H) : s*t = times s t := rfl
  unfold Short.letter shift
  split_ifs <;> simp only [ea,eb,p] <;> ext <;> simp only [a,b,times] <;> grind

theorem move (p : B) (r : Char) :
    mark (p * Short.letter x y r) = shift (mark p) r := by
  rw [← advance,map_mul]
  unfold Short.letter
  split_ifs <;> simp [mark]

def walk : H → List Char → List H
  | v, [] => [v]
  | v, r::l => v :: walk (shift v r) l

def mid : List Char := "XyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxy".toList

theorem spelling : FortyTwo.letters.toList = 'Y' :: (mid ++ ['x']) := by rfl

def interior := walk (shift 1 'Y') mid

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem avoids : (1 : H) ∉ interior := by decide +kernel

theorem end_mark : mark (FortyTwo.word x y) = 1 := by
  rw [FortyTwo.naturality,mark,lift_x,lift_y,FortyTwo.expansion]
  decide +kernel

#print axioms law
#print axioms advance
#print axioms move
#print axioms avoids
#print axioms end_mark
end Fifth.Marker

#print axioms Fifth.Marker.spelling
