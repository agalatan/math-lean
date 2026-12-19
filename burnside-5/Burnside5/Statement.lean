-- burnside-5/Burnside5/Statement.lean
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Definitions for the Burnside problem and the exact word test.
The two elements of Bool distinguish the generators x and y. -/
namespace Burnside5

abbrev F := FreeGroup Bool

def fifthPowers : Subgroup F :=
  Subgroup.normalClosure (Set.range fun w : F => w ^ 5)

instance : fifthPowers.Normal := by unfold fifthPowers; infer_instance

abbrev B := F ⧸ fifthPowers
def Finiteness : Prop := Finite B

def targetText : String := "YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx"

def readLetter (c : Char) : F :=
  let x := FreeGroup.of false
  let y := FreeGroup.of true
  if c = 'x' then x else if c = 'y' then y else if c = 'X' then x⁻¹ else y⁻¹

def target : F := (targetText.toList.map readLetter).prod

def factors (roots : List F) : F := (roots.map (fun v => v ^ 5)).prod

def ExactProduct : Prop := ∃ roots : List F, factors roots = target

def engel {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n+1 => let u := engel x y n; u⁻¹ * (y⁻¹ * u * y)

def step {G : Type*} [Group G] (p : G × G) : G × G :=
  ((p.1 * p.2)^2, p.2^2)

/-- Unfold the question directly into Mathlib's quotient of the ordinary free group. -/
theorem finiteness_iff_quotient :
    Finiteness ↔ Finite (FreeGroup Bool ⧸
      Subgroup.normalClosure (Set.range fun w : FreeGroup Bool => w ^ 5)) :=
  Iff.rfl

/-- The factor list lives in the ordinary free group. There is no quotient in this test. -/
theorem exactProduct_iff_list :
    ExactProduct ↔ ∃ roots : List (FreeGroup Bool),
      (roots.map (fun v => v ^ 5)).prod = (targetText.toList.map readLetter).prod :=
  Iff.rfl

/-- The fallback branch of the letter reader is used only for the inverse of y. -/
theorem target_alphabet :
    targetText.toList.length = 50 ∧
      targetText.toList.all (fun c => ['x', 'y', 'X', 'Y'].contains c) = true := by
  decide +kernel

end Burnside5
