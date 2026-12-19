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

/-- The companion permutation on pairs. -/
def twistStep {G : Type*} [Group G] (p : G × G) : G × G :=
  ((p.2 * p.1)^2, p.1⁻¹ * p.2^2 * p.1)

/-- Lift that retains the central part of the twenty-step product. -/
def liftedStep {G : Type*} [Group G] (p : (G × G) × G) : (G × G) × G :=
  (step p.1, p.2 * p.1.1⁻¹)

end Burnside5
