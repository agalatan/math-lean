-- burnside-5/Burnside5/Statement.lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Subgroup.Simple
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

/-- The other three exact tests, read directly as free words. -/
def text42 := "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx"

def text84 :=
  "YxyXYXyxYxyxxYXyxYxyXYXyyxYYxyxYXyXYxyXXYXyXYxyxYXyyxYxyxYXXyXYXXyXXYxyXYXXyXXYXyXXY"

def text100 :=
  "YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY"

def ExactWord (s : String) : Prop :=
  ∃ roots : List F, factors roots = (s.toList.map readLetter).prod

def letterSum (a : Bool) : F →* Multiplicative (ZMod 5) :=
  FreeGroup.lift fun b => Multiplicative.ofAdd (if a = b then (1 : ZMod 5) else 0)

/-- Slopes X = iY for 0 ≤ i < 5 and the sixth line Y = 0, excluding the origin. -/
def slopes (roots : List F) : List (Fin 6) :=
  (List.finRange 6).filter fun i => roots.any fun g =>
    let x := (letterSum false g).toAdd
    let y := (letterSum true g).toAdd
    decide (x ≠ 0 ∨ y ≠ 0) && decide (if i.val = 5 then y = 0 else x = (i.val : ZMod 5) * y)

def WordCriteria : Prop :=
  (Finiteness ↔ ExactProduct) ∧
  (Finiteness ↔ ExactWord text42) ∧
  (Finiteness ↔ ExactWord text84) ∧
  (Finiteness ↔ ExactWord text100) ∧
  (Finiteness ↔ ∃ roots, factors roots = target ∧ 5 ≤ (slopes roots).length)

def StructuralCriteria : Prop :=
  (∀ (G : Type*) [Group G], (∀ a : G, a ^ 5 = 1) → ∀ x y : G,
    Finite (Subgroup.closure ({x,y} : Set G)) ↔ engel x y 6 = 1) ∧
  (¬ Finiteness ↔ ∃ (H : Type) (_ : Group H), (∀ a : H, a ^ 5 = 1) ∧ IsSimpleGroup H ∧
    ∃ u : ℕ → H, (∀ n, u n = engel (u (n+1)) (u (n+2)) 1) ∧ u 0 ≠ 1 ∧
      Subgroup.closure (Set.range u) = ⊤)

def OrbitCriteria : Prop :=
  ∀ (G : Type*) [Group G], (∀ a : G, a ^ 5 = 1) → ∀ p : G × G,
    step^[100] p = p ∧ (∀ t, liftedStep^[100] (p,t) = (p,t)) ∧
    (Function.minimalPeriod step p = 100 → ¬ Finiteness) ∧
    (p.2 ≠ 1 →
      (Function.minimalPeriod step p = 20 ∨ Function.minimalPeriod step p = 100) ∧
      (Finite (Subgroup.closure ({p.1,p.2} : Set G)) → Function.minimalPeriod step p = 20) ∧
      Function.minimalPeriod twistStep p = 20)

end Burnside5
