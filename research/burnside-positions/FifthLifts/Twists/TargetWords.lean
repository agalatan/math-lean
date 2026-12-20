-- codex-2f29, #164. Short explicit commutations in the two twist groups.
import Downstairs

namespace Fifth.Kernel
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Syllable Table Residual

/-- Capital letters are inverses. The empty string is the identity. -/
def words (pos : Bool) : List String :=
  if pos then
    ["yxyyxxyxy","XYX","yxyyXXyXXyxy","","yxyyx","yxyy",
     "XYXXYxYXX","XYXYXYYXX","yxyyxyxy","YXYX","yxyyXXyXXyxyX","yxyyxxyXX"]
  else
    ["yxyyxxyxy","XYXYXYxy","yxyyx","XYXYXXyx","yxyyxxyXyx","yxyyxYX","XYXYXYYXyyxy",
     "yxyyXYxx","XYXYXYYX","XYXYXXyyx","yxYx","yxyyxxyxyx","yxyyXyx","yxyyXYxYx"]

private def expand : List Char → List Bool
  | [] => []
  | c::cs =>
    expand cs ++
    (if c = 'x' then [true] else if c = 'y' then [false] else
      if c = 'X' then [true,true,true,true] else [false,false,false,false])

private theorem expansion {G : Type} [Group G] (h : Five G) (x y : G) (cs : List Char) :
    Gauge.eval x y (expand cs) = (cs.map (Short.letter x y)).prod := by
  have ap (l r : List Bool) :
      Gauge.eval x y (l ++ r) = Gauge.eval x y r * Gauge.eval x y l := by
    induction l with
    | nil => simp [Gauge.eval]
    | cons a l ih => simp only [List.cons_append,Gauge.eval,ih,mul_assoc]
  have four (z : G) : z * z * z * z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [show (5:ℕ) = 4+1 by rfl,pow_succ,pow_zero,one_mul,mul_assoc] using h z
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [expand,ap,ih,List.map_cons,List.prod_cons]
    unfold Short.letter
    split_ifs <;> simp [Gauge.eval,four]

private def collected : List Bool → List Bool
  | [] => []
  | a::w => Gauge.step a (collected w)

private theorem collect {G : Type} [Group G] (h : Five G) (x y : G) (l : List Bool) :
    Gauge.eval x y (collected l) = Gauge.eval x y l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [collected,Gauge.eval_step h,ih]; rfl

private theorem strings (pos : Bool) :
    (starts pos).map (fun i => Gauge.routes pos true (Encode.decode i)) =
      (words pos).map (fun s => collected (expand s.toList)) := by
  cases pos <;> native_decide

variable (pos : Bool)
local notation "j" => exponent pos
local notation "T" => TwistGroup j
local notation "x" => twistU j
local notation "y" => twistA j

def testElement (s : String) : T :=
  let g := (s.toList.map (Short.letter x y)).prod
  g * cm y (cj y x) * g⁻¹

private theorem matching :
    (starts pos).map (conjugate pos x y) = (words pos).map (testElement pos) := by
  let f := fun l => Gauge.eval x y l * cm y (cj y x) * (Gauge.eval x y l)⁻¹
  have e := congrArg (List.map f) (strings pos)
  simp only [List.map_map,Function.comp_def,f,collect (twistGroup_five j),
    expansion (twistGroup_five j)] at e
  exact e

theorem short_basis :
    closure {g | g ∈ FortyTwo.word x y :: (words pos).map (testElement pos)} = K T := by
  rw [← matching]
  exact ordinary pos

theorem short_test :
    Finite T ↔ ∀ s ∈ words pos, Commute (FortyTwo.word x y) (testElement pos s) := by
  rw [downstairs]
  have e := congrArg (fun l : List T => ∀ g ∈ l, Commute (FortyTwo.word x y) g) (matching pos)
  simpa only [List.forall_mem_map] using (Iff.of_eq e)

#print axioms short_basis
#print axioms short_test
end Fifth.Kernel
