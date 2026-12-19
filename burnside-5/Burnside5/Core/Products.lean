-- Burnside5/Core/Products.lean
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! A direct free group certificate for the 192 terminal words. -/
namespace ShortPowers

def decode (s : String) : List (Bool × Bool) :=
  s.toList.map fun c => (c == 'b' || c == 'B', c == 'a' || c == 'b')

def readWord (s : String) : FreeGroup Bool := FreeGroup.mk (decode s)

def expand (l : List String) : List (Bool × Bool) :=
  l.flatMap fun s => (List.replicate 5 (decode s)).flatten

theorem expansion (l : List String) :
    (l.map (fun s => readWord s ^ 5)).prod = FreeGroup.mk (expand l) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [readWord, FreeGroup.pow_mk, FreeGroup.mul_mk, expand, List.flatMap_cons]

def data : List (String × List String) :=
  ((include_str "../../data/Products.txt").trimAscii.toString.splitOn "\n").map fun line =>
    let l := line.splitOn " "
    (l.headD "", l.tail)

def valid (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => ['a','b','A','B'].contains c)

def check (p : String × List String) : Bool :=
  (FreeGroup.reduce (expand p.2) == FreeGroup.reduce (decode p.1)) &&
  (p.2.length + 12 ≤ p.1.length || p.1.length == 42) &&
  valid p.1 && p.2.all valid

theorem checked : data.all check = true ∧ data.length = 192 ∧
    (data.map Prod.fst).Nodup ∧ (data.filter (fun p => p.1.length < 42)).length = 152 := by
  native_decide

theorem products {w : String} {l : List String} (h : (w,l) ∈ data) :
    (l.map (fun s => readWord s ^ 5)).prod = readWord w ∧
    (w.length < 42 → l.length + 12 ≤ w.length) := by
  have t := List.all_eq_true.mp checked.1 _ h
  simp only [check, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at t
  refine ⟨?_, ?_⟩
  · rw [expansion]
    exact FreeGroup.reduce.exact t.1.1.1
  · have := t.1.1.2
    omega

#print axioms expansion
#print axioms products
end ShortPowers
