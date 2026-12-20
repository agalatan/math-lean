-- codex-2f29
import Frontier
namespace AtSixty
open Burnside5.Burnside
variable {G : Type*} [Group G]

def L := "abbabaababbaabababbaababbabaab"
def R := "bababaabbaabbababaabbaabbababa"
def T := "abbaabbababaabbaabbababaabbaab"
def block := "bababaabbaab"
def first := "aabababbaabbaabababbaabbabaababbabaabbababaabbabaababbabaabb"
def second := "aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb"
def val (a b : G) (l : List Char) : G := (l.map (fun c => if c = 'a' then a else b)).prod
def rot (s : String) (i : ℕ) := s.toList.drop i ++ s.toList.take i
def flip (l : List Char) := l.map fun c => if c = 'a' then 'b' else 'a'

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem strings :
    R.toList ++ T.toList = block.toList ++ (block.toList ++
      (block.toList ++ (block.toList ++ block.toList))) ∧
    rot second 49 = L.toList ++ T.toList ∧
    flip (rot first 25) = L.toList ++ T.toList ∧
    first.length = 60 ∧ second.length = 60 ∧ L.length = 30 ∧ R.length = 30 ∧
    T.length = 30 ∧ block.length = 12 := by decide +kernel

theorem mul (a b : G) (u v : List Char) :
    val a b (u++v) = val a b u * val a b v := by simp [val]

theorem flip_val (a b : G) (l : List Char) : val a b (flip l) = val b a l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change (if (if c = 'a' then 'b' else 'a') = 'a' then a else b) * val a b (flip l) =
      (if c = 'a' then b else a) * val b a l
    by_cases h : c = 'a' <;> simp [h,ih]

theorem rotation (a b : G) (s : String) (i : ℕ) :
    val a b s.toList = 1 ↔ val a b (rot s i) = 1 := by
  conv_lhs => rw [← List.take_append_drop i s.toList,mul]
  rw [rot,mul]
  exact mul_eq_one_comm

theorem bridge (h : Five G) (a b : G) :
    val a b (L.toList ++ T.toList) = 1 ↔ val a b L.toList = val a b R.toList := by
  have ht : val a b (R.toList ++ T.toList) = 1 := by
    rw [strings.1,mul,mul,mul,mul]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h (val a b block.toList)
  rw [mul] at ht ⊢
  exact ⟨fun e => mul_right_cancel (e.trans ht.symm),fun e => by rw [e,ht]⟩

theorem second_iff (h : Five G) (a b : G) :
    val a b second.toList = 1 ↔ val a b L.toList = val a b R.toList := by
  rw [rotation a b second 49,strings.2.1,bridge h]

theorem first_iff (h : Five G) (a b : G) :
    val a b first.toList = 1 ↔ val b a L.toList = val b a R.toList := by
  rw [rotation a b first 25,← flip_val b a,strings.2.2.1,bridge h]

theorem both (h : Five G) :
    (∀ a b : G, val a b first.toList = 1 ∧ val a b second.toList = 1) ↔
    (∀ a b : G, val a b L.toList = val a b R.toList) := by
  constructor
  · intro hm a b
    exact (second_iff h a b).mp (hm a b).2
  · intro hm a b
    exact ⟨(first_iff h a b).mpr (hm b a),(second_iff h a b).mpr (hm a b)⟩
#print axioms both
end AtSixty
