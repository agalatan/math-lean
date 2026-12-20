-- codex-2f29
import Frontier

namespace Burnside5.Burnside.Positive
variable {G : Type} [Group G]

def left : String := "bbbaabbbababbbaabbbababbaaabbababb"
def right : String := "ababbaaabbababbbaabbbababbbaa"
def value (a b : G) (l : List Char) : G := (l.map (fun c => if c = 'a' then a else b)).prod

theorem prod (a b : G) (u v : List Char) :
    value a b (u++v) = value a b u * value a b v := by simp [value]

def suffix41 : String := "aaabbbabababbbaaabbbabababbbbaabbbbababab"
def single75 : String := "bbbaabbbababbbaabbbababbaaabbababbaaabbbabababbbaaabbbabababbbbaabbbbababab"

def cuts : List (ℕ × ℕ) :=
  [(27,1),(31,2),(21,1),(26,1),(15,2),(18,1),(10,1),(11,1),(7,1),(2,2),(0,1)]

def eraseCheck : List Char → List (ℕ × ℕ) → Bool
  | w, [] => decide (w = [])
  | w, (i,k)::t =>
      let r := w.drop i ++ w.take i
      let p := r.take k
      let s := r.drop (5*k)
      decide (r = p ++ (p ++ (p ++ (p ++ (p ++ s))))) && eraseCheck s t

theorem erase_ok (h : Five G) (a b : G) (t : List (ℕ × ℕ)) (w : List Char)
    (ok : eraseCheck w t = true) : value a b w = 1 := by
  induction t generalizing w with
  | nil =>
    have e : w = [] := of_decide_eq_true ok
    rw [e]
    rfl
  | cons step t ih =>
    obtain ⟨i,k⟩ := step
    let r := w.drop i ++ w.take i
    let p := r.take k
    let s := r.drop (5*k)
    obtain ⟨he,hs⟩ := Bool.and_eq_true _ _ |>.mp ok
    have e : r = p ++ (p ++ (p ++ (p ++ (p ++ s)))) := of_decide_eq_true he
    have hr : value a b r = 1 := by
      rw [e,prod,prod,prod,prod,prod,ih s hs,mul_one]
      simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h (value a b p)
    change value a b (w.drop i ++ w.take i) = 1 at hr
    rw [prod] at hr
    conv_lhs => rw [← List.take_append_drop i w,prod]
    rw [← inv_eq_of_mul_eq_one_right hr,inv_mul_cancel]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem cert75 : eraseCheck (right.toList ++ suffix41.toList) cuts = true ∧
    single75.toList = left.toList ++ suffix41.toList ∧
    single75.length = 75 ∧ single75.toList.all (fun c => c == 'a' || c == 'b') = true := by
  decide +kernel

theorem single_equiv (h : Five G) (a b : G) :
    value a b left.toList = value a b right.toList ↔ value a b single75.toList = 1 := by
  have e := erase_ok h a b _ _ cert75.1
  rw [prod] at e
  rw [cert75.2.1,prod]
  exact ⟨fun he => he.symm ▸ e,fun he => mul_right_cancel (he.trans e.symm)⟩
#print axioms single_equiv
end Burnside5.Burnside.Positive
