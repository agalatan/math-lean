-- codex-2f29
import Positive34

namespace Burnside5.Burnside.Positive
variable {G : Type} [Group G]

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

theorem single_pair (h : Five G) (a b : G) :
    Finite (Subgroup.closure ({a,b} : Set G)) ↔ value a b single75.toList = 1 := by
  have e := erase_ok h a b _ _ cert75.1
  rw [prod] at e
  rw [finite_pair h,cert75.2.1,prod]
  exact ⟨fun he => he.symm ▸ e,fun he => mul_right_cancel (he.trans e.symm)⟩

theorem single_infinite : Infinite Free.B ↔ value Free.x Free.y single75.toList ≠ 1 := by
  rw [←not_finite_iff_infinite,ne_eq,←single_pair Free.five,Free.generated]
  exact not_congr ⟨fun _ => inferInstance,fun _ => Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,Subgroup.mem_top z⟩,rfl⟩)⟩

#print axioms single_pair
#print axioms single_infinite
end Burnside5.Burnside.Positive
