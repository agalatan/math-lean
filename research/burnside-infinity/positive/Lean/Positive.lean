-- codex-2f29
import Burnside5.Core.Short
namespace Burnside5.Burnside.Positive
variable {G : Type*} [Group G]

def left : String := "bbbaabbbababbbaabbbababbaaabbababb"
def right : String := "ababbaaabbababbbaabbbababbbaa"
def conjugator : String := "bbbababbaaabbaaaabbbbaaaabbaaabbaaaabbbbaaaabbbaabbbaaaabbbbaaaa"
def old : String := "xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy"

def expand (c : Char) : List Char :=
  (if c = 'x' then "bbba" else if c = 'y' then "bb" else if c = 'X' then "aaaabb"
    else "bbb").toList

def value (a b : G) (l : List Char) : G := (l.map (fun c => if c = 'a' then a else b)).prod

theorem lengths : left.length = 34 ∧ right.length = 29 ∧
    (left.toList ++ right.toList).all (fun c => c == 'a' || c == 'b') = true := by
  decide +kernel

theorem prod (a b : G) (u v : List Char) :
    value a b (u++v) = value a b u * value a b v := by simp [value]

def push (c : Char) (t : List Char) : List Char :=
  if t.take 4 = List.replicate 4 c then t.drop 4 else c::t

def red (w : List Char) : List Char := w.foldr push []

theorem keep (h : Five G) (a b : G) (w : List Char) :
    value a b (red w) = value a b w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change value a b (push c (red w)) = _
    unfold push
    split
    · rename_i e
      have eq := List.take_append_drop 4 (red w)
      rw [e] at eq
      change _ = (if c = 'a' then a else b) * value a b w
      rw [← ih]
      conv_rhs => rw [← eq,prod]
      simp only [value,List.map_replicate,List.prod_replicate]
      rw [← mul_assoc,← pow_succ',h,one_mul]
    · change (if c = 'a' then a else b) * value a b (red w) =
        (if c = 'a' then a else b) * value a b w
      rw [ih]

theorem sub (h : Five G) (a b : G) (c : Char) :
    value a b (expand c) = Short.letter (b^3*a) (b^2) c := by
  have inv (g : G) : g^4 = g⁻¹ := by rw [eq_inv_iff_mul_eq_one,← pow_succ,h]
  have inv2 : (b^2)⁻¹ = b^3 := by rw [inv_eq_iff_mul_eq_one,← pow_add]; exact h _
  have inv3 : (b^3)⁻¹ = b^2 := by rw [inv_eq_iff_mul_eq_one,← pow_add]; exact h _
  unfold expand Short.letter
  split
  · change b*(b*(b*(a*1))) = b^3*a
    simp only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc]
  split
  · change b*(b*1) = b^2
    simp only [pow_succ,pow_zero,one_mul,mul_one]
  split
  · rw [mul_inv_rev,inv3,← inv]
    change a*(a*(a*(a*(b*(b*1))))) = a^4*b^2
    simp only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc]
  · rw [inv2]
    change b*(b*(b*1)) = b^3
    simp only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc]

theorem subst_word (h : Five G) (a b : G) (w : List Char) :
    value a b (w.flatMap expand) = (w.map (Short.letter (b^3*a) (b^2))).prod := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [List.flatMap_cons,prod,sub h,ih,List.map_cons,List.prod_cons]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem cert : red (old.toList.flatMap expand ++ (conjugator.toList ++ right.toList)) =
    red (conjugator.toList ++ left.toList) := by decide +kernel

theorem convert_word (h : Five G) (a b : G) :
    (old.toList.map (Short.letter (b^3*a) (b^2))).prod = 1 ↔
      value a b left.toList = value a b right.toList := by
  have e := congrArg (value a b) cert
  rw [keep h,keep h,prod,prod,prod,subst_word h] at e
  constructor
  · intro eq
    rw [eq,one_mul] at e
    exact (mul_left_cancel e).symm
  · intro eq
    rw [eq] at e
    exact mul_right_cancel (e.trans (one_mul _).symm)

#print axioms convert_word
end Burnside5.Burnside.Positive
