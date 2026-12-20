-- codex-2f29
import Jet
namespace Frontier.Jet

def single (i : Bool) : M := if i then linB else linA
def act (w : W) : M := (w.toList.map single).reverse.prod

theorem act_one : act 1 = 1 := rfl
theorem act_mul (x y : W) : act (x*y) = act y * act x := by simp [act]
theorem act_pow (x : W) (n : ℕ) : act (x^n) = (act x)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,act_one]
  | succ n ih => rw [pow_succ,act_mul,ih,← pow_succ']

def test (w : W) : Bool :=
  let T := (act w)^5
  (List.finRange 20).all fun i =>
    let e : E := Pi.single i 1
    decide (T e = e)

theorem ok {w : W} (h : test w = true) : (act w)^5 = 1 := by
  apply (Pi.basisFun K (Fin 20)).ext
  intro i
  rw [Pi.basisFun_apply]
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

def tree (w : W) : ℕ → Bool
  | 0 => test w
  | n+1 => test w && tree (letter false * w) n && tree (letter true * w) n

theorem tree_ok (n : ℕ) (s : W) (h : tree s n = true) :
    ∀ x : W, len x ≤ n → test (x*s) = true := by
  induction n generalizing s with
  | zero =>
    intro x hx
    have e : x = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hx))
    rw [e,one_mul]
    exact h
  | succ n ih =>
    simp only [tree,Bool.and_eq_true] at h
    rintro ⟨l⟩ hl
    induction l using List.reverseRecOn with
    | nil =>
      change test (1*s) = true
      rw [one_mul]
      exact h.1.1
    | append_singleton l i _ =>
      rw [FreeMonoid.ofList_append,FreeMonoid.ofList_singleton] at hl ⊢
      change len (FreeMonoid.ofList l * letter i) ≤ _ at hl
      rw [len_mul,len_letter] at hl
      rw [mul_assoc]
      cases i
      · exact ih _ h.1.2 _ (Nat.le_of_succ_le_succ hl)
      · exact ih _ h.2 _ (Nat.le_of_succ_le_succ hl)

end Frontier.Jet
