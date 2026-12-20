-- codex-2f29
import CheckEight
namespace Frontier.Jet

theorem cancels {a : M} (h : a^5 = 1) (x y : M) :
    (x*a = y*a ↔ x = y) ∧ (a*x = a*y ↔ x = y) := by
  constructor
  · refine ⟨fun e => ?_,fun e => by rw [e]⟩
    have q := congrArg (· * a^4) e
    simpa only [mul_assoc,← pow_succ',h,mul_one] using q
  · refine ⟨fun e => ?_,fun e => by rw [e]⟩
    have q := congrArg (a^4 * ·) e
    simpa only [← mul_assoc,← pow_succ,h,one_mul] using q

theorem len_pow (w : W) (n : ℕ) : len (w^n) = n*len w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,len_mul,ih,Nat.succ_mul]

def model (n : ℕ) (hn : n < 45) : Stage n where
  rel x y := act x = act y
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  left i x y _ _ := by
    rw [act_mul,act_mul]
    exact (cancels (small_five (letter i) (by simp)) _ _).1
  right i x y _ _ := by
    rw [act_mul,act_mul]
    exact (cancels (small_five (letter i) (by simp)) _ _).2
  fifth w hw := by
    rw [len_pow] at hw
    rw [act_pow,act_one]
    exact small_five w (by omega)

theorem separated : act u ≠ act v := by
  intro eq
  have h := witnesses.1
  rw [eq,witnesses.2.1] at h
  exact (by decide : (3:K) ≠ 0) h

/-- A proof by positive local moves must reach length 45 or more. -/
theorem need45 (n : ℕ) (h : forced n u v) : 45 ≤ n := by
  by_contra! hlt
  exact separated (h (model n hlt))

/-- The matrix construction itself stops at the next layer. -/
theorem fails_next : len bad = 9 ∧ act bad ^ 5 ≠ 1 := by
  refine ⟨by decide +kernel, fun eq => ?_⟩
  have valid : test bad = true := by
    unfold test
    simp [eq]
  rw [witnesses.2.2] at valid
  contradiction

#print axioms need45
#print axioms fails_next
end Frontier.Jet
