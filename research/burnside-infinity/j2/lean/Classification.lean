import Identify
import Rigidity

/-! A complete reduction of the 25^4 products beginning at cell (0,0)
to the two specific unresolved words. No hypothesis on B(2,5). -/
namespace Burnside5.Burnside.J2Grid
open Free
set_option maxHeartbeats 1500000
variable {G : Type*} [Group G]

def conj (u d : G) := u*d*u⁻¹

private theorem axis (h : Five G) (a g d : G) :
    conj a d * conj (a*g) d * conj (a*g^2) d * conj (a*g^3) d * conj (a*g^4) d = 1 := by
  calc
    _ = a * (d*g)^5 * (g^5)⁻¹ * a⁻¹ := by
      have ex (v : G) : v^5 = v*v*v*v*v := by simp only [pow_succ,pow_zero,one_mul]
      rw [ex (d*g)]
      unfold conj
      group
    _ = 1 := by rw [h, h]; group

private theorem power (h : Five G) (b : G) (n i : ℕ) :
    b^(n*i%5) = (b^i)^n := by
  rw [← pow_mul, Nat.mul_comm i n]
  calc
    _ = b^(n*i % 5 + 5*(n*i / 5)) := by rw [pow_add, pow_mul _ 5, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private theorem atStep (h : Five G) (a b : G) (p : Idx) (n : ℕ) :
    cell a b (progression n p) =
      conj (((b^(p.val / 5))⁻¹)^n * a * (b^(p.val%5))^n) (a*b*a⁻¹*b⁻¹) := by
  have E : (progression n p).val / 5 = n * (p.val/5) % 5 := by unfold progression; dsimp; omega
  have F : (progression n p).val % 5 = n * (p.val%5) % 5 := by unfold progression; dsimp; omega
  simp only [cell, E, F, power h, inv_pow, conj]

theorem axes (h : Five G) (a b : G) (p : Idx) (e : p.val/5=0 ∨ p.val%5=0) :
    line a b p = 1 := by
  have u : progression 0 p = 0 := by apply Fin.ext; simp [progression]
  have v : progression 1 p = p := by apply Fin.ext; simp only [progression, one_mul]; omega
  have mid := atStep h a b p 1
  have start := atStep h a b p 0
  rw [v] at mid
  rw [u] at start
  rw [line, start, mid, atStep h, atStep h, atStep h]
  rcases e with e | e
  · simpa only [e, pow_zero, inv_one, one_pow, one_mul, mul_one, pow_one]
      using axis h a (b^(p.val%5)) (a*b*a⁻¹*b⁻¹)
  · simp only [e, pow_zero, one_pow, mul_one, one_mul, pow_one]
    simpa only [conj, inv_one, mul_one, one_mul, mul_inv_rev, mul_assoc]
      using axis h 1 (b^(p.val/5))⁻¹ (a*(a*b*a⁻¹*b⁻¹)*a⁻¹)

def remaining (p : Idx) : Prop :=
  p.val/5 = 0 ∨ p.val%5 = 0 ∨ p = 16 ∨
  (p = 8 ∧ J1Half.eval x y ImageComm.J2 = 1) ∨ (p = 12 ∧ J1Half.eval x y companion = 1)

theorem classify (p q r s : Idx) :
    cell x y 0 * cell x y p * cell x y q * cell x y r * cell x y s = 1 ↔
    q = progression 2 p ∧ r = progression 3 p ∧ s = progression 4 p ∧ remaining p := by
  constructor
  · intro h
    have e := rigidity p q r s h
    simp only [good, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at e
    obtain ⟨⟨⟨a, rfl⟩, rfl⟩, rfl⟩ := e
    refine ⟨rfl, rfl, rfl, ?_⟩
    rcases a with (u|v)|w
    · exact Or.inl u
    · exact Or.inr (Or.inl v)
    · have C : p.val/5 = 0 ∨ p.val%5 = 0 ∨ p = 16 ∨ p = 8 ∨ p = 12 := by
        exact (by decide : ∀ i : Idx, (i.val/5+i.val%5+1)%5 = 0 →
          i.val/5 = 0 ∨ i.val%5 = 0 ∨ i = 16 ∨ i = 8 ∨ i = 12) p w
      rcases C with c|c|c|rfl|rfl
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (first_iff x y five).mp h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (second_iff x y five).mp h⟩)))
  · rintro ⟨rfl,rfl,rfl,t⟩
    rcases t with t|t|rfl|⟨rfl,t⟩|⟨rfl,t⟩
    · exact axes five x y p (.inl t)
    · exact axes five x y p (.inr t)
    · exact third x y five
    · exact (first_iff x y five).mpr t
    · exact (second_iff x y five).mpr t

#print axioms axes
#print axioms classify
end Burnside5.Burnside.J2Grid
