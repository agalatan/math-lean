-- Burnside5/Directions/EllBridge.lean
import Burnside5.Directions.ThreeSupports

/-! The two powers suffice for every coefficient, including the empty word.
Left multiplication by a positive generator gives the subsequence recursion. -/
namespace Burnside.FiniteTest
open Burnside.Positive Magnus SignedLog
local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

private theorem log_id (a : Positive.S) :
    log2 (a - 1) = (a + a*a) + (a + a*a) + 1 := by
  calc
    _ = (a + a*a) + (a + a*a) + 1 - (a+a+a+a+a) := by
      unfold log2
      noncomm_ring
    _ = _ := by rw [char_five, sub_zero]

theorem ell_equation (g : G) (w : W) :
    (ell Positive.ρ g).cf w =
      (2 : Positive.K) * ((Positive.ρ (g^5)).cf w + (Positive.ρ (g^10)).cf w) + E w := by
  rw [ell, ← aug_fifth, aug, log_id, ← map_mul, ← pow_add]
  simp only [Series.add_cf, Series.one_cf, two_mul]

theorem letter_step (b a : Bool) (g : G) (w : W) (h : (a :: w).length ≤ 12) :
    (Positive.ρ (FreeGroup.of b * g)).cf (a :: w) =
    (Positive.ρ g).cf (a :: w) + (if a = b then (Positive.ρ g).cf w else 0) := by
  have t : (fun u => (Positive.ρ (FreeGroup.of b)).cf (a::u)) =
      fun u => (if a = b then (1:Positive.K) else 0) * E u := by
    funext u
    cases u <;> simp [Positive.ρ, X, Series.trunc, E]
  simp only [map_mul,Series.mul_cf _ _ h,C,rho_nil,one_mul,t,C_scale,one_C]
  split <;> simp

theorem repeat_word (w : W) (k : ℕ) :
    Positive.word ((List.replicate k w).flatten) = (Positive.word w)^k := by
  induction k with
  | zero => simp [Positive.word]
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,pow_succ',← ih]
    simp [Positive.word]

theorem linear_word (w : W) (b : Bool) :
    Positive.c b (Positive.word w) = ((w.count b : ℕ) : Positive.K) := by
  induction w with
  | nil => simp [Positive.word, Positive.c, E]
  | cons a w ih =>
    have e : Positive.word (a::w) = FreeGroup.of a * Positive.word w := by simp [Positive.word]
    rw [e,Positive.c_add,ih,List.count_cons]
    by_cases h : a = b
    · subst a; simp [Positive.c, Positive.ρ, X, Series.trunc, E, add_comm]
    · have h2 := Ne.symm h
      simp [Positive.c, Positive.ρ, X, Series.trunc, E, h, h2, add_comm]

end Burnside.FiniteTest
#print axioms Burnside.FiniteTest.ell_equation
#print axioms Burnside.FiniteTest.letter_step
#print axioms Burnside.FiniteTest.repeat_word
#print axioms Burnside.FiniteTest.linear_word
