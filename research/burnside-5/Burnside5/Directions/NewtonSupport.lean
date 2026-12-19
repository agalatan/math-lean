-- Burnside5/Directions/NewtonSupport.lean
import Std

namespace Burnside5

namespace Burnside.NewtonSupport

/- A finite Newton expansion, with the constant term already removed.
   D indexes the nonconstant terms kept at a given cost.
   n measures the total number of occurrences, independent of cost. -/
variable {D R X : Type}

def weighted (add : R → R → R) (zero : R) (f : D → R) : List D → R
  | [] => zero
  | a :: l => add (f a) (weighted add zero f l)

theorem weighted_zero {add : R → R → R} {zero : R}
    (unit : add zero zero = zero) (f : D → R) (l : List D)
    (h : ∀ a ∈ l, f a = zero) : weighted add zero f l = zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [weighted, h a (by simp), ih (fun b hb => h b (by simp [hb])), unit]

/-- For a grid node d the diagonal term is coeff d. All off-diagonal
    nonzero terms have smaller total degree. Evaluations away from
    the grid only use the expansion bound, with no restrictions on
    the weights at these points. -/
theorem triangular (add : R → R → R) (zero : R)
    (right : ∀ x, add x zero = x)
    (coeff : D → R) (n : D → Nat) (lower : D → List D)
    (smaller : ∀ d e, e ∈ lower d → n e < n d)
    (term : X → D → R → R) (ann : ∀ x d, term x d zero = zero)
    (node : D → X)
    (grid : ∀ d, add (coeff d)
      (weighted add zero (fun e => term (node d) e (coeff e)) (lower d)) = zero)
    (x : X) (allTerms : List D) :
    weighted add zero (fun e => term x e (coeff e)) allTerms = zero := by
  have vanish : ∀ k : Nat, ∀ d, n d < k → coeff d = zero := by
    intro k
    induction k with
    | zero => intro d hd; omega
    | succ k ih =>
      intro d hd
      have h := grid d
      have low : ∀ e ∈ lower d, term (node d) e (coeff e) = zero := by
        intro e he
        have hlt := smaller d e he
        rw [ih e (by omega), ann]
      rw [weighted_zero (right zero) _ _ low, right] at h
      exact h
  apply weighted_zero (right zero)
  intro e _
  rw [vanish (n e + 1) e (by omega), ann]

abbrev K := Fin 5

theorem pair_cross : ∀ a b c d : K,
    a*c-b*d = (a-b)*(3*(c+d)) + (c-d)*(3*(a+b)) := by native_decide

theorem triple : ∀ r s t h : K, h ≠ 0 → r+s+t=0 →
    h*(r-t)=0 → r=t ∧ s=3*r := by native_decide

theorem two_lines : ∀ p q u v u' v' : K, p ≠ q →
    p*v-u=p*v'-u' → q*v-u=q*v'-u' → u=u' ∧ v=v' := by native_decide

/-- Two distinct original slopes pin down the normalized quadratic
    digit on a third slope, even if the conjugations were made separately. -/
theorem missing_digit (p q l a b c c' : K) (hp : p ≠ q)
    (first : ∃ u v, p*v-u=a ∧ q*v-u=b ∧ l*v-u=c)
    (second : ∃ u v, p*v-u=a ∧ q*v-u=b ∧ l*v-u=c') : c = c' := by
  obtain ⟨u,v,h₁,h₂,h₃⟩ := first
  obtain ⟨w,z,g₁,g₂,g₃⟩ := second
  obtain ⟨rfl,rfl⟩ := two_lines p q u v w z hp
    (h₁.trans g₁.symm) (h₂.trans g₂.symm)
  exact h₃.symm.trans g₃

end Burnside.NewtonSupport

end Burnside5
