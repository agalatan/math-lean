-- codex-2f29. Two explicit word equalities and the ordering of the signed letters.
import Mathlib.Tactic.Group
namespace Fifth
variable {G : Type*} [Group G]

def half (x y : G) := x*y*x*y*x

theorem cube22 (law : ∀ t : G, t^5 = 1) (x y : G) :
    half x y ^ 2 * (x*y) * half y x ^ 2 = half y x ^ 2 * (y*x) * half x y ^ 2 := by
  have pq : half y x = (half x y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa only [half,pow_succ,pow_zero,one_mul,mul_assoc] using law (x*y)
  have sw : (x*y)*half x y = half x y*(y*x) := by simp only [half,mul_assoc]
  have p : half x y ^ 3 = (half x y)⁻¹^2 := by
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    exact law _
  rw [pq,show x*y = half x y*(y*x)*(half x y)⁻¹ by rw [← sw,mul_inv_cancel_right],
    show half x y ^ 2 * (half x y*(y*x)*(half x y)⁻¹) * (half x y)⁻¹^2 =
      half x y ^ 3 * (y*x) * (half x y ^ 3)⁻¹ by
        simp only [pow_succ,pow_zero,one_mul]; group,p,inv_pow,inv_inv]

def turn (s x : G) := s*x*s⁻¹

theorem ring5 (law : ∀ t : G, t^5 = 1) (s a b c d e : G)
    (ab : turn s a = b) (bc : turn s b = c) (cd : turn s c = d) (de : turn s d = e) :
    a*b*c*d*e = 1 := by
  unfold turn at *
  subst b c d e
  calc
    _ = (a*s)^5*(s^5)⁻¹ := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = _ := by rw [law,law,inv_one,one_mul]

def signed (a b c : G) :=
  (a⁻¹*b⁻¹*c⁻¹)*a⁻¹*c*(a*b*c)*(a⁻¹*c⁻¹)*(a*b*c)*a*c⁻¹*(a⁻¹*b⁻¹*c⁻¹)*(a*c)

theorem signedCycle (law : ∀ t : G, t^5 = 1) (s a b c d e : G)
    (ab : turn s a = b) (bc : turn s b = c) (cd : turn s c = d) (de : turn s d = e)
    (ea : turn s e = a) : signed a b c = 1 := by
  have dbl {a b c : G} (h : turn s a = b) (k : turn s b = c) :
      turn (s*s) a = c := by unfold turn at *; rw [← k,← h]; group
  have opp {u v : G} (h : turn s u = v) : turn s u⁻¹ = v⁻¹ := by
    unfold turn at *; rw [← h]; group
  have p : a*b*c = e⁻¹*d⁻¹ := by
    rw [← mul_inv_rev]; apply eq_inv_of_mul_eq_one_left
    rw [← mul_assoc]; exact ring5 law s a b c d e ab bc cd de
  have q : a⁻¹*b⁻¹*c⁻¹ = e*d := by
    apply mul_inv_eq_one.mp
    simpa only [mul_inv_rev,mul_assoc] using
      ring5 law s a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ (opp ab) (opp bc) (opp cd) (opp de)
  have r : a*c = d⁻¹*b⁻¹*e⁻¹ := by
    rw [← mul_inv_rev,← mul_inv_rev]; apply eq_inv_of_mul_eq_one_left
    simpa only [mul_assoc] using ring5 law (s*s) a c e b d (dbl ab bc) (dbl cd de)
      (dbl ea ab) (dbl bc cd)
  have t : a⁻¹*c⁻¹ = d*b*e := by
    have z := ring5 law (s*s) a⁻¹ c⁻¹ e⁻¹ b⁻¹ d⁻¹ (dbl (opp ab) (opp bc))
      (dbl (opp cd) (opp de)) (dbl (opp ea) (opp ab)) (dbl (opp bc) (opp cd))
    have y : a⁻¹*c⁻¹*(d*b*e)⁻¹ = 1 := by simpa only [mul_inv_rev,mul_assoc] using z
    exact mul_inv_eq_one.mp y
  have back {u v w z : G} (h : turn s u = v) (k : turn s w = z) :
      turn s⁻¹ (v*z⁻¹) = u*w⁻¹ := by unfold turn at *; rw [← h,← k]; group
  have l := ring5 law s⁻¹ (d*a⁻¹) (c*e⁻¹) (b*d⁻¹) (a*c⁻¹) (e*b⁻¹)
    (back cd ea) (back bc de) (back ab cd) (back ea bc)
  unfold signed
  rw [q,p,t,r]
  calc
    _ = e*(d*a⁻¹*(c*e⁻¹)*(b*d⁻¹)*(a*c⁻¹)*(e*b⁻¹))*e⁻¹ := by group
    _ = 1 := by rw [l,mul_one,mul_inv_cancel]

def letter (x y : G) (i : ℕ) := y^i * x * (y^i)⁻¹

theorem corrected (law : ∀ t : G, t^5 = 1) (x y : G) :
    signed (letter x y 1) (letter x y 4) (letter x y 2) = 1 := by
  have step (i : ℕ) : turn (y^3) (letter x y i) = letter x y (3+i) := by
    unfold turn letter
    rw [pow_add]; group
  have period (i : ℕ) : letter x y (5+i) = letter x y i := by
    unfold letter
    rw [pow_add,law,one_mul]
  exact signedCycle law (y^3) _ _ _ (letter x y 0) (letter x y 3) (step 1)
    ((step 4).trans (period 2)) ((step 2).trans (period 0)) (step 0)
    ((step 3).trans (period 1))

#print axioms cube22
#print axioms ring5
#print axioms signedCycle
#print axioms corrected
end Fifth
