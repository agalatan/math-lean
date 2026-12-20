-- codex-2f29
import Petresco

/-! A group can satisfy the Hall–Petresco identities from index ten onwards
at every pair even when some fifth powers are nontrivial. -/
namespace Burnside5.Burnside.Petresco
open Subgroup
variable {G : Type*} [Group G]

theorem map_coeff {H : Type*} [Group H] (f : G →* H) (a b : G) :
    (fun i ↦ f (coeff (powers a b) i)) = coeff (powers (f a) (f b)) := by
  apply unique
  intro m
  have E (j : ℕ) : terms (fun i ↦ f (coeff (powers a b) i)) m j =
      f (terms (coeff (powers a b)) m j) := by
    induction j with
    | zero => simp [terms]
    | succ j ih => rw [terms,terms,ih,map_mul,map_pow]
  rw [E,expand,powers,powers,map_mul,map_pow,map_pow]

private theorem mod_power {a : G} (h : a^5 = 1) (k : ℕ) : a^k = a^(k%5) := by
  calc
    _ = a^(k%5+5*(k/5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem low {a : G} (h : a^5 = 1) (n i : ℕ) (hi : i < 5) :
    a^(n.choose i) = a^((n%5).choose i) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have E := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := n) (k := i)
  rw [Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,Nat.choose_zero_right,mul_one] at E
  rw [mod_power h (n.choose i),mod_power h ((n%5).choose i)]
  exact congrArg (fun t : ℕ ↦ a^t) E

private theorem upper {a : G} (h : a^5 = 1) (n i : ℕ) (hi : i < 5) :
    a^(n.choose (5+i)) = (a^((n%5+5).choose (5+i)))^(n/5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have E := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := n) (k := 5+i)
  have D := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := n%5+5) (k := 5+i)
  rw [show (5+i)/5 = 1 by omega,Nat.choose_one_right] at E
  rw [show (5+i)/5 = 1 by omega,Nat.choose_one_right,show (n%5+5)/5=1 by omega,
    mul_one,show (n%5+5)%5=n%5 by omega] at D
  rw [← pow_mul, mod_power h (n.choose (5+i)), mod_power h (((n%5+5).choose (5+i))*(n/5))]
  exact congrArg (fun t : ℕ ↦ a^t) (E.trans (D.symm.mul_right (n/5)))

private theorem small_head (x y : G)
    (lo : ∀ i, 2 ≤ i → i < 5 → coeff (powers x y) i ^ 5 = 1) (n : ℕ) :
    terms (coeff (powers x y)) n 5 =
      ((x*y)^5)^(n/5) * powers x y (n%5) := by
  let c := coeff (powers x y)
  have H (j : ℕ) (hj : 2 ≤ j) (hk : j ≤ 5) :
      terms c n j = ((x*y)^5)^(n/5) * terms c (n%5) j := by
    induction j, hj using Nat.le_induction with
    | base =>
      have e : (x*y)^n = ((x*y)^5)^(n/5) * (x*y)^(n%5) := by
        rw [← pow_mul,← pow_add,Nat.add_comm,Nat.mod_add_div]
      simp only [terms,c,(initial x y).1,(initial x y).2,Nat.choose_one_right,one_pow,one_mul,e]
    | succ j hj ih =>
      rw [terms,terms,ih (by omega),low (lo j hj (by omega)) n j (by omega),mul_assoc]
  rw [H 5 (by decide) le_rfl, terms_stable c (show n%5+1 ≤ 5 by omega)]
  exact congrArg (_ * ·) (expand _ _)

private def tail5 (c : ℕ → G) (n i : ℕ) := (terms c n 5)⁻¹ * terms c n (5+i)

private theorem next5 (c : ℕ → G) (n i : ℕ) :
    tail5 c n (i+1) = tail5 c n i * c (5+i) ^ n.choose (5+i) := by
  rw [tail5,tail5,← Nat.add_assoc,mul_assoc]
  rfl

private theorem tail_linear (A : Subgroup G)
    (ab : ∀ a ∈ A, ∀ b ∈ A, Commute a b) (exp : ∀ a ∈ A, a^5 = 1)
    (c : ℕ → G) (hc : ∀ i, 5 ≤ i → c i ∈ A) (n : ℕ) :
    tail5 c n 5 = (tail5 c (n%5+5) 5)^(n/5) := by
  suffices E : ∀ i, i ≤ 5 → tail5 c (n%5+5) i ∈ A ∧
      tail5 c n i = (tail5 c (n%5+5) i)^(n/5) from (E 5 le_rfl).2
  intro i
  induction i with
  | zero => intro; simp [tail5]
  | succ i ih =>
    intro h
    obtain ⟨mem,e⟩ := ih (by omega)
    have H := hc (5+i) (by omega)
    have H' := A.pow_mem H ((n%5+5).choose (5+i))
    rw [next5,next5]
    refine ⟨A.mul_mem mem H',?_⟩
    rw [e,upper (exp _ H) n i (by omega),(ab _ mem _ H').mul_pow]

private theorem error_linear (A : Subgroup G) [norm : A.Normal]
    (ab : ∀ a ∈ A, ∀ b ∈ A, Commute a b) (fifth : ∀ a : G, a^5 ∈ A)
    (x y : G) (lo : ∀ i, 2 ≤ i → i < 5 → coeff (powers x y) i ^ 5 = 1) (n : ℕ) :
    let E := fun m ↦ (terms (coeff (powers x y)) m 5)⁻¹ * powers x y m
    E n = E (n%5+5) ^ (n/5) := by
  let c := coeff (powers x y)
  let r := n%5
  let u := ((x*y)^5)⁻¹ * x^5
  let v := powers x y r
  have H (k : ℕ) :
      (terms c (r+5*k) 5)⁻¹ * powers x y (r+5*k) = (v⁻¹*u*v*y^5)^k := by
    have mem : u ∈ A := A.mul_mem (A.inv_mem (fifth _)) (fifth _)
    have mem' := norm.conj_mem' _ mem v
    have F : powers x y (r+5*k) = (x^5)^k * v * (y^5)^k := by
      unfold v powers
      rw [pow_add y,Nat.add_comm r, pow_add x, pow_mul,pow_mul]
      simp only [mul_assoc]
    rw [small_head x y lo,show (r+5*k)%5=r by unfold r; omega,
      show (r+5*k)/5=k by unfold r; omega,F,(ab _ mem' _ (fifth y)).mul_pow]
    have P : (v⁻¹*u*v)^k = v⁻¹ * u^k * v := by
      simpa only [inv_inv] using (conj_pow (a := v⁻¹) (b := u) (i := k))
    rw [P,show u^k = (((x*y)^5)⁻¹)^k * (x^5)^k from
      (ab _ (A.inv_mem (fifth _)) _ (fifth _)).mul_pow k,inv_pow]
    unfold v
    group
  have T := H 1
  rw [Nat.mul_one,pow_one] at T
  have R := H (n/5)
  rw [show r+5*(n/5)=n from Nat.mod_add_div n 5,← T] at R
  exact R

/-- If all fifth powers lie in a normal elementary abelian subgroup and the
three low coefficients have fifth power one, then all coefficients of index
at least ten vanish. There is no exponent-five hypothesis on G. -/
theorem ten (A : Subgroup G) [A.Normal] (ab : ∀ a ∈ A, ∀ b ∈ A, Commute a b)
    (exp : ∀ a ∈ A, a^5 = 1) (fifth : ∀ a : G, a^5 ∈ A) (x y : G)
    (lo : ∀ i, 2 ≤ i → i < 5 → coeff (powers x y) i ^ 5 = 1)
    (n : ℕ) (hn : 10 ≤ n) : coeff (powers x y) n = 1 := by
  let c := coeff (powers x y)
  let q := QuotientGroup.mk' A
  have law : Five (G ⧸ A) := by
    intro g
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective A g
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (fifth u)
  have hc (i : ℕ) (hi : 5 ≤ i) : c i ∈ A := by
    apply (QuotientGroup.eq_one_iff (N := A) _).mp
    exact (congrFun (map_coeff q x y) i).trans (five law _ _ i hi)
  have trunc (m : ℕ) : terms c m 10 = powers x y m := by
    have H := tail_linear A ab exp c hc m
    unfold tail5 at H
    rw [show 5+5=10 from rfl,terms_stable c (show m%5+5+1 ≤ 10 by omega),expand] at H
    have E := error_linear A ab fifth x y lo m
    exact mul_left_cancel (H.trans E.symm)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h : terms c n n = terms c n 10 := by
      suffices t : ∀ j, 10 ≤ j → j ≤ n → terms c n j = terms c n 10 from t n hn le_rfl
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ ↦ rfl
      | succ j hj h =>
        intro h'
        rw [terms,h (by omega),show c j = 1 from ih j (by omega) hj,one_pow,mul_one]
    have e : terms c n (n+1) = powers x y n := expand _ _
    rw [terms,Nat.choose_self,pow_one,h,trunc] at e
    exact mul_left_cancel (e.trans (mul_one _).symm)

#print axioms map_coeff
#print axioms ten

/-- Commuting inputs have trivial coefficients at all indices at least two. -/
theorem comm_coeff {u v : G} (h : Commute u v) (i : ℕ) (hi : 2 ≤ i) :
    coeff (powers u v) i = 1 := by
  let c : ℕ → G := fun j ↦ if j = 1 then u*v else 1
  have E : c = coeff (powers u v) := by
    apply unique
    intro m
    by_cases hz : m = 0
    · simp [hz,terms,c,powers]
    suffices H : ∀ j, 2 ≤ j → terms c m j = (u*v)^m by
      rw [H _ (by omega),h.mul_pow]; rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [terms,c]
    | succ j hj ih =>
      rw [terms,ih,show c j = 1 by simp [c,show j ≠ 1 by omega],one_pow,mul_one]
  rw [← E]
  simp [c,show i ≠ 1 by omega]

/-- Every pair in G, assuming elementary abelian fifth powers and a normal
subgroup of exponent dividing five with abelian quotient. -/
theorem universal (A D : Subgroup G) [A.Normal] [D.Normal]
    (ab : ∀ a ∈ A, ∀ b ∈ A, Commute a b) (exp : ∀ a ∈ A, a^5 = 1)
    (fifth : ∀ a : G, a^5 ∈ A) (dexp : ∀ d ∈ D, d^5 = 1)
    (comm : ∀ u v : G ⧸ D, Commute u v)
    (x y : G) (n : ℕ) (hn : 10 ≤ n) : coeff (powers x y) n = 1 := by
  apply ten A ab exp fifth x y _ n hn
  intro i hi _
  apply dexp
  let q := QuotientGroup.mk' D
  apply (QuotientGroup.eq_one_iff (N := D) _).mp
  exact (congrFun (map_coeff q x y) i).trans (comm_coeff (comm _ _) i hi)

#print axioms comm_coeff
#print axioms universal
end Burnside5.Burnside.Petresco
