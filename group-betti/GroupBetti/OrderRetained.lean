-- group-betti/GroupBetti/OrderRetained.lean
import GroupBetti.OrderIdentity

/-! # The retained walk after deleting all identity endpoints of d-step blocks -/
namespace GroupBetti.MW.Order
open Finset Real Overlap Filter
open scoped Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {X : Ω → G} {d : ℕ}

def returnMass (μ : Law Ω) (X : Ω → G) (d : ℕ) :=
  (μ.iid (Fin d)).pr (fun ω => endpt X d ω = 1)

theorem return_le (μ : Law Ω) (X : Ω → G) (d : ℕ) : returnMass μ X d ≤ 1 := by
  apply le_trans ((μ.iid (Fin d)).mono (C:=fun _ => True) (by simp))
  simp [Law.pr,Law.total]

theorem return_product (μ : Law Ω) (X : Ω → G) (n m : ℕ) :
    returnMass μ X n * returnMass μ X m ≤ returnMass μ X (n+m) := by
  unfold returnMass
  rw [split_walk μ X n m (fun x => x = 1)]
  let A (p : (Fin n → Ω) × (Fin m → Ω)) := endpt X n p.1 = 1 ∧ endpt X m p.2 = 1
  apply le_trans _ ((joint _ _).mono (A:=A) ?_)
  · simp only [A,Law.pr,joint,Fintype.sum_prod_type,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    by_cases h : endpt X n x = 1 <;> by_cases k : endpt X m y = 1 <;> simp [h,k]
  · intro p h
    rw [h.1,h.2,one_mul]

theorem return_lt [Nontrivial G] (hd : 0 < d) (hk : kappa μ X < 1) :
    returnMass μ X d < 1 := by
  by_contra! h
  have hh (n : ℕ) : 1 ≤ returnMass μ X (d*n) := by
    induction n with
    | zero => simp [returnMass,endpt,Law.pr,Law.iid,walk]
    | succ n ih =>
      rw [Nat.mul_succ]
      exact (one_le_mul_of_one_le_of_one_le ih h).trans (return_product _ _ _ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hk (root_bdd μ X))
  have hl := hN (d*N) (Nat.le_mul_of_pos_left _ hd)
  obtain ⟨g,hg⟩ := exists_ne (1:G)
  have he := (hh N).trans ((μ.iid _).mono (C:=fun ω =>
    endpt X (d*N) ω * g * (endpt X (d*N) ω)⁻¹ = g) (by
      intro ω e; simp only [e,one_mul,inv_one,mul_one]))
  have hmax := he.trans (maximum_bound μ X (d*N) g g hg)
  exact hl.not_ge (one_le_rpow hmax (by positivity))

def retained (μ : Law Ω) (X : Ω → G) (d : ℕ) (h : returnMass μ X d < 1) : Law (Fin d → Ω) where
  w ω := (if endpt X d ω = 1 then 0 else (μ.iid (Fin d)).w ω) / (1-returnMass μ X d)
  pos ω := div_nonneg (by split <;> simp [Law.pos]) (by positivity)
  total := by
    rw [←sum_div,div_eq_iff (by positivity : 1-returnMass μ X d ≠ 0),one_mul]
    conv_rhs => lhs; rw [←(μ.iid (Fin d)).total]
    unfold returnMass Law.pr
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro ω _
    by_cases e : endpt X d ω = 1 <;> simp [e]

theorem retained_law (μ : Law Ω) (X : Ω → G) (d : ℕ) (h : returnMass μ X d < 1) :
    Deleted μ X (retained μ X d h) (endpt X d) d (returnMass μ X d) := by
  intro F
  rw [avg_one]
  let a := returnMass μ X d
  change avg μ X d F = a*F 1 + (1-a)*Visible.expect (retained μ X d h) _
  unfold avg Visible.expect
  conv_rhs => lhs; lhs; unfold a returnMass Law.pr
  rw [sum_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro ω _
  have he : 1-a ≠ 0 := (sub_pos.mpr h).ne'
  simp only [retained,←mul_assoc (1-a)]
  change _ = _ + (1-a) * (_ / (1-a)) * _
  rw [mul_div_cancel₀ _ he]
  by_cases e : endpt X d ω = 1 <;> simp [e]

theorem retained_no_returns (μ : Law Ω) (X : Ω → G) (d : ℕ) (h : returnMass μ X d < 1) :
    (retained μ X d h).pr (fun ω => endpt X d ω = 1) = 0 := by
  unfold Law.pr
  apply sum_eq_zero
  intro ω _
  by_cases e : endpt X d ω = 1 <;> simp [retained,e]

end
end GroupBetti.MW.Order
