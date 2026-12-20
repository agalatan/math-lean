-- codex-2f29. A square-zero test in the actual group algebra.
import ThreeResidual
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing
namespace Burnside5.Burnside.Twenty
open InnerMatches Free Subgroup
noncomputable section
abbrev A := MonoidAlgebra (ZMod 5) B
def f : B →* A := MonoidAlgebra.of _ _
def P : A := 1 + f y + f y ^ 2 + f y ^ 3 + f y ^ 4
def W (j : ℕ) := third x y j
def T (j : ℕ) := f (W j) + f (W (j+1)) - (1+1)
def test (j : ℕ) := (f y - 1) * T j * P
def erase : B →* B := subst 1 y

theorem norm_y : f y * P = P ∧ P * f y = P := by
  have e : f y ^ 5 = 1 := by rw [← map_pow,five,map_one]
  have h : f y * P = P + (f y ^ 5 - 1) := by unfold P; noncomm_ring
  have k : P * f y = f y * P := by unfold P; noncomm_ring
  rw [k,h,e,sub_self,add_zero]
  exact ⟨rfl,rfl⟩

theorem test_square (j : ℕ) : test j ^ 2 = 0 := by
  have h : P * (f y - 1) = 0 := by rw [mul_sub,norm_y.2,mul_one,sub_self]
  rw [sq,test,← mul_assoc,← mul_assoc,mul_assoc ((f y - 1) * T j),h,mul_zero,
    zero_mul,zero_mul]

def C (a : B) := y*a*y⁻¹
theorem reduced (j : ℕ) :
    test j = 0 ↔ (f (C (W j)) + f (C (W (j+1)))) * P =
                       (f (W j) + f (W (j+1))) * P := by
  have e (a : B) : f (C a) * P = f y * f a * P := by
    have q : f y⁻¹ * P = P := by
      calc
        _ = f y⁻¹ * (f y * P) := by rw [norm_y.1]
        _ = P := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    rw [C,map_mul,map_mul,mul_assoc,q]
  conv => rhs; rw [← sub_eq_zero,add_mul,e,e]
  have h : f y * P = P := norm_y.1
  unfold test T
  simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,mul_assoc,h]
  abel_nf

theorem eraseW (j : ℕ) : erase (W j) = 1 := by
  simp [erase,subst,W,third,inner,cm,cj]
theorem eraseC (a : B) (ha : erase a = 1) : erase (C a) = 1 := by
  rw [C,map_mul,map_mul,ha,map_inv,mul_one,mul_inv_cancel]

open scoped Classical in
theorem slice (ny : y ≠ 1) (a b : B) (ha : erase a = 1) (hb : erase b = 1) :
    (f a * P).coeff b = if a=b then 1 else 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ey : erase y = y := by simp [erase,subst]
  have h (n : ℕ) (h0 : n ≠ 0) (hn : n < 5) : a * y^n ≠ b := by
    intro e
    have q := congrArg erase e
    rw [map_mul,map_pow,ha,hb,ey,one_mul] at q
    exact pow_ne_one_of_lt_orderOf h0 (by rw [orderOf_eq_prime (five y) ny];exact hn) q
  have k : a*y ≠ b := by simpa only [pow_one] using h 1 (by decide) (by decide)
  simp only [P,mul_add,mul_one,← map_pow,← map_mul]
  simp only [MonoidAlgebra.coeff_add,
    Finsupp.add_apply,f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,
    k,h 2 (by decide) (by decide),h 3 (by decide) (by decide),h 4 (by decide) (by decide),
    ite_false,add_zero]


theorem moves (j : ℕ) (h : test j = 0) :
    (C (W j) = W j ∨ C (W j) = W (j+1)) ∧
    (C (W (j+1)) = W j ∨ C (W (j+1)) = W (j+1)) := by
  classical
  by_cases ny : y = 1
  · simp [C,ny]
  have e := (reduced j).mp h
  rw [add_mul,add_mul] at e
  have p (a : B) (ha : erase a = 1)
      (q : C (W j) = a ∨ C (W (j+1)) = a) : a = W j ∨ a = W (j+1) := by
    have t := congrArg (fun z : A => z.coeff a) e
    simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,
      slice ny _ _ (eraseC _ (eraseW _)) ha, slice ny _ _ (eraseW _) ha] at t
    by_contra neg
    have l : W j ≠ a := fun w => neg (.inl w.symm)
    have r : W (j+1) ≠ a := fun w => neg (.inr w.symm)
    simp only [l,r,ite_false] at t
    split at t <;> split at t
    · exact (by decide : (1 : ZMod 5)+1 ≠ 0+0) t
    · exact (by decide : (1 : ZMod 5)+0 ≠ 0+0) t
    · exact (by decide : (0 : ZMod 5)+1 ≠ 0+0) t
    · exact q.elim (by assumption) (by assumption)
  exact ⟨p _ (eraseC _ (eraseW _)) (.inl rfl),p _ (eraseC _ (eraseW _)) (.inr rfl)⟩

theorem fixes {a b : B} (h : C a = a ∨ C a = b) (k : C b = b ∨ C b = a) :
    C a = a := by
  rcases h with rfl' | h
  · exact rfl'
  rcases k with k | k
  · have eq := h.trans k.symm
    unfold C at eq
    exact h.trans (mul_left_cancel (mul_right_cancel eq)).symm
  have l : C (C a) = a := by rw [h,k]
  have z : C (C (C (C (C a)))) = a := by
    have e : C (C (C (C (C a)))) = y^5*a*(y^5)⁻¹ := by unfold C; simp only [pow_succ,pow_zero,one_mul]; group
    rw [e,five,one_mul,inv_one,mul_one]
  rwa [l,l] at z

theorem fixed_word (j : ℕ) : subst x (x*y) (W j) = W j := by
  have h : cj x (x*y) = cj x y := by unfold cj; group
  unfold W
  rw [map_third]
  simp only [subst,lift_x,lift_y,third,mark,h]

theorem local_word (j : ℕ) (h : C (W j) = W j) : W j ∈ LF.radical B := by
  have cy : y * W j = W j * y := by
    unfold C at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have cx : x * W j = W j * x := by
    have e := congrArg (subst x (x*y)) cy
    rw [map_mul,map_mul,fixed_word] at e
    change x*y*W j = W j*(x*y) at e
    rw [mul_assoc,cy,← mul_assoc,← mul_assoc] at e
    exact mul_right_cancel e
  have gen : closure ({x,y} : Set B) ≤ centralizer ({W j} : Set B) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨mem_centralizer_singleton_iff.mpr cx,
      mem_centralizer_singleton_iff.mpr cy⟩)
  rw [generated] at gen
  apply LF.mem_radical_of_differences five ⊤
  apply (LF.local_of_finite (⊥ : Subgroup B)).mono
  apply (closure_le _).mpr
  rintro _ ⟨z,_,rfl⟩
  have hz := mem_centralizer_singleton_iff.mp (gen (mem_top z))
  change cm (W j) z ∈ (⊥ : Subgroup B)
  rw [mem_bot,cm,cj,mul_assoc _ (W j),← hz.eq,inv_mul_cancel_left,inv_mul_cancel]

theorem finite_of_test (j : ℕ) (h : test j = 0) : Finite B := by
  obtain ⟨a,b⟩ := moves j h
  exact third_local five generated j (local_word j (fixes a b.symm))
    (local_word (j+1) (fixes b.symm a))

theorem single (j : ℕ) : test j = 0 ↔ Finite B := by
  refine ⟨finite_of_test j,fun fin => ?_⟩
  obtain ⟨a,b⟩ := (free_third j).mp fin
  apply (reduced j).mpr
  simp [W,a,b,C]

#print axioms norm_y
#print axioms test_square
#print axioms reduced
#print axioms eraseW
#print axioms eraseC
#print axioms slice
#print axioms moves
#print axioms fixes
#print axioms fixed_word
#print axioms local_word
#print axioms finite_of_test
#print axioms single

end
end Burnside5.Burnside.Twenty
