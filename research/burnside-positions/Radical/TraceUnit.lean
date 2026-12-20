-- codex-2f29. An isolated coefficient in a sum of five conjugates.
import Odd
import Stable
namespace Burnside5.Burnside.TwoUnits
open Twenty Free Subgroup
noncomputable section

def H := Engel.seq x y 6
def J (u : B) : A := f (C u) * P - f u * P

theorem form (u : B) : J u = (f y - 1) * f u * P := by
  have inv : f y⁻¹ * P = P := by
    calc
      _ = f y⁻¹ * (f y * P) := by rw [norm_y.1]
      _ = P := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [J,C,map_mul,map_mul,mul_assoc,inv,sub_mul,one_mul,sub_mul]

theorem squareJ (u : B) : J u ^ 2 = 0 := by
  have h : P * (f y - 1) = 0 := by rw [mul_sub,norm_y.2,mul_one,sub_self]
  rw [sq,form,← mul_assoc,← mul_assoc,mul_assoc ((f y - 1) * f u),h,
    mul_zero,zero_mul,zero_mul]

theorem fixJ (u : B) : J u * f y = J u := by rw [form,mul_assoc,norm_y.2]

theorem erased : erase H = 1 := by
  have h (n : ℕ) : Engel.seq (1:B) y n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Engel.seq,ih,cm,cj]
  rw [H,Engel.naturality]
  simpa only [erase,subst,lift_x,lift_y] using h 6

open scoped Classical in
theorem value (ny : y ≠ 1) (u w : B) (eu : erase u = 1) (ew : erase w = 1) :
    (J u).coeff w = (if C u = w then 1 else 0) - (if u = w then 1 else 0) := by
  rw [J,MonoidAlgebra.coeff_sub,Finsupp.sub_apply,slice ny _ _ (eraseC _ eu) ew,
      slice ny _ _ eu ew]

theorem term (ny : y ≠ 1) (u : B) (eu : erase u = 1)
    (nc : ¬ Commute u (C u)) (i j k : ℕ) (e : u^3 = u^i * u^j)
    (gen : (u^i)^k = u) :
    (f u ^ i * J u * f u ^ j).coeff (C u * u^3) = 0 := by
  classical
  let w := (u^i)⁻¹ * C u * u^i
  have l : (u^i)⁻¹ * (C u * u^3 * (u^j)⁻¹) = w := by unfold w; rw [e];group
  have ew : erase w = 1 := by
    unfold w
    rw [map_mul,map_mul,map_inv,map_pow,eu,eraseC _ eu,one_pow,inv_one,one_mul,one_mul]
  have z : C u ≠ w := by
    intro m
    have a : Commute (u^i) (C u) := by
      change u^i * C u = C u * u^i
      calc
        _ = u^i * w := by rw [← m]
        _ = _ := by unfold w;group
    exact nc (by simpa only [gen] using a.pow_left k)
  have v : u ≠ w := by
    intro m
    have q : u = C u := by
      calc
        _ = u^i * u * (u^i)⁻¹ := by group
        _ = u^i * w * (u^i)⁻¹ := by rw [← m]
        _ = _ := by unfold w; group
    exact nc (q ▸ Commute.refl u)
  rw [← map_pow,← map_pow]
  simp only [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply,mul_one,one_mul,l]
  rw [value ny u w eu ew]
  simp [z,v]

theorem coeffL (u : B) (eu : erase u = 1) (nc : ¬ Commute u (C u)) :
    (L (f u) (J u)).coeff (C u * u^3) = 1 := by
  classical
  have ny : y ≠ 1 := by
    intro w
    apply nc
    simpa only [C,w,one_mul,inv_one,mul_one] using Commute.refl u
  have w : u ≠ C u := by intro e; exact nc (e ▸ Commute.refl u)
  have f1 : (J u * f u^3).coeff (C u*u^3) = 1 := by
    rw [← map_pow]
    simp only [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,
      mul_one,mul_inv_cancel_right]
    rw [value ny u _ eu (eraseC _ eu)]
    simp [w]
  have f2 := term ny u eu nc 1 2 1 (by rw [← pow_add]) (by rw [pow_one,pow_one])
  have f3 := term ny u eu nc 2 1 3 (by rw [← pow_add])
    (by rw [← pow_mul,show (2:ℕ)*3 = 5+1 by decide,pow_add,five,one_mul,pow_one])
  have f4 := term ny u eu nc 4 4 4
    (by rw [← pow_add,show (4:ℕ)+4 = 5+3 by decide,pow_add,five,one_mul])
    (by rw [← pow_mul,show (4:ℕ)*4 = 5*3+1 by decide,pow_add,pow_mul,five,one_pow,one_mul,pow_one])
  have f5 := term ny u eu nc 3 0 2 (by rw [← pow_add])
    (by rw [← pow_mul,show (3:ℕ)*2 = 5+1 by decide,pow_add,five,one_mul,pow_one])
  simp only [pow_one,pow_zero,mul_one] at f2 f3 f5
  simp only [L,MonoidAlgebra.coeff_add,Finsupp.add_apply,f1,f2,f3,f4,f5,add_zero]

theorem force (u : B) (eu : erase u = 1)
    (p : ((1+J u)*f u)^5 = 1) (m : ((1-J u)*f u)^5 = 1) :
    Finite (closure ({u,y} : Set B)) := by
  by_cases e : Commute u (C u)
  · apply Fibonacci.finite_pair five
    have q := congrArg (fun w => y⁻¹*w*y) e.eq
    unfold C at q
    change u * (y⁻¹*u*y) = y⁻¹*u*y*u
    convert q.symm using 1 <;> group
  have h : f u ^ 5 = 1 := by rw [← map_pow,five,map_one]
  let z := L (f u) (J u) * f u ^ 4
  have co : Commute z (f u) :=
    (commuteL (f u) (J u) h).mul_left ((Commute.refl _).pow_left 4)
  have ne : z ≠ 0 := by
    intro ze
    have v := congrArg (· * f u) ze
    unfold z at v
    rw [mul_assoc,← pow_succ,h,mul_one,zero_mul] at v
    have a := coeffL u eu e
    rw [v,MonoidAlgebra.coeff_zero,Finsupp.zero_apply] at a
    exact (by decide : (0:ZMod 5) ≠ 1) a
  apply finite_stable z u ne co
  unfold z
  rw [odd _ _ h (squareJ u) p m,neg_mul,mul_assoc _ (f u) (f u ^ 4),
    ← pow_succ',h,mul_one,neg_mul,mul_assoc,fixJ]

theorem finite_of_two
    (p : ((1+J H)*f H)^5 = 1) (m : ((1-J H)*f H)^5 = 1) : Finite B := by
  have fin := (Engel.iterate five x y 6).mp (force H erased p m)
  rw [generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup B).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem two_iff : Finite B ↔ ((1+J H)*f H)^5 = 1 ∧ ((1-J H)*f H)^5 = 1 := by
  refine ⟨fun h => ?_,fun v => finite_of_two v.1 v.2⟩
  have e : H = 1 := Engel.free_finite_iff.mp h
  simp [e,J,C]

#print axioms form
#print axioms squareJ
#print axioms fixJ
#print axioms erased
#print axioms value
#print axioms term
#print axioms coeffL
#print axioms force
#print axioms finite_of_two
#print axioms two_iff

end
end Burnside5.Burnside.TwoUnits
