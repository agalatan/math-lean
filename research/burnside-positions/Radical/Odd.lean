-- codex-2f29. Two tests of the fifth-power law isolate a commuting element.
import Twenty
namespace Burnside5.Burnside.TwoUnits
open Twenty Free Subgroup
noncomputable section
variable {R : Type*} [Ring R]

def L (r b : R) := b*r^3 + r*b*r^2 + r^2*b*r + r^4*b*r^4 + r^3*b

theorem commuteL (r b : R) (h : r^5 = 1) : Commute (L r b) r := by
  have e : L r b * r - r * L r b = r^4*b*(r^5-1) - (r^5-1)*b*r^4 := by
    unfold L
    noncomm_ring
  rw [h,sub_self,mul_zero,zero_mul,zero_mul,sub_self] at e
  exact sub_eq_zero.mp e

private theorem eq3 (r b : R) (h : r^5 = 1) (z : b^2 = 0)
    (w : ((1+b)*r)^5 = 1) : ((1+b)*r)^3 = (r^4*(1-b))^2 := by
  have e : r*r^4 = 1 := by rw [← pow_succ',h]
  have p : (1+b)*(1-b) = 1 := by rw [add_mul,one_mul,mul_sub,mul_one,← sq,z];abel
  have u : (1+b)*r*(r^4*(1-b)) = 1 := by
    rw [← mul_assoc,mul_assoc (1+b),e,mul_one,p]
  have v : ((1+b)*r)^2*(r^4*(1-b))^2 = 1 := by
    rw [sq,sq,mul_assoc,← mul_assoc ((1+b)*r) (r^4*(1-b)),u,one_mul,u]
  calc
    _ = ((1+b)*r)^3 * (((1+b)*r)^2*(r^4*(1-b))^2) := by rw [v,mul_one]
    _ = _ := by rw [← mul_assoc,← pow_add,w,one_mul]

private theorem diff (r b : R) (h : r^5 = 1) :
    (((1+b)*r)^3 - (r^4*(1-b))^2) - (((1+ -b)*r)^3 - (r^4*(1- -b))^2) =
       (L r b + b*r*b*r*b*r) + (L r b + b*r*b*r*b*r) := by
  let e := L r b + b*r*b*r*b*r
  have q : (((1+b)*r)^3 - (r^4*(1-b))^2) - (((1+ -b)*r)^3 - (r^4*(1- -b))^2) =
      (e + (r^8-r^3)*b) + (e + (r^8-r^3)*b) := by
    unfold e L
    noncomm_ring
  have k : r^8 = r^3 := by rw [show (8:ℕ) = 5+3 by decide,pow_add,h,one_mul]
  rw [q,k,sub_self,zero_mul,add_zero]

theorem odd (r b : A) (h : r^5 = 1) (z : b^2 = 0)
    (p : ((1+b)*r)^5 = 1) (m : ((1-b)*r)^5 = 1) :
    L r b = -(b*r*b*r*b*r) := by
  have l := diff r b h
  rw [eq3 r b h z p,eq3 r (-b) h (by rw [neg_sq,z]) (by rwa [← sub_eq_add_neg]),
    sub_self,sub_self,sub_self] at l
  apply eq_neg_of_add_eq_zero_left
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro i
  have u := congrArg (fun w : A => w.coeff i) l
  rw [MonoidAlgebra.coeff_zero]
  let a := (L r b + b*r*b*r*b*r).coeff i
  have v : 0 = a+a := by
    simpa only [MonoidAlgebra.coeff_zero,MonoidAlgebra.coeff_add,Finsupp.zero_apply,
      Finsupp.add_apply,a] using u
  exact (by decide : ∀ t : ZMod 5, 0 = t+t → t = 0) a v

#print axioms commuteL
#print axioms odd

end
end Burnside5.Burnside.TwoUnits
