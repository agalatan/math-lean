-- codex-2f29. For a generating family of nonzero norms, one commutator suffices.
import Corner
import Mathlib.Algebra.Group.Subgroup.Basic
namespace Burnside5.Burnside.Corner
variable {R : Type*} [Ring R] {G : Type*} [Group G]

def D (f : G →* R) (g : G) := f g - 1
def N (f : G →* R) (g : G) := (D f g)^4
def ct (f : G →* R) (g : G) (t : R) := f g * t * f g⁻¹
variable {f : G →* R} {t : R}

theorem ct_mul (f : G →* R) (g : G) (x y : R) :
    ct f g (x*y) = ct f g x * ct f g y := by
  unfold ct
  have inv : f g⁻¹ * f g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  rw [mul_assoc (f g * x),← mul_assoc (f g⁻¹) (f g * y),
      ← mul_assoc (f g⁻¹),inv,one_mul]
  simp only [mul_assoc]

theorem ct_inv (f : G →* R) (g : G) (x : R) : ct f g (ct f g⁻¹ x) = x := by
  unfold ct
  rw [inv_inv,← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,
    mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem ct_D (f : G →* R) (g h : G) : ct f g (D f h) = D f (g*h*g⁻¹) := by
  unfold D ct
  rw [mul_sub,mul_one,sub_mul,← map_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]

theorem ct_N (f : G →* R) (g h : G) : ct f g (N f h) = N f (g*h*g⁻¹) := by
  simp only [N,show (4:ℕ) = 2+2 by decide,pow_add,pow_two,ct_mul,ct_D]

def Links (f : G →* R) (t : R) := ∀ g, Link (D f g) (N f g) t

theorem Links.conj (H : Links f t) (u : G) : Links f (ct f u t) := by
  intro g r
  have e := congrArg (ct f u) (H (u⁻¹*g*u) (ct f u⁻¹ r))
  have a : u*(u⁻¹*g*u)*u⁻¹ = g := by group
  simpa only [ct_mul,ct_D,ct_N,ct_inv,a] using e

theorem Links.commN (p : PrimeTest R) (H : Links f t) (g : G) : Commute t (N f g) := by
  by_cases q : N f g = 0
  · rw [q]; exact Commute.zero_right _
  have s (r : R) : N f g*r*t*N f g = N f g*t*r*N f g := by
    have e := congrArg (fun z => D f g ^ 3 * z) (H g r)
    simpa only [N,← mul_assoc,← pow_succ] using e
  change t*N f g = N f g*t
  apply sub_eq_zero.mp
  apply (p _ _ ?_).resolve_left q
  intro r
  apply (p _ _ ?_).resolve_right q
  intro v
  simp only [mul_sub,sub_mul,sub_eq_zero,mul_assoc]
  have z : N f g*r*t*N f g*(v*N f g) = N f g*(r*N f g*v)*t*N f g := by
    rw [s r,s (r*N f g*v)]
    simp only [mul_assoc]
  have w := congrArg (fun a => N f g*r*a) (s v)
  simp only [mul_assoc] at z w
  exact z.trans w

#print axioms ct_mul
#print axioms ct_inv
#print axioms ct_D
#print axioms ct_N
#print axioms Links.conj
#print axioms Links.commN

end Burnside5.Burnside.Corner
