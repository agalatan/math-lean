-- codex-2f29. Three fixed coefficients, with no group prefix.
import Proportional
import UnitTest
namespace Burnside5.Burnside.Corner
variable {R : Type*} [Ring R] {G : Type*} [Group G]
  {f : G →* R} {t : R}

def bump (f : G →* R) (z : G) := f z + f z⁻¹ - 1 - 1
def adj (c t : R) := (1+c)*t*(1-c+c^2)
def weight (a b t : R) := a*t*b = 0

def Tests (f : G →* R) (t : R) (g : G) :=
  weight (D f g) (N f g) t ∧
  ∀ z, let c := bump f z
       weight (D f g) (N f g) (adj c t) ∧
       weight (D f g) (N f g) (adj (-c) t) ∧
       weight (D f g) (N f g) (adj (c+c) t)

theorem sample [CharP R 5] (a b t c : R) (z : weight a b t)
    (u : weight a b (adj c t)) (v : weight a b (adj (-c) t))
    (w : weight a b (adj (c+c) t)) : a*(c*t-t*c)*b = 0 := by
  have eq : adj c t - adj (-c) t - adj (-c) t - adj (c+c) t + t + t =
      c*t-t*c - 5 • (t*c^2-c*t*c+c*t*c^2) := by
    unfold adj
    noncomm_ring
  rw [nsmul_eq_mul,CharP.cast_eq_zero R 5,zero_mul,sub_zero] at eq
  unfold weight at *
  rw [← eq]
  simp only [mul_add,mul_sub,sub_mul,add_mul,u,v,w,z,add_zero,sub_zero]

def F (a b t r : R) := a*(r*t-t*r)*b

theorem Tests.odd [CharP R 5] {g : G} (h : Tests f t g) (z : G) :
    F (D f g) (N f g) t (f z) = - F (D f g) (N f g) t (f z⁻¹) := by
  obtain ⟨u,v,w⟩ := h.2 z
  have H := sample _ _ _ _ h.1 u v w
  apply eq_neg_of_add_eq_zero_left
  rw [← H]
  unfold F bump
  noncomm_ring

theorem bump_cube (f : G →* R) (z : G) (nil : D f z ^ 5 = 0) : bump f z ^ 3 = 0 := by
  have inv : f z * f z⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have rev : f z⁻¹ * f z = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have co : Commute (D f z) (f z⁻¹) :=
    (show Commute (f z) (f z⁻¹) from inv.trans rev.symm).sub_left (Commute.one_left _)
  have e : bump f z = D f z ^ 2 * f z⁻¹ := by
    unfold bump D
    rw [sq,sub_mul,one_mul,mul_sub,mul_one,sub_mul,sub_mul,mul_assoc,inv,mul_one,
        sub_mul,inv,one_mul]
    abel
  rw [e,(co.pow_left 2).mul_pow,← pow_mul,show (2:ℕ)*3 = 5+1 by decide,
      pow_succ,nil,zero_mul,zero_mul]

theorem adj_inverse (c : R) (nil : c^3 = 0) :
    (1+c)*(1-c+c^2)=1 ∧ (1-c+c^2)*(1+c)=1 := by
  have l : (1+c)*(1-c+c^2) = 1+c^3 := by noncomm_ring
  have r : (1-c+c^2)*(1+c) = 1+c^3 := by noncomm_ring
  rw [l,r,nil,add_zero]
  exact ⟨rfl,rfl⟩

#print axioms sample
#print axioms Tests.odd
#print axioms bump_cube
#print axioms adj_inverse

end Burnside5.Burnside.Corner
