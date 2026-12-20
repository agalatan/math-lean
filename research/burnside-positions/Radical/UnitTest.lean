-- codex-2f29. Convert vanishing of the tested products to Lie identities.
import Prime
import Affine
namespace Burnside5.Burnside.Corner
open Burnside5.Burnside.Affine
variable {R : Type*} [Ring R] {G : Type*} [Group G]
  {t : R} {f : G →* R}

def Van (f : G →* R) (t : R) := ∀ g, D f g * t * N f g = 0

def Twist (h t : R) := V h * t * Q h

theorem Van.conj (H : Van f t) (u : G) : Van f (ct f u t) := by
  intro g
  have e := congrArg (ct f u) (H (u⁻¹*g*u))
  have a : u*(u⁻¹*g*u)*u⁻¹ = g := by group
  have z : ct f u 0 = 0 := by simp only [ct,mul_zero,zero_mul]
  simpa only [ct_mul,ct_D,ct_N,a,z] using e

variable [CharP R 5]

theorem norm_eq (h : R) : (h-1)^4 = Affine.N h := by
  have e : (h-1)^4 = Affine.N h + 5 • (-h^3+h^2-h) := by
    unfold Affine.N
    noncomm_ring
  rw [e,nsmul_eq_mul,CharP.cast_eq_zero R 5,zero_mul,add_zero]

theorem diff5 (h : R) (h5 : h^5 = 1) : (h-1)^5 = 0 := by
  rw [pow_succ,norm_eq]
  have u : Affine.N h * (h-1) = h^5-1 := by unfold Affine.N; noncomm_ring
  rw [u,h5,sub_self]

omit [CharP R 5] in
theorem van_base (H : ∀ h, Van f (Twist (f h) t)) : Van f t := by
  have v : V (1:R) = 1 := by rw [V,add_sub_cancel_right]
  have q : Q (1:R) = 1 := by unfold Q; simp only [one_pow]; abel
  simpa only [Twist,map_one,v,q,one_mul,mul_one] using H 1

theorem van_comm (five : ∀ h, f h ^ 5 = 1) (H : ∀ h, Van f (Twist (f h) t))
    (h : G) : Van f (f h * t - t * f h) := by
  have inv (k : ℕ) (l : ℕ) (e : k+l=5) : f (h^k)⁻¹ = (f h)^l := by
    calc
      _ = f (h^k)⁻¹ * (f (h^k) * (f h)^l) := by rw [map_pow,← pow_add,e,five,mul_one]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have i : f h⁻¹ = f h ^ 4 := by simpa only [pow_one] using inv 1 4 rfl
  have H0 := van_base H
  have z : (f h-1)*t*Affine.N (f h) = 0 := by
    simpa only [N,D,norm_eq] using H0 h
  have e : f h * t - t * f h =
      t - 2 • ct f h t + 2 • ct f (h^3) t -
        2 • (Twist (f h) t + ct f (h^3) (Twist (f (h^2)) t) +
             ct f h (Twist (f (h^2)) t)) := by
    rw [derivative (f h) t (five h),z,sub_zero]
    simp only [ct,Twist,inv 3 2 rfl,i,map_pow,mul_assoc]
  rw [e]
  intro g
  simp only [mul_add,mul_sub,two_nsmul,add_mul,sub_mul,H0 g,
    H0.conj h g,H0.conj (h^3) g,H h g,(H (h^2)).conj (h^3) g,
    (H (h^2)).conj h g,add_zero,sub_zero]


theorem to_links (sp : Spans f) (five : ∀ h, f h ^ 5 = 1)
    (H : ∀ h, Van f (Twist (f h) t)) : Links f t := by
  intro g
  apply sp (fun r => D f g * r * t * N f g = D f g * t * r * N f g)
  · simp only [mul_zero,zero_mul]
  · intro a b ha hb
    rw [mul_add,mul_add,add_mul,add_mul,add_mul,ha,hb]
  · intro h
    simpa only [mul_sub,sub_mul,sub_eq_zero,mul_assoc] using van_comm five H h g

theorem detect (p : PrimeTest R) (sp : Spans f)
    (five : ∀ h, f h ^ 5 = 1) (b : G) (hb : N f b ≠ 0)
    (nc : ¬ ∀ r, Commute t r) :
    ∃ g h : G, D f g * Twist (f h) t * N f g ≠ 0 := by
  by_contra neg
  have H (h : G) : Van f (Twist (f h) t) := by
    intro g
    by_contra ne
    exact neg ⟨g,h,ne⟩
  exact nc ((to_links sp five H).central p sp b hb)

#print axioms Van.conj
#print axioms norm_eq
#print axioms diff5
#print axioms van_base
#print axioms van_comm
#print axioms to_links
#print axioms detect

end Burnside5.Burnside.Corner
