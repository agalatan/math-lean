-- codex-2f29. Only one norm is needed in a prime image.
import Meet
namespace Burnside5.Burnside.Corner
variable {R : Type*} [Ring R] {G : Type*} [Group G]
  {t : R} {f : G →* R}

theorem sweep (p : PrimeTest R) (sp : Spans f) (b : G)
    (hb : N f b ≠ 0) (z : R) (zero : ∀ g, N f g ≠ 0 → z * D f g = 0) : z = 0 := by
  have n : D f b ≠ 0 := by intro e; exact hb (by rw [N,e,zero_pow (by decide : 4 ≠ 0)])
  apply (p _ _ ?_).resolve_right n
  apply sp (fun r => z*r*D f b = 0)
  · rw [mul_zero,zero_mul]
  · intro a c ha hc
    rw [mul_add,add_mul,ha,hc,add_zero]
  · intro g
    have hg : N f (g*b*g⁻¹) ≠ 0 := by
      intro q
      rw [← ct_N] at q
      rw [← ct_inv f g⁻¹ (N f b)] at hb
      simp only [inv_inv] at hb
      exact hb (by rw [q,ct,mul_zero,zero_mul])
    have e := congrArg (· * f g) (zero _ hg)
    rw [← ct_D,ct,mul_assoc,mul_assoc,mul_assoc,← map_mul,inv_mul_cancel,
        map_one,mul_one,zero_mul] at e
    simpa only [mul_assoc] using e

theorem Links.central (p : PrimeTest R) (sp : Spans f) (H : Links f t)
    (b : G) (hb : N f b ≠ 0) (r : R) : Commute t r := by
  have k (g : G) (hg : N f g ≠ 0) : D f g * (t*r-r*t) = 0 := by
    apply sweep p sp b hb
    intro h hh
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc, H.pair p sp g h hg hh r,sub_self]
  apply sub_eq_zero.mp
  apply (p (D f b) _ ?_).resolve_left
  · intro e; exact hb (by rw [N,e,zero_pow (by decide : 4 ≠ 0)])
  apply sp (fun x => D f b*x*(t*r-r*t) = 0)
  · rw [mul_zero,zero_mul]
  · intro a c ha hc
    rw [mul_add,add_mul,ha,hc,add_zero]
  · intro g
    have hg : N f (g⁻¹*b*g) ≠ 0 := by
      intro q
      apply hb
      rw [← ct_inv f g (N f b),ct_N,inv_inv,q,ct,mul_zero,zero_mul]
    have e := congrArg (f g * ·) (k _ hg)
    have E : D f (g⁻¹*b*g) = f g⁻¹ * D f b * f g := by
      simpa only [ct,inv_inv] using (ct_D f g⁻¹ b).symm
    rw [E,← mul_assoc,← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,
      map_one,one_mul,mul_zero] at e
    exact e

#print axioms sweep
#print axioms Links.central

end Burnside5.Burnside.Corner
