-- codex-2f29. Join the nonzero norm spaces without a generation assumption.
import Central
namespace Burnside5.Burnside.Corner
variable {R : Type*} [Ring R] {G : Type*} [Group G]
  {a b c d t : R} {f : G →* R}

theorem Link.meet (p : PrimeTest R) (u : Link a b t) (v : Link c b t)
    (hc : Commute t c) (hb : b ≠ 0) : Link a c t := by
  intro r
  apply sub_eq_zero.mp
  apply (p _ _ ?_).resolve_right hb
  intro s
  rw [sub_mul,sub_mul,sub_eq_zero]
  calc
    _ = a*r*(c*t*s*b) := by rw [mul_assoc (a*r) t c,hc.eq]; simp only [mul_assoc]
    _ = a*(r*c*s)*t*b := by rw [← v]; simp only [mul_assoc]
    _ = _ := by rw [u]; simp only [mul_assoc]

theorem Link.bridge (p : PrimeTest R) (u : Link a a t) (v : Link c c t)
    (ha : Commute t a) (hc : Commute t c) (w : a*c ≠ 0) : Link a c t := by
  intro r
  apply sub_eq_zero.mp
  apply (p _ _ ?_).resolve_right w
  intro s
  rw [sub_mul,sub_mul,sub_eq_zero]
  calc
    _ = a*r*(c*t*(s*a)*c) := by rw [mul_assoc (a*r) t c,hc.eq]; simp only [mul_assoc]
    _ = a*(r*c*s)*t*a*c := by
      rw [← v, mul_assoc (c*(s*a)) t c]
      simp only [mul_assoc]
      simp only [← mul_assoc,← ha.eq]
    _ = _ := by rw [u]; simp only [mul_assoc]

theorem Links.commD (p : PrimeTest R) (sp : Spans f) (H : Links f t)
    (g : G) (hg : N f g ≠ 0) : Commute t (D f g) :=
  (H.good p sp g hg).sub_right (Commute.one_right _)

theorem Links.same (p : PrimeTest R) (sp : Spans f) (H : Links f t)
    (g : G) (hg : N f g ≠ 0) : Link (D f g) (D f g) t :=
  (H g).meet p (H g) (H.commD p sp g hg) hg

private theorem join (p : PrimeTest R) (sp : Spans f) (H : Links f t)
    (g h : G) (hg : N f g ≠ 0) (hh : N f h ≠ 0)
    (w : D f g * D f h ≠ 0) : Link (D f g) (D f h) t :=
  (H.same p sp g hg).bridge p (H.same p sp h hh)
    (H.commD p sp g hg) (H.commD p sp h hh) w

private theorem join_reverse (p : PrimeTest R) (sp : Spans f) (H : Links f t)
    (g h : G) (hg : N f g ≠ 0) (hh : N f h ≠ 0)
    (w : D f h * D f g ≠ 0) : Link (D f g) (D f h) t := by
  have ne : D f g ≠ 0 := by intro e; exact w (by rw [e,mul_zero])
  exact (H.same p sp g hg).meet p (join p sp H h g hh hg w) (H.commD p sp h hh) ne

private theorem fourth (x y : R) (u : x*y = 0) (v : y*x = 0) :
    (x+y)^4 = x^4 + y^4 := by
  have e : (x+y)^2 = x^2 + y^2 := by
    rw [sq,sq,sq,add_mul,mul_add,mul_add,u,v,add_zero,zero_add]
  have z : x^2 * y^2 = 0 := by rw [sq,sq,mul_assoc,← mul_assoc x y y,u,zero_mul,mul_zero]
  have w : y^2 * x^2 = 0 := by rw [sq,sq,mul_assoc,← mul_assoc y x x,v,zero_mul,mul_zero]
  rw [show (4:ℕ) = 2+2 by decide,pow_add,pow_add,pow_add,e,add_mul,mul_add,mul_add,
      z,w,add_zero,zero_add]

private theorem sq_ne (x : R) (h : x^4 ≠ 0) : x*x ≠ 0 := by
  intro u
  exact h (by rw [show (4:ℕ) = 2+2 by decide,pow_add,sq,u,zero_mul])

theorem Links.pair (p : PrimeTest R) (sp : Spans f) (H : Links f t)
    (g h : G) (hg : N f g ≠ 0) (hh : N f h ≠ 0) : Link (D f g) (D f h) t := by
  by_cases u : D f g * D f h = 0
  swap
  · exact join p sp H g h hg hh u
  by_cases v : D f h * D f g = 0
  swap
  · exact join_reverse p sp H g h hg hh v
  have d : D f (g*h) = D f g + D f h := by
    rw [← zero_add (D f g + D f h),← u,D,D,D,map_mul]
    noncomm_ring
  by_cases n : N f (g*h) = 0
  · have w : N f g = - N f h := eq_neg_of_add_eq_zero_left
      (by unfold N at *; rw [d,fourth _ _ u v] at n; exact n)
    have q : Link (D f h) (N f g) t := by
      intro r
      rw [w,mul_neg,mul_neg,H h r]
    exact (H g).meet p q (H.commD p sp h hh) hg
  have a : D f g * D f (g*h) ≠ 0 := by rw [d,mul_add,u,add_zero]; exact sq_ne _ hg
  have b : D f h * D f (g*h) ≠ 0 := by rw [d,mul_add,v,zero_add]; exact sq_ne _ hh
  have c : D f (g*h) ≠ 0 := by intro e; exact a (by rw [e,mul_zero])
  exact (join p sp H g _ hg n a).meet p (join p sp H h _ hh n b) (H.commD p sp h hh) c

#print axioms Link.meet
#print axioms Link.bridge
#print axioms Links.commD
#print axioms Links.same
#print axioms Links.pair

end Burnside5.Burnside.Corner
