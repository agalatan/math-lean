-- codex-2f29. Proportionality in prime images using products only.
import Prime
namespace Burnside5.Burnside.Corner
variable {R : Type*} [Ring R] {G : Type*} [Group G]

def PropPair (x y : R) := ∀ r : R, x*r*y = y*r*x
def Related (a b x y : R) := ∀ r : R, a*r*y = b*r*x
variable {a b x y t : R} {f : G →* R}

theorem Related.right (p : PrimeTest R) (u : Related a b x y) (ha : a ≠ 0) :
    PropPair x y := by
  intro s
  apply sub_eq_zero.mp
  apply (p _ _ ?_).resolve_left ha
  intro r
  have v := u (r*x*s)
  have w := congrArg (· * s * x) (u r)
  rw [mul_sub,sub_eq_zero]
  simp only [mul_assoc] at v w ⊢
  exact v.trans w.symm

theorem Related.left (p : PrimeTest R) (u : Related a b x y) (hx : x ≠ 0) :
    PropPair a b := by
  intro s
  apply sub_eq_zero.mp
  apply (p _ _ ?_).resolve_right hx
  intro r
  have v := u (s*a*r)
  have w := congrArg (a * s * ·) (u r)
  rw [sub_mul,sub_mul,sub_eq_zero]
  simp only [mul_assoc] at v w ⊢
  exact w.symm.trans v

theorem PropPair.shift (u : PropPair a b) (l r : R) : PropPair (l*a*r) (l*b*r) := by
  intro s
  simpa only [mul_assoc] using congrArg (fun z => l*z*r) (u (r*s*l))

theorem PropPair.sub (u : PropPair x a) (v : PropPair x b) : PropPair x (a-b) := by
  intro r
  rw [mul_sub,sub_mul,sub_mul,u r,v r]

theorem PropPair.cancel (p : PrimeTest R) (u : PropPair x y) (z : R)
    (hx : z*x ≠ 0) (hy : z*y = 0) : y = 0 := by
  apply (p _ _ ?_).resolve_left hx
  intro s
  rw [mul_assoc z,mul_assoc z,u s,← mul_assoc,← mul_assoc,hy,zero_mul,zero_mul]

def Mid (f : G →* R) (t : R) (g : G) :=
  Related ((D f g)^2) (D f g * t * D f g) (N f g) (t * N f g)

theorem Mid.prop (p : PrimeTest R) {g : G} (u : Mid f t g) : PropPair (N f g) (t*N f g) := by
  by_cases z : (D f g)^2 = 0
  · have e : N f g = 0 := by rw [N,show (4:ℕ) = 2+2 by decide,pow_add,z,zero_mul]
    intro r
    rw [e,mul_zero,zero_mul,zero_mul]
  exact Related.right p u z


theorem PropPair.vanish (p : PrimeTest R) (u : PropPair a b) (ha : a ≠ 0)
    (l r : R) (z : l*a*r = 0) : l*b*r = 0 := by
  apply (p _ _ ?_).resolve_left ha
  intro s
  have eq := congrArg (· * r) (u (s*l))
  simp only [← mul_assoc] at eq ⊢
  rw [eq,mul_assoc (b*s) l a,mul_assoc (b*s),z,mul_zero]

theorem local_step (p : PrimeTest R) (d t x : R) (hn : d^2 ≠ 0)
    (l : PropPair (d^2) (d*t*d)) (v : PropPair x (t*x))
    (w : PropPair ((d+1)*x) (t*((d+1)*x))) (i : ℕ) (h : d^i*x = 0) :
    t*((d+1)*x) = (d+1)*(t*x) := by
  induction i with
  | zero =>
    rw [pow_zero,one_mul] at h
    rw [h,mul_zero,mul_zero,mul_zero]
  | succ i ih =>
    by_cases q : d^i*x = 0
    · exact ih q
    have e : d^i * ((d+1)*x) ≠ 0 := by
      rwa [add_mul,one_mul,mul_add,← mul_assoc,← pow_succ,h,zero_add]
    have w' : PropPair ((d+1)*x) ((d+1)*(t*x)) := by
      simpa only [mul_one] using v.shift (d+1) 1
    apply sub_eq_zero.mp
    apply (w.sub w').cancel p _ e
    have hx : x ≠ 0 := by intro z; exact q (by rw [z,mul_zero])
    have u : d^i * (d*(t*x)) = 0 := by
      rw [← mul_assoc,← pow_succ]
      simpa only [mul_one] using v.vanish p hx (d^(i+1)) 1 (by rw [h,zero_mul])
    have z : d^i * (t*(d*x)) = 0 := by
      cases i with
      | zero => rw [pow_one] at h; rw [h,mul_zero,mul_zero]
      | succ j =>
        have zz : d^j * d^2 * x = 0 := by rw [← pow_add]; exact h
        simpa only [pow_succ,mul_assoc] using l.vanish p hn (d^j) x zz
    rw [add_mul,add_mul,one_mul,one_mul,mul_add t,mul_sub,mul_add,mul_add,u,z,sub_self]


/-- Three tests give the commutation on one norm image. -/
theorem Mid.row (p : PrimeTest R) {g c : G} (hg : Mid f t g)
    (hc : Mid f t c) (hu : Mid f t (g*c*g⁻¹))
    (nz : N f g ≠ 0) (five : D f g ^ 5 = 0) :
    (t * f g - f g * t) * N f c = 0 := by
  have prop : PropPair (f g * N f c) (t * (f g * N f c)) := by
    have e : N f (g*c*g⁻¹) * f g = f g * N f c := by
      rw [← ct_N,ct,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
    simpa only [one_mul,mul_assoc t,e] using (hu.prop p).shift 1 (f g)
  have hn : D f g ^ 2 ≠ 0 := by
    intro e
    exact nz (by rw [N,show (4:ℕ) = 2+2 by decide,pow_add,e,zero_mul])
  have k : D f g + 1 = f g := sub_add_cancel _ _
  have eq := local_step p (D f g) t (N f c) hn (Related.left p hg nz)
    (hc.prop p) (by rwa [k]) 5 (by rw [five,zero_mul])
  rw [k] at eq
  rw [sub_mul,mul_assoc,mul_assoc,eq,sub_self]

#print axioms Related.right
#print axioms Related.left
#print axioms PropPair.shift
#print axioms PropPair.sub
#print axioms PropPair.cancel
#print axioms Mid.prop
#print axioms PropPair.vanish
#print axioms local_step
#print axioms Mid.row

end Burnside5.Burnside.Corner
