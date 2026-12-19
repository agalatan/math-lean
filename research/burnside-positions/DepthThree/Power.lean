-- codex-2f29. Powers supported on the specified two lines.
import Balance

namespace Burnside5.Burnside.Cover

def prod5 (p q r s t : P) := p*q*r*s*t

theorem row (w : W) (i : K) :
    (w^5).r i = prod5 (w.r (i+4*w.s)) (w.r (i+3*w.s)) (w.r (i+2*w.s)) (w.r (i+w.s)) (w.r i) := by
  simp only [pow_succ,pow_zero,one_mul,wmul,prod5]
  rw [show i+w.s+w.s+w.s+w.s=i+4*w.s by ring,
      show i+w.s+w.s+w.s=i+3*w.s by ring,show i+w.s+w.s=i+2*w.s by ring]

theorem shift5 (w : W) : (w^5).s = 0 := by
  simp only [pow_succ,pow_zero,one_mul,wmul]
  calc
    _ = 5*w.s := by ring
    _ = 0 := by rw [fiveK,zero_mul]

theorem zero_shift (w : W) (h : w.s = 0) : w^5 = 1 := by
  apply W.ext (shift5 w)
  funext i
  change (w^5).r i = (1:P)
  rw [row,h]
  simpa only [mul_zero,add_zero,prod5,pow_succ,pow_zero,one_mul] using pfive (w.r i)

private theorem list_c (p q r s t : P) :
    (prod5 p q r s t).c = p.c + q.c + p.a*q.b + r.c + (p.a+q.a)*r.b +
      s.c + (p.a+q.a+r.a)*s.b + t.c + (p.a+q.a+r.a+s.a)*t.b := rfl

set_option maxHeartbeats 2400000 in
theorem zero_c (w : W) (hs : w.s ≠ 0) (h : Good w) (a : S (A w) = 0) :
    ((w^5).r 0).c = 0 := by
  have ha : (w.r 4).a = -((w.r 0).a+(w.r 1).a+(w.r 2).a+(w.r 3).a) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans a)
  have f0 : (w.r 0).b = (w.r 2).a + (w.r 3).a := h.1 0
  have f1 : (w.r 1).b = (w.r 3).a + (w.r 4).a := h.1 1
  have f2 : (w.r 2).b = (w.r 4).a + (w.r 0).a := h.1 2
  have f3 : (w.r 3).b = (w.r 0).a + (w.r 1).a := h.1 3
  have f4 : (w.r 4).b = (w.r 1).a + (w.r 2).a := h.1 4
  have he : 2 * ((w^5).r 0).c = S (D w) := by
    rw [row]
    simp only [zero_add,S,D,A,B]
    rcases k_cases w.s with r|r|r|r|r
    · contradiction
    · rw [r,show (4:K)*1 = 4 by decide,show (3:K)*1 = 3 by decide,show (2:K)*1 = 2 by decide]
      simp only [list_c,f0,f1,f2,f3,f4,ha]
      ring
    · rw [r,show (4:K)*2 = 3 by decide,show (3:K)*2 = 1 by decide,show (2:K)*2 = 4 by decide]
      simp only [list_c,f0,f1,f2,f3,f4,ha]
      ring
    · rw [r,show (4:K)*3 = 2 by decide,show (3:K)*3 = 4 by decide,show (2:K)*3 = 1 by decide]
      simp only [list_c,f0,f1,f2,f3,f4,ha]
      ring
    · rw [r,show (4:K)*4 = 1 by decide,show (3:K)*4 = 2 by decide,show (2:K)*4 = 3 by decide]
      simp only [list_c,f0,f1,f2,f3,f4,ha]
      ring
  rw [h.2] at he
  exact (mul_eq_zero.mp he).resolve_left (by decide)

#print axioms zero_c
#print axioms row
#print axioms shift5
#print axioms zero_shift
end Burnside5.Burnside.Cover
