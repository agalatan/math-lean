-- burnside-5/Burnside5/Core/BackwardsNorm.lean
import Burnside5.Core.Base

namespace Burnside5

/-! Two opposite norm identities cannot both close a nontrivial reverse
commutator window. The obstruction uses only two of the three internal
commutator relations. -/
namespace Burnside.Backwards
variable {G : Type*} [Group G]

/-- Reflection of a commutator across a pentagon with both norm identities. -/
theorem reflect_cm (a b c d e : G)
    (f : a*b*c*d*e = 1) (r : e*d*c*b*a = 1)
    (q : b = cm c d) : b = cm a e := by
  have E : e = d⁻¹*c⁻¹*b⁻¹*a⁻¹ := by
    calc
      _ = d⁻¹*c⁻¹*b⁻¹*a⁻¹ * (a*b*c*d*e) := by group
      _ = _ := by rw [f,mul_one]
  have BC : b⁻¹*c⁻¹ = a*e*d := by
    calc
      _ = a * (e*d*c*b*a) * a⁻¹ * b⁻¹ * c⁻¹ := by rw [r]; group
      _ = _ := by group
  have DC : d⁻¹*c⁻¹ = b⁻¹*c⁻¹*d⁻¹ := by rw [q]; unfold cm cj; group
  have h : e = a*e*b⁻¹*a⁻¹ := by
    calc
      e = d⁻¹*c⁻¹*b⁻¹*a⁻¹ := E
      _ = b⁻¹*c⁻¹*d⁻¹*b⁻¹*a⁻¹ := by rw [DC]
      _ = a*e*b⁻¹*a⁻¹ := by rw [BC]; group
  calc
    b = a⁻¹ * (a*e*b⁻¹*a⁻¹)⁻¹ * a * e := by group
    _ = _ := by rw [← h]; unfold cm cj; group

theorem no_doubling (b c : G) (hb : b^5 = 1) (hc : c^5 = 1)
    (eq : cj c b = c^2) : c = 1 := by
  have E (i : ℕ) : cj c (b^i) = c^(2^i) := by
    induction i with
    | zero => simp [cj]
    | succ i ih =>
      calc
        _ = (b^i)⁻¹ * cj c b * b^i := by rw [pow_succ']; unfold cj; group
        _ = (cj c (b^i))^2 := by rw [eq]; unfold cj; simp only [pow_two]; group
        _ = _ := by rw [ih,← pow_mul,pow_succ]
  have t := E 5
  rw [hb,show 2^5=5*6+2 by decide,pow_add,pow_mul,hc,one_pow,one_mul] at t
  have : c*1 = c*c := by simpa [cj,pow_two] using t
  exact (mul_left_cancel this).symm

theorem local_collapse (a b c d e : G) (hb : b^5 = 1) (hc : c^5 = 1)
    (f : a*b*c*d*e = 1) (r : e*d*c*b*a = 1)
    (x : a = cm b c) (z : c = cm d e) : a = 1 ∧ c = 1 := by
  have f' : e*a*b*c*d = 1 := by
    calc
      _ = e * (a*b*c*d*e) * e⁻¹ := by group
      _ = _ := by rw [f]; group
  have r' : d*c*b*a*e = 1 := by
    calc
      _ = e⁻¹ * (e*d*c*b*a) * e := by group
      _ = _ := by rw [r]; group
  have t : a = c⁻¹ := by
    calc
      a = cm e d := reflect_cm e a b c d f' r' x
      _ = (cm d e)⁻¹ := by unfold cm cj; group
      _ = _ := by rw [← z]
  have H := no_doubling b c hb hc (by
    calc
      cj c b = c * (cm b c)⁻¹ := by unfold cm cj; group
      _ = c^2 := by rw [← x,t,pow_two,inv_inv])
  exact ⟨by rw [t,H,inv_one],H⟩

theorem no_inner (h : Five G) (u t : G)
    (q : u = cm (cj u t) (cj u (t^2))) : u = 1 := by
  have z : cj u (t^2) = cm (cj u (t^3)) (cj u (t^4)) := by
    calc
      _ = cj (cm (cj u t) (cj u (t^2))) (t^2) := congrArg (fun w => cj w (t^2)) q
      _ = _ := by unfold cm cj; group
  apply (local_collapse u (cj u t) (cj u (t^2)) (cj u (t^3)) (cj u (t^4))
    (h _) (h _) _ _ q z).1
  · calc
      _ = (u*t⁻¹)^5*t^5 := by unfold cj; simp only [pow_succ,pow_zero]; group
      _ = _ := by rw [h,h,one_mul]
  · calc
      _ = (t^5)⁻¹*(t*u)^5 := by unfold cj; simp only [pow_succ,pow_zero]; group
      _ = _ := by rw [h,h,inv_one,one_mul]

end Burnside.Backwards

end Burnside5
