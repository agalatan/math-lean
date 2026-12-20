-- codex-2f29. Keep the conjugator when taking a five-step trace.
import CentralPowers

namespace Fifth.Exact
variable {E : Type*} [Group E]

open Subgroup
local instance : CommGroup (center E) where
  mul_comm u v := Subtype.ext (mem_center_iff.mp v.property u.val)

def raw (a x : E) := (x⁻¹)^2 * a⁻¹ * x^2 * a⁻¹
def conjWord (a x : E) := a*x*a*(a*x)⁻¹
variable (h : ∀ a x : E, Commute (a^5) x)

def δ (a x : E) : Z E := value h (x^2*a) - value h x - value h (a*x)

theorem step (a x : E) :
    raw a (a*x) = (conjWord a x * raw a x * (conjWord a x)⁻¹) * toE (δ h a x) := by
  let c := conjWord a x * raw a x * (conjWord a x)⁻¹
  let u := a*x*a*x⁻¹*((x^2*a)⁻¹)^2*(a*x*a)⁻¹
  have p : (a*x)^5 * raw a (a*x) = u * (x^2*a)^5 := by
    unfold raw u
    rw [mul_assoc (_ * _ * _ * _ * _), ← (h _ _).eq, ← mul_assoc]
    simp only [pow_succ,pow_zero,one_mul]
    group
  have r : c = u * x^5 := by
    have e : raw a x = ((x⁻¹)^2 * a⁻¹ * (x⁻¹)^3 * a⁻¹) * x^5 := by
      unfold raw
      rw [mul_assoc (_ * _ * _), ← (h _ _).eq]
      group
    unfold c
    rw [e,← mul_assoc,mul_assoc (_ * (_ * _ * _ * _)),(h _ _).eq]
    unfold conjWord u
    simp only [pow_succ,pow_zero,one_mul]
    group
  unfold δ
  rw [sub_eq_add_neg,sub_eq_add_neg]
  change _ = c * ((x^2*a)^5 * (x^5)⁻¹ * ((a*x)^5)⁻¹)
  rw [← mul_assoc,r,mul_assoc u (x^5), (h x _).eq, ← mul_assoc, mul_assoc u,
      mul_assoc, inv_mul_cancel_right, ← mul_assoc, ← p, (h (a*x) _).eq]
  group

theorem central (v : Z E) (x : E) : Commute (toE v) x :=
  (Subgroup.mem_center_iff.mp v.toMul.property x).symm

theorem roll (a x z p : E) (zcomm : Commute z a) (v : Z E)
    (ih : raw a (z*x) = (z*p) * raw a x * (z*p)⁻¹ * toE v) :
    raw a ((a*z)*x) = ((a*z)*((x*a*x⁻¹*a⁻¹)*p)) * raw a x *
      ((a*z)*((x*a*x⁻¹*a⁻¹)*p))⁻¹ * toE (v + δ h a (z*x)) := by
  let c := conjWord a (z*x)
  have cq : c * (z*p) = (a*z)*((x*a*x⁻¹*a⁻¹)*p) := by
    unfold c conjWord
    have hz : z⁻¹ * a⁻¹ * z = a⁻¹ := by
      rw [zcomm.inv_left.inv_right.eq]
      group
    calc
      _ = a*z*x*a*x⁻¹*(z⁻¹*a⁻¹*z)*p := by group
      _ = _ := by rw [hz]; group
  rw [← cq]
  rw [mul_assoc a z x,step h,ih]
  change c * ((z*p * raw a x * (z*p)⁻¹) * toE v) * c⁻¹ * _ =
    _ * (toE v * toE (δ h a (z*x)))
  rw [← mul_assoc c, mul_assoc (c*_),(central v _).eq]
  group

def walk (a x : E) : ℕ → Z E
  | 0 => 0
  | n+1 => walk a x n + δ h a (a^n*x)

theorem running (a x : E) (n : ℕ) :
    raw a (a^n*x) = (a^n*(x*a*x⁻¹*a⁻¹)^n) * raw a x *
      (a^n*(x*a*x⁻¹*a⁻¹)^n)⁻¹ * toE (walk h a x n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,walk,one_mul,one_mul,one_mul,inv_one,mul_one]
    exact (mul_one _).symm
  | succ n ih =>
    rw [walk,pow_succ',pow_succ' (x*a*x⁻¹*a⁻¹)]
    exact roll h a x _ _ ((Commute.refl a).pow_left n) _ ih

theorem closed (a x : E) : walk h a x 5 = 0 := by
  have cyc : raw a (a^5*x) = raw a x := by
    unfold raw
    have e : Commute ((a^5)^2) a⁻¹ := (h a a⁻¹).pow_left 2
    rw [inv_pow, (h a x).mul_pow, mul_inv_rev, mul_assoc (x^2)⁻¹,
      e.inv_left.eq]
    group
  have r := running h a x 5
  rw [cyc, ((h a _).mul_left (h _ _)).eq,mul_inv_cancel_right] at r
  apply faithful
  exact mul_left_cancel (a := raw a x) (r.symm.trans (mul_one _).symm)

def slope (x a : E) := (centralTrace h).t (x*a) - (centralTrace h).t a

theorem slope_period (x a : E) : slope h x (x^5*a) = slope h x a := by
  unfold slope
  rw [← mul_assoc, ← (h x x).eq, mul_assoc, (centralTrace h).shift, (centralTrace h).shift]
  abel

theorem delta_Y (x a : E) :
    δ h (x^2) a = Y (centralTrace h) x a + slope h x a - slope h x (x*a) := by
  change (centralTrace h).t (a^2*x^2) - (centralTrace h).t a -
    (centralTrace h).t (x^2*a) = _
  unfold Y slope
  rw [(centralTrace h).rot (a^2),← mul_assoc,← sq x]
  abel

theorem delta_period (x a : E) : δ h (x^2) (x^5*a) = δ h (x^2) a := by
  rw [delta_Y, delta_Y, Ysymm, Yperiod, Ysymm, slope_period,
    ← mul_assoc, ← (h x x).eq, mul_assoc, slope_period]

theorem first (x a : E) :
    Y (centralTrace h) x (x⁻¹^3*a) + Y (centralTrace h) x (x⁻¹^2*a) +
      Y (centralTrace h) x (x⁻¹*a) + Y (centralTrace h) x a +
      Y (centralTrace h) x (x*a) = 0 := by
  have e := closed h (x^2) (x⁻¹^3*a)
  simp only [walk,pow_zero,one_mul,pow_one,zero_add] at e
  rw [show x^2*(x⁻¹^3*a) = x⁻¹*a by group,
    show (x^2)^2*(x⁻¹^3*a) = x*a by group,
    show (x^2)^3*(x⁻¹^3*a) = x^5*(x⁻¹^2*a) by group,
    show (x^2)^4*(x⁻¹^3*a) = x^5*a by group,
    delta_period,delta_period] at e
  simp only [delta_Y] at e
  rw [show x*(x⁻¹^3*a) = x⁻¹^2*a by group,
    show x*(x⁻¹^2*a) = x⁻¹*a by group,mul_inv_cancel_left,
    show x*(x*a) = x^5*(x⁻¹^3*a) by rw [← mul_assoc,← sq]; group,slope_period] at e
  linear_combination (norm := abel) e

theorem flow (x a : E) :
    Y (centralTrace h) x (x⁻¹*a) =
      flux (centralTrace h) x a - flux (centralTrace h) (a*x) a := by
  have e := first h (a*(a*x)) a
  rw [Ypair1,← mul_assoc a a x,← sq a,Ypair0,
    show a^2*x = a*(a*x) by rw [sq,mul_assoc],Ymiddle,Ymiddle] at e
  unfold flux
  linear_combination (norm := abel) e

theorem kill (x a : E) : 5 • Y (centralTrace h) x (x⁻¹*a) = 0 := by
  have f := flow h x a
  have i := flow h (a*x) a
  have j := flow h (a*(a*x)) a
  have k := flow h (a*(a*(a*x))) a
  have l := flow h (a*(a*(a*(a*x)))) a
  simp only [Ymiddle] at i j k l
  rw [show a*(a*(a*(a*(a*x)))) = a^5*x by simp only [pow_succ,pow_zero,one_mul,mul_assoc],
      fluxPeriod] at l
  linear_combination (norm := abel) f+i+j+k+l

theorem killFive (x a : E) : 5 • Y (centralTrace h) x a = 0 := by
  simpa only [inv_mul_cancel_left] using kill h x (x*a)

theorem bound25 (x a : E) :
    25 • ((centralTrace h).t (x*a) - (centralTrace h).t x - (centralTrace h).t a) = 0 := by
  have f := killFive h x a
  have k := killFive h (x^2) (a^2)
  unfold Y at f k
  rw [fourth] at k
  linear_combination (norm := abel) -k-f-f

include h in
theorem power125 (x y : E) : (x*y)^125 = x^125 * y^125 := by
  have b := bound25 h x y
  rw [smul_sub,smul_sub,sub_eq_zero,sub_eq_iff_eq_add'] at b
  have e := congrArg toE b
  change toE (25 • value h (x*y)) = toE (25 • value h x) * toE (25 • value h y) at e
  rw [scalar,scalar,scalar] at e
  change ((x*y)^5)^25 = (x^5)^25 * (y^5)^25 at e
  rw [← pow_mul,← pow_mul,← pow_mul] at e
  exact e

#print axioms step
#print axioms central
#print axioms roll
#print axioms running
#print axioms closed
#print axioms slope_period
#print axioms delta_Y
#print axioms delta_period
#print axioms first
#print axioms flow
#print axioms kill
#print axioms killFive
#print axioms bound25
#print axioms power125
end Fifth.Exact
