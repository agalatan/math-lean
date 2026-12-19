--  Burnside-Nielsen/Compression.lean
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Group
import Mathlib.Algebra.Module.NatInt
namespace BurnsideResidual
variable {R : Type*} [Ring R] [StarRing R]

inductive Squares : R → Prop
 | sq (x : R) : Squares (star x * x)
 | add {x y : R} : Squares x → Squares y → Squares (x+y)

theorem sandwich {a : R} (ha : Squares a) (x : R) :
    Squares (star x * a * x) := by
  induction ha with
  | sq t => simpa only [star_mul, mul_assoc] using (Squares.sq (t*x))
  | add _ _ h k =>
    rw [mul_add, add_mul]
    exact h.add k

omit [StarRing R] in
theorem telescope (p q u v d e : R)
    (dp : d*p=(1-u)*p) (dq : d*q=(u-1)*q)
    (ep : e*p=(1-v)*p) (eq : e*q=(v-1)*q) :
    (d+u*e)*p=(1-u*v)*p ∧ (d+u*e)*q=(u*v-1)*q := by
  constructor
  · rw [add_mul, mul_assoc, dp, ep]; noncomm_ring
  · rw [add_mul, mul_assoc, dq, eq]; noncomm_ring

theorem conversion (p q l : R)
    (pp : p*p=p) (qq : q*q=q) (ps : star p=p) (qs : star q=q)
    (lp : l*p=0) (lq : l*q=0)
    (h : Squares (100*(p+q)+50*l-10)) :
    let t := 2-(p+q)
    Squares (19*(10*t^2-t)) := by
  let t := 2-(p+q)
  let d := q-p
  have ds : star d = d := by simp [d,ps,qs]
  have ts : star t = t := by simp [t, ps, qs]
  have z : l*d=0 := by simp [d,mul_sub,lp,lq]
  have r : d*(p+q)=t*d := by
    unfold t d
    simp only [sub_mul, add_mul, mul_add, mul_sub,pp,qq]
    noncomm_ring
  have dd : d*d=t*(2-t) := by
    unfold t d
    rw [sub_sub_cancel]
    simp only [sub_mul,add_mul,mul_add,mul_sub,pp,qq]
    noncomm_ring
  have s : Squares t := by
    have m := (Squares.sq (1-p)).add (Squares.sq (1-q))
    simp only [star_sub,star_one,ps,qs,sub_mul,mul_sub,mul_one,one_mul,pp,qq] at m
    convert m using 1
    unfold t
    rw [← one_add_one_eq_two]
    noncomm_ring
  have k := sandwich h d
  rw [ds, show d*(100*(p+q)+50*l-10)*d =
      100*(d*(p+q))*d+50*d*(l*d)-10*(d*d) by noncomm_ring,
      r,z,mul_zero,add_zero, show 100*(t*d)*d=100*t*(d*d) by noncomm_ring,dd] at k
  have w := sandwich s (10*t-1)
  have st : star (10*t-1) = 10*t-1 := by
    simp only [star_sub,star_one,star_mul,ts,star_ofNat]
    noncomm_ring
  rw [st] at w
  change Squares (19*(10*t^2-t))
  convert k.add w using 1
  noncomm_ring
end BurnsideResidual

namespace Nielsen
variable {G : Type*} [Group G]
def comm (x y : G) : G := x * y * x⁻¹ * y⁻¹

theorem identities (u x y : G) (hx : u*x*u⁻¹ = y⁻¹) (hy : u*y*u⁻¹ = y*x)
    (hu : u^6 = (comm x y)⁻¹) :
    let r := u^3
    let C := x*r
    C^2=1 ∧ (C*u)^3=1 := by
  have conj (g : G) (n : ℕ) : u^(n+1)*g*(u^(n+1))⁻¹ =
       u^n*(u*g*u⁻¹)*(u^n)⁻¹ := by group
  have h2 : u^2*x*(u^2)⁻¹ = (y*x)⁻¹ := by
    rw [conj x 1,hx,pow_one,← hy]; group
  have h3 : u^3*x*(u^3)⁻¹ = x⁻¹*comm x y := by
    rw [conj x 2,hx]
    have h : u^2*y*(u^2)⁻¹ = y*x*y⁻¹ := by
      rw [conj y 1,hy,pow_one,show u*(y*x)*u⁻¹=(u*y*u⁻¹)*(u*x*u⁻¹) by group,hy,hx]
    rw [show u^2*y⁻¹*(u^2)⁻¹=(u^2*y*(u^2)⁻¹)⁻¹ by group,h]
    unfold comm
    group
  have h4 : u^4*x*(u^4)⁻¹ = y*comm x y := by
    have hc : u*comm x y*u⁻¹ = comm x y := by
      rw [show u*comm x y*u⁻¹=comm (u*x*u⁻¹) (u*y*u⁻¹) by unfold comm; group,hx,hy]
      unfold comm
      group
    rw [show u^4*x*(u^4)⁻¹=u*(u^3*x*(u^3)⁻¹)*u⁻¹ by group,h3,
      show u*(x⁻¹*comm x y)*u⁻¹=(u*x*u⁻¹)⁻¹*(u*comm x y*u⁻¹) by group,hx,hc,inv_inv]
  have h8 : u^8*x*(u^8)⁻¹ = (comm x y)⁻¹*(y*x)⁻¹*comm x y := by
    rw [show u^8*x*(u^8)⁻¹=u^6*(u^2*x*(u^2)⁻¹)*(u^6)⁻¹ by group,h2,hu,inv_inv]
  change (x*u^3)^2=1 ∧ (x*u^3*u)^3=1
  constructor
  · rw [show (x*u^3)^2=x*(u^3*x*(u^3)⁻¹)*u^6 by rw [pow_two]; group,h3,hu]
    group
  · rw [show (x*u^3*u)^3=x*(u^4*x*(u^4)⁻¹)*(u^8*x*(u^8)⁻¹)*(u^6)^2 by rw [pow_succ, pow_two]; group,h4,h8,hu]
    rw [pow_two]
    unfold comm
    group
end Nielsen

#print axioms BurnsideResidual.conversion
#print axioms Nielsen.identities
