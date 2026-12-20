-- Burnside-Nielsen/Angle.lean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.Hom.Basic

namespace BurnsideNielsen
variable {R : Type*} [Ring R] [StarRing R]

def delta (t : R) : R := 2 - t - star t

def orbitSum (x z : R) : R :=
  delta z + delta (x*z) + delta (x^2*z) + delta (x^3*z) + delta (x^4*z)

omit [StarRing R] in
def cyclic (x : R) : R := 1 + x + x^2 + x^3 + x^4

omit [StarRing R] in
lemma cyclic_sq (x : R) (hx : x^5 = 1) : cyclic x * cyclic x = (5:R)*cyclic x := by
  have k : cyclic x * x = cyclic x := by
    unfold cyclic
    rw [add_mul,add_mul,add_mul,add_mul,← pow_succ,← pow_succ,← pow_succ,hx]
    noncomm_ring
  have g : ∀ i : ℕ, cyclic x * x^i = cyclic x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih,k]
  calc
    _ = cyclic x * (1+x+x^2+x^3+x^4) := rfl
    _ = _ := by
      rw [mul_add,mul_add,mul_add,mul_add,mul_one,k,g,g,g]
      noncomm_ring

lemma orbit (x z : R) : orbitSum x z = 10 - cyclic x*z - star (cyclic x*z) := by
  unfold orbitSum delta cyclic
  simp only [star_mul,star_add,star_one]
  rw [show (10:R)=2+2+2+2+2 by norm_num]
  noncomm_ring

lemma angle (x z : R) (hx : x^5 = 1)
    (hs : star (cyclic x) = cyclic x) :
    let q := cyclic x
    star (q*(z-1))*(q*(z-1)) =
      5 • (orbitSum x z - (5-q) - (5-star z*q*z)) := by
  dsimp only
  rw [star_mul, star_sub, star_one, hs, mul_assoc, ← mul_assoc (cyclic x),
      cyclic_sq x hx, orbit, star_mul, hs]
  rw [show (10:R)=5+5 by norm_num]
  noncomm_ring

theorem averaged_angle (x z : R) (hx : x^5 = 1)
    (hs : star (cyclic x) = cyclic x) (A : R →+ R)
    (h1 : A (orbitSum x z) = 5 • A (delta x))
    (h2 : A (5-cyclic x) = A (delta x) + A (delta (x^2)))
    (h3 : A (5-star z*cyclic x*z) = A (5-cyclic x)) :
    A (star (cyclic x*(z-1))*(cyclic x*(z-1))) =
      5 • (3 • A (delta x) - 2 • A (delta (x^2))) := by
  have g := angle x z hx hs
  dsimp only at g
  rw [g, map_nsmul,map_sub,map_sub,h1,h3,h2]
  noncomm_ring

lemma cyclic_star (x : R) (hx : x^5 = 1) (hu : star x = x^4) :
    star (cyclic x) = cyclic x := by
  have inv1 : star x * x = 1 := by rw [hu, ← pow_succ, hx]
  have z : star x * star x = x^3 := by
    calc
      _ = star x * x^4 := by rw [hu]
      _ = _ := by rw [show (4:ℕ) = 1+3 from rfl, pow_add, pow_one, ← mul_assoc, inv1, one_mul]
  have z' : star x * x^3 = x^2 := by
    rw [show (3:ℕ) = 1+2 from rfl, pow_add, pow_one, ← mul_assoc, inv1, one_mul]
  have z'' : star x * x^2 = x := by rw [pow_two, ← mul_assoc, inv1, one_mul]
  have a2 : star (x^2) = x^3 := by rw [pow_two, star_mul, z]
  have a3 : star (x^3) = x^2 := by rw [show x^3=x^2*x by rw [←pow_succ],star_mul,a2,z']
  have a4 : star (x^4) = x := by rw [show x^4=x^3*x by rw [←pow_succ],star_mul,a3,z'']
  unfold cyclic
  simp only [star_add, star_one, a4,a3,a2,hu]
  noncomm_ring

lemma paired (x : R) (hx : x^5 = 1) (hu : star x = x^4) :
    (5:R)-cyclic x = delta x + delta (x^2) := by
  have inv1 : star x * x = 1 := by rw [hu, ← pow_succ, hx]
  have z : star (x^2) = x^3 := by
    rw [pow_two,star_mul,show star x * star x = star x * x^4 by rw [hu]]
    rw [show (4:ℕ) = 1+3 from rfl, pow_add, pow_one, ← mul_assoc, inv1, one_mul]
  unfold delta cyclic
  rw [z, hu,show (5:R) = 2+2+1 by norm_num]
  noncomm_ring

theorem averaged_nielsen (x z : R) (hx : x^5 = 1) (hu : star x = x^4)
    (A : R →+ R)
    (hs : ∀ i : ℕ, A (delta (x^i*z)) = A (delta x))
    (hr : A (star z*cyclic x*z) = A (cyclic x)) :
    A (star (cyclic x*(z-1))*(cyclic x*(z-1))) =
      5 • (3 • A (delta x) - 2 • A (delta (x^2))) := by
  refine averaged_angle x z hx (cyclic_star x hx hu) A ?_ ?_ ?_
  · have h0 := hs 0
    have h1 := hs 1
    rw [pow_zero,one_mul] at h0
    rw [pow_one] at h1
    unfold orbitSum
    simp only [map_add,hs,h0,h1]
    abel
  · rw [paired x hx hu,map_add]
  · rw [map_sub,map_sub,hr]
end BurnsideNielsen
#print axioms BurnsideNielsen.averaged_nielsen
