-- codex-2f29. One prescribed coefficient detects the two-generator obstruction.
import GradeTable
import Extract
namespace Burnside5.Burnside.OneUnit
open Free CubeBase TwoUnits Subgroup
noncomputable section

def norm (t : B) : A := 1 + f t + f t ^ 2 + f t ^ 3 + f t ^ 4
def bump (u t : B) := (f t - 1) * f u * norm t
def W (u t : B) := (1 + bump u t) * f u
def point (u t : B) := t*u*t⁻¹*u^3

variable {G : Type} [Group G] (φ : B →* G) (u t : B)
    (comm : Commute (φ u) (φ t))
    (sep : ∀ i j k l : ℕ, φ u ^ i * φ t ^ j = φ u ^ k * φ t ^ l →
      i % 5 = k % 5 ∧ j % 5 = l % 5)
include comm sep

open scoped Classical in
private theorem sliceB (v : B) (hv : φ v = φ u) :
    (bump u t).coeff v =
      (if t*u*t⁻¹ = v then 1 else 0) - (if u = v then 1 else 0) := by
  have ct : φ (t*u*t⁻¹) = φ u := by
    rw [map_mul,map_mul,map_inv,comm.symm.eq,mul_inv_cancel_right]
  have line (a : B) (ha : φ a = φ u) :
      (f a * norm t).coeff v = if a = v then 1 else 0 := by
    have ne (i : ℕ) (n : i % 5 ≠ 0) : a*t^i ≠ v := by
      intro e
      have l : φ u ^ 1 * φ t ^ i = φ u ^ 1 * φ t ^ 0 := by
        rw [pow_one,pow_zero,mul_one,← ha,← map_pow,← map_mul,e,hv,ha]
      exact n (sep _ _ _ _ l).2
    have n1 : a*t ≠ v := by simpa only [pow_one] using ne 1 (by decide)
    simp only [norm,mul_add,mul_one,← map_pow,← map_mul]
    simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,f,MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single,Finsupp.single_apply,n1,ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ite_false,add_zero]
  have stable : f t * norm t = norm t := by
    have e : f t ^ 5 = 1 := by rw [← map_pow,five,map_one]
    have s : f t * norm t = norm t + (f t^5-1) := by unfold norm; noncomm_ring
    rw [s,e,sub_self,add_zero]
  have ht : f t⁻¹ * norm t = norm t := by
    calc
      _ = f t⁻¹ * (f t * norm t) := by rw [stable]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have form : bump u t = f (t*u*t⁻¹) * norm t - f u * norm t := by
    rw [bump,map_mul,map_mul,mul_assoc _ (f t⁻¹),ht,sub_mul,one_mul,sub_mul]
  rw [form,MonoidAlgebra.coeff_sub,Finsupp.sub_apply,line _ ct,line _ rfl]

private theorem term
    (nc : ¬ Commute u (t*u*t⁻¹)) (i j k : ℕ) (e : u^3 = u^i * u^j)
    (gen : (u^i)^k = u) :
    (f u ^ i * bump u t * f u ^ j).coeff ((t*u*t⁻¹) * u^3) = 0 := by
  classical
  let w := (u^i)⁻¹ * (t*u*t⁻¹) * u^i
  have l : (u^i)⁻¹ * ((t*u*t⁻¹) * u^3 * (u^j)⁻¹) = w := by unfold w; rw [e];group
  have ew : φ w = φ u := by
    have h : φ (t*u*t⁻¹) = φ u := by
      rw [map_mul,map_mul,map_inv,comm.symm.eq,mul_inv_cancel_right]
    unfold w
    rw [map_mul,map_mul,map_inv,h,map_pow]
    group
  have z : (t*u*t⁻¹) ≠ w := by
    intro m
    have a : Commute (u^i) (t*u*t⁻¹) := by
      change u^i * (t*u*t⁻¹) = (t*u*t⁻¹) * u^i
      calc
        _ = u^i * w := by rw [← m]
        _ = _ := by unfold w;group
    exact nc (by simpa only [gen] using a.pow_left k)
  have v : u ≠ w := by
    intro m
    have q : u = (t*u*t⁻¹) := by
      calc
        _ = u^i * u * (u^i)⁻¹ := by group
        _ = u^i * w * (u^i)⁻¹ := by rw [← m]
        _ = _ := by unfold w; group
    exact nc (q ▸ Commute.refl u)
  rw [← map_pow,← map_pow]
  simp only [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply,mul_one,one_mul,l]
  rw [sliceB φ u t comm sep w ew]
  simp [z,v]

theorem coefficient (nc : ¬ Commute u (t*u*t⁻¹)) :
    (L (f u) (bump u t)).coeff ((t*u*t⁻¹) * u^3) = 1 := by
  classical
  have w : u ≠ (t*u*t⁻¹) := by intro e; exact nc (e ▸ Commute.refl u)
  have f1 : (bump u t * f u^3).coeff ((t*u*t⁻¹)*u^3) = 1 := by
    rw [← map_pow]
    simp only [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,
      mul_one,mul_inv_cancel_right]
    rw [sliceB φ u t comm sep _ (by rw [map_mul,map_mul,map_inv,comm.symm.eq,mul_inv_cancel_right])]
    simp [w]
  have f2 := term φ u t comm sep nc 1 2 1 (by rw [← pow_add]) (by rw [pow_one,pow_one])
  have f3 := term φ u t comm sep nc 2 1 3 (by rw [← pow_add])
    (by rw [← pow_mul,show (2:ℕ)*3 = 5+1 by decide,pow_add,five,one_mul,pow_one])
  have f4 := term φ u t comm sep nc 4 4 4
    (by rw [← pow_add,show (4:ℕ)+4 = 5+3 by decide,pow_add,five,one_mul])
    (by rw [← pow_mul,show (4:ℕ)*4 = 5*3+1 by decide,pow_add,pow_mul,five,one_pow,one_mul,pow_one])
  have f5 := term φ u t comm sep nc 3 0 2 (by rw [← pow_add])
    (by rw [← pow_mul,show (3:ℕ)*2 = 5+1 by decide,pow_add,five,one_mul,pow_one])
  simp only [pow_one,pow_zero,mul_one] at f2 f3 f5
  simp only [L,MonoidAlgebra.coeff_add,Finsupp.add_apply,f1,f2,f3,f4,f5,add_zero]

theorem commute_of_zero
    (zero : (L (f u) (bump u t)).coeff (point u t) = 0) : Commute u (t*u*t⁻¹) := by
  by_contra nc
  exact (by decide : (1:ZMod 5) ≠ 0) ((coefficient φ u t comm sep nc).symm.trans zero)

theorem commute_of_linear
    (h : L (f u) (bump u t) = 0) : Commute u (t*u*t⁻¹) := by
  apply commute_of_zero φ u t comm sep
  rw [h,MonoidAlgebra.coeff_zero,Finsupp.zero_apply]

omit comm sep in
theorem finite_pair_of_comm (e : Commute u (t*u*t⁻¹)) :
    Finite (closure ({u,t} : Set B)) := by
  apply Fibonacci.finite_pair five
  have q := congrArg (fun w => t⁻¹*w*t) e.eq
  change u * (t⁻¹*u*t) = t⁻¹*u*t*u
  convert q.symm using 1 <;> group

theorem finite_of_power (p : W u t ^ 5 = 1) : Finite (closure ({u,t} : Set B)) :=
  finite_pair_of_comm u t (commute_of_linear φ u t comm sep
    (extract φ u t comm (fun i j k l h => (sep i j k l h).1) p))

omit comm sep in
theorem finite_of_adjacent (e : Finite (closure ({Grade.U,Grade.T} : Set B))) :
    Finite B := by
  have fin := (Engel.iterate five x y 2).mp ((Single.adjacent five Grade.U y).mp e)
  rw [generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup B).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

omit comm sep in
theorem power_suffices (p : W Grade.U Grade.T ^ 5 = 1) : Finite B :=
  finite_of_adjacent (finite_of_power Grade.phi Grade.U Grade.T Grade.commute Grade.split p)

omit comm sep in
theorem infinite_coefficient (h : ¬Finite B) :
    (L (f Grade.U) (bump Grade.U Grade.T)).coeff (point Grade.U Grade.T) = 1 :=
  coefficient Grade.phi Grade.U Grade.T Grade.commute Grade.split
    (fun c => h (finite_of_adjacent (finite_pair_of_comm _ _ c)))

#print axioms coefficient
#print axioms commute_of_zero
#print axioms commute_of_linear
#print axioms finite_pair_of_comm
#print axioms finite_of_power
#print axioms finite_of_adjacent
#print axioms power_suffices
#print axioms infinite_coefficient
end
end Burnside5.Burnside.OneUnit
