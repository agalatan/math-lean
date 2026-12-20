-- codex-2f29. A five-term sum whose cube tests finiteness.
import Applications
import UniversalScalar

namespace Burnside5.Burnside.Cube
open Free Grade OneUnit
open CubeBase (A f)
open scoped UniversalTrace
open UniversalTrace (Small triple)
noncomputable section

def D (a t : B) : A := norm a * f t

private def atPoint (g : B) : A →+ ZMod 5 where
  toFun x := x.coeff g
  map_zero' := by rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  map_add' x y := by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem piece (a t : B) (inf : ¬Small a t) (i j k : ℕ)
    (hi : i < 5) (hj : j < 5) (hk : k < 5) :
    atPoint (t^3) (f (a^i*t)*f (a^j*t)*f (a^k*t)) =
      if i=0 ∧ j=0 ∧ k=0 then 1 else 0 := by
  classical
  have eq : a^i*t*(a^j*t)*(a^k*t) = t^3 ↔ i=0 ∧ j=0 ∧ k=0 := by
    constructor
    · intro h
      have m : a^i*t*a^j*t*a^k*t^3 = 1 := by
        calc
          _ = a^i*t*(a^j*t)*(a^k*t)*t^2 := by group
          _ = 1 := by rw [h,← pow_add,five]
      obtain ⟨p,q,r⟩ := triple inf i j k m
      omega
    · rintro ⟨rfl,rfl,rfl⟩
      simp [pow_succ]
  rw [← map_mul,← map_mul]
  change (f _).coeff _ = _
  rw [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  simp only [eq]

theorem infinite_value (a t : B) (inf : ¬Small a t) :
    (D a t ^ 3).coeff (t^3) = 1 := by
  have form : D a t = ∑ i ∈ Finset.range 5, f (a^i*t) := by
    simp only [D,norm,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_mul,
      map_pow,pow_zero,pow_one,one_mul,add_mul]
  change atPoint (t^3) (D a t ^ 3) = 1
  rw [pow_succ (D a t) 2,sq (D a t),form,Finset.sum_mul,Finset.sum_mul,map_sum]
  calc
    _ = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
          (if i=0 ∧ j=0 ∧ k=0 then 1 else 0 : ZMod 5) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      nth_rw 2 [Finset.mul_sum]
      rw [Finset.sum_mul,map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum,map_sum]
      exact Finset.sum_congr rfl (fun k hk =>
        piece a t inf i j k (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
          (Finset.mem_range.mp hk))
    _ = _ := by decide

private theorem sum_five (v : A) : v+v+v+v+v = 0 := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]
  exact (by decide : ∀ a : ZMod 5, a+a+a+a+a = 0) _

theorem cube_of_central (a t : B) (h1 : Commute (cm a t) a) (h2 : Commute (cm a t) t) :
    D a t ^ 3 = 0 := by
  let c := f (cm a t)⁻¹
  let N := norm a
  have ha : Commute c (f a) := h1.inv_left.map f
  have ht : Commute c (f t) := h2.inv_left.map f
  have move : f t * f a = c * f a * f t := by
    rw [ha.eq,mul_assoc,ht.eq,← mul_assoc]
    unfold c
    rw [← map_mul,← map_mul,← map_mul]
    congr 1
    unfold cm cj
    group
  have l : f a * N = N := by
    have e : f a * N = N + (f a^5-1) := by unfold N norm; noncomm_ring
    rw [e,← map_pow,five,map_one,sub_self,add_zero]
  have r : N * f a = N := by
    have e : N*f a = f a*N := by unfold N norm; noncomm_ring
    rw [e,l]
  have hn : Commute c N := ((((Commute.one_right c).add_right ha).add_right
    (ha.pow_right 2)).add_right (ha.pow_right 3)).add_right (ha.pow_right 4)
  have stab : N*f t*N*c = N*f t*N := by
    calc
      _ = N*f a*c*f t*N := by rw [r,mul_assoc (N*f t),← hn.eq,← mul_assoc,
        mul_assoc N (f t),← ht.eq,← mul_assoc,hn.eq]
      _ = N*f t*N := by rw [mul_assoc N (f a),← ha.eq, mul_assoc N,← move,
        ← mul_assoc,mul_assoc _ (f a),l]
  have fix : D a t ^ 2 * f a = D a t ^ 2 := by
    change (N*f t)^2 * f a = (N*f t)^2
    rw [sq,← mul_assoc,mul_assoc,move,← mul_assoc,← mul_assoc,stab,mul_assoc _ N,r]
  have powfix (i : ℕ) : D a t ^ 2 * f a ^ i = D a t ^ 2 := by
    induction i with
    | zero => rw [pow_zero,mul_one]
    | succ i ih => rw [pow_succ (f a),← mul_assoc,ih,fix]
  have ann : D a t^2 * N = 0 := by
    unfold N norm
    rw [mul_add,mul_add,mul_add,mul_add,mul_one,fix,powfix,powfix,powfix,sum_five]
  rw [pow_succ]
  change D a t ^ 2 * (N * f t) = 0
  rw [← mul_assoc,ann,zero_mul]

def value : ZMod 5 := (D U T ^ 3).coeff (T^3)

theorem value_infinite (hi : ¬Finite B) : value = 1 :=
  infinite_value U T (fun h => hi (finite_of_adjacent h))

theorem zero_suffices (h : value = 0) : Finite B := by
  by_contra hi
  exact (by decide : (1:ZMod 5) ≠ 0) ((value_infinite hi).symm.trans h)

theorem cube_suffices (h : D U T ^ 3 = 0) : Finite B := by
  apply zero_suffices
  rw [value,h,MonoidAlgebra.coeff_zero,Finsupp.zero_apply]

theorem finite_cube (step : PC.Step) (h : Finite B) : D U T ^ 3 = 0 :=
  cube_of_central U T (@pc step h).1 (@pc step h).2

theorem finite_value (step : PC.Step) (h : Finite B) : value = 0 := by
  rw [value,finite_cube step h,MonoidAlgebra.coeff_zero,Finsupp.zero_apply]

theorem ordinary_cube : Finite B ↔ D U T ^ 3 = 0 :=
  ⟨finite_cube PC.step,cube_suffices⟩

theorem ordinary_value : Finite B ↔ value = 0 :=
  ⟨finite_value PC.step,zero_suffices⟩

theorem ordinary_one : ¬Finite B ↔ value = 1 :=
  ⟨value_infinite,fun h hf => (by decide : (0:ZMod 5) ≠ 1)
    ((finite_value PC.step hf).symm.trans h)⟩

#print axioms infinite_value
#print axioms cube_of_central
#print axioms value_infinite
#print axioms zero_suffices
#print axioms cube_suffices
#print axioms finite_cube
#print axioms finite_value
#print axioms ordinary_cube
#print axioms ordinary_value
#print axioms ordinary_one
end
end Burnside5.Burnside.Cube
