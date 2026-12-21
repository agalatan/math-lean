-- codex-2f29
import Factors

namespace Burnside5.Burnside.Last.Wheel
open Subgroup Free
variable {G : Type} [Group G]

theorem commutes (h : Five G) (a b : G) :
    Commute b (step b a) ↔ Commute b a := by
  constructor
  · intro hyp
    let t := a * b⁻¹
    have e : target b t = step b a := by unfold t step target; rw [sq]; group
    have w : bracket b (target b t) = 1 := by
      rw [bracket, e, hyp.eq]
      group
    have f := three_conjugates b t (h _) (h _) (h _)
    simp only [w,ad,mul_one,mul_inv_cancel] at f
    have eq := inv_mul_eq_one.mp f
    have co : Commute b (t^3) := by
      change b * t^3 = t^3 * b
      unfold target at eq
      symm
      convert congrArg (fun z => t*z*t) eq using 1 <;> simp only [pow_succ,pow_zero,one_mul] <;> group
    have m := co.pow_right 2
    rw [← pow_mul, show 3*2 = 5+1 by decide, pow_succ, h, one_mul] at m
    simpa only [t,inv_mul_cancel_right] using m.mul_right (Commute.refl b)
  · intro hyp
    have sub : b⁻¹ * a * b = a := by rw [mul_assoc, ← hyp.eq,inv_mul_cancel_left]
    rwa [step, sub, mul_inv_cancel_right]

theorem commute_of_mutual (h : Five G) (a b : G) (m : Commute (cj b a) (cj a b)) : Commute b a := by
  apply (commutes h a b).mp
  change b * step b a = step b a * b
  unfold step
  unfold cj at m
  convert congrArg (fun z => a*z*a⁻¹) m.eq using 1 <;> group

theorem iterates (h : Five G) (a b : G) (n : ℕ) :
    Commute b (orbit b a n) ↔ Commute b a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,commutes h,ih]

/-- A single commutator in the core decides generation. -/
theorem core_iff : cm y (step y x) ∈ D.normalCore ↔ x ∈ D := by
  constructor
  · intro h
    let π := QuotientGroup.mk' D.normalCore
    have eq : π (cm y (step y x)) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    simp only [cm,cj,map_inv,map_mul] at eq
    have e : cm (π y) (step (π y) (π x)) = 1 := by rw [← step_map]; exact eq
    have hp := Residual.five_of_surjective five π (QuotientGroup.mk'_surjective _)
    have c := (commutes hp (π x) (π y)).mp (Residual.cm_eq_one_iff.mp e).symm
    have same : π (step y x) = π x := by
      rw [step_map, step, mul_assoc (π y)⁻¹, ← c.eq,inv_mul_cancel_left,mul_inv_cancel_right]
    have sub : (step y x)⁻¹ * x ∈ D.normalCore := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π _ = _
      rw [map_mul,map_inv,same,inv_mul_cancel]
    have mem : step y x ∈ D := subset_closure (by simp)
    simpa only [mul_inv_cancel_left] using D.mul_mem mem (D.normalCore_le sub)
  · intro mem
    have hb : y ∈ D := subset_closure (by simp)
    have sub : closure ({x,y} : Set B) ≤ D := by
      apply (closure_le _).mpr
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
      exact ⟨mem,hb⟩
    rw [generated] at sub
    rw [top_unique sub]
    simp

#print axioms commutes
#print axioms commute_of_mutual
#print axioms core_iff
end Burnside5.Burnside.Last.Wheel
