-- codex-2f29
import Audit7.Bridge

/-! Lift the four table calculations to arbitrary finite images. -/
namespace Wheel125.Table
open BurnsideFrontier Wheel125.Polygon Wheel125.Ordinary Wheel125.One
open Burnside5.Burnside Subgroup

variable {G : Type} [Group G]

theorem killsMarker (checked : Check) (step : PC.Step) [Finite G] (π : B →* G)
    (h : IsExponentFive G) : π t = 1 := by
  obtain ⟨_,_,e,c⟩ := laws checked step π h
  have r := (laws checked step (π.comp rho) h).2.2.2
  have k : π (One.comm f g) = π (rho (One.w a f g)) := by
    simpa only [MonoidHom.comp_apply,One.comm,map_mul,map_inv,actual.rf,actual.rg] using r
  have p : π (pos rho a f g) = 1 := by
    simp only [pos,One.mid,map_mul,map_inv,map_pow,← c,← k,mul_inv_cancel,one_pow,one_mul]
  have n : π (neg rho a b f g) = 1 := by
    have q := eq_inv_of_mul_eq_one_right e
    simp only [neg,One.mid,map_mul,map_inv,map_pow,q,inv_inv]
    rw [← pow_two,← pow_mul,← pow_succ]
    exact h _
  rw [t,test,map_mul,p,n,one_mul]

def ResidualWord (u : B) : Prop :=
  ∀ (T : Type) [Group T] [Finite T] (_ : IsExponentFive T) (π : B →* T), π u = 1

theorem residual (checked : Check) (step : PC.Step) :
    ResidualWord U ∧ ResidualWord other ∧ ResidualWord t := by
  exact ⟨fun _ _ _ h π => (laws checked step π h).1,
    fun _ _ _ h π => (laws checked step π h).2.1,fun _ _ _ h π => killsMarker checked step π h⟩

theorem ResidualWord.mem_finite_index {u : B} (q : ResidualWord u) (K : Subgroup B)
    [K.FiniteIndex] : u ∈ K := by
  let L := K.normalCore
  let π := QuotientGroup.mk' L
  have : Finite (B ⧸ L) := finiteIndex_iff_finite_quotient.mp (finiteIndex_normalCore K)
  have five : IsExponentFive (B ⧸ L) := by
    intro z
    obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective L z
    rw [← map_pow,burnside25_exponent_five,map_one]
  exact K.normalCore_le ((QuotientGroup.eq_one_iff (N := L) u).mp (q _ five π))

theorem ResidualWord.infinite {u : B} (q : ResidualWord u) (p : u ≠ 1) :
    Burnside25Infinite := by
  rw [burnside25Infinite_iff_not_finite]
  intro fin
  exact p (q B burnside25_exponent_five (MonoidHom.id B))

theorem large (checked : Check) (step : PC.Step)
    (K : Subgroup B) (e : t ∈ K ↔ H ≤ normalizer K) (n : ¬ H ≤ normalizer K) :
    Infinite (B ⧸ K) ∧ Burnside25Infinite := by
  have q := (residual checked step).2.2
  have p := mt e.mp n
  constructor
  · rw [← not_finite_iff_infinite,← finiteIndex_iff_finite_quotient]
    intro h
    exact p (q.mem_finite_index K)
  · exact q.infinite fun r => p (r.symm ▸ K.one_mem)

#print axioms residual
#print axioms large
end Wheel125.Table
