-- burnside-5/Burnside5/Core/OuterShear.lean
import Burnside5.Core.Single

namespace Burnside5

/-! A shear of an infinite marked pair cannot be induced by
conjugation anywhere inside an exponent-five group. -/
namespace Burnside.ShearRestriction
open Subgroup
variable {G : Type} [Group G] {a b : G}

theorem finite_of_inner (h : Five G) (s : G) (ha : cj a s = a*b) (hb : cj b s = b) :
    Finite (closure ({a,b} : Set G)) := by
  have E : cj s a = s*b⁻¹ := by
    have e : b = a⁻¹ * cj a s := by rw [ha]; group
    rw [e,cj,cj]
    group
  have e : Commute s b := by
    change s * b = b * s
    calc
      _ = s * cj b s := congrArg (s * ·) hb.symm
      _ = _ := by unfold cj; group
  have fin := Fibonacci.finite_pair h (x := s) (y := a)
    (by rw [E]; exact (Commute.refl s).mul_right e.inv_right)
  let L := closure ({s,a} : Set G)
  have hs : s ∈ L := subset_closure (by simp)
  have hA : a ∈ L := subset_closure (by simp)
  have hB : b ∈ L := by
    rw [show b = a⁻¹ * cj a s by rw [ha]; group]
    exact L.mul_mem (L.inv_mem hA) (L.mul_mem (L.mul_mem (L.inv_mem hs) hA) hs)
  have le : closure ({a,b} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hA,hB⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

theorem fixed_pair (h : Five G) (inf : ¬Finite (closure ({a,b} : Set G)))
    (f : G →* G) (ha : f a = a*b) (hb : f b = b) :
    ¬Finite (closure ({b,cj b a⁻¹} : Set G)) ∧
    ∀ t ∈ closure ({b,cj b a⁻¹} : Set G), f t = t := by
  constructor
  · intro fin
    have e := (Single.adjacent h b a⁻¹).mp fin
    have le : closure ({a,b} : Set G) ≤ closure ({b,a⁻¹} : Set G) := by
      apply (closure_le _).mpr
      apply Set.pair_subset_iff.mpr
      refine ⟨?_,subset_closure (by simp)⟩
      exact inv_mem_iff.mp (subset_closure (by simp))
    exact inf (Finite.of_injective _ (Subgroup.inclusion_injective le))
  · intro t ht
    induction ht using Subgroup.closure_induction with
    | mem u hu =>
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact hb
      · rw [Set.mem_singleton_iff.mp hu]
        simp only [cj,map_mul,map_inv,ha,hb]
        group
    | one => exact map_one f
    | mul u v _ _ hu hv => rw [map_mul,hu,hv]
    | inv u _ hu => rw [map_inv,hu]

end Burnside.ShearRestriction

end Burnside5
