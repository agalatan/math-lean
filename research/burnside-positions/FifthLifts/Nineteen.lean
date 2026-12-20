-- codex-2f29. The fifth-power defect vanishes after one further fifth power in class ≤ 19.
import Collect
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Fifth.Small
open Subgroup Burnside5.Burnside
variable {E : Type*} [Group E]

theorem defect_mem (h : ∀ a z : E, Commute (a^5) z) (x y : E) :
    (x*y)^5 * (x^5*y^5)⁻¹ ∈ L E 4 := by
  let f := QuotientGroup.mk' (L E 4)
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  have ker : f.ker = L E 4 := QuotientGroup.ker_mk' _
  have cl : L (E ⧸ L E 4) 4 = ⊥ := by
    have r := Subgroup.map_lowerCentralSeries (⊤ : Subgroup E) f 4
    rw [Subgroup.map_top, MonoidHom.range_eq_top_of_surjective f sur] at r
    exact r.symm.trans ((Subgroup.map_eq_bot_iff _).mpr ker.ge)
  have hc : ∀ a z : E ⧸ L E 4, Commute (a^5) z := by
    intro a z
    obtain ⟨a,rfl⟩ := sur a
    obtain ⟨z,rfl⟩ := sur z
    rw [← map_pow]
    exact (h a z).map f
  rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_pow,map_mul,map_pow,map_pow]
  exact mul_inv_eq_one.mpr (classFour hc cl _ _)

theorem gammaFour_class (cl : L E 19 = ⊥) : L (L E 3) 4 = ⊥ := by
  apply (map_eq_bot_iff_of_injective _ (subtype_injective (L E 3))).mp
  rw [top_subtype_lowerCentralSeries]
  have b : ∀ n : ℕ, (L E 3).lowerCentralSeries n ≤ L E (3+n*4) := by
    intro n
    induction n with
    | zero => rw [lowerCentralSeries_zero]
    | succ n ih =>
      rw [lowerCentralSeries_succ, Nat.succ_mul, ← Nat.add_assoc]
      exact (commutator_mono ih le_rfl).trans (Depth.lower_comm E (3+n*4) 3)
  exact le_bot_iff.mp ((b 4).trans cl.le)

theorem mul_gammaFour (h : ∀ a z : E, Commute (a^5) z) (cl : L E 19 = ⊥)
    {x y : E} (hx : x ∈ L E 3) (hy : y ∈ L E 3) :
    (x*y)^5 = x^5*y^5 := by
  have hc : ∀ a z : L E 3, Commute (a^5) z := by
    intro a z
    apply Subtype.ext
    exact (h a z).eq
  exact congrArg Subtype.val (classFour hc (gammaFour_class cl) ⟨x,hx⟩ ⟨y,hy⟩)

theorem gammaFive_killed (h : ∀ a z : E, Commute (a^5) z) (cl : L E 19 = ⊥)
    {x : E} (hx : x ∈ L E 4) : x^5 = 1 := by
  let D : Subgroup E := {
    carrier := {u | u ∈ L E 3 ∧ u^5 = 1}
    one_mem' := ⟨one_mem _,one_pow _⟩
    mul_mem' := by
      intro a b ha hb
      exact ⟨mul_mem ha.1 hb.1, by rw [mul_gammaFour h cl ha.1 hb.1,ha.2,hb.2,one_mul]⟩
    inv_mem' := by
      intro a ha
      exact ⟨inv_mem ha.1, by rw [inv_pow,ha.2,inv_one]⟩
  }
  have le : L E 4 ≤ D := by
    change ⁅L E 3,(⊤ : Subgroup E)⁆ ≤ D
    apply commutator_le.mpr
    intro u hu v _
    have hv : v*u⁻¹*v⁻¹ ∈ L E 3 := Normal.conj_mem _ (inv_mem hu) _
    rw [commutatorElement_def,mul_assoc u v,mul_assoc u]
    refine ⟨mul_mem hu hv, ?_⟩
    rw [mul_gammaFour h cl hu hv,conj_pow,inv_pow,← (h u v).inv_left.eq]
    group
  exact (le hx).2

theorem classNineteen (h : ∀ a z : E, Commute (a^5) z) (cl : L E 19 = ⊥) (x y : E) :
    (x*y)^25 = x^25*y^25 := by
  have p := gammaFive_killed h cl (defect_mem h x y)
  rw [(h (x*y) _).mul_pow,inv_pow,(h x _).mul_pow,mul_inv_eq_one,
    ← pow_mul,← pow_mul,← pow_mul] at p
  exact p

#print axioms defect_mem
#print axioms gammaFour_class
#print axioms mul_gammaFour
#print axioms gammaFive_killed
#print axioms classNineteen
end Fifth.Small
