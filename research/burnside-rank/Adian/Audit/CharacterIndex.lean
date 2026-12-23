import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A character criterion for inclusion in all finite-index overgroups. -/

namespace Sweep
open Subgroup

/-- If every mod-five character of T killing A is trivial, then every finite-index
subgroup containing A contains T. The ambient group need not be finitely generated. -/
theorem le_finiteIndex_of_characters {G : Type*} [Group G] (five : ∀ g : G, g ^ 5 = 1)
    {A T : Subgroup G} (hAT : A ≤ T)
    (chars : ∀ χ : T →* Multiplicative (ZMod 5),
      (∀ a : A, χ (Subgroup.inclusion hAT a) = 1) → χ = 1)
    (M : Subgroup G) [M.FiniteIndex] (hAM : A ≤ M) : T ≤ M := by
  let K := M.comap T.subtype
  let q := QuotientGroup.mk' K.normalCore
  have hp : IsPGroup 5 (T ⧸ K.normalCore) := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective K.normalCore x
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow, show t ^ 5 = 1 from Subtype.ext (five t.val), map_one]
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Group.IsNilpotent (T ⧸ K.normalCore) := hp.isNilpotent
  obtain htop | ⟨U, hU, hKU⟩ := eq_top_or_exists_le_coatom (K.map q)
  · have e := congrArg (Subgroup.comap q) htop
    rw [Subgroup.comap_map_eq, Subgroup.comap_top,
      show q.ker = K.normalCore from QuotientGroup.ker_mk' _,
      sup_eq_left.mpr K.normalCore_le] at e
    intro g hg
    change (⟨g, hg⟩ : T) ∈ K
    rw [e]
    exact mem_top _
  have : U.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom U hU
  have hc : Nat.card ((T ⧸ K.normalCore) ⧸ U) = 5 :=
    U.index_eq_card.symm.trans (hp.isCoatom_iff_index_eq_prime.mp hU)
  let e : ((T ⧸ K.normalCore) ⧸ U) ≃* Multiplicative (ZMod 5) :=
    mulEquivOfPrimeCardEq hc (Nat.card_zmod 5)
  let χ := e.toMonoidHom.comp ((QuotientGroup.mk' U).comp q)
  have he (t : T) : χ t = 1 ↔ q t ∈ U :=
    e.map_eq_one_iff.trans (QuotientGroup.eq_one_iff _)
  have hχ : χ = 1 := chars χ fun a ↦
    (he _).mpr (hKU (mem_map_of_mem q (show Subgroup.inclusion hAT a ∈ K from hAM a.property)))
  exfalso
  apply hU.1
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective K.normalCore x
  exact (he t).mp (by rw [hχ]; rfl)

#print axioms le_finiteIndex_of_characters
end Sweep
