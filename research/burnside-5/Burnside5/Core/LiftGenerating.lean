-- Burnside5/Core/LiftGenerating.lean
import Burnside5.Core.Residual
import Burnside5.Core.Transitions
import Mathlib.GroupTheory.Nilpotent

namespace Burnside5

/-!
Lifting generating sets from the quotient by the centralizer of the finite
residual. All groups here have exponent dividing five. Only the finite
index of the residual is assumed, not that the group itself is finite.
-/
namespace Burnside.Residual
open Subgroup
open scoped commutatorElement

variable {B : Type*} [Group B]

/-- Every subgroup that maps onto the centralizer quotient contains the
    finite residual. The image of H ∩ K has finite index in the quotient,
    so K is contained in the product of H ∩ K and Z(K). Perfection removes
    the central factor. -/
theorem residual_le_of_centralizer_surjection [Group.FG B] [(K B).FiniteIndex]
    (five : Five B) (H : Subgroup B)
    (sur : H.map (QuotientGroup.mk' (C B)) = ⊤) : K B ≤ H := by
  let π := QuotientGroup.mk' (C B)
  let f := π.comp H.subtype
  have hf : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    rw [show f = π.comp H.subtype from rfl, MonoidHom.range_comp, range_subtype]
    exact sur
  have hi : ((K B).subgroupOf H).FiniteIndex := inferInstance
  have im : (((K B).subgroupOf H).map f).FiniteIndex :=
    FiniteIndex.map_of_surjective _ hf
  have split (t : B) (ht : t ∈ K B) : ∃ u ∈ H, u ∈ K B ∧ ∃ c ∈ C B, t = u * c := by
    have hu : π t ∈ ((K B).subgroupOf H).map f :=
      K_le (((K B).subgroupOf H).map f) (K_le_comap π ht)
    obtain ⟨u, uk, ue⟩ := Subgroup.mem_map.mp hu
    change π (u : B) = π t at ue
    refine ⟨u, u.property, uk, (u:B)⁻¹ * t, ?_, by group⟩
    exact QuotientGroup.eq.mp ue
  have perfectK : Group.IsPerfect (K B) := perfect five
  rw [← Subgroup.commutator_eq_self (H := K B)]
  apply Subgroup.commutator_le.mpr
  intro t ht w hw
  obtain ⟨u, hu, uk, c, hc, et⟩ := split t ht
  obtain ⟨v, hv, _, d, hd, ew⟩ := split w hw
  have cw : ⁅c,w⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp hc _ hw).symm
  have ud : ⁅u,d⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp hd _ uk)
  rw [et, commutatorElement_mul_left_eq_conj_mul, cw, mul_one, mul_inv_cancel, one_mul,
    ew, commutatorElement_mul_right_eq_mul_conj, ud, mul_one, mul_inv_cancel_right]
  exact Subgroup.commutator_le_self H (commutator_mem_commutator hu hv)

/-- A finite exponent-five group has no proper subgroup surjecting to its
    abelianization. Use a maximal subgroup and the finite p-group theorem. -/
theorem finite_frattini [Finite B] (five : Five B) {H : Subgroup B}
    (gen : H ⊔ _root_.commutator B = ⊤) : H = ⊤ := by
  have hp : IsPGroup 5 B := fun g => ⟨1,by simpa only [pow_one] using five g⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Group.IsNilpotent B := hp.isNilpotent
  obtain h | ⟨M, hm, le⟩ := eq_top_or_exists_le_coatom H
  · exact h
  have : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hm
  have : Fact (Nat.Prime M.index) := ⟨M.isCoatom_iff_index_prime.mp hm⟩
  have : IsCyclic (B ⧸ M) := isCyclic_of_prime_card (M.index_eq_card.symm)
  have hc : _root_.commutator B ≤ M :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp IsCyclic.isMulCommutative
  have ht := sup_le le hc
  rw [gen] at ht
  exact False.elim (hm.1 (top_unique ht))

/-- Generation can be tested in the centralizer quotient together with
    the abelianization. -/
theorem lift_generating_subgroup [Group.FG B] [(K B).FiniteIndex]
    (five : Five B) {H : Subgroup B}
    (sur : H.map (QuotientGroup.mk' (C B)) = ⊤)
    (ab : H ⊔ _root_.commutator B = ⊤) : H = ⊤ := by
  have hK := residual_le_of_centralizer_surjection five H sur
  let q := QuotientGroup.mk' (K B)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have g : H.map q ⊔ _root_.commutator (B ⧸ K B) = ⊤ := by
    have h := congrArg (Subgroup.map q) ab
    rw [Subgroup.map_sup, _root_.map_commutator_eq, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hq] at h
    exact h
  have e := finite_frattini (five_of_surjective five q hq) g
  have t := congrArg (Subgroup.comap q) e
  rw [Subgroup.comap_map_eq, Subgroup.comap_top, show q.ker = K B from QuotientGroup.ker_mk' _,
    sup_eq_left.mpr hK] at t
  exact t



section GeneratingPairs
variable [Group.FG B] [(K B).FiniteIndex] {x y u v : B}

/-- Pair form, with abelianization expressed as a join of subgroups. -/
theorem lift_generating_pair (five : Five B)
    (sur : closure ({QuotientGroup.mk' (C B) u, QuotientGroup.mk' (C B) v} :
      Set (B ⧸ C B)) = ⊤)
    (ab : closure ({u,v} : Set B) ⊔ _root_.commutator B = ⊤) :
    closure ({u,v} : Set B) = ⊤ := by
  apply lift_generating_subgroup five _ ab
  rwa [MonoidHom.map_closure, Set.image_pair]

/-- Any pair projecting to generators both modulo C and in the abelianization
    already generates the whole group. -/
theorem lift_generating_abelianization (five : Five B)
    (sur : closure ({QuotientGroup.mk' (C B) u, QuotientGroup.mk' (C B) v} :
      Set (B ⧸ C B)) = ⊤)
    (ab : closure ({Group.Abelianization.of u, Group.Abelianization.of v} :
      Set (Group.Abelianization B)) = ⊤) : closure ({u,v} : Set B) = ⊤ := by
  apply lift_generating_pair five sur
  have he : (closure ({u,v} : Set B)).map Group.Abelianization.of = ⊤ := by
    rwa [MonoidHom.map_closure, Set.image_pair]
  rw [← Group.Abelianization.ker_of, ← Subgroup.comap_map_eq, he, Subgroup.comap_top]

/-- In particular, one may replace a generating pair by any pair having
    the same abelianized entries and generating modulo C. -/
theorem lift_same_abelianization (five : Five B) (gen : closure ({x,y} : Set B) = ⊤)
    (sur : closure ({QuotientGroup.mk' (C B) u, QuotientGroup.mk' (C B) v} :
      Set (B ⧸ C B)) = ⊤)
    (hx : Group.Abelianization.of u = Group.Abelianization.of x)
    (hy : Group.Abelianization.of v = Group.Abelianization.of y) :
    closure ({u,v} : Set B) = ⊤ := by
  apply lift_generating_abelianization five sur
  rw [hx,hy]
  exact generated_of_surjective gen _ (Group.Abelianization.surjective_of B)

/-- Lifting the extra shear from the centralizer quotient. -/
theorem modified_generates_lift (five : Five B) (gen : closure ({x,y} : Set B) = ⊤)
    (hy : Commute (V (QuotientGroup.mk' (C B) x) (QuotientGroup.mk' (C B) y))
        (QuotientGroup.mk' (C B) y))
    (hc : Commute (V (QuotientGroup.mk' (C B) x) (QuotientGroup.mk' (C B) y))
       (Words.c (QuotientGroup.mk' (C B) x) (QuotientGroup.mk' (C B) y))) :
    closure ({x * V x y, y} : Set B) = ⊤ := by
  let π := QuotientGroup.mk' (C B)
  have gen' := generated_of_surjective gen π (QuotientGroup.mk'_surjective _)
  have shift : π (V x y) = V (π x) (π y) := by
    simp only [V, Words.c, cm, cj, map_inv, map_mul]
  have zero : Group.Abelianization.of (V x y) = 1 := by
    rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, _root_.commutator_def]
    let a := Words.c x y
    let b := cj a y
    rw [show V x y = ⁅a⁻¹,b⁻¹⁆ by simp [V,a,b,commutatorElement_def,cm,cj,mul_assoc]]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  refine lift_same_abelianization five gen ?_ (by rw [map_mul, zero, mul_one]) rfl
  change closure ({π (x * V x y), π y} : Set (B ⧸ C B)) = ⊤
  rw [map_mul, shift]
  exact modified_generates gen' hy hc

end GeneratingPairs

end Burnside.Residual

end Burnside5
