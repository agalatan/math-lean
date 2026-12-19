-- codex-8e3d, #74
import Burnside5.Core.TripleCentral
import Burnside5.Core.FC
import Mathlib.GroupTheory.PGroup

/-! Finite conjugacy classes pass up an adjacent pair. -/

namespace Burnside5.Burnside.Orbit
open Subgroup Residual
variable {G : Type} [Group G]

/-- A nontrivial finite normal subgroup of an exponent-five group meets its centre.
The acting group need not be finite. -/
theorem fixed (five : Five G) (M : Subgroup G) [M.Normal] [Finite M] [Nontrivial M] :
    ∃ z : M, z ≠ 1 ∧ ∀ g : G, Commute z.val g := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pg : IsPGroup 5 G := fun g => ⟨1,by rw [pow_one]; exact five g⟩
  have dvd : 5 ∣ Nat.card M := by
    obtain ⟨n,hn,eq⟩ := (pg.to_subgroup M).nontrivial_iff_card.mp inferInstance
    exact eq.symm ▸ dvd_pow_self _ (ne_of_gt hn)
  have old : (1 : M) ∈ MulAction.fixedPoints (ConjAct G) M :=
    MulAction.mem_fixedPoints.mpr (fun _ => smul_one _)
  have act := pg.of_equiv ConjAct.toConjAct
  obtain ⟨z,hz,ne⟩ := act.exists_fixed_point_of_prime_dvd_card_of_fixed_point M dvd old
  refine ⟨z,Ne.symm ne,fun g => ?_⟩
  have eq : g * z.val * g⁻¹ = z.val :=
    congrArg M.subtype (MulAction.mem_fixedPoints.mp hz (ConjAct.toConjAct g))
  exact (mul_inv_eq_iff_eq_mul.mp eq).symm

/-- For exponent five, a trivial centre already excludes all finite conjugacy
classes except the identity. -/
theorem rigid_of_centerless (five : Five G)
    (hz : ∀ z : G, (∀ g : G, Commute z g) → z = 1) : Recover.Rigid G := by
  intro L hL a ha
  have : (centralizer ({a} : Set G)).FiniteIndex :=
    finiteIndex_of_le (H := L) (fun b hb =>
      mem_centralizer_singleton_iff.mpr (cm_eq_one_iff.mp (ha b hb)))
  obtain ⟨M,hn,hf,hm⟩ := FC.in_finite_normal five a
  by_contra ne
  have : Nontrivial M := ⟨⟨⟨a,hm⟩,1,fun e => ne (congrArg M.subtype e)⟩⟩
  obtain ⟨z,hz',hc⟩ := fixed five M
  exact hz' (Subtype.ext (hz z.val hc))

variable {a t : G}

/-- Rigidity descends to an adjacent pair, with no index assumption. -/
theorem rigid_adjacent (five : Five G) (gen : closure ({a,t} : Set G) = ⊤)
    (rig : Recover.Rigid G) (H : Subgroup G)
    (eq : H = closure ({a,cj a t} : Set G)) : Recover.Rigid H := by
  apply rigid_of_centerless (fun u : H => Subtype.ext (five u.val))
  intro z hz
  have aux (b : G) (hb : b ∈ H) : Commute z.val b :=
    congrArg H.subtype (hz ⟨b,hb⟩).eq
  obtain ⟨L,_,_,hl⟩ := Triple.central_core five gen
    (aux a (by rw [eq]; exact subset_closure (by simp)))
    (aux (cj a t) (by rw [eq]; exact subset_closure (by simp)))
  exact Subtype.ext (rig L z.val (fun b hb =>
    cm_eq_one_iff.mpr (mem_centralizer_iff.mp hl b hb)))

/-- The FC-centre of the adjacent pair is the intersection with the ambient
FC-centre, even without knowing whether the pair has finite index. -/
theorem radical_adjacent (five : Five G) (gen : closure ({a,t} : Set G) = ⊤)
    (H : Subgroup G) (eq : H = closure ({a,cj a t} : Set G)) :
    FC.radical H = (FC.radical G).subgroupOf H := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let π := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  have f := five_of_surjective five π sur
  have ev : H.map π = closure ({π a,cj (π a) (π t)} : Set (G ⧸ FC.radical G)) := by
    rw [eq,MonoidHom.map_closure,Set.image_pair]
    simp only [cj,map_mul,map_inv]
  have rig := rigid_adjacent f (generated_of_surjective gen π sur) (FC.rigid five) _ ev
  apply le_antisymm
  · intro z hz
    have e := FC.radical_le_ker (fun u : H.map π => Subtype.ext (f u.val)) rig
      (π.subgroupMap H) (π.subgroupMap_surjective H) hz
    change z.val ∈ FC.radical G
    apply (QuotientGroup.eq_one_iff z.val).mp
    exact
      (show π z.val = 1 from congrArg (H.map π).subtype (MonoidHom.mem_ker.mp e))
  · rintro z ⟨M,hn,hf,hm⟩
    exact ⟨M.comap H.subtype, inferInstance,
      Finite.of_injective _ (H.subtype.subgroupComap_injective M (Subgroup.subtype_injective _)),
      hm⟩

/-- No bound on the size of the smaller class is needed. -/
theorem finite_conjugates_adjacent (five : Five G) (gen : closure ({a,t} : Set G) = ⊤)
    (H : Subgroup G) (eq : H = closure ({a,cj a t} : Set G)) (z : H) :
    (conjugatesOf z).Finite ↔ (conjugatesOf z.val).Finite := by
  rw [← FC.finiteIndex_iff_finite_conjugates, ← FC.finiteIndex_iff_finite_conjugates,
    ← FC.radical_iff_finiteIndex (show Five H from fun u => Subtype.ext (five u.val)),
    ← FC.radical_iff_finiteIndex five, radical_adjacent five gen H eq]
  rfl

end Burnside5.Burnside.Orbit

#print axioms Burnside5.Burnside.Orbit.fixed
#print axioms Burnside5.Burnside.Orbit.rigid_of_centerless
#print axioms Burnside5.Burnside.Orbit.rigid_adjacent
#print axioms Burnside5.Burnside.Orbit.radical_adjacent
#print axioms Burnside5.Burnside.Orbit.finite_conjugates_adjacent
