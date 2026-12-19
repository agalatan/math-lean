-- Burnside5/Core/Descent.lean
import Burnside5.Core.LFOrbit
import Burnside5.Core.OldConclusion
import Mathlib.GroupTheory.IsSubnormal

namespace Burnside5

namespace Burnside.Descent
open Subgroup Residual LF
variable {G : Type*} [Group G]

theorem subrad {H : Subgroup G} (h : H.IsSubnormal) :
    (radical H).map H.subtype ≤ radical G := by
  induction h with
  | top => exact radical_subgroup_le _
  | step H M le _ n ih =>
    let e := (subgroupOfEquivOfLe le).symm
    rintro z ⟨a,ha,rfl⟩
    have he : e a ∈ radical (H.subgroupOf M) :=
      map_radical_le e.toMonoidHom e.surjective (mem_map.mpr ⟨a,ha,rfl⟩)
    exact ih (mem_map.mpr ⟨(e a).val,
      radical_subgroup_le (H.subgroupOf M) (mem_map.mpr ⟨e a,he,rfl⟩),rfl⟩)

theorem subcentral (h : Five G) {H : Subgroup G} (sub : H.IsSubnormal)
    {z : G} (hz : z ∈ H) (e : ∀ a ∈ H, cm z a ∈ radical G) : z ∈ radical G := by
  let f := QuotientGroup.mk' (radical G)
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  let M := H.map f
  let w : M := ⟨f z,mem_map.mpr ⟨z,hz,rfl⟩⟩
  have hw : w ∈ radical M := by
    have ht : Five M := fun a => Subtype.ext (five_of_surjective h f sur a.val)
    have : (centralizer ({w} : Set M)).FiniteIndex := by
      have hh : centralizer ({w} : Set M) = ⊤ := by
        apply top_unique
        intro a _
        apply mem_centralizer_singleton_iff.mpr
        apply Commute.symm
        apply Square.cm_eq_one.mp
        apply Subtype.ext
        change cm (f z) a.val = 1
        obtain ⟨b,hb,hb'⟩ := mem_map.mp a.property
        rw [← hb']
        have eq : f (cm z b) = 1 := (QuotientGroup.eq_one_iff _).mpr (e b hb)
        simpa only [cm,cj,map_inv,map_mul] using eq
      rw [hh]
      infer_instance
    obtain ⟨N,_,_,hp⟩ := FC.in_finite_normal ht w
    exact le_radical (H := N) (local_of_finite _) hp
  have hc : f z ∈ radical (G ⧸ radical G) :=
    subrad (sub.map sur) (mem_map.mpr ⟨w,hw,rfl⟩)
  rw [quotient,mem_bot] at hc
  exact (QuotientGroup.eq_one_iff _).mp hc

def inside (z : G) (H : Subgroup G) : Subgroup G := orbitGroup z H

theorem next_sub {H : Subgroup G} (sub : H.IsSubnormal) {z : G} (hz : z ∈ H) :
    (inside z H).IsSubnormal ∧ z ∈ inside z H ∧ inside z H ≤ H := by
  have le : inside z H ≤ H := by
    apply (closure_le _).mpr
    rintro _ ⟨a,ha,rfl⟩
    exact H.mul_mem (H.mul_mem (H.inv_mem ha) hz) ha
  refine ⟨.step _ H le sub ?_,subset_closure ⟨1,H.one_mem,by simp [cj]⟩,le⟩
  constructor
  intro u hu t
  let f := (MulAut.conj t.val).toMonoidHom
  have inc : inside z H ≤ (inside z H).comap f := by
    apply (closure_le _).mpr
    rintro _ ⟨a,ha,rfl⟩
    change t.val * cj z a * t.val⁻¹ ∈ inside z H
    exact subset_closure ⟨a*t.val⁻¹,H.mul_mem ha (H.inv_mem t.property),by unfold cj; group⟩
  exact inc (show u.val ∈ inside z H from hu)

end Burnside.Descent

namespace Burnside.Descent
open Subgroup Residual LF
variable {G : Type*} [Group G]

theorem descend (h : Five G) {H : Subgroup G} (sub : H.IsSubnormal)
    {z : G} (hz : z ∈ H) (bad : z ∉ radical G) :
    ∃ a ∈ H, cm z (cj z a) ∉ radical G := by
  by_contra! e
  let f := QuotientGroup.mk' (radical G)
  have incl : inside z H ≤ (centralizer ({f z} : Set _)).comap f := by
    apply (closure_le _).mpr
    rintro _ ⟨a,ha,rfl⟩
    apply mem_centralizer_singleton_iff.mpr
    apply Commute.symm
    apply Square.cm_eq_one.mp
    have eq : f (cm z (cj z a)) = 1 := (QuotientGroup.eq_one_iff _).mpr (e a ha)
    simpa only [cm,cj,map_inv,map_mul] using eq
  obtain ⟨hn,hm,_⟩ := next_sub sub hz
  apply bad
  apply subcentral h hn hm
  intro b hb
  have eq := Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp
    (show f b ∈ centralizer ({f z} : Set _) from incl hb)).symm
  apply (QuotientGroup.eq_one_iff _).mp
  change f (cm z b) = 1
  simpa only [cm,cj,map_inv,map_mul] using eq

open Free

theorem finite_iff_W_local : Finite B ↔ Old.W x y ∈ radical B := by
  refine ⟨fun _ => le_radical (H := ⊤) (local_of_finite _) (mem_top _),fun hw => ?_⟩
  let f := QuotientGroup.mk' (radical B)
  have gen := generated_of_surjective generated f (QuotientGroup.mk'_surjective _)
  have h := five_of_surjective five f (QuotientGroup.mk'_surjective _)
  have eq : f (Old.W x y) = 1 := (QuotientGroup.eq_one_iff _).mpr hw
  have he : Old.W (f x) (f y) = 1 := by
    simpa only [Old.W,Words.T,Words.D,Words.c,cm,cj,map_mul,map_inv] using eq
  have hc := Old.finish h gen (LF.pairLifts free) (LF.rigid five) he
  have : Subsingleton (B ⧸ radical B) :=
    ⟨fun a b => (FC.trivial_of_commute (LF.rigid five) gen hc a).trans
      (FC.trivial_of_commute (LF.rigid five) gen hc b).symm⟩
  exact LF.finite_of_quotient inferInstance

theorem finite_iff_T_local : Finite B ↔ Words.T x y ∈ radical B := by
  refine ⟨fun _ => le_radical (H := ⊤) (local_of_finite _) (mem_top _),fun ht => ?_⟩
  apply finite_iff_W_local.mpr
  exact (radical B).mul_mem ((radical B).inv_mem ht)
    (radical_normal.conj_mem' _ ht _)

end Burnside.Descent

end Burnside5
