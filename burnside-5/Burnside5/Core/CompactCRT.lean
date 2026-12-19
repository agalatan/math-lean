-- Burnside5/Core/CompactCRT.lean
import Burnside5.Core.FiberCRT
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen

namespace Burnside5

/-!
The space of maximal normal subgroups carries the topology of pointwise
membership. For a finitely generated perfect group, compactness of this
space permits gluing solutions modulo all maximal normal subgroups.
-/

namespace Burnside.Fibers
open Subgroup

/-- Maximal normal subgroups with the topology of their indicator functions. -/
def Spectrum (R : Type) [Group R] := {M : Subgroup R // JI.MaxNormal M}

variable {R : Type} [Group R]

namespace Spectrum

def ker (M : Spectrum R) : Subgroup R := M.val

theorem maximal (M : Spectrum R) : JI.MaxNormal M.ker := M.property

instance normal (M : Spectrum R) : M.ker.Normal := M.maximal.1

theorem ext {M N : Spectrum R} (e : M.ker = N.ker) : M = N := Subtype.ext e

noncomputable def mark (M : Spectrum R) (r : R) : Bool := by
  classical
  exact decide (r ∈ M.ker)

noncomputable instance : TopologicalSpace (Spectrum R) :=
  TopologicalSpace.induced mark inferInstance

theorem cylinder (r : R) : IsClopen {M : Spectrum R | r ∈ M.ker} := by
  have hc : Continuous (mark (R := R)) := continuous_induced_dom
  have hh := (isClopen_discrete ({true} : Set Bool)).preimage ((continuous_apply r).comp hc)
  simpa only [Set.preimage,Set.mem_singleton_iff,Function.comp_apply,mark,decide_eq_true_eq] using hh

/-- Elements vanishing in all the quotients in U. -/
def ideal (U : Set (Spectrum R)) : Subgroup R := ⨅ M : U, M.val.ker

instance normal_ideal (U : Set (Spectrum R)) : (ideal U).Normal := by
  unfold ideal
  constructor
  intro x hx a
  exact Subgroup.mem_iInf.mpr fun M => (M.val.maximal.1).conj_mem _ (Subgroup.mem_iInf.mp hx M) a

theorem ideal_le {U : Set (Spectrum R)} {M : Spectrum R} (h : M ∈ U) :
    ideal U ≤ M.ker := iInf_le (fun N : U => N.val.ker) ⟨M,h⟩

private theorem finite_sep [Group.IsPerfect R] (M : Spectrum R)
    (s : Finset {r : R // r ∉ M.ker}) :
    ∃ D : Subgroup R, D.Normal ∧ M.ker ⊔ D = ⊤ ∧
      ∀ N : Spectrum R, (∃ z ∈ s, z.val ∈ N.ker) → D ≤ N.ker := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤,inferInstance,sup_top_eq _,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨D,hn,eq,incl⟩ := ih
    let P := normalClosure ({z.val} : Set R)
    have mem : z.val ∈ P := subset_normalClosure (Set.mem_singleton _)
    have p : M.ker ⊔ P = ⊤ :=
      (M.maximal.2.2 _ inferInstance le_sup_left).resolve_right
        (fun h => z.property (sup_eq_left.mp h mem))
    have full : M.ker ⊔ (P ⊓ D) = ⊤ := by
      have le : ⁅M.ker ⊔ P,M.ker ⊔ D⁆ ≤ M.ker ⊔ (P ⊓ D) := by
        rw [commutator_sup_right,commutator_sup_left P]
        exact sup_le ((commutator_le_left M.ker _).trans le_sup_left)
          (sup_le ((commutator_le_right P M.ker).trans le_sup_left)
            ((commutator_le_inf P D).trans le_sup_right))
      rw [p,eq,commutator_eq_self] at le
      exact top_unique le
    refine ⟨P ⊓ D,inferInstance,full,?_⟩
    rintro N ⟨w,hw,hn⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact inf_le_left.trans (normalClosure_le_normal (Set.singleton_subset_iff.mpr hn))
    · exact inf_le_right.trans (incl N ⟨w,hw,hn⟩)

theorem separate [Group.IsPerfect R] {U : Set (Spectrum R)} (hc : IsCompact U)
    {M : Spectrum R} (hm : M ∉ U) : M.ker ⊔ ideal U = ⊤ := by
  let V := fun z : {r : R // r ∉ M.ker} => {N : Spectrum R | z.val ∈ N.ker}
  have covers : U ⊆ ⋃ z, V z := by
    intro N hN
    have ne : ¬ N.ker ≤ M.ker := fun le =>
      hm (ext ((N.maximal.2.2 _ M.maximal.1 le).resolve_left M.maximal.2.1).symm ▸ hN)
    obtain ⟨r,hr,h⟩ := Set.not_subset.mp (show ¬ (N.ker : Set R) ⊆ M.ker from ne)
    exact Set.mem_iUnion.mpr ⟨⟨r,h⟩,hr⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover V (fun z => (cylinder z.val).isOpen) covers
  obtain ⟨D,_,full,incl⟩ := finite_sep M s
  have le : D ≤ ideal U := by
    apply le_iInf
    intro N
    obtain ⟨z,hz,hN⟩ := Set.mem_iUnion₂.mp (hs N.property)
    exact incl N.val ⟨z,hz,hN⟩
  exact top_unique (full.ge.trans (sup_le_sup_left le _))

variable [Group.IsPerfect R] [Group.FG R]

theorem split (hc : CompactSpace (Spectrum R)) {U : Set (Spectrum R)} (hu : IsClopen U) :
    ideal U ⊔ ideal Uᶜ = ⊤ := by
  by_contra fail
  obtain ⟨P,hP,h⟩ := JI.maximal_extension _ inferInstance fail
  let M : Spectrum R := ⟨P,hP⟩
  apply hP.2.1
  apply top_unique
  by_cases hm : M ∈ U
  · exact (separate hu.compl.isClosed.isCompact (show M ∉ Uᶜ from fun h => h hm)).ge.trans
      (sup_le le_rfl (le_sup_right.trans h))
  · exact (separate hu.isClosed.isCompact hm).ge.trans
      (sup_le le_rfl (le_sup_left.trans h))

theorem patch (hc : CompactSpace (Spectrum R)) {U : Set (Spectrum R)} (hu : IsClopen U)
    (a b : R) : ∃ k : R, (∀ M ∈ U, a⁻¹*k ∈ M.ker) ∧ (∀ M ∉ U, b⁻¹*k ∈ M.ker) := by
  have mem : a⁻¹*b ∈ ideal U ⊔ ideal Uᶜ := by rw [split hc hu]; exact mem_top _
  obtain ⟨u,hu,v,hv,e⟩ := mem_sup_of_normal_right.mp mem
  refine ⟨b*v⁻¹,?_,?_⟩
  · intro M hm
    rw [← mul_assoc,← e,mul_inv_cancel_right]
    exact ideal_le hm hu
  · intro M hm
    rw [inv_mul_cancel_left]
    exact M.ker.inv_mem (ideal_le (show M ∈ Uᶜ from hm) hv)

theorem glue (hc : CompactSpace (Spectrum R)) (U : R → Set (Spectrum R))
    (op : ∀ a, IsClopen (U a)) (cover : ∀ M, ∃ a, M ∈ U a) :
    ∃ k : R, ∀ M, ∃ a : R, M ∈ U a ∧ a⁻¹*k ∈ M.ker := by
  classical
  have all : Set.univ ⊆ ⋃ a, U a := fun M _ => Set.mem_iUnion.mpr (cover M)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun a => (op a).isOpen) all
  have localSol (t : Finset R) :
      ∃ k : R, ∀ M ∈ ⋃ a ∈ t, U a, ∃ a : R, M ∈ U a ∧ a⁻¹*k ∈ M.ker := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert a t _ ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨k,hk,hk'⟩ := patch hc (op a) a b
      refine ⟨k,?_⟩
      intro M hm
      by_cases ha : M ∈ U a
      · exact ⟨a,ha,hk M ha⟩
      obtain ⟨z,hz,hMz⟩ := Set.mem_iUnion₂.mp hm
      have hzt := (Finset.mem_insert.mp hz).resolve_left (fun e => ha (e ▸ hMz))
      obtain ⟨w,hw,eq⟩ := hb M (Set.mem_iUnion₂.mpr ⟨z,hzt,hMz⟩)
      refine ⟨w,hw,?_⟩
      simpa only [mul_assoc,mul_inv_cancel_left] using M.ker.mul_mem eq (hk' M ha)
  obtain ⟨k,hk⟩ := localSol s
  exact ⟨k,fun M => hk M (hs (Set.mem_univ _))⟩

end Spectrum

variable [Group.IsPerfect R] [Group.FG R]

/-- Every locally constant assignment of representatives can be realized
simultaneously modulo all maximal normal subgroups. -/
theorem compact_crt (hc : CompactSpace (Spectrum R)) (b : Spectrum R → R)
    (lc : ∀ r, IsClopen {M | b M = r}) : ∃ k : R, ∀ M, (b M)⁻¹*k ∈ M.ker := by
  obtain ⟨k,hk⟩ := Spectrum.glue hc (fun r => {M | b M = r}) lc (fun M => ⟨b M,rfl⟩)
  refine ⟨k,?_⟩
  intro M
  obtain ⟨r,h,e⟩ := hk M
  rwa [show b M = r from h]

/-- A congruence-preserving map that can avoid each maximal normal
subgroup separately can avoid all of them at one argument. -/
theorem compact_avoidance (hc : CompactSpace (Spectrum R)) (f : R → R)
    (compatible : ∀ M : Subgroup R, JI.MaxNormal M → ∀ k l : R, k⁻¹*l ∈ M → (f k)⁻¹*f l ∈ M)
    (hit : ∀ M : Subgroup R, JI.MaxNormal M → ∃ k : R, f k ∉ M) :
    ∃ k : R, ∀ M : Subgroup R, JI.MaxNormal M → f k ∉ M := by
  obtain ⟨k,hk⟩ := Spectrum.glue hc (fun r => {M | f r ∈ M.ker}ᶜ)
    (fun r => (Spectrum.cylinder (f r)).compl) (fun M => hit _ M.maximal)
  refine ⟨k,?_⟩
  intro M hm
  obtain ⟨a,ha,h⟩ := hk ⟨M,hm⟩
  intro fail
  apply ha
  have eq := compatible M hm a k h
  change f a ∈ M
  simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using M.mul_mem fail (M.inv_mem eq)

end Burnside.Fibers

end Burnside5
