-- Burnside5/Core/GenUniform.lean
import Burnside5.Core.GenDirect

namespace Burnside5

/-!
A finite universal marked quotient for the law on generating pairs.
The predicate is inherited by subdirect products, which supplies a
uniform bound without using the restricted Burnside theorem.
-/
namespace Burnside.GenLaw
open Subgroup Residual Free

def MarkedLaw (G : Type*) [Group G] : Prop :=
  ∀ a b : G, closure ({a,b} : Set G) = ⊤ → Words.omega a b = 1

def N : Subgroup B :=
  ⨅ H : Subgroup B, ⨅ _ : H.Normal, ⨅ _ : MarkedLaw (B ⧸ H), H

theorem mem_N {t : B} :
    t ∈ N ↔ ∀ (H : Subgroup B) [H.Normal], MarkedLaw (B ⧸ H) → t ∈ H := by
  simp only [N,Subgroup.mem_iInf]

instance N_normal : N.Normal := by
  constructor
  intro t ht b
  apply mem_N.mpr
  intro H hH law
  exact hH.conj_mem t (mem_N.mp ht H law) b

theorem N_law : MarkedLaw (B ⧸ N) := by
  intro a b gen
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective N (Words.omega a b)
  rw [← hw,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  apply mem_N.mpr
  intro H hH law
  let f := QuotientGroup.mk' H
  have hk : N ≤ f.ker := by
    rw [show f.ker = H from QuotientGroup.ker_mk' _]
    exact fun _ ht => mem_N.mp ht H law
  let π := QuotientGroup.lift N f hk
  have sur : Function.Surjective π := by
    intro z
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective H z
    exact ⟨QuotientGroup.mk' N t,rfl⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change π (QuotientGroup.mk' N w) = 1
  rw [hw, Law.map_omega]
  exact law _ _ (generated_of_surjective gen π sur)

theorem N_finite : Finite (B ⧸ N) := by
  let π := QuotientGroup.mk' N
  have sur := QuotientGroup.mk'_surjective N
  exact generated_law_direct (five_of_surjective five π sur)
    (generated_of_surjective Free.generated π sur) N_law

theorem N_le_ker {G : Type*} [Group G] (law : MarkedLaw G) (f : B →* G)
    (sur : Function.Surjective f) : N ≤ f.ker := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f sur
  have law' : MarkedLaw (B ⧸ f.ker) := by
    intro a b gen
    apply e.injective
    change e.toMonoidHom (Words.omega a b) = e.toMonoidHom 1
    rw [Law.map_omega, map_one]
    exact law _ _ (generated_of_surjective gen e.toMonoidHom e.surjective)
  exact fun _ ht => mem_N.mp ht f.ker law'

theorem uniform_bound {G : Type*} [Group G] {a b : G} (h : Five G)
    (gen : closure ({a,b} : Set G) = ⊤) (law : MarkedLaw G) :
    Nat.card G ≤ Nat.card (B ⧸ N) := by
  have := N_finite
  let f := Free.lift h a b
  have sur : Function.Surjective f :=
    MonoidHom.range_eq_top.mp ((Free.range_lift h a b).trans gen)
  apply Nat.card_le_card_of_surjective (QuotientGroup.lift N f (N_le_ker law f sur))
  intro z
  obtain ⟨t,rfl⟩ := sur z
  exact ⟨QuotientGroup.mk' N t,rfl⟩

theorem N_eq_K_iff : N = K B ↔ Words.omega x y ∈ K B := by
  constructor
  · intro hn
    rw [← hn]
    let π := QuotientGroup.mk' N
    apply (QuotientGroup.eq_one_iff _).mp
    change π (Words.omega x y) = 1
    rw [Law.map_omega]
    exact N_law _ _ (generated_of_surjective Free.generated π (QuotientGroup.mk'_surjective _))
  · intro hw
    have := N_finite
    have : N.FiniteIndex := finiteIndex_of_finite_quotient
    apply le_antisymm _ (K_le N)
    intro w hw'
    apply mem_K_iff_normal.mpr
    intro H hH hi
    have f := five_of_surjective five (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
    exact mem_N.mp hw' H (fun a b _ => Law.law_of_pairs hw f (fun _ _ => inferInstance) a b)

end Burnside.GenLaw

end Burnside5
