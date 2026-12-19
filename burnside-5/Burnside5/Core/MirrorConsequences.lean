-- Burnside5/Core/MirrorConsequences.lean
import Burnside5.Core.MirrorFinite
import Burnside5.Core.MirrorFixed
import Burnside5.Core.MirrorTower

/-! No assumption that the ambient group is finite. -/
namespace Burnside.Mirror
open Subgroup Residual

theorem E4_universal (s : PC.Step) {G : Type*} [Group G] (h : Five G) (a b : G) :
    Depth.At 5 (Engel.seq a b 4) := by
  let N := LCS Free.B 5
  let q := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have fi := (PC.residual_bound_of_step s Free.five Free.generated).1
  have le : K Free.B ≤ N := by
    rw [PC.residual_eq_of_step s Free.five Free.generated]
    exact (⊤ : Subgroup Free.B).lowerCentralSeries_antitone (by decide : 5 ≤ 12)
  have := finiteIndex_of_le le
  have hf : Finite (Free.B ⧸ N) := finiteIndex_iff_finite_quotient.mp this
  have cl : LCS (Free.B ⧸ N) 5 = ⊥ := by
    have e : N.map q = ⊥ := by
      apply (Subgroup.map_eq_bot_iff _).mpr
      exact (QuotientGroup.ker_mk' N).symm.le
    unfold N LCS at e
    rw [map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr sur] at e
    exact e
  have z : Engel.seq Free.x Free.y 4 ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (Engel.seq Free.x Free.y 4) = 1
    rw [Engel.naturality,← mem_bot,← cl]
    exact fourth_finite s (five_of_surjective Free.five q sur) _ _
  let f := Free.lift h a b
  have e := mem_map_of_mem f z
  unfold N LCS at e
  rw [map_lowerCentralSeries,Engel.naturality,show f Free.x = a by simp [f],
      show f Free.y = b by simp [f]] at e
  exact lowerCentralSeries_mono 5 le_top e

theorem W_universal {G : Type*} [Group G] (h : Five G) (a b : G) :
    Depth.At 5 (W a b) :=
  W_follows h a b _ inferInstance le_rfl (E4_universal PC.step h _ _)

theorem test_mem {G : Type} [Group G] {x y : G} (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (a b c : G) : cm (W a b) (cj (W a b) c) ∈ K G := by
  rw [residual_gamma h gen]
  exact ((W_universal h a b).conj_self (Depth.at_zero c)).reindex rfl

theorem fixed_in_K {G : Type*} [Group G] [Group.FG G] [(K G).FiniteIndex] [Infinite G]
    (h : Five G) (f : G →* G) (hf : Function.Involutive f) :
    Infinite {a : K G // f a.val = a.val} := by
  have hn : Nontrivial (K G) := (nontrivial_iff_ne_bot _).mpr fun e =>
    not_finite_iff_infinite.mpr (inferInstance : Infinite G) (finite_iff_K_eq_bot.mpr e)
  let r : K G →* K G :=
    (f.comp (K G).subtype).codRestrict (K G) (fun u => K_le_comap f u.property)
  have hr : Function.Involutive r := fun a => Subtype.ext (hf a.val)
  have inf := residual_fixed h r hr
  let inc : Fixed r → {a : K G // f a.val = a.val} :=
    fun z => ⟨z.val,congrArg Subtype.val z.property⟩
  exact Infinite.of_injective inc (fun _ _ he => Subtype.ext (congrArg (fun z : {a : K G // f a.val = a.val} => z.val) he))

theorem fixed_free (hInf : Infinite Free.B) (f : Free.B →* Free.B) (hf : Function.Involutive f) :
    Infinite {a : K Free.B // f a.val = a.val} := by
  have := (PC.residual_bound_of_step PC.step Free.five Free.generated).1
  exact fixed_in_K Free.five f hf

#print axioms E4_universal
#print axioms W_universal
#print axioms fixed_in_K
#print axioms fixed_free
end Burnside.Mirror
