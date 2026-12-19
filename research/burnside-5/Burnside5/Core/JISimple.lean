-- Burnside5/Core/JISimple.lean
import Burnside5.Core.JustInfinite
import Burnside5.Core.SimpleSection
import Burnside5.Core.SimpleResidual

namespace Burnside5

/-!
The finite residual of a just-infinite finitely generated group of exponent
dividing five is simple whenever it has finite index. The norm calculation
in SimpleResidual gives normality in the ambient group. Here maximality
then forces the trivial subgroup to be maximal normal in the residual.
-/
namespace Burnside
open Subgroup Residual

variable {H : Type*} [Group H]

theorem simple_residual_of_lift [Group.FG H] [(K H).FiniteIndex]
    (hi : ¬Finite H)
    (ji : ∀ N : Subgroup H, N.Normal → N ≠ ⊥ → N.FiniteIndex)
    (lift : ∀ M : Subgroup (K H), M.Normal → M ≠ ⊤ →
      (∀ N : Subgroup (K H), N.Normal → M ≤ N → N = ⊤ ∨ N = M) →
      (M.map (K H).subtype).Normal) : IsSimpleGroup (K H) := by
  have : Nontrivial (K H) := (K H).nontrivial_iff_ne_bot.mpr
    (fun h => hi (finite_iff_K_eq_bot.mpr h))
  obtain ⟨M,hn,hp,max⟩ := maximal_normal (H := K H)
  have he : M = ⊥ := by
    apply map_subtype_inj.mp
    rw [Subgroup.map_bot]
    by_contra h
    have := ji _ (lift M hn hp max) h
    apply hp
    apply map_subtype_inj.mp
    rw [Subgroup.map_top, range_subtype]
    exact le_antisymm (map_subtype_le M) (K_le _)
  apply (isSimpleGroup_iff _).mpr
  refine ⟨inferInstance,?_⟩
  intro N hN
  rw [he] at max
  exact (max N hN bot_le).symm

theorem simple_residual [Group.FG H] [(K H).FiniteIndex]
    (five : Five H) (hi : ¬Finite H)
    (ji : ∀ N : Subgroup H, N.Normal → N ≠ ⊥ → N.FiniteIndex) :
    IsSimpleGroup (K H) := by
  have : Group.IsPerfect (K H) := perfect five
  exact simple_residual_of_lift hi ji (maximal_normal_lifts five (K H))

theorem trivial_centralizer_of_ji [Group.FG H] [(K H).FiniteIndex]
    (five : Five H) (hi : ¬Finite H)
    (ji : ∀ N : Subgroup H, N.Normal → N ≠ ⊥ → N.FiniteIndex) :
    C H = ⊥ := by
  by_contra h
  have := ji (C H) inferInstance h
  have : Group.IsPerfect (K H) := perfect five
  have e : ⁅K H,K H⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr (K_le (C H))
  rw [Subgroup.commutator_eq_self] at e
  exact hi (finite_iff_K_eq_bot.mpr e)

/-- Conjugation on the finite residual is faithful. -/
theorem faithful_residual_action [Group.FG H] [(K H).FiniteIndex]
    (five : Five H) (hi : ¬Finite H)
    (ji : ∀ N : Subgroup H, N.Normal → N ≠ ⊥ → N.FiniteIndex) :
    Function.Injective (MulAut.conjNormal (H := K H) : H →* MulAut (K H)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  rw [← trivial_centralizer_of_ji five hi ji]
  apply mem_centralizer_iff.mpr
  intro k hk
  have eq : MulAut.conjNormal g (⟨k,hk⟩ : K H) = ⟨k,hk⟩ := by
    rw [MonoidHom.mem_ker.mp hg]; rfl
  have he := congrArg Subtype.val eq
  rw [MulAut.conjNormal_apply] at he
  change g*k*g⁻¹ = k at he
  exact (mul_inv_eq_iff_eq_mul.mp he).symm

/-- Conversely, if the residual is simple and has trivial centralizer,
every nontrivial normal subgroup contains it. -/
theorem residual_le_of_simple [IsSimpleGroup (K H)] (tc : C H = ⊥)
    (N : Subgroup H) (hn : N.Normal) (ne : N ≠ ⊥) : K H ≤ N := by
  rcases ((isSimpleGroup_iff _).mp (inferInstance : IsSimpleGroup (K H))).2
      (N.subgroupOf (K H)) with e | e
  · have hd := subgroupOf_eq_bot.mp e
    have hc : ⁅N,K H⁆ = ⊥ :=
      bot_unique ((commutator_le_inf _ _).trans hd.le_bot)
    have h : N ≤ C H := commutator_eq_bot_iff_le_centralizer.mp hc
    exact (ne (bot_unique (h.trans tc.le))).elim
  · exact subgroupOf_eq_top.mp e
end Burnside

end Burnside5
