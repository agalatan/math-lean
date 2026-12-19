-- Burnside5/Core/SimpleSection.lean
import Burnside5.Core.Main
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Order.Zorn

namespace Burnside5

/-!
A finitely generated nontrivial group without proper subgroups of finite
index has an infinite simple quotient. The argument works in particular for
the finite residual of a finitely generated group when the residual is
nontrivial and has finite index.
-/
namespace Burnside
open Subgroup

variable {H : Type*} [Group H]

private theorem finite_in_chain {c : Set (Subgroup H)} (hne : c.Nonempty)
    (hc : IsChain (· ≤ ·) c) (s : Set H) (hs : s.Finite)
    (sub : s ⊆ (sSup c : Subgroup H)) : ∃ U ∈ c, s ⊆ U := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨U,hu⟩ := hne
    exact ⟨U,hu,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨U,hu,us⟩ := ih ((Set.subset_insert a s).trans sub)
    obtain ⟨V,hv,hav⟩ := (mem_sSup_of_directedOn hne hc.directedOn).mp
      (sub (Set.mem_insert a s))
    obtain ⟨W,hw,uw,vw⟩ := hc.directedOn U hu V hv
    exact ⟨W,hw,Set.insert_subset (vw hav) (fun _ hx => uw (us hx))⟩

theorem maximal_normal [Group.FG H] [Nontrivial H] :
    ∃ M : Subgroup H, M.Normal ∧ M ≠ ⊤ ∧
      ∀ N : Subgroup H, N.Normal → M ≤ N → N = ⊤ ∨ N = M := by
  let S : Set (Subgroup H) := {M | M.Normal ∧ M ≠ ⊤}
  have bound (c : Set (Subgroup H)) (sub : c ⊆ S) (hc : IsChain (· ≤ ·) c)
      (U : Subgroup H) (hu : U ∈ c) : ∃ V ∈ S, ∀ W ∈ c, W ≤ V := by
    refine ⟨sSup c,⟨sSup_normal c (fun _ h => (sub h).1),?_⟩,fun _ h => le_sSup h⟩
    intro ht
    obtain ⟨s,gen,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
    have inc : s ⊆ (sSup c : Subgroup H) := by rw [ht]; exact fun _ _ => mem_top _
    obtain ⟨V,hv,sv⟩ := finite_in_chain ⟨U,hu⟩ hc s hs inc
    exact (sub hv).2 (top_unique (gen ▸ (closure_le V).mpr sv))
  obtain ⟨M,_,hm,hmax⟩ := zorn_le_nonempty₀ S bound ⊥ ⟨inferInstance,bot_ne_top⟩
  refine ⟨M,hm.1,hm.2,?_⟩
  intro N hn hle
  by_cases h : N = ⊤
  · exact Or.inl h
  exact Or.inr (le_antisymm (hmax ⟨hn,h⟩ hle) hle)

theorem simple_quotient [Group.FG H] [Nontrivial H]
    (h : ∀ N : Subgroup H, N.FiniteIndex → N = ⊤) :
    ∃ M : Subgroup H, ∃ _ : M.Normal, (¬Finite (H ⧸ M)) ∧ IsSimpleGroup (H ⧸ M) := by
  obtain ⟨M,hn,hprop,hmax⟩ := maximal_normal (H:=H)
  have inf : ¬Finite (H ⧸ M) := fun hf => hprop (h M (finiteIndex_iff_finite_quotient.mpr hf))
  have : Infinite (H ⧸ M) := not_finite_iff_infinite.mp inf
  refine ⟨M,hn,inf,(isSimpleGroup_iff _).mpr ⟨inferInstance,?_⟩⟩
  intro N nN
  let π := QuotientGroup.mk' M
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective M
  have ker : π.ker = M := QuotientGroup.ker_mk' _
  have sub : M ≤ N.comap π := ker.symm.le.trans (π.ker_le_comap N)
  rcases hmax (N.comap π) (normal_comap π) sub with ht | hM
  · exact Or.inr (comap_injective sur (ht.trans (comap_top π).symm))
  · exact Or.inl (comap_injective sur (hM.trans ker.symm))

end Burnside

end Burnside5
