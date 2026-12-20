-- codex-2f29, #164. The last commutations can be tested in the exponent-five group itself.
import ResidualBasis

namespace Fifth.Kernel
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Syllable Table Residual

variable (pos : Bool)
local notation "j" => exponent pos
local notation "T" => TwistGroup j
local notation "x" => twistU j
local notation "y" => twistA j
local notation "w" => FortyTwo.word x y

/-- Only the 12 or 14 conjugators listed in Table.starts are needed. -/
theorem downstairs :
    Finite T ↔ ∀ i ∈ starts pos, Commute w (conjugate pos x y i) := by
  constructor
  · intro fin i hi
    have e : w = 1 := by
      have m : w ∈ K T := by
        rw [← ordinary pos]
        exact subset_closure (List.mem_cons_self ..)
      rw [(twistGroup_finiteness_equiv j).1.mp fin] at m
      exact mem_bot.mp m
    rw [e]
    exact Commute.one_left _
  · intro h
    have le : K T ≤ centralizer ({w} : Set T) := by
      rw [← ordinary pos]
      apply (closure_le _).mpr
      intro g hg
      apply mem_centralizer_iff.mpr
      rintro u hu
      rw [Set.mem_singleton_iff.mp hu]
      change g ∈ basis pos at hg
      rw [basis,generators,List.mem_cons] at hg
      rcases hg with rfl | hg
      · rfl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
      exact (h i hi).eq
    have gen : closure ({x,y} : Set T) = ⊤ := by rw [Set.pair_comm,twistGroup_generated]
    have cc : K T ≤ centralizer (K T : Set T) := by
      have := finiteIndex_iff_finite_quotient.mpr (FortyTwo.quotient (twistGroup_five j) gen)
      apply le_trans (K_le (normalClosure ({w} : Set T)))
      apply normalClosure_le_normal
      apply Set.singleton_subset_iff.mpr
      exact mem_centralizer_iff.mpr (fun z hz =>
        (mem_centralizer_iff.mp (le hz) w (Set.mem_singleton _)).symm)
    have full : center (K T) = ⊤ := by
      apply top_unique
      intro g _
      apply mem_center_iff.mpr
      intro t
      exact Subtype.ext (mem_centralizer_iff.mp (cc g.property) t.val t.property)
    have trivial : (⊤ : Subgroup (K T)) = ⊥ :=
      (twistGroup_K_fg_and_perfect j).2.commutator_eq_top.symm.trans
        ((commutator_eq_bot_iff_center_eq_top _).mpr full)
    apply (twistGroup_finiteness_equiv j).1.mpr
    apply (eq_bot_iff_forall _).mpr
    intro g hg
    have gm : (⟨g,hg⟩ : K T) ∈ (⊥ : Subgroup (K T)) := by rw [← trivial]; exact mem_top _
    exact congrArg Subtype.val (mem_bot.mp gm)

theorem infinite_witness (hi : ¬Finite T) :
    ∃ i ∈ starts pos, cm w (conjugate pos x y i) ≠ 1 := by
  have t := mt (downstairs pos).mpr hi
  push Not at t
  obtain ⟨i,h,ne⟩ := t
  exact ⟨i,h,mt Triangle.cm_one_iff.mp ne⟩

#print axioms downstairs
#print axioms infinite_witness
end Fifth.Kernel
