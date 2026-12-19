-- group-betti/GroupBetti/Ends.lean
import GroupBetti.OnePush
import GroupBetti.OneTree
import GroupBetti.OneCycle
import GroupBetti.OneVirtual
import GroupBetti.OneCut
import GroupBetti.AllTimes

/-! # The endpoint p = 1 without a growth classification theorem
A strict inclusion by a right translate gives either a finite fundamental
domain or two disjoint copies of a half-space inside itself.
-/
namespace GroupBetti.MW.Ends
open HeatTransfer
variable {G : Type*} [Group G] [DecidableEq G] [Group.FG G] {S : Finset G}

theorem dichotomy (hg : Subgroup.closure (S : Set G) = ⊤)
    {A : Set G} (ha : Cut A) (hi : A.Infinite) (hj : Aᶜ.Infinite) :
    (∃ t : G, (Subgroup.zpowers t).FiniteIndex) ∨ ExpGrowth S := by
  obtain ⟨B,hB,hI,hJ,t,ht,hne⟩ := ha.nest hi hj
  let D := {x | x ∈ B ∧ x*t⁻¹ ∉ B}
  by_cases hf : D.Finite
  · exact Or.inl ⟨t,cycle hB ht hf hne⟩
  right
  have hd : Cut D := hB.diff (hB.right t⁻¹)
  obtain ⟨s,hs | hs⟩ := hB.into hd hf
  · refine exponential hg hI.nonempty s t (fun x hx => (hs x hx).1) ht ?_
    intro x hx y hy he
    apply (hs x hx).2
    simpa [he] using hy
  · have hb : ∀ x ∈ Bᶜ, x*t⁻¹ ∈ Bᶜ := by
      intro x hx hh
      exact hx (by simpa using ht _ hh)
    refine exponential hg hJ.nonempty (s*t⁻¹) t⁻¹ ?_ hb ?_
    · intro x hx
      rw [← mul_assoc]
      exact (hs x hx).2
    · intro x hx y hy he
      rw [← mul_assoc] at he
      exact hy (mul_right_cancel he ▸ (hs x hx).1 : y ∈ B)

end GroupBetti.MW.Ends


namespace GroupBetti.MW
open HeatTransfer
open scoped ENNReal
variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G] [Group.FG G]
  {μ : Overlap.Law Ω} {step : Ω → G} {p : ℝ≥0∞}

theorem HasLpClass.one_growth (h : HasLpClass G 1) (hg : Generates μ step)
    (hn : ¬Group.IsVirtuallyCyclic G) : ExpGrowth (HeatTransfer.push μ step).S := by
  obtain ⟨_,hi,hj,ha⟩ := h.one_cut
  exact (Ends.dichotomy hg ha hi hj).resolve_left (fun H => hn (Ends.virtually_cyclic H))

theorem HasLpClass.fast_all (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hg : Generates μ step) (hn : ¬ Group.IsVirtuallyCyclic G) :
    FastGrowth (HeatTransfer.push μ step).S := by
  rcases hp.eq_or_lt with he | hl
  · have hpt : p ≠ ⊤ := by rintro rfl; simp at he
    have h1 : p = 1 := by
      exact (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
    subst p
    exact (h.one_growth hg hn).fast
  exact h.fast hl hg

theorem risk_of_growth_dichotomy (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hg : Generates μ step) (hw : ∀ a : Ω, 0 < μ.w a) (hn : ¬ Group.IsVirtuallyCyclic G) :
    LpConclusion μ step (1/3) :=
  risk_of_growth h hp hg hw (h.fast_all hp hg hn)

end GroupBetti.MW
