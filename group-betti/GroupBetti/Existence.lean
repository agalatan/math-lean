-- group-betti/GroupBetti/Existence.lean
import GroupBetti.LOColumn
import GroupBetti.LOGroup
import GroupBetti.LOPositive
import GroupBetti.WordAtomsBeta

/-! # Torsion groups with large spaces of regular cocycles
All finite models, dimension estimates and the limiting group are constructed here
or in the imported modules. There is no group-existence hypothesis.
-/
noncomputable section
namespace GroupBetti.MW.LO
open BP Filter
open scoped Classical Topology RealInnerProductSpace
variable {l : ℕ}

theorem construct (hp : l.Prime) :
    ∃ (G : Type) (_ : Group G), Group.ResiduallyFinite G ∧ IsPGroup l G ∧
      Group.FG G ∧ ∃ x y : G, Subgroup.closure ({x,y} : Set G) = ⊤ ∧
        2 - 1 / (2*(l:ℝ)) ≤ dim (liftPair (Z x y)) := by
  obtain ⟨M,D,hD,hcost,hb,hf,he⟩ := tower hp
  obtain ⟨G,inst,q,hq,hker,hlim,hr,hp',hfg,hgen⟩ := build_group M hb he
  refine ⟨G,inst,hr,hp',hfg,q a,q b,hgen,?_⟩
  have hF (w) (h : q w = 1) := hf w ((hker w).mp h)
  choose U hU hgood hdim using fun n => estimate (M n) (hD n)
  obtain ⟨j,r,hj,ht,h1⟩ := subseq hp M D U hD hU hgood q hq hlim hF false
  obtain ⟨k,s,hk,hs,h2⟩ := subseq hp (M ∘ j) (D ∘ j) (fun n => U (j n))
    (fun n => hD _) (fun n => hU _) (fun n => hgood _) q hq
    (fun w => hj.tendsto_atTop.eventually (hlim w))
    (fun w hw => hj.tendsto_atTop.eventually (hF w hw)) true

  refine le_trans (b:=r+s) ?_ (add_le_add h1 h2)
  apply ge_of_tendsto' ((ht.comp hk.tendsto_atTop).add hs)
  intro n
  exact (sub_le_sub_left (hcost (j (k n))) 2).trans (hdim _)

/-- The existence statement used by the dimension argument, in its real model. -/
theorem input (hp : l.Prime) : LuckOsinInput.{0} l := by
  obtain ⟨G,inst,hr,hg,_,x,y,hgen,hd⟩ := construct hp
  exact ⟨G,inst,hr,hg,x,y,canonical G,hgen,hd⟩

/-- Proposition 17, together with the quantitative generator-pair bound,
the positivity of the harmonic trace and the failure of BP₀. -/
theorem torsion_counterexample (hp : l.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      Group.ResiduallyFinite G ∧ IsPGroup l G ∧
      (∃ x y : G, Subgroup.closure ({x,y} : Set G) = ⊤ ∧
        2 - 1 / (2*(l:ℝ)) ≤ dim (liftPair (Z x y))) ∧
      0 < Burnside.betaOne G ∧ BadRegular G ∧ ¬ BPzero G := by
  obtain ⟨G,inst,hr,hg,hfg,x,y,hgen,hd⟩ := construct hp
  have hl : (2:ℝ) ≤ l := by exact_mod_cast hp.two_le
  have hp0 : 0 < (l:ℝ) := by linarith
  have hsmall : 1 / (2 * (l:ℝ)) < 1 / (l:ℝ) := one_div_lt_one_div_of_lt hp0 (by linarith)
  have hle : 1 / (l:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hl
  refine ⟨G,inst,hfg,hr,hg,⟨x,y,hgen,hd⟩,positive (a:=x) (b:=y) (by linarith),?_⟩
  exact bad_of_trace hp hg hgen (by linarith)
end GroupBetti.MW.LO
