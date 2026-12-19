-- Burnside5/Core/PCClass.lean
import Burnside5.Core.PCInduction
import Burnside5.Core.Transitions
import Mathlib.GroupTheory.Nilpotent
import Burnside5.Core.SquareFinite

namespace Burnside5

/-!
Class bound from the first two columns of the HWW table.
A generator at height n+1 commutes modulo the nth upper central term
with both marked generators. Combined with generation, this puts it in
the (n+1)st upper central term. No size or uniqueness hypothesis is used.
-/
namespace Burnside.PC
open Subgroup Residual

private def ht (i : ℕ) : ℕ :=
  if i < 3 then 12 else if i < 4 then 11 else if i < 6 then 10 else
  if i < 9 then 9 else if i < 11 then 8 else if i < 15 then 7 else
  if i < 19 then 6 else if i < 23 then 5 else if i < 29 then 4 else
  if i < 32 then 3 else if i < 34 then 2 else 1

private def column (i j : ℕ) : W := entry (max i j) (min i j)

private def validHeights : Bool :=
  (List.range 35).all fun i =>
    decide (0 < ht i) && [1,2].all fun j =>
      (column i j).all fun k => decide (k < 35 ∧ ht k < ht i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem heights_correct : validHeights = true := by decide +kernel

private theorem heights (i : ℕ) (hi : i < 35) :
    0 < ht i ∧ ∀ j ∈ ([1,2] : List ℕ), ∀ k ∈ column i j, k < 35 ∧ ht k < ht i := by
  have h := heights_correct
  simp only [validHeights,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h i (List.mem_range.mpr hi)

variable {G : Type*} [Group G]

private theorem column_mem (g : ℕ → G) (m : Matches g entry) (H : Subgroup G)
    (i j : ℕ) (h : ∀ k ∈ column i j, g k ∈ H) : Burnside.cm (g i) (g j) ∈ H := by
  have hv : value g (column i j) ∈ H := by
    apply H.list_prod_mem
    intro w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    exact h k hk
  rcases lt_trichotomy j i with e | e | e
  · rw [m i j e]
    simpa only [column,max_eq_left e.le,min_eq_right e.le] using hv
  · subst j
    simp [Burnside.cm,Burnside.cj]
  · rw [show Burnside.cm (g i) (g j) = (Burnside.cm (g j) (g i))⁻¹ by unfold Burnside.cm Burnside.cj; group, m j i e]
    apply H.inv_mem
    simpa only [column,max_eq_right e.le,min_eq_left e.le] using hv

private theorem next_term {a b z : G} {n : ℕ}
    (gen : closure ({a,b} : Set G) = ⊤)
    (ha : Burnside.cm z a ∈ upperCentralSeries G n)
    (hb : Burnside.cm z b ∈ upperCentralSeries G n) :
    z ∈ upperCentralSeries G (n+1) := by
  let H := upperCentralSeries G n
  let q := QuotientGroup.mk' H
  have hq := generated_of_surjective gen q (QuotientGroup.mk'_surjective H)
  have hc (w : G) (hw : Burnside.cm z w ∈ H) : q w * q z = q z * q w := by
    apply cm_eq_one_iff.mp
    have e : q (Burnside.cm z w) = 1 := (QuotientGroup.eq_one_iff _).mpr hw
    simpa only [Burnside.cm,Burnside.cj,map_inv,map_mul] using e
  have he : q z ∈ centralizer ({q a,q b} : Set (G ⧸ H)) := by
    apply mem_centralizer_iff.mpr
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact hc _ ha
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact hc _ hb
  rw [← centralizer_closure, hq, coe_top, centralizer_univ] at he
  apply mem_upperCentralSeries_succ_iff.mpr
  intro t
  apply (QuotientGroup.eq_one_iff (N := H) _).mp
  change q _ = 1
  rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
    ← mem_center_iff.mp he (q t)]
  group

theorem Matches.class_bound {g : ℕ → G} (m : Matches g entry)
    (gen : closure ({g 1,g 2} : Set G) = ⊤) :
    (⊤ : Subgroup G).lowerCentralSeries 12 = ⊥ := by
  have main (n : ℕ) (i : ℕ) (hi : i < 35) (hn : ht i ≤ n) :
      g i ∈ upperCentralSeries G n := by
    induction n generalizing i with
    | zero => exact False.elim ((Nat.not_le_of_lt (heights i hi).1) hn)
    | succ n ih =>
      have t (j : ℕ) (hj : j ∈ ([1,2] : List ℕ)) :
          Burnside.cm (g i) (g j) ∈ upperCentralSeries G n := by
        apply column_mem g m
        intro k hk
        obtain ⟨hb,hl⟩ := (heights i hi).2 j hj k hk
        exact ih k hb (Nat.le_of_lt_succ (lt_of_lt_of_le hl hn))
      exact next_term gen (t 1 (by decide)) (t 2 (by decide))
  apply lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr
  exact top_of_contains_pair gen _ (main 12 1 (by decide) (by decide))
    (main 12 2 (by decide) (by decide))

theorem Good.class_bound {D : Type} [Group D] {x y : D}
    (h : Good D x y) (gen : closure ({x,y} : Set D) = ⊤) :
    (⊤ : Subgroup D).lowerCentralSeries 12 = ⊥ := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := h
  exact m.class_bound gen

/-- In a finitely generated torsion group every lower central term has
finite index, since it contains the corresponding derived term. -/
theorem lower_finite_index [Group.FG G] (five : Five G) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).FiniteIndex := by
  have hd := Square.derived_finiteIndex (torsion_of_five five) n
  apply finiteIndex_of_le (H := Subgroup.derivedSeries G n)
  clear hd
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero, lowerCentralSeries_zero]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, lowerCentralSeries_succ]
    exact commutator_mono ih le_top

private theorem to_ker (n : ℕ) (H : Subgroup G) [H.Normal]
    (h : (⊤ : Subgroup (G ⧸ H)).lowerCentralSeries n = ⊥) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ H := by
  have e : ((⊤ : Subgroup G).lowerCentralSeries n).map (QuotientGroup.mk' H) = ⊥ := by
    rw [map_lowerCentralSeries, Subgroup.map_top,
      MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact h
  simpa only [QuotientGroup.ker_mk'] using (Subgroup.map_eq_bot_iff _).mp e

/-- Step suffices to bound the nilpotency class of every finite 2-generator
quotient. In Mathlib index 12 denotes γ₁₃. -/
theorem residual_eq_of_step (step : Step) {D : Type} [Group D] {x y : D}
    (five : Five D) (gen : closure ({x,y} : Set D) = ⊤) :
    K D = (⊤ : Subgroup D).lowerCentralSeries 12 := by
  have : Group.FG D := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have h := lower_finite_index five 12
  apply le_antisymm (K_le _)
  intro w hw
  apply mem_K_iff_normal.mpr
  intro H _ _
  let q := QuotientGroup.mk' H
  have sur := QuotientGroup.mk'_surjective H
  have m := Good.of_finite step (D ⧸ H) (five_of_surjective five q sur) (q x) (q y)
  exact to_ker 12 H (m.class_bound (generated_of_surjective gen q sur)) hw

open Free

theorem residual_eq_of_HWW (hyp : HWW) :
    K B = (⊤ : Subgroup B).lowerCentralSeries 12 := by
  obtain ⟨g,gx,gy,m⟩ := hyp
  have gen : closure ({g 1,g 2} : Set (B ⧸ K B)) = ⊤ := by
    rw [gx,gy]
    exact generated_of_surjective generated _ (QuotientGroup.mk'_surjective _)
  have := lower_finite_index five 12
  exact le_antisymm (K_le _) (to_ker 12 (K B) (m.class_bound gen))

/-- A class bound on the free finite-residual quotient controls every
2-generator group in the variety, in any universe. -/
theorem residual_eq_of_free {x y : G} {n : ℕ}
    (h : K B = (⊤ : Subgroup B).lowerCentralSeries n)
    (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    K G = (⊤ : Subgroup G).lowerCentralSeries n := by
  let f := Free.lift five x y
  have sur : f.range = ⊤ := (Free.range_lift five x y).trans gen
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have hi := lower_finite_index five n
  apply le_antisymm (K_le _)
  have he : (K B).map f ≤ K G := map_le_iff_le_comap.mpr (K_le_comap f)
  rwa [h,map_lowerCentralSeries,Subgroup.map_top,sur] at he

/-- After reaching the residual, all remaining terms coincide with it. -/
theorem stabilized [Group.FG G] {n : ℕ}
    (h : K G = (⊤ : Subgroup G).lowerCentralSeries n) (five : Five G)
    {k : ℕ} (hk : n ≤ k) : K G = (⊤ : Subgroup G).lowerCentralSeries k := by
  have hi := lower_finite_index five k
  apply le_antisymm (K_le _)
  rw [h]
  exact lowerCentralSeries_antitone _ hk

end Burnside.PC

end Burnside5
