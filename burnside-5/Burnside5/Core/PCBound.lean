-- Burnside5/Core/PCBound.lean
import Burnside5.Core.PCInduction

namespace Burnside5

/-!
The triangular table gives a uniform bound of 5^34 on the orders of finite
two-generated quotients. The maximum is attained by a quotient whose kernel
is exactly the finite residual.
-/
namespace Burnside.PC
open Subgroup

private def triangular : Bool :=
  (List.range 35).all fun a =>
    (List.range a).all fun b => (entry a b).all fun k => decide (b < k)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem triangular_correct : triangular = true := by decide +kernel

private theorem later {a b k : ℕ} (ha : a < 35) (hb : b < a)
    (hk : k ∈ entry a b) : b < k := by
  have t := triangular_correct
  simp only [triangular, List.all_eq_true, List.mem_range, decide_eq_true_eq] at t
  exact t a ha b hb k hk

variable {G : Type} [Group G]

private def tailGroup (g : ℕ → G) (i : ℕ) : Subgroup G :=
  closure (g '' Set.Ici i)

private theorem generator (g : ℕ → G) {i j : ℕ} (h : i ≤ j) :
    g j ∈ tailGroup g i :=
  subset_closure ⟨j,h,rfl⟩

private theorem nested (g : ℕ → G) (i : ℕ) :
    tailGroup g (i+1) ≤ tailGroup g i :=
  closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ i)))

private theorem preserves_tail {g : ℕ → G} (pad : ∀ i, 34 < i → g i = 1)
    (m : Matches g entry) (i : ℕ) {u : G} (hu : u ∈ tailGroup g (i+1)) :
    Burnside.cj u (g i) ∈ tailGroup g (i+1) := by
  unfold tailGroup at hu
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨j,hj,rfl⟩ := hu
    change i < j at hj
    by_cases h : j < 35
    · have hword (w : W) (hw : ∀ k ∈ w, i < k) : value g w ∈ tailGroup g (i+1) := by
        induction w with
        | nil => exact (tailGroup g (i+1)).one_mem
        | cons a t ih =>
          rw [vcons]
          exact (tailGroup g (i+1)).mul_mem (generator g (hw a (by simp)))
            (ih (fun k hk => hw k (List.mem_cons_of_mem _ hk)))
      rw [show Burnside.cj (g j) (g i) = g j * Burnside.cm (g j) (g i) by simp [Burnside.cm], m j i hj]
      exact (tailGroup g (i+1)).mul_mem (generator g hj)
        (hword _ (fun _ hk => later h hj hk))
    · rw [pad j (by omega)]
      simp [Burnside.cj]
  | one => simp [Burnside.cj]
  | mul u v _ _ hu hv =>
    rw [show Burnside.cj (u*v) (g i) = Burnside.cj u (g i) * Burnside.cj v (g i) by unfold Burnside.cj; group]
    exact (tailGroup g (i+1)).mul_mem hu hv
  | inv u _ hu =>
    rw [show Burnside.cj u⁻¹ (g i) = (Burnside.cj u (g i))⁻¹ by unfold Burnside.cj; group]
    exact (tailGroup g (i+1)).inv_mem hu

private theorem coset_form {g : ℕ → G} (five : Five G)
    (pad : ∀ i, 34 < i → g i = 1) (m : Matches g entry) (i : ℕ)
    {u : G} (hu : u ∈ tailGroup g i) :
    ∃ k : ℕ, (g i ^ k)⁻¹ * u ∈ tailGroup g (i+1) := by
  have shift (j : ℕ) (hj : i < j) (k : ℕ) :
      Burnside.cj (g j) (g i ^ k) ∈ tailGroup g (i+1) := by
    induction k with
    | zero => simpa [Burnside.cj] using generator g (i := i+1) hj
    | succ k ih =>
      rw [pow_succ, show Burnside.cj (g j) (g i ^ k * g i) =
          Burnside.cj (Burnside.cj (g j) (g i ^ k)) (g i) by unfold Burnside.cj; group]
      exact preserves_tail pad m i ih
  unfold tailGroup at hu
  induction hu using Subgroup.closure_induction_left with
  | one => exact ⟨0,by simp⟩
  | mul_left z hz u _ ih =>
    obtain ⟨j,hj,rfl⟩ := hz
    obtain ⟨k,hk⟩ := ih
    rcases (show i ≤ j from hj).eq_or_lt with rfl | lt
    · exact ⟨k+1,by rw [pow_succ', mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact hk⟩
    · refine ⟨k, ?_⟩
      convert (tailGroup g (i+1)).mul_mem (shift j lt k) hk using 1
      unfold Burnside.cj; group
  | inv_mul_cancel z hz u _ ih =>
    obtain ⟨j,hj,rfl⟩ := hz
    obtain ⟨k,hk⟩ := ih
    rcases (show i ≤ j from hj).eq_or_lt with rfl | lt
    · refine ⟨4+k, ?_⟩
      have hinv : g i ^ 4 = (g i)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ]; exact five _)
      rw [pow_add, hinv, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact hk
    · refine ⟨k, ?_⟩
      convert (tailGroup g (i+1)).mul_mem ((tailGroup g (i+1)).inv_mem (shift j lt k)) hk using 1
      unfold Burnside.cj; group

private theorem index_step {g : ℕ → G} (five : Five G)
    (pad : ∀ i, 34 < i → g i = 1) (m : Matches g entry) (i : ℕ) :
    (tailGroup g (i+1)).IsFiniteRelIndex (tailGroup g i) ∧
    (tailGroup g (i+1)).relIndex (tailGroup g i) ≤ 5 := by
  let A := tailGroup g (i+1)
  let B := tailGroup g i
  have hg : g i ∈ B := generator g le_rfl
  let r (k : Fin 5) : B := ⟨g i ^ k.val, B.pow_mem hg k.val⟩
  have sur : Function.Surjective (fun k : Fin 5 => (↑(r k) : B ⧸ A.subgroupOf B)) := by
    intro z
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨k,hk⟩ := coset_form five pad m i u.property
    have ep : g i ^ (k % 5) = g i ^ k := by
      calc
        _ = g i ^ (k % 5 + 5 * (k / 5)) := by rw [pow_add,pow_mul,five,one_pow,mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    refine ⟨⟨k%5,Nat.mod_lt _ (by decide)⟩, QuotientGroup.eq.mpr ?_⟩
    change (g i ^ (k%5))⁻¹ * u.val ∈ A
    rw [ep]
    exact hk
  refine ⟨isFiniteRelIndex_iff_finiteIndex.mpr
    (finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective _ sur)), ?_⟩
  change (A.subgroupOf B).index ≤ 5
  rw [index_eq_card]
  simpa using Nat.card_le_card_of_surjective _ sur

/-- A marking and generation imply the cardinal bound, without any
independence or uniqueness of collected words. -/
theorem Good.size {x y : G} (h : Good G x y) (five : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) : Finite G ∧ Nat.card G ≤ 5 ^ 34 := by
  obtain ⟨g,rfl,rfl,_,pad,m⟩ := h
  have start : tailGroup g 1 = ⊤ := by
    apply top_unique
    rw [← gen]
    apply (closure_le _).mpr
    intro z hz
    rcases (show z = g 1 ∨ z = g 2 by simpa using hz) with rfl|rfl
    · exact generator g le_rfl
    · exact generator g (by decide)
  have last : tailGroup g 35 = ⊥ := by
    apply bot_unique
    apply (closure_le _).mpr
    rintro z ⟨j,hj,rfl⟩
    exact mem_bot.mpr (pad j hj)
  have idx (n : ℕ) : (tailGroup g (n+1)).FiniteIndex ∧
      (tailGroup g (n+1)).index ≤ 5^n := by
    induction n with
    | zero => rw [start,index_top,pow_zero]; exact ⟨inferInstance,le_rfl⟩
    | succ n ih =>
      obtain ⟨fin,le⟩ := index_step five pad m (n+1)
      refine ⟨isFiniteRelIndex_top_iff.mp (fin.trans (isFiniteRelIndex_top_iff.mpr ih.1)), ?_⟩
      rw [← relIndex_mul_index (nested g (n+1)), pow_succ']
      exact Nat.mul_le_mul le ih.2
  rw [← finiteIndex_bot_iff, ← index_bot, ← last]
  exact idx 34

open Residual

/-- Uniform order bound for every finite quotient of the marked group. -/
theorem finite_quotient_bound_of_step (step : Step) {x y : G} (five : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)] :
    Nat.card (G ⧸ H) ≤ 5^34 := by
  let f := QuotientGroup.mk' H
  have sur := QuotientGroup.mk'_surjective H
  have h := five_of_surjective five f sur
  exact ((Good.of_finite step (G ⧸ H) h (f x) (f y)).size h
    (generated_of_surjective gen f sur)).2

/-- The order bound applies to the quotient by the finite residual itself. -/
theorem residual_bound_of_step (step : Step) {x y : G} (five : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) :
    (K G).FiniteIndex ∧ (K G).index ≤ 5^34 := by
  have h := finiteIndex_of_finite_quotient_bound (5^34)
    (finite_quotient_bound_of_step step five gen)
  exact ⟨h,by rw [index_eq_card]; exact finite_quotient_bound_of_step step five gen (K G)⟩

open Free

/-- Recover the marked-table statement using only central lifting. -/
theorem hww_of_step (step : Step) : HWW := by
  have := (residual_bound_of_step step five generated).1
  let f := QuotientGroup.mk' (K B)
  have h := five_of_surjective five f (QuotientGroup.mk'_surjective _)
  obtain ⟨g,gx,gy,_,_,m⟩ := Good.of_finite step (B ⧸ K B) h (f x) (f y)
  exact ⟨g,gx,gy,m⟩

end Burnside.PC

end Burnside5
