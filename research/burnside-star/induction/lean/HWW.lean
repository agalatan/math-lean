-- codex-2f29
import Cores
import Burnside5.Core.PCStep
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Compare the actual Star test word with the Havas–Wall–Wamsley collector.
This file uses native_decide. The abstract induction does not import it. -/
namespace Star
open Burnside5.Burnside

private def indices : Bool × Bool → PC.W
  | (false, true) => [1]
  | (true, true) => [2]
  | (false, false) => [1,1,1,1]
  | (true, false) => [2,2,2,2]

private theorem collected :
    PC.collect PC.entry 350000000 [] (test.toWord.flatMap indices) = [] := by
  native_decide

private theorem read {G : Type} [Group G] (h : Five G) (g : ℕ → G) (ρ : F →* G)
    (h₁ : ρ (FreeGroup.of false) = g 1) (h₂ : ρ (FreeGroup.of true) = g 2)
    (w : List (Bool × Bool)) :
    ρ (FreeGroup.mk w) = PC.value g (w.flatMap indices) := by
  have inv (x : G) : x⁻¹ = x * (x * (x * x)) := by
    calc
      x⁻¹ = x⁻¹ * x^5 := by rw [h, mul_one]
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, inv_mul_cancel_left, mul_assoc]
  induction w with
  | nil => exact map_one ρ
  | cons c w ih =>
    change ρ (FreeGroup.mk [c] * FreeGroup.mk w) = _
    rw [map_mul, List.flatMap_cons, PC.vcat, ih]
    congr 1
    rcases c with ⟨i,s⟩
    cases s
    · change ρ ((FreeGroup.of i)⁻¹) = _
      cases i <;> simp [indices, PC.value, inv, h₁, h₂]
    · change ρ (FreeGroup.of i) = _
      cases i <;> simp [indices, PC.value, h₁, h₂]

/-- Every homomorphism to a finite group of exponent dividing five kills the test. -/
theorem finite_law {G : Type} [Group G] [Finite G] (h : Five G) (ρ : F →* G) :
    ρ test = 1 := by
  obtain ⟨g, h₁, h₂, _, _, m⟩ := PC.Good.of_finite PC.step G h
    (ρ (FreeGroup.of false)) (ρ (FreeGroup.of true))
  have e := congrArg (PC.value g) collected
  rw [PC.collect_ok h m, List.reverse_nil, show PC.value g [] = 1 by rfl, one_mul] at e
  have v := read h g ρ h₁.symm h₂.symm test.toWord
  rw [FreeGroup.mk_toWord] at v
  exact v.trans e

theorem finite_comparison (fin : Finite B) : π test = 1 := by
  let _ : Finite B := fin
  exact finite_law (G := B) Burnside5.Burnside.Free.five π

variable {G : Type} [Group G] {D : Subgroup G} {E : Charge D k} {M : Mark D E}

theorem infinite_of_star (ρ : F →* G) (marked : Identifies ρ M) (T : Tower M)
    (allPowers : ∀ x : G, x ^ 5 ∈ D) (cover : Covered T) : Infinite B :=
  infinite_of_cover ρ marked T allPowers cover finite_comparison

theorem infinite_of_drop (ρ : F →* G) (marked : Identifies ρ M) (len : G → ℕ)
    (a : M.a ∈ M.chart.K) (b : M.b ∈ M.chart.K) (c : M.c ∈ M.chart.K) (d : M.d ∈ M.chart.K)
    (drop : Drop len M.chart.X M.chart.Y) : Infinite B :=
  not_finite_iff_infinite.mp fun fin =>
    test_survives_drop len ρ marked a b c d drop (finite_comparison fin)

end Star
