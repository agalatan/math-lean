-- Burnside5/Core/LocalRow.lean
import Burnside5.Core.LocalWitness

namespace Burnside5

/-!
Derivation of the class-two row from 25 right coset membership tests.
The remaining input is precisely Local.EndpointCheck.
-/
namespace Burnside.Local
open Subgroup Triangle
variable {G : Type*} [Group G]

private theorem translated (h : Five G) (x a : G) (r i : ℕ) :
    cj (cj a (x^(i+4*r))) (x^r) = cj a (x^i) := by
  have e : x^(i+4*r) * x^r = x^i := by
    rw [← pow_add, add_assoc, show 4*r+r = 5*r by omega, pow_add, pow_mul,
      h x, one_pow, mul_one]
  calc
    _ = cj a (x^(i+4*r) * x^r) := by unfold cj; group
    _ = _ := by rw [e]

private theorem extend_central {s : Set G} (t : G) (hc : ∀ a ∈ s, Commute t a) :
    ∀ a ∈ closure s, Commute t a := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem w hw => exact hc w hw
  | one => exact Commute.one_right _
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul_right h₂
  | inv _ _ h => exact h.inv_right

private theorem extend_cm {s : Set G} (t : G)
    (hc : ∀ a ∈ s, ∀ b ∈ closure s, Commute (cm a t) b) :
    ∀ a ∈ closure s, ∀ b ∈ closure s, Commute (cm a t) b := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem w hw => exact hc w hw
  | one =>
    intro b _
    have e : cm (1 : G) t = 1 := by unfold cm cj; group
    rw [e]
    exact Commute.one_left _
  | mul a b _ hb ha' hb' =>
    intro z hz
    rw [cm_mul_left, cj_fix (ha' b hb)]
    exact (ha' z hz).mul_left (hb' z hz)
  | inv a ha ha' =>
    intro z hz
    rw [cm_inv_left (ha' a ha)]
    exact (ha' z hz).inv_left

theorem classTwo_of_generators (s : Set G)
    (hc : ∀ a ∈ s, ∀ b ∈ s, ∀ d ∈ s, Commute (cm a b) d) :
    ∀ a ∈ closure s, ∀ b ∈ closure s, ∀ d ∈ closure s, Commute (cm a b) d := by
  intro a ha
  have ea : ∀ b ∈ s, ∀ d ∈ closure s, Commute (cm b a) d := by
    intro b hb d hd
    rw [cm_swap a b]
    exact (extend_cm b (fun u hu => extend_central _ (hc u hu b hb)) a ha d hd).inv_left
  intro b hb d hd
  rw [cm_swap b a]
  exact (extend_cm a ea b hb d hd).inv_left

theorem row_of_triples {x y : G} (h : Five G)
    (triples : ∀ i j : ℕ, triple x (Words.c x y) i j = 1) : Row.ClassTwo x y := by
  let a := Words.c x y
  let s := Set.range fun i : ℕ => cj a (x^i)
  refine ⟨closure s, subset_closure ⟨0, by simp [a, cj]⟩, ?_, ?_⟩
  · intro z hz
    induction hz using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      apply subset_closure
      refine ⟨i+1, ?_⟩
      simp only [pow_succ, cj]
      group
    | one =>
      have e : cj (1 : G) x = 1 := by unfold cj; group
      rw [e]
      exact (closure s).one_mem
    | mul u v _ _ hu hv =>
      rw [show cj (u*v) x = cj u x * cj v x by unfold cj; group]
      exact (closure s).mul_mem hu hv
    | inv u _ hu =>
      rw [show cj u⁻¹ x = (cj u x)⁻¹ by unfold cj; group]
      exact (closure s).inv_mem hu
  · apply classTwo_of_generators
    rintro _ ⟨r,rfl⟩ _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    have e := cj_comm (cm_one_iff.mp (triples (i + 4*r) (j + 4*r))) (x^r)
    rw [cj_cm, translated h, translated h] at e
    exact e

/-- Only the values of A at (x,y) and (x²,y) enter the local argument. -/
theorem local_row (check : EndpointCheck (G × W)) (h : Five G) (x y : G)
    (ha : Words.A x y = 1) (ha₂ : Words.A (x^2) y = 1) : Row.ClassTwo x y := by
  apply row_of_triples h
  apply triples_of_check check h
  · exact ha
  · have eq : (x^2)⁻¹ * (x * Words.c x y)^2 = Words.c (x^2) y := by
      unfold Words.c cm cj
      simp only [pow_two]
      group
    rw [second, eq]
    exact ha₂

end Burnside.Local

end Burnside5
