-- BurnsideCocycles/Bridge.lean
import BurnsideCocycles.Walk
import BurnsideCocycles.Orbit

/-! Pushforward of the group walk under the conjugation action. -/
noncomputable section
namespace Burnside

open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

omit [DecidableEq G] in
private theorem conj_iff (s u h t : G) :
    (s * u) * h * (s * u)⁻¹ = t ↔ u * h * u⁻¹ = s⁻¹ * t * s := by
  constructor
  · intro he
    rw [← he]
    simp [mul_assoc]
  · intro he
    rw [show (s * u) * h * (s * u)⁻¹ = s * (u * h * u⁻¹) * s⁻¹ by simp [mul_assoc], he]
    simp [mul_assoc]

/-- Equality of the conjugation-walk atom and the total mass of a centralizer coset. -/
theorem walk_conjugation (S : Finset G) (n : ℕ) (h t : G) :
    (∑ u ∈ S^n, if u*h*u⁻¹=t then ((walk S)^[n] deltaOne) u else 0) =
      ((conjWalk S)^[n] (deltaAt h)) t := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero]
    change (∑ u ∈ ({1} : Finset G), _) = _
    simp [deltaOne, deltaAt, eq_comm]
  | succ n ih =>
    have hv := walk_expectation_succ S n (fun u => if u*h*u⁻¹=t then (1:ℝ) else 0)
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, conj_iff] at hv
    rw [hv, Function.iterate_succ_apply', conjWalk, div_eq_inv_mul]
    simp_rw [ih]

private theorem conjugation_support (S : Finset G) (n : ℕ) (h : G) :
    Function.support (fun y => (((conjWalk S)^[n] (deltaAt h)) y)^2) ⊆
      ↑((S^n).image (fun u => u*h*u⁻¹)) := by
  rw [Function.support_pow _ (by decide : 2 ≠ 0)]
  intro t ht
  by_contra hn
  apply ht
  rw [← walk_conjugation]
  exact sum_eq_zero fun u hu => ite_eq_right (fun he =>
    hn (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, he⟩)))


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E}

/-- A centered law of linearly bounded displacements, assigning exponentially
small mass to every coset of an infinite-index centralizer. -/
theorem diffuse_of_conj_heat (hb : Cocycle π b) (h1 : (1:G) ∈ S)
    (hmean : ∑ s ∈ S, b s = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hd : ∀ h : G, (Set.range (fun z : G => z*h*z⁻¹)).Infinite → ∀ n : ℕ,
      (∑ᶠ y : G, (((conjWalk S)^[n] (deltaAt h)) y)^2) ≤ ρ^n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∃ (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) ∧ (∑ g ∈ A, p g) = 1 ∧
      (∀ h : G, (Set.range (fun z : G => z*h*z⁻¹)).Infinite → ∀ t : G,
        ∑ u ∈ A, (if u*h*u⁻¹=t then p u else 0) ≤ r^n) ∧
      (∑ g ∈ A, p g • b g) = 0 ∧ (∀ g ∈ A, ‖b g‖ ≤ (n:ℝ) * L) := by
  have hS : S.Nonempty := ⟨1, h1⟩
  obtain ⟨s, _, hs⟩ := S.exists_max_image (fun x => ‖b x‖) hS
  have hlt : Real.sqrt ρ < 1 := (Real.sqrt_lt hρ zero_le_one).mpr (by simpa using hr)
  refine ⟨Real.sqrt ρ, Real.sqrt_nonneg _, hlt, ‖b s‖, norm_nonneg _, fun n =>
    ⟨S ^ n, (walk S)^[n] deltaOne, fun g _ => walk_nonnegative S n g, walk_total hS n, ?_,
      walk_mean hb hS hmean n, norm_le_length hb hs n⟩⟩
  intro h hh t
  have ht : 0 ≤ ∑ u ∈ S^n, (if u*h*u⁻¹=t then ((walk S)^[n] deltaOne) u else 0) :=
    sum_nonneg fun u _ => by split <;> first | exact walk_nonnegative S n u | exact le_rfl
  apply (sq_le_sq₀ ht (by positivity)).mp
  rw [walk_conjugation, pow_right_comm, Real.sq_sqrt hρ]
  let F := (S^n).image (fun u => u*h*u⁻¹)
  have hc := hd h hh n
  have hsub : Function.support (fun y => (((conjWalk S)^[n] (deltaAt h)) y)^2) ⊆
      ↑(insert t F) :=
    (conjugation_support S n h).trans (Finset.coe_subset.mpr (Finset.subset_insert t F))
  rw [finsum_eq_sum_of_support_subset _ hsub] at hc
  exact (single_le_sum (f := fun y => (((conjWalk S)^[n] (deltaAt h)) y)^2)
    (fun y _ => sq_nonneg _) (mem_insert_self t F)).trans hc

end Burnside

