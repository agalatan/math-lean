-- group-betti/GroupBetti/Burnside/Prime.lean
import GroupBetti.Burnside.Heat
import GroupBetti.Burnside.Rectangle
import GroupBetti.Burnside.Reduced

/-! # Finite-moment tests for groups of prime exponent -/

noncomputable section

/-! ## Prime power-map bijections -/

namespace GroupBetti.Burnside

/-- A common power inverse works on the whole group. No commutativity is used. -/
theorem bijective_pow_coprime {G : Type*} [Group G] {p i : ℕ} (hp : 1 < p)
    (hexp : ∀ g : G, g ^ p = 1) (hi : i.Coprime p) :
    Function.Bijective (fun g : G => g ^ i) := by
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hi hp
  have inv (g : G) : (g ^ i) ^ m = g := by
    rw [← pow_mul, pow_eq_pow_mod (i * m) (hexp g), hm, pow_one]
  refine ⟨Function.LeftInverse.injective (g := fun g : G => g ^ m) inv, ?_⟩
  intro g
  exact ⟨g ^ m, by simpa only [← pow_mul, Nat.mul_comm m i] using inv g⟩

theorem injective_pow_prime {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ g : G, g ^ p = 1) {i : ℕ} (hi : 0 < i) (hip : i < p) :
    Function.Injective (fun g : G => g ^ i) :=
  (bijective_pow_coprime hp.one_lt hexp
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hip)).symm).injective

end GroupBetti.Burnside

/-! Exponential norm decay for diffuse averages of a summable diagonal test vector. -/

namespace GroupBetti.Burnside
open Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E}

private theorem scalar_cut {p x ε : ℝ} {q : ℕ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hε : 0 ≤ ε) (hc : p ≤ ε ^ (q + 1)) :
    p * x ≤ p * ε + ε * x ^ (q + 1) := by
  rcases le_total x ε with h|h
  · exact (mul_le_mul_of_nonneg_left h hp).trans (le_add_of_nonneg_right (by positivity))
  · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε h q) hε
    rw [pow_succ'] at hc
    exact (mul_le_mul_of_nonneg_right (hc.trans h') hx).trans (by
      rw [mul_assoc, ← pow_succ]
      exact le_add_of_nonneg_left (by positivity))

omit [Group G] in
private theorem mean_le {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) {f : G → ℝ} {C : ℝ} (hf : ∀ g ∈ A, f g ≤ C) :
    ∑ g ∈ A, p g * f g ≤ C := by
  calc
    _ ≤ ∑ g ∈ A, p g * C :=
      sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hf g hg) (hp g hg)
    _ = _ := by rw [← sum_mul, ht, one_mul]

private theorem diagonal_bound {ξ : E} {q : ℕ} {M t : ℝ}
    (hm : ∀ F : Finset G, ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M)
    {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (hc : ∀ g ∈ A, p g ≤ (t^2)^(q+1)) {u : G → G} (hu : Function.Injective u) :
    (∑ g ∈ A, p g * ⟪π (u g) ξ, ξ⟫) ≤ (1+M) * t^2 := by
  classical
  have hh := hm (A.image u)
  rw [sum_image hu.injOn] at hh
  calc
    _ ≤ ∑ g ∈ A, (p g * t^2 + t^2 * |⟪π (u g) ξ, ξ⟫| ^ (q + 1)) :=
      sum_le_sum fun g hg => (mul_le_mul_of_nonneg_left (le_abs_self _) (hp g hg)).trans
        (scalar_cut (hp g hg) (abs_nonneg _) (sq_nonneg _) (hc g hg))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ht, ← mul_sum, add_mul, mul_comm M]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

private theorem test_bound {ξ : E} {q : ℕ} {M t : ℝ}
    (hm : ∀ F : Finset G, ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M)
    {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (ht0 : 0 ≤ t) (hc : ∀ g ∈ A, p g ≤ (t^2)^(q+1)) {u : G → G}
    (hu : Function.Injective u) :
    ‖∑ g ∈ A, p g • π (u g) ξ‖ ≤ Real.sqrt (1+M) * t := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hm0 : 0 ≤ M := by simpa using hm ∅
  rw [mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq]
  simp only [inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, ← mul_sum]
  refine mean_le hp ht fun h _ => ?_
  have hi : Function.Injective (fun g => (u h)⁻¹ * u g) :=
    (mul_right_injective (u h)⁻¹).comp hu
  have he (g : G) : ⟪π (u g) ξ, π (u h) ξ⟫ = ⟪π ((u h)⁻¹ * u g) ξ, ξ⟫ := by
    rw [← (π (u h)⁻¹).inner_map_map (π (u g) ξ) (π (u h) ξ), ← rep_mul, ← rep_mul]
    simp
  simp_rw [he]
  exact diagonal_bound hm hp ht hc hi

/-- The diagonal coefficient hypothesis gives a bound uniform over injective
transformations of a probability distribution with exponentially small collisions. -/
theorem moment_decay {ξ : E} (hξ : FiniteMoment π ξ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ) (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) → (∑ g ∈ A, p g) = 1 → (∑ g ∈ A, p g ^2) ≤ ρ^n →
      ∀ f : G → G, Function.Injective f → ‖∑ g ∈ A, p g • π (f g) ξ‖ ≤ C * r^n := by
  obtain ⟨q, hq⟩ := hξ
  let M := ∑' g : G, |⟪π g ξ, ξ⟫| ^ (q + 1)
  have hm (F : Finset G) : ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M :=
    hq.sum_le_tsum F (fun _ _ => by positivity)
  let d := 2 * ((q+1) * 2)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  obtain ⟨r, hrange, hroot⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (f := fun t : ℝ => t^d) (continuous_id.pow d).continuousOn
    (show ρ ∈ Set.Icc ((0:ℝ)^d) (1^d) by simpa [hd] using And.intro hρ hr.le)
  change r^d = ρ at hroot
  have hr0 : 0 ≤ r := hrange.1
  have hr1 : r < 1 := hrange.2.lt_of_ne (by
    intro he
    rw [he, one_pow] at hroot
    exact hr.ne hroot.symm)
  refine ⟨Real.sqrt (1 + M), r, Real.sqrt_nonneg _, hr0, hr1,
    fun n A p hp ht hs f hf => test_bound hm hp ht (pow_nonneg hr0 n) ?_ hf⟩
  intro g hg
  apply (sq_le_sq₀ (hp g hg) (by positivity)).mp
  have hg' := (single_le_sum (f := fun y => p y ^ 2)
    (fun y _ => sq_nonneg (p y)) hg).trans hs
  rwa [← pow_mul, ← pow_mul, pow_right_comm, hroot]

end GroupBetti.Burnside

/-! No assumption that the representation is regular in this module. -/

namespace GroupBetti.Burnside
open Filter Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {π : Rep G E} {b : G → E} {S : Finset G} {m : ℕ}

theorem prime_test_zero (hm : m.Prime) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (he : Expands S) (hb : Cocycle π b)
    (hh : ∑ s ∈ S, b s = 0) (a : G) {ξ : E} (hξ : FiniteMoment π ξ) :
    ⟪b a, ξ⟫ = 0 := by
  obtain ⟨ρ,hρ,hr,hd⟩ := heat_decay h1 he
  obtain ⟨L,hL,hw⟩ := diffuse_of_heat hb h1 hh hd
  obtain ⟨C,t,hC,ht,ht',hdec⟩ := moment_decay hξ hρ hr
  refine squeeze_geometric (B := ‖b a‖) (L := L) (C := C) m ht ht' ?_
  intro n
  obtain ⟨A,p,hp,hp1,hsmall,hz,hlen⟩ := hw n
  have hc := hdec n A p hp hp1 hsmall
  refine rectangle_bound hb hp hp1 hz a ξ hlen (by positivity)
    (by positivity) hm.pos (fun _ => m) (fun _ => hm.pos) (fun _ => le_rfl)
    (fun u w => split_sum hb u w (hexp _)) ?_ ?_
  · intro i hi hlt u _
    simp only [mask, ite_eq_left hlt]
    refine hc (fun z => ((a*u*z⁻¹)^i)⁻¹) ?_
    intro z y h
    exact inv_injective (mul_left_cancel (injective_pow_prime hm hexp hi hlt
      (inv_injective h)))
  · intro i hi hlt y _
    simp only [mask, ite_eq_left hlt]
    refine hc (fun u => ((a*u*y⁻¹)^i)⁻¹) ?_
    intro u v h
    exact mul_left_cancel (mul_right_cancel (injective_pow_prime hm hexp hi hlt
      (inv_injective h)))

/-- The diagonal tests can use different positive integer moments. -/
theorem prime_almostInner [CompleteSpace E] (hm : m.Prime)
    (hexp : ∀ g : G, g ^ m = 1) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S)
    (htotal : ∀ w : E, (∀ ξ, FiniteMoment π ξ → ⟪w, ξ⟫ = 0) → w = 0)
    (hb : Cocycle π b) : AlmostInner π b :=
  almostInner_of_harmonic S hsym hgen
    (fun _ hc hh a => htotal _ fun _ => prime_test_zero hm hexp h1 he hc hh a) hb

end GroupBetti.Burnside

end
