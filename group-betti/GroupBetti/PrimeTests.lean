-- group-betti/GroupBetti/PrimeTests.lean
import GroupBetti.Hilbert.RectangleAverage
import GroupBetti.MultiplicityVanishing
import GroupBetti.FolnerCriterion

/-! # Prime-exponent cocycle vanishing from summable diagonal moments

On any group of prime exponent `m`, each nontrivial power map `g ↦ g^i`
(`0 < i < m`) is bijective. Combining this injectivity with diffuse walk
samples on a nonamenable finitely generated group kills `⟪b a, ξ⟫` for every
harmonic cocycle `b` and every vector `ξ` whose diagonal matrix coefficient
`g ↦ ⟪π g ξ, ξ⟫` belongs to `ℓ^{q+1}(G)` for some `q : ℕ`. A total family of
such vectors (with exponents allowed to vary with `ξ`) therefore forces
`ReducedH1 π` to vanish. -/

noncomputable section

namespace GroupBetti.Hilbert
open Finset Filter
open scoped RealInnerProductSpace Pointwise

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E}

/-- A vector has a finite diagonal matrix-coefficient moment if `g ↦ |⟪π g ξ, ξ⟫|^{q+1}`
is summable for some integer `q ≥ 0`. -/
def FiniteMoment (π : Rep G E) (ξ : E) : Prop :=
  ∃ q : ℕ, Summable fun g : G ↦ |⟪π g ξ, ξ⟫| ^ (q + 1)

/-- On a group of exponent `p > 1`, every power map `g ↦ g^i` with `gcd(i, p) = 1`
is bijective, with inverse `g ↦ g^m` where `i * m ≡ 1 (mod p)`. -/
theorem bijective_pow_coprime {p i : ℕ} (hp : 1 < p)
    (hexp : ∀ g : G, g ^ p = 1) (hi : i.Coprime p) :
    Function.Bijective (fun g : G ↦ g ^ i) := by
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hi hp
  have inv (g : G) : (g ^ i) ^ m = g := by
    rw [← pow_mul, pow_eq_pow_mod (i * m) (hexp g), hm, pow_one]
  refine ⟨Function.LeftInverse.injective (g := fun g : G ↦ g ^ m) inv, ?_⟩
  intro g
  exact ⟨g ^ m, by simpa only [← pow_mul, Nat.mul_comm m i] using inv g⟩

private theorem injective_pow_prime {p : ℕ} (hp : p.Prime)
    (hexp : ∀ g : G, g ^ p = 1) {i : ℕ} (hi : 0 < i) (hip : i < p) :
    Function.Injective (fun g : G ↦ g ^ i) :=
  (bijective_pow_coprime hp.one_lt hexp
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hip)).symm).injective

private theorem scalar_cut {p x ε : ℝ} {q : ℕ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hε : 0 ≤ ε) (hc : p ≤ ε ^ (q + 1)) :
    p * x ≤ p * ε + ε * x ^ (q + 1) := by
  rcases le_total x ε with h | h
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
      sum_le_sum fun g hg ↦ mul_le_mul_of_nonneg_left (hf g hg) (hp g hg)
    _ = _ := by rw [← sum_mul, ht, one_mul]

private theorem diagonal_bound {ξ : E} {q : ℕ} {M t : ℝ}
    (hm : ∀ F : Finset G, ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M)
    {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (hc : ∀ g ∈ A, p g ≤ (t ^ 2) ^ (q + 1)) {u : G → G} (hu : Function.Injective u) :
    (∑ g ∈ A, p g * ⟪π (u g) ξ, ξ⟫) ≤ (1 + M) * t ^ 2 := by
  classical
  have hh := hm (A.image u)
  rw [sum_image hu.injOn] at hh
  calc
    _ ≤ ∑ g ∈ A, (p g * t ^ 2 + t ^ 2 * |⟪π (u g) ξ, ξ⟫| ^ (q + 1)) :=
      sum_le_sum fun g hg ↦ (mul_le_mul_of_nonneg_left (le_abs_self _) (hp g hg)).trans
        (scalar_cut (hp g hg) (abs_nonneg _) (sq_nonneg _) (hc g hg))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ht, ← mul_sum, add_mul, mul_comm M]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

private theorem test_bound {ξ : E} {q : ℕ} {M t : ℝ}
    (hm : ∀ F : Finset G, ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M)
    {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (ht0 : 0 ≤ t) (hc : ∀ g ∈ A, p g ≤ (t ^ 2) ^ (q + 1)) {u : G → G}
    (hu : Function.Injective u) :
    ‖∑ g ∈ A, p g • π (u g) ξ‖ ≤ Real.sqrt (1 + M) * t := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hm0 : 0 ≤ M := by simpa using hm ∅
  rw [mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq]
  simp only [inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, ← mul_sum]
  refine mean_le hp ht fun h _ ↦ ?_
  have hi : Function.Injective (fun g ↦ (u h)⁻¹ * u g) :=
    (mul_right_injective (u h)⁻¹).comp hu
  have he (g : G) : ⟪π (u g) ξ, π (u h) ξ⟫ = ⟪π ((u h)⁻¹ * u g) ξ, ξ⟫ := by
    rw [← (π (u h)⁻¹).inner_map_map (π (u g) ξ) (π (u h) ξ), ← rep_mul, ← rep_mul]
    simp
  simp_rw [he]
  exact diagonal_bound hm hp ht hc hi

private theorem moment_decay {ξ : E} (hξ : FiniteMoment π ξ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ) (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) → (∑ g ∈ A, p g) = 1 → (∑ g ∈ A, p g ^ 2) ≤ ρ ^ n →
      ∀ f : G → G, Function.Injective f → ‖∑ g ∈ A, p g • π (f g) ξ‖ ≤ C * r ^ n := by
  obtain ⟨q, hq⟩ := hξ
  let M := ∑' g : G, |⟪π g ξ, ξ⟫| ^ (q + 1)
  have hm (F : Finset G) : ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M :=
    hq.sum_le_tsum F fun _ _ ↦ by positivity
  let d := 2 * ((q + 1) * 2)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  obtain ⟨r, hrange, hroot⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (f := fun t : ℝ ↦ t ^ d) (continuous_id.pow d).continuousOn
    (show ρ ∈ Set.Icc ((0 : ℝ) ^ d) (1 ^ d) by simpa [hd] using And.intro hρ hr.le)
  change r ^ d = ρ at hroot
  have hr0 : 0 ≤ r := hrange.1
  have hr1 : r < 1 := hrange.2.lt_of_ne fun he ↦ by
    rw [he, one_pow] at hroot
    exact hr.ne hroot.symm
  refine ⟨Real.sqrt (1 + M), r, Real.sqrt_nonneg _, hr0, hr1,
    fun n A p hp ht hs f hf ↦ test_bound hm hp ht (pow_nonneg hr0 n) ?_ hf⟩
  intro g hg
  apply (sq_le_sq₀ (hp g hg) (by positivity)).mp
  have hg' := (single_le_sum (f := fun y ↦ p y ^ 2)
    (fun y _ ↦ sq_nonneg (p y)) hg).trans hs
  rwa [← pow_mul, ← pow_mul, pow_right_comm, hroot]

private theorem prime_test_zero [DecidableEq G] {S : Finset G} {m : ℕ}
    (hm : m.Prime) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (he : Expands S) (hb : Cocycle π b)
    (hh : ∑ s ∈ S, b s = 0) (a : G) {ξ : E} (hξ : FiniteMoment π ξ) :
    ⟪b a, ξ⟫ = 0 := by
  obtain ⟨ρ, hρ, hr, hd⟩ := heat_decay h1 he
  obtain ⟨L, hL, hw⟩ := diffuse_of_heat hb h1 hh hd
  obtain ⟨C, t, hC, ht, ht', hdec⟩ := moment_decay hξ hρ hr
  refine squeeze_geometric (B := ‖b a‖) (L := L) (C := C) m ht ht' ?_
  intro n
  obtain ⟨A, p, hp, hp1, hsmall, hz, hlen⟩ := hw n
  have hc := hdec n A p hp hp1 hsmall
  refine rectangle_bound hb hp hp1 hz a ξ hlen (by positivity) (by positivity) hm.pos hexp ?_ ?_
  · intro i hi hlt u _
    refine hc (fun z ↦ ((a * u * z⁻¹) ^ i)⁻¹) fun z y h ↦ ?_
    exact inv_injective (mul_left_cancel (injective_pow_prime hm hexp hi hlt (inv_injective h)))
  · intro i hi hlt y _
    refine hc (fun u ↦ ((a * u * y⁻¹) ^ i)⁻¹) fun u v h ↦ ?_
    exact mul_left_cancel (mul_right_cancel (injective_pow_prime hm hexp hi hlt (inv_injective h)))

/-- On a group of prime exponent `m` with an expanding symmetric finite generating
set, a total set of finite-moment vectors forces every cocycle to be almost inner. -/
theorem prime_almostInner [DecidableEq G] [CompleteSpace E] {S : Finset G} {m : ℕ}
    (hm : m.Prime) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S)
    (htotal : ∀ w : E, (∀ ξ, FiniteMoment π ξ → ⟪w, ξ⟫ = 0) → w = 0)
    (hb : Cocycle π b) : AlmostInner π b :=
  almostInner_of_harmonic S hsym hgen
    (fun _ hc hh a ↦ htotal _ fun _ ↦ prime_test_zero hm hexp h1 he hc hh a) hb

end GroupBetti.Hilbert

namespace GroupBetti.MW
open Hilbert Finset HeatTransfer
open scoped RealInnerProductSpace Pointwise

/-- Every nonamenable finitely generated group of prime exponent `m` has vanishing
reduced first cohomology in any complete orthogonal representation `π` possessing
a total family of summable diagonal-moment vectors. -/
theorem prime_exponent_reduced_zero {G E : Type*} [Group G] [Group.FG G] [DecidableEq G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : m.Prime) (hexp : ∀ g : G, g ^ m = 1) (hna : Nonamenable G)
    (π : Rep G E) (htotal : ∀ w : E, (∀ ξ, FiniteMoment π ξ → ⟪w, ξ⟫ = 0) → w = 0) :
    Subsingleton (ReducedH1 π) := by
  obtain ⟨T, ht⟩ := hna
  obtain ⟨S, h1, hsym, hgen⟩ := exists_symmetric_generators G
  obtain ⟨len, _, _, _, hl⟩ := word_length_power h1 hsym hgen
  have he : Expands S := expansion_transfer h1 ht (n := T.sup len) fun x hx ↦
    pow_subset_pow_right h1 (le_sup (f := len) hx) (hl x)
  exact reducedH1_zero fun _ hb ↦ prime_almostInner hm hexp h1 hsym hgen he htotal hb

end GroupBetti.MW
