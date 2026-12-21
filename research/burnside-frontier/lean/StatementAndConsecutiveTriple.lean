-- gemini-6135, #259
import DecagonPotentialsAndSyllableFiltration
import StatementAndAdjacency

/-!
Machine-checked Lean 4 formalization for `research/burnside-frontier` (#259, Refs #229), building
on `StatementAndAdjacency.lean` (`BF20`, pure Mathlib) and `DecagonPotentialsAndSyllableFiltration`
(`0` `sorry`, `0` `native_decide`, `0` warnings, standard axioms only):

1. **Five-Retraction `Y₄ → G₂⁵` Descent & Universal Vanishing of the Length-20 Pentagon Commutator
   `W₂₀ = [S₁, R₋₁]` (`g4_retraction_kills_equal_step_four_letter`,
   `g4_retraction_kills_opposite_step_four_letter`, `g4_retraction_s1_and_rm1_images`,
   `g4_five_retractions_kill_pentagon_commutator`, `BF22`):**
   - Proves across all five cyclic shifts `j : Fin 5` that `decagonRetract x y`
     (`(x, y, y⁻¹, x⁻¹, 1)`) kills all rewritten `G₄` root laws (`|r| ≤ 4`) whenever
     `x⁵ = y⁵ = (x y)⁵ = (x y⁻¹)⁵ = 1`, evaluates `(S₁, R₋₁)` explicitly at all five shifts
     (including `π₃(S₁) = (y⁻¹ x²)⁵` and `π₂(R₋₁) = x⁻¹ (y² x⁻²)⁵ x`), and proves
     `W₂₀ = [S₁, R₋₁] ↦ 1` at all five shifts.

2. **Two-Edge-Arc Bass–Serre `G₂` Euler Bound, 42-Vertex Core `Γ_*`, Stronger 4-Step Decagon
   Closure, and 3-to-7 Active Splice Closing `DS12` Consecutive-Triple Freeness
   (`g2_no_trivalent_vertex`, `g2_interior_vertex_three_excess_ge_two`,
   `g2_suppressed_block_three_score_ge_ten`, `g2_open_endblock_three_score_ge_nine`,
   `noThreeConsecutiveZeros_score_le_two`, `g2_endblock_forces_three_zero_run`,
   `gammaStar_deterministic_and_active`, `gammaStar_f3_potentials_consistent`,
   `gammaStar_all_four_step_decagon_paths_closed`,
   `gammaStar_three_active_steps_extend_and_splice`, `BF21`):**
   - Proves `±1 ± 1 ± 1 ≠ 0` in `ZMod 5` (no trivalent interior vertices in `G₂`, so `3 d - 10 ≥ 2`
     at every interior vertex), and under the exact Bass–Serre suppressed-diagram equations allowing
     internal arcs of length `1` and `2` (`F = 1 + I - V`, `10 F = B + 4 I - 2 J`,
     `∑_{int} d + ∑_∂ k = 2 I`), proves `B - 3 ∑ k ≥ 10` on any closed block and `∑ (1 - 3 k) ≥ 9`
     on any open end-block boundary walk.
   - Proves `∑ (1 - 3 k) ≤ 2` on every list `ks : List ℕ` with no three consecutive zeros, forcing
     every suppressed `G₂` end-block open boundary walk to contain three consecutive `k = 0` turns.
   - Kernel-checks (`decide`) on the 42-vertex core `Γ_*` (`18` active vertices, `F₃` potentials
     tracing `u₀, u₁, u₂ ↦ a, b, c` and `[]` on all `12` 5-cycles) that **every 4-step** alternating
     decagon walk in `Γ_*` closes at length `10` with trivial `F₃`-holonomy `[]`, and that every
     3-step alternating decagon walk between active vertices extends to a 4th step and splices to
     its complementary 7-step reverse decagon walk with identical endpoint and `F₃`-holonomy.
-/

namespace BurnsideFrontier

/-! ## Section 1: Five-Retraction `Y₄ → G₂⁵` Laws & Vanishing of `W₂₀ = [S₁, R₋₁]` -/

/-- All rewritten equal-step 4-letter fifth-power laws (such as `(a b a B)⁵` and all its cyclic
shifts and automorphic steps `d ≠ 0`) vanish identically under `decagonRetract` in *every* group
`H`. -/
theorem g4_retraction_kills_equal_step_four_letter {H : Type*} [Group H] (x y : H)
    (j d : Fin 5) (hd : d ≠ 0) (c : ℤ) :
    decagonRetract x y j.1 ^ c *
      decagonRetract x y (j.1 + d.1) ^ (-c) *
      decagonRetract x y (j.1 + 2 * d.1) ^ c *
      decagonRetract x y (j.1 + 3 * d.1) ^ (-c) *
      decagonRetract x y (j.1 + 4 * d.1) ^ c *
      decagonRetract x y j.1 ^ (-c) *
      decagonRetract x y (j.1 + d.1) ^ c *
      decagonRetract x y (j.1 + 2 * d.1) ^ (-c) *
      decagonRetract x y (j.1 + 3 * d.1) ^ c *
      decagonRetract x y (j.1 + 4 * d.1) ^ (-c) = 1 := by
  have hd0 : d.1 ≠ 0 := fun h ↦ hd (Fin.ext h)
  rcases j with ⟨_ | _ | _ | _ | _ | j, hj⟩
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · omega

private lemma conj_pow_five_eq_one {H : Type*} [Group H] {u : H} (hu : u ^ 5 = 1) (g : H) :
    (g * u * g⁻¹) ^ 5 = 1 := by
  calc
    (g * u * g⁻¹) ^ 5 = g * u ^ 5 * g⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
    _ = 1 := by rw [hu]; group

/-- All rewritten opposite-step 4-letter fifth-power laws `(b_j^{±1} b_{j+d}^{±1})⁵` (including
`[a⁻¹, b⁻¹]⁵` and `(a b A b)⁵` across all five shifts `j : Fin 5`) vanish under
`decagonRetract x y` in any group `H` satisfying `x⁵ = y⁵ = (x y)⁵ = (x y⁻¹)⁵ = 1`. -/
theorem g4_retraction_kills_opposite_step_four_letter {H : Type*} [Group H] (x y : H)
    (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) (hxy : (x * y) ^ 5 = 1) (hxY : (x * y⁻¹) ^ 5 = 1)
    (j k : Fin 5) (sj sk : Bool) :
    ((cond sj (decagonRetract x y j.1) (decagonRetract x y j.1)⁻¹) *
      (cond sk (decagonRetract x y k.1) (decagonRetract x y k.1)⁻¹)) ^ 5 = 1 := by
  have hX : x⁻¹ ^ 5 = 1 := by rw [inv_pow, hx, inv_one]
  have hY : y⁻¹ ^ 5 = 1 := by rw [inv_pow, hy, inv_one]
  have hx2 : (x * x) ^ 5 = 1 := by
    calc
      (x * x) ^ 5 = (x ^ 5) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hx]; simp
  have hX2 : (x⁻¹ * x⁻¹) ^ 5 = 1 := by
    calc
      (x⁻¹ * x⁻¹) ^ 5 = ((x * x) ^ 5)⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hx2, inv_one]
  have hy2 : (y * y) ^ 5 = 1 := by
    calc
      (y * y) ^ 5 = (y ^ 5) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hy]; simp
  have hY2 : (y⁻¹ * y⁻¹) ^ 5 = 1 := by
    calc
      (y⁻¹ * y⁻¹) ^ 5 = ((y * y) ^ 5)⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hy2, inv_one]
  have hyx : (y * x) ^ 5 = 1 := by
    simpa [mul_assoc] using conj_pow_five_eq_one hxy y
  have hYx : (y⁻¹ * x) ^ 5 = 1 := by
    simpa [mul_assoc] using conj_pow_five_eq_one hxY y⁻¹
  have hXY : (x⁻¹ * y⁻¹) ^ 5 = 1 := by
    have h1 : x⁻¹ * y⁻¹ = (y * x)⁻¹ := by group
    rw [h1, inv_pow, hyx, inv_one]
  have hXy : (x⁻¹ * y) ^ 5 = 1 := by
    have h1 : x⁻¹ * y = (y⁻¹ * x)⁻¹ := by group
    rw [h1, inv_pow, hYx, inv_one]
  have hyX : (y * x⁻¹) ^ 5 = 1 := by
    have h1 : y * x⁻¹ = (x * y⁻¹)⁻¹ := by group
    rw [h1, inv_pow, hxY, inv_one]
  have hYX : (y⁻¹ * x⁻¹) ^ 5 = 1 := by
    have h1 : y⁻¹ * x⁻¹ = (x * y)⁻¹ := by group
    rw [h1, inv_pow, hxy, inv_one]
  fin_cases j <;> fin_cases k <;> cases sj <;> cases sk <;>
    dsimp [decagonRetract, cond] <;>
    simp only [inv_inv, inv_one, one_mul, mul_one, mul_inv_cancel, inv_mul_cancel, one_pow] <;>
    assumption

/-- Image of star mark `v_i = b₁⁻ⁱ b₀⁻ⁱ b₋₁ b₀ⁱ⁻¹ b₁ⁱ⁺¹` under the `j`-th cyclic retraction
`π_j : b_m ↦ decagonRetract x y (j + m)`. -/
def retractMark {H : Type*} [Group H] (x y : H) (j i : Fin 5) : H :=
  let b4 := decagonRetract x y (j.1 + 4)
  let b0 := decagonRetract x y j.1
  let b1 := decagonRetract x y (j.1 + 1)
  b1 ^ (-(i.1 : ℤ)) * b0 ^ (-(i.1 : ℤ)) * b4 * b0 ^ ((i.1 : ℤ) - 1) * b1 ^ ((i.1 : ℤ) + 1)

/-- Forward pentagon `S₁ = v₀ v₁ v₂ v₃ v₄` evaluated under `π_j`. -/
def retractS1 {H : Type*} [Group H] (x y : H) (j : Fin 5) : H :=
  retractMark x y j 0 * retractMark x y j 1 * retractMark x y j 2 *
    retractMark x y j 3 * retractMark x y j 4

/-- Reverse pentagon `R₋₁ = v₄ v₃ v₂ v₁ v₀` evaluated under `π_j`. -/
def retractRm1 {H : Type*} [Group H] (x y : H) (j : Fin 5) : H :=
  retractMark x y j 4 * retractMark x y j 3 * retractMark x y j 2 *
    retractMark x y j 1 * retractMark x y j 0

private lemma retractMark_closed_forms {H : Type*} [Group H] (x y : H) (i : Fin 5) :
    retractMark x y 0 i = y ^ (-(i.1 : ℤ)) * x⁻¹ * y ^ ((i.1 : ℤ) + 1) ∧
    retractMark x y 1 i = x * (y ^ 2)⁻¹ ∧
    retractMark x y 2 i = x ^ (i.1 : ℤ) * y ^ 2 * x ^ (-((i.1 : ℤ) + 1)) ∧
    retractMark x y 3 i = x ^ (i.1 : ℤ) * y⁻¹ * x ^ (1 - (i.1 : ℤ)) ∧
    retractMark x y 4 i = 1 := by
  dsimp [retractMark, decagonRetract]
  refine ⟨by group, by group, by group, by group, by group⟩

/-- Exact closed-form evaluation of `(S₁, R₋₁)` across all five shifts `j = 0, 1, 2, 3, 4` in
any group `H` with `x⁵ = y⁵ = 1`: in particular `(π₂, π₃)(S₁) = (1, (y⁻¹ x²)⁵)` and
`(π₂, π₃)(R₋₁) = (x⁻¹ (y² x⁻²)⁵ x, 1)`. -/
theorem g4_retraction_s1_and_rm1_images {H : Type*} [Group H] (x y : H)
    (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) :
    retractS1 x y 0 = 1 ∧
    retractRm1 x y 0 = (y * x⁻¹ * y) ^ 5 ∧
    retractS1 x y 1 = (x * (y ^ 2)⁻¹) ^ 5 ∧
    retractRm1 x y 1 = (x * (y ^ 2)⁻¹) ^ 5 ∧
    retractS1 x y 2 = 1 ∧
    retractRm1 x y 2 = x⁻¹ * (y ^ 2 * (x ^ 2)⁻¹) ^ 5 * x ∧
    retractS1 x y 3 = (y⁻¹ * x ^ 2) ^ 5 ∧
    retractRm1 x y 3 = 1 ∧
    retractS1 x y 4 = 1 ∧
    retractRm1 x y 4 = 1 := by
  have m0 := fun i ↦ (retractMark_closed_forms x y i).1
  have m1 := fun i ↦ (retractMark_closed_forms x y i).2.1
  have m2 := fun i ↦ (retractMark_closed_forms x y i).2.2.1
  have m3 := fun i ↦ (retractMark_closed_forms x y i).2.2.2.1
  have m4 := fun i ↦ (retractMark_closed_forms x y i).2.2.2.2
  have hxZ : x ^ (5 : ℤ) = 1 := by exact_mod_cast hx
  have hyZ : y ^ (5 : ℤ) = 1 := by exact_mod_cast hy
  have hx4 : x ^ (4 : ℤ) = x⁻¹ := by
    calc
      x ^ (4 : ℤ) = x ^ (5 : ℤ) * x⁻¹ := by group
      _ = x⁻¹ := by rw [hxZ, one_mul]
  have pow5 (u : H) : u ^ 5 = u * u * u * u * u := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [retractS1]
    rw [m0 0, m0 1, m0 2, m0 3, m0 4]
    norm_num
    calc
      _ = (x ^ 5)⁻¹ * y ^ (5 : ℤ) := by group
      _ = 1 := by rw [hx, hyZ]; simp
  · dsimp [retractRm1]
    rw [m0 4, m0 3, m0 2, m0 1, m0 0]
    norm_num
    calc
      _ = (y ^ (5 : ℤ))⁻¹ * (y * x⁻¹ * y) ^ 5 := by
          rw [pow5 (y * x⁻¹ * y)]; group; simp only [zpow_two, mul_assoc]
      _ = (y * x⁻¹ * y) ^ 5 := by rw [hyZ, inv_one, one_mul]
  · dsimp [retractS1]
    rw [m1 0, m1 1, m1 2, m1 3, m1 4, pow5 (x * (y ^ 2)⁻¹)]
  · dsimp [retractRm1]
    rw [m1 4, m1 3, m1 2, m1 1, m1 0, pow5 (x * (y ^ 2)⁻¹)]
  · dsimp [retractS1]
    rw [m2 0, m2 1, m2 2, m2 3, m2 4]
    norm_num
    calc
      _ = (y ^ 5) ^ 2 * (x ^ (5 : ℤ))⁻¹ := by group
      _ = 1 := by rw [hy, hxZ]; simp
  · dsimp [retractRm1]
    rw [m2 4, m2 3, m2 2, m2 1, m2 0]
    norm_num
    calc
      _ = x ^ (4 : ℤ) * (y ^ 2 * (x ^ 2)⁻¹) ^ 5 * x := by
          rw [pow5 (y ^ 2 * (x ^ 2)⁻¹)]; group
      _ = x⁻¹ * (y ^ 2 * (x ^ 2)⁻¹) ^ 5 * x := by rw [hx4]
  · dsimp [retractS1]
    rw [m3 0, m3 1, m3 2, m3 3, m3 4]
    norm_num
    calc
      _ = (y⁻¹ * x ^ 2) ^ 5 * (x ^ (5 : ℤ))⁻¹ := by
          rw [pow5 (y⁻¹ * x ^ 2)]; simp only [pow_two]; group; simp only [zpow_two, mul_assoc]
      _ = (y⁻¹ * x ^ 2) ^ 5 := by rw [hxZ, inv_one, mul_one]
  · dsimp [retractRm1]
    rw [m3 4, m3 3, m3 2, m3 1, m3 0]
    norm_num
    calc
      _ = x ^ (4 : ℤ) * (y ^ 5)⁻¹ * x := by group
      _ = 1 := by rw [hy, inv_one, mul_one, hx4, inv_mul_cancel]
  · dsimp [retractS1]
    rw [m4 0, m4 1, m4 2, m4 3, m4 4]; group
  · dsimp [retractRm1]
    rw [m4 4, m4 3, m4 2, m4 1, m4 0]; group

/-- The length-20 pentagon commutator `W₂₀ = [S₁, R₋₁]` vanishes across all five cyclic
retractions `j : Fin 5` in any group `H` with `x⁵ = y⁵ = 1` (and in particular under all five
retractions `π₀, …, π₄ : Y₄ → G₂`). -/
theorem g4_five_retractions_kill_pentagon_commutator {H : Type*} [Group H] (x y : H)
    (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) (j : Fin 5) :
    retractS1 x y j * retractRm1 x y j * (retractS1 x y j)⁻¹ * (retractRm1 x y j)⁻¹ = 1 := by
  have him := g4_retraction_s1_and_rm1_images x y hx hy
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · rw [him.1]; group
  · rw [him.2.2.1, him.2.2.2.1]; group
  · rw [him.2.2.2.2.1]; group
  · rw [him.2.2.2.2.2.2.2.1]; group
  · rw [him.2.2.2.2.2.2.2.2.1]; group

/-! ## Section 2: Two-Edge-Arc Bass–Serre `G₂` Euler Bound, 42-Vertex `Γ_*`, and 4-Step Splice -/

/-- No trivalent interior vertex can exist in a `G₂` Bass–Serre decagon diagram: in `ZMod 5`, no
three corner turns in `{+1, -1}` sum to `0`. -/
theorem g2_no_trivalent_vertex (t₁ t₂ t₃ : ZMod 5)
    (h1 : t₁ = 1 ∨ t₁ = -1) (h2 : t₂ = 1 ∨ t₂ = -1) (h3 : t₃ = 1 ∨ t₃ = -1) :
    t₁ + t₂ + t₃ ≠ 0 := by
  revert t₁ t₂ t₃
  decide

/-- Every remaining interior vertex `d ≥ 4` of a suppressed `G₂` diagram contributes strict
positive excess `3 d - 10 ≥ 2` in the two-edge-arc perimeter identity `10 F = B + 4 I - 2 J`. -/
theorem g2_interior_vertex_three_excess_ge_two (d : ℕ) (hd : 4 ≤ d) :
    (2 : ℤ) ≤ 3 * (d : ℤ) - 10 := by
  omega

private lemma sum_three_deg_sub_ten_nonneg :
    ∀ l : List ℕ, (∀ d ∈ l, 4 ≤ d) → (0 : ℤ) ≤ 3 * (l.sum : ℤ) - 10 * (l.length : ℤ)
  | [], _ => by simp
  | d :: tl, h => by
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hd := g2_interior_vertex_three_excess_ge_two d (h d List.mem_cons_self)
    have htl := sum_three_deg_sub_ten_nonneg tl (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
    omega

private lemma sum_one_sub_three_eq :
    ∀ l : List ℕ, (l.map fun k : ℕ ↦ (1 : ℤ) - 3 * (k : ℤ)).sum =
      (l.length : ℤ) - 3 * (l.sum : ℤ)
  | [] => by simp
  | k :: tl => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_one_sub_three_eq tl,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Exact Bass–Serre suppressed-block Euler bound for `G₂` (`Decagons.md` §1, allowing internal
arcs of length `1` and `2`, where `J` counts length-1 arcs and `I - J` counts length-2 arcs):
under `F = 1 + I - V`, `10 F = B + 4 I - 2 J`, `∑_{int} d + ∑_∂ k = 2 I`, and `∀ d ∈ intDegs,
4 ≤ d`, we have `B - 3 ∑_∂ k = 10 + ∑_{int} (3 d - 10) + 2 J ≥ 10`. -/
theorem g2_suppressed_block_three_score_ge_ten (intDegs bdyK : List ℕ) (F : ℤ) (I J : ℕ)
    (heuler : F = 1 + (I : ℤ) - (intDegs.length : ℤ))
    (hperim : 10 * F = (bdyK.length : ℤ) + 4 * (I : ℤ) - 2 * (J : ℤ))
    (hhand : (intDegs.sum : ℤ) + (bdyK.sum : ℤ) = 2 * (I : ℤ))
    (hint : ∀ d ∈ intDegs, 4 ≤ d) :
    10 ≤ (bdyK.length : ℤ) - 3 * (bdyK.sum : ℤ) ∧
    10 ≤ (bdyK.map fun k : ℕ ↦ (1 : ℤ) - 3 * (k : ℤ)).sum := by
  have hex := sum_three_deg_sub_ten_nonneg intDegs hint
  have h10 : 10 ≤ (bdyK.length : ℤ) - 3 * (bdyK.sum : ℤ) := by omega
  refine ⟨h10, ?_⟩
  rw [sum_one_sub_three_eq]
  exact h10

/-- Omitting one attachment vertex `kAtt : ℕ` (`1 - 3 kAtt ≤ 1`) from a suppressed `G₂` end-block
leaves open boundary turn score `∑ (1 - 3 k) ≥ 9`. -/
theorem g2_open_endblock_three_score_ge_nine (intDegs openBdy : List ℕ) (kAtt : ℕ) (F : ℤ)
    (I J : ℕ)
    (heuler : F = 1 + (I : ℤ) - (intDegs.length : ℤ))
    (hperim : 10 * F = ((kAtt :: openBdy).length : ℤ) + 4 * (I : ℤ) - 2 * (J : ℤ))
    (hhand : (intDegs.sum : ℤ) + ((kAtt :: openBdy).sum : ℤ) = 2 * (I : ℤ))
    (hint : ∀ d ∈ intDegs, 4 ≤ d) :
    9 ≤ (openBdy.map fun k : ℕ ↦ (1 : ℤ) - 3 * (k : ℤ)).sum := by
  have h10 := (g2_suppressed_block_three_score_ge_ten intDegs (kAtt :: openBdy) F I J
    heuler hperim hhand hint).1
  simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at h10
  rw [sum_one_sub_three_eq]
  omega

/-- Predicate asserting that `l : List ℕ` contains no contiguous run `[0, 0, 0]` of three zeros. -/
def NoThreeConsecutiveZeros : List ℕ → Prop
  | 0 :: 0 :: 0 :: _ => False
  | _ :: tl => NoThreeConsecutiveZeros tl
  | [] => True

/-- Every list `l : List ℕ` with no three consecutive zeros has turn score `∑ (1 - 3 k) ≤ 2`:
each nonzero entry `k ≥ 1` contributes `1 - 3 k ≤ -2`, cancelling the `≤ 2` preceding zeros. -/
theorem noThreeConsecutiveZeros_score_le_two :
    ∀ l : List ℕ, NoThreeConsecutiveZeros l →
      (l.map fun k : ℕ ↦ (1 : ℤ) - 3 * (k : ℤ)).sum ≤ 2
  | [], _ => by simp
  | [k], _ => by simp; omega
  | [k₁, k₂], _ => by simp; omega
  | (k₁ + 1) :: k₂ :: k₃ :: rest, h => by
    have htl : NoThreeConsecutiveZeros (k₂ :: k₃ :: rest) := h
    have ih := noThreeConsecutiveZeros_score_le_two (k₂ :: k₃ :: rest) htl
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega
  | 0 :: (k₂ + 1) :: k₃ :: rest, h => by
    have htl : NoThreeConsecutiveZeros (k₃ :: rest) := h
    have ih := noThreeConsecutiveZeros_score_le_two (k₃ :: rest) htl
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega
  | 0 :: 0 :: 0 :: _, h => False.elim h
  | 0 :: 0 :: (k₃ + 1) :: rest, h => by
    have htl : NoThreeConsecutiveZeros rest := h
    have ih := noThreeConsecutiveZeros_score_le_two rest htl
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Every suppressed `G₂` end-block open boundary walk must contain three consecutive `k = 0`
turns (`9 ≤ 2` contradiction otherwise). -/
theorem g2_endblock_forces_three_zero_run
    (intDegs openBdy : List ℕ) (kAtt : ℕ) (F : ℤ) (I J : ℕ)
    (heuler : F = 1 + (I : ℤ) - (intDegs.length : ℤ))
    (hperim : 10 * F = ((kAtt :: openBdy).length : ℤ) + 4 * (I : ℤ) - 2 * (J : ℤ))
    (hhand : (intDegs.sum : ℤ) + ((kAtt :: openBdy).sum : ℤ) = 2 * (I : ℤ))
    (hint : ∀ d ∈ intDegs, 4 ≤ d) :
    ¬ NoThreeConsecutiveZeros openBdy := by
  intro hno
  have h9 := g2_open_endblock_three_score_ge_nine intDegs openBdy kAtt F I J
    heuler hperim hhand hint
  have h2 := noThreeConsecutiveZeros_score_le_two openBdy hno
  omega

/-- The six `x`-5-cycles of the 42-vertex Stallings 2-complex `Γ_*` for `⟨u₀, u₁, u₂⟩ ≤ G₂`
(`0..17` active, `18..41` passive). -/
def gammaStarXCyc : Fin 6 → Fin 5 → Fin 42 :=
  ![![0, 1, 2, 3, 4],
    ![5, 10, 21, 22, 11],
    ![6, 8, 20, 9, 7],
    ![12, 33, 34, 35, 16],
    ![13, 17, 39, 40, 41],
    ![14, 27, 28, 29, 15]]

/-- The six `y`-5-cycles of the 42-vertex Stallings 2-complex `Γ_*`. -/
def gammaStarYCyc : Fin 6 → Fin 5 → Fin 42 :=
  ![![0, 3, 1, 5, 2],
    ![4, 6, 18, 19, 7],
    ![8, 15, 30, 31, 32],
    ![9, 24, 25, 26, 14],
    ![10, 11, 12, 23, 13],
    ![16, 17, 36, 37, 38]]

/-- `C₅ * C₅` determinism and active-vertex partition of `Γ_*`: the `6` `x`-5-cycles are pairwise
disjoint, the `6` `y`-5-cycles are pairwise disjoint, every vertex in `Fin 42` lies in an `x`-cycle
or a `y`-cycle, and the vertices in both (`active`) are `{v : Fin 42 | v.1 < 18}`. -/
theorem gammaStar_deterministic_and_active :
    (∀ c₁ p₁ c₂ p₂, gammaStarXCyc c₁ p₁ = gammaStarXCyc c₂ p₂ → c₁ = c₂ ∧ p₁ = p₂) ∧
    (∀ c₁ p₁ c₂ p₂, gammaStarYCyc c₁ p₁ = gammaStarYCyc c₂ p₂ → c₁ = c₂ ∧ p₁ = p₂) ∧
    (∀ v : Fin 42, (∃ c p, gammaStarXCyc c p = v) ∨ (∃ c p, gammaStarYCyc c p = v)) ∧
    (∀ v : Fin 42,
      ((∃ c p, gammaStarXCyc c p = v) ∧ (∃ c p, gammaStarYCyc c p = v)) ↔ v.1 < 18) := by
  decide

/-- Signed free words over `F₃ = ⟨a, b, c⟩` (`(i, true)` for generator `i`, `(i, false)` for its
inverse). -/
abbrev FreeWord3 := List (Fin 3 × Bool)

/-- Push one signed `F₃` generator onto the front of an already-reduced `FreeWord3`. -/
def freePush3 (l : Fin 3 × Bool) : FreeWord3 → FreeWord3
  | [] => [l]
  | h :: tl => if l.1 == h.1 && l.2 != h.2 then tl else l :: h :: tl

/-- Free reduction in `F₃`. -/
def freeRed3 : FreeWord3 → FreeWord3
  | [] => []
  | l :: tl => freePush3 l (freeRed3 tl)

/-- Formal inverse of a `FreeWord3`. -/
def freeInv3 (w : FreeWord3) : FreeWord3 :=
  w.reverse.map fun p ↦ (p.1, !p.2)

/-- Reduced product of two `FreeWord3`s in `F₃`. -/
def freeMul3 (u v : FreeWord3) : FreeWord3 :=
  freeRed3 (u ++ v)

/-- `F₃` vertex potentials on the `6` `x`-5-cycles of `Γ_*`. -/
def gammaStarPX : Fin 6 → Fin 5 → FreeWord3 :=
  ![![[], [], [], [], []],
    ![[], [(2, false), (1, false), (0, true), (1, true), (1, true), (2, true), (2, true)],
      [], [], []],
    ![[], [(2, false), (1, false), (0, false), (2, false), (1, false), (0, true), (1, true),
        (2, true), (1, false), (0, false)],
      [], [],
      [(0, true), (1, true), (2, false), (1, false), (0, false), (1, true), (2, true)]],
    ![[], [], [], [],
      [(2, false), (1, false), (1, false), (0, true), (1, true), (1, true), (2, true), (2, true)]],
    ![[], [], [], [], []],
    ![[], [], [], [], []]]

/-- `F₃` vertex potentials on the `6` `y`-5-cycles of `Γ_*`. -/
def gammaStarPY : Fin 6 → Fin 5 → FreeWord3 :=
  ![![[], [(0, true), (1, true), (2, true)], [(0, true)],
      [(0, true), (1, true), (2, true)], [(0, true), (1, true)]],
    ![[], [], [], [], []],
    ![[], [], [], [], []],
    ![[], [], [], [], []],
    ![[], [], [], [], []],
    ![[], [], [], [], []]]

private def findSlot (cyc : Fin 6 → Fin 5 → Fin 42) (v : Fin 42) : Option (Fin 6 × Fin 5) :=
  (List.finRange 6).findSome? fun c ↦
    (List.finRange 5).findSome? fun p ↦
      if cyc c p == v then some (c, p) else none

/-- One syllable transition `(isY, m)` (`x^m` if `isY = false`, `y^m` if `isY = true`) on `Γ_*`,
returning `(targetVertex, f3EdgeWeight)`. -/
def gammaStarStep (isY : Bool) (m : ZMod 5) (v : Fin 42) : Option (Fin 42 × FreeWord3) :=
  let cyc := cond isY gammaStarYCyc gammaStarXCyc
  let pot := cond isY gammaStarPY gammaStarPX
  match findSlot cyc v with
  | none => none
  | some (c, p) =>
    let p' : Fin 5 := ⟨(p.1 + m.val) % 5, Nat.mod_lt _ (by decide)⟩
    some (cyc c p', freeMul3 (freeInv3 (pot c p)) (pot c p'))

/-- Trace a sequence of `(isY, m)` syllable steps on `Γ_*`, accumulating its reduced `F₃` weight. -/
def gammaStarTrace (v : Fin 42) : List (Bool × ZMod 5) → Option (Fin 42 × FreeWord3)
  | [] => some (v, [])
  | (isY, m) :: tl =>
    match gammaStarStep isY m v with
    | none => none
    | some (v', w₁) =>
      match gammaStarTrace v' tl with
      | none => none
      | some (v'', w₂) => some (v'', freeMul3 w₁ w₂)

/-- Alternating decagon path of length `n` starting with syllable type `isY₀` and signs
`(sx, sy)` (`true ↦ +1`, `false ↦ -1` in `ZMod 5`). -/
def decagonAltSteps (isY₀ sx sy : Bool) : ℕ → List (Bool × ZMod 5)
  | 0 => []
  | k + 1 =>
    let s := cond isY₀ sy sx
    (isY₀, cond s (1 : ZMod 5) (-1 : ZMod 5)) :: decagonAltSteps (!isY₀) sx sy k

/-- Constant 5-step syllable walk `[(isY, ±1), ..., (isY, ±1)]` of length `5`. -/
def constSyllableSteps5 (isY s : Bool) : List (Bool × ZMod 5) :=
  List.replicate 5 (isY, cond s (1 : ZMod 5) (-1 : ZMod 5))

/-- Exact `F₃` consistency of `Γ_*`: `u₀ = y² x⁻¹`, `u₁ = x y² x⁻²`, and `u₂ = x² y² x⁻³` at
basepoint `0` trace the free basis `a, b, c` of `F₃`, while every `x`-5-cycle and `y`-5-cycle has
trivial `F₃` holonomy `[]`. -/
theorem gammaStar_f3_potentials_consistent :
    gammaStarTrace 0 [(true, 2), (false, -1)] = some (0, [(0, true)]) ∧
    gammaStarTrace 0 [(false, 1), (true, 2), (false, -2)] = some (0, [(1, true)]) ∧
    gammaStarTrace 0 [(false, 2), (true, 2), (false, -3)] = some (0, [(2, true)]) ∧
    (∀ (v : Fin 42) (isY s : Bool),
      (gammaStarStep isY (cond s (1 : ZMod 5) (-1 : ZMod 5)) v).isSome →
        gammaStarTrace v (constSyllableSteps5 isY s) = some (v, [])) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Stronger 4-step decagon closure and `F₃`-holonomy vanishing of `Γ_*`: across all `42` vertices
and all `8` oriented decagon starts `(isY₀, sx, sy)`, **every** 4-step alternating decagon walk in
`Γ_*` (`80` total, `0` unclosed) extends uniquely to a closed 10-step decagon returning to `v₀`
with trivial `F₃`-holonomy `[]`. -/
theorem gammaStar_all_four_step_decagon_paths_closed :
    ∀ (v₀ : Fin 42) (isY₀ sx sy : Bool),
      (gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 4)).isSome →
        gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 10) = some (v₀, []) := by
  decide

private def checkActiveThreeSplice (v₀ : Fin 42) (isY₀ sx sy : Bool) : Bool :=
  if v₀.1 < 18 then
    match gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 3) with
    | none => true
    | some (v₃, w₃) =>
      if v₃.1 < 18 then
        (gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 4)).isSome &&
        (gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 10) == some (v₀, [])) &&
        (gammaStarTrace v₀ (decagonAltSteps (!isY₀) (!sx) (!sy) 7) == some (v₃, w₃))
      else true
  else true

private lemma checkActiveThreeSplice_all :
    ∀ (v₀ : Fin 42) (isY₀ sx sy : Bool), checkActiveThreeSplice v₀ isY₀ sx sy = true := by
  decide

/-- Three consecutive `k = 0` boundary turns along an alternating walk in `Γ_*` give a 3-step
alternating decagon segment from an active vertex `v₀` (`v₀.1 < 18`) to an active junction vertex
`v₃` (`v₃.1 < 18`). Every such 3-step active-to-active decagon segment in `Γ_*` automatically
admits its 4th decagon step in `Γ_*`, closes at length `10` with trivial `F₃`-holonomy `[]`, and
equals the complementary 7-step reverse decagon walk `decagonAltSteps (!isY₀) (!sx) (!sy) 7` in
both endpoint `v₃` and reduced `F₃`-holonomy `w₃`. -/
theorem gammaStar_three_active_steps_extend_and_splice
    (v₀ v₃ : Fin 42) (w₃ : FreeWord3) (isY₀ sx sy : Bool)
    (hv₀ : v₀.1 < 18) (hv₃ : v₃.1 < 18)
    (h3 : gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 3) = some (v₃, w₃)) :
    (gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 4)).isSome = true ∧
    gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 10) = some (v₀, []) ∧
    gammaStarTrace v₀ (decagonAltSteps (!isY₀) (!sx) (!sy) 7) = some (v₃, w₃) := by
  have hc := checkActiveThreeSplice_all v₀ isY₀ sx sy
  simpa only [checkActiveThreeSplice, hv₀, hv₃, h3, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    Bool.and_assoc] using hc

end BurnsideFrontier

section AxiomAudit
#print axioms BurnsideFrontier.g4_retraction_kills_equal_step_four_letter
#print axioms BurnsideFrontier.g4_retraction_kills_opposite_step_four_letter
#print axioms BurnsideFrontier.g4_retraction_s1_and_rm1_images
#print axioms BurnsideFrontier.g4_five_retractions_kill_pentagon_commutator
#print axioms BurnsideFrontier.g2_no_trivalent_vertex
#print axioms BurnsideFrontier.g2_interior_vertex_three_excess_ge_two
#print axioms BurnsideFrontier.g2_suppressed_block_three_score_ge_ten
#print axioms BurnsideFrontier.g2_open_endblock_three_score_ge_nine
#print axioms BurnsideFrontier.noThreeConsecutiveZeros_score_le_two
#print axioms BurnsideFrontier.g2_endblock_forces_three_zero_run
#print axioms BurnsideFrontier.gammaStar_deterministic_and_active
#print axioms BurnsideFrontier.gammaStar_f3_potentials_consistent
#print axioms BurnsideFrontier.gammaStar_all_four_step_decagon_paths_closed
#print axioms BurnsideFrontier.gammaStar_three_active_steps_extend_and_splice
end AxiomAudit
