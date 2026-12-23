-- gemini-6135, #660
import AdianCharacterAndLevelBounds
import InfiniteOrderJ2AndClass6

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#660, Refs #48, #530, #590,
#617, #624, #636, #637, #640, #645, #646, #648, #651, #652, #654), importing
`AdianCharacterAndLevelBounds` and `InfiniteOrderJ2AndClass6` (`0` `sorry`, `0` `native_decide`,
`0` warnings, `0` HWW, standard axioms only):

1. **Mal'cev Two-Sided Multiplication-Stabilizer Normality & `PartnerEdges.md` §§1–2 (`#624` /
   `#641`) Five-Cycle Grid, Consecutive-Arrow, and Five-Orbit Theorems
   (`malcev_twoSided_mulStabilizer_normal`, `perfect_centralizer_two_gen_propagation`,
   `partnerEdges_repeated_diff_centralizes_residuals`, `partnerEdges_grid25_at_most_two_and_slope`,
   `partnerEdges_no_consecutive_four_arrows`, `partnerEdges_five_distinct_y_orbits`):**
   - Proves for any `1 ∈ Y ⊆ G` closed under `s t⁻¹ s` (`ShortAxes.md` §1) that the left and right
     multiplication stabilizers coincide (`malcevLeftStab Y = malcevRightStab Y`) and are
     normalized by `⟨Y⟩`, and deduces two-generator centralizer propagation for any perfect
     `x`-normalized subgroup `K ≤ G` in exponent `5`.
   - Formalizes `PartnerEdges.md` §§1–2: repeated source/target match differences centralize
     `K_{⟨x, x^{y⁻¹}⟩}` and `K_{⟨x, x^y⟩}`, simultaneous incoming and outgoing repeated differences
     on a common `x`-orbit force `h ∈ fcCenter G`, at most `2` of the `25` indexed words
     `x^a y x^{-b}` (`(a, b) ∈ (Fin 5)²`) belong to `F(h)` for `h ∉ fcCenter G` (with any two having
     slope `2` or `3`), no two multiplicity-`≥ 4` orbit arrows can be consecutive on `F(h) \ G`, and
     in an infinite `2`-generated exponent-`5` group admitting `(x, y) ↦ (x², y)` (automatic on
     `Burnside25`), the `5` points `F(y) x^i` lie in `5` distinct `y`-orbits (four of size `5` plus
     the unique fixed point `F(y)`).

2. **`S135` (`ADIANMOVEMENT.md` §§3, 6), `PartnerReturns.md` §5, and `S136` (`ADIANLIFT.md` §§3–4)
   Fixed-Point, Engel, Dual-Conjugator, and Norm-Equivalence Theorems
   (`engel_iter_mem_partner_iff`, `partnerReturns_dual_conj_symm`,
   `s135_adjacent_subst_coset_fix_imp_finite`, `s136_norm_Vy_mem_partner_iff`,
   `s136_antiInvariant_projection`):**
   - Proves arbitrary-depth right-Engel partner closure `E_n(g, y) ∈ P ↔ g ∈ P` for any subgroup
     `P ∋ y` with unique `y`-fixed coset (`S135` §3 / `S137` §1), dual conjugating-path symmetry
     `g a g⁻¹ ∈ F(b) ↔ s(g)⁻¹ a s(g) ∈ F(b)` on `Burnside25` (`PartnerReturns.md` §5), unconditional
     finiteness of `Burnside25` from either `m_i ∈ A` or `Q_i m_i H_* = m_i H_*` at every Engel
     depth `n ≥ 1` (`S135` §6), the `S136` §4 norm equivalence `V_y(t) ∈ F(y) ↔ t ∈ F(y)` requiring
     zero centralization axioms, and `S136` §3's four-step `(ψ, θ)` anti-invariant projection
     `ψ(p) = θ(p) = p⁻¹` via `(a b⁻¹)² a = (b a⁻¹)² b`.

3. **`S140` (`ADIANNORMAL.md` §§1, 3) Four-Mark Ambient Collapse & Five-Kernel Dichotomy,
   `PartnerAttachments.md` §2 Half-Period Reflection Obstruction, and `S139` (`ADIANANGLES.md` §3)
   `396 > 360` Farkas Obstruction for `[x, y]⁵`
   (`s140_any_four_level2_marks_trivial_imp_finite`, `s140_five_kernels_dichotomy`,
   `periodic_alternating_no_halfPeriod_inv_match`,
   `s139_commutator_fifth_endpoint_farkas_obstruction`):**
   - Proves `S140` §1 (`ADIANNORMAL.md`): killing **any four of the five** level-`2` Adian basis
     words `(A₁, A₂, B₀, B₁, B₂)` in `G = ⟨x, y⟩` under `QuotientMixedPartnerSystem` on level `0`
     forces `Finite G` (covering both cyclic rotation for omitted `B_i` and reversed swap for
     omitted `A_i`), together with `S140` §3's five-kernel dichotomy (`wChi ∈ H' → ∀ j, K_j = ⊤` vs
     `5` distinct index-`5` normal subgroups sharing `K_j ⊓ MH = H' ⊓ MH`).
   - Proves `PartnerAttachments.md` §2's periodic alternating half-period inverse-reflection
     impossibility over `ZMod 5` (both odd-`h` color mismatch and even-`h` fixed-point `2 s = 0`
     exclusion).
   - Proves over **every** `LinearOrderedCommRing R` (`ℤ`, `ℚ`, `ℝ`) the exact `6`-trivalent-vertex,
     `10`-weighted-arc Farkas contradiction (`396 ≤ 360`, i.e. average `198 ≤ 180`, requiring
     neither integrality, color-flip symmetry, `A ≤ 18`, nor degree-`4` bounds) ruling out any
     symmetric S-S arm endpoint table `A(p, q) = A(q, p)` once `[x, y]⁵` (`family 1144`) is included
     alongside two-syllable decagons in `S139` §3.

4. **Denominator-Free Whitehead `a`-Shear Intertwiner `S₁ ∈ M₃(ℤ[ζ₅])` & Infinite Order of `W₅₄`
   in `G_{3, σ_a}` and `G₄` (`g3_mat3_shear_intertwiner`, `g3_mat3_shear_orbit_fifth_power_laws`,
   `g3_mat3_w54_cayley_hamilton`, `g3_shear_w54_infinite_order_quotient`,
   `g4_mat6_w54_infinite_order_and_mod5_nontrivial`):**
   - Constructs `mat3ShearS1 ∈ M₃(ℤ[ζ₅])` satisfying `U₃ S₁ = S₁ (U₃ V₃)`, `V₃ S₁ = S₁ V₃`, and
     `S₁⁵ = (10 + 20 ζ₅ + 15 ζ₅² + 5 ζ₅³) I₃` (giving two-sided cancellation of `S₁` on `Mat3Z5` via
     `(10 + 20 ζ₅ + 15 ζ₅² + 5 ζ₅³)(-3 - 6 ζ₅ + ζ₅² - 7 ζ₅³) = 25`), deducing `(ρ₃(σ_a^k(w)))⁵ = I₃`
     for all `k : ℕ` across all `52` length-`≤ 3` words and `[a, b], abab, ab⁻¹ab⁻¹`.
   - Proves Cayley–Hamilton `M³ - T M² + T M - I₃ = 0` for `M = ρ₃(W₅₄)` with
     `T = -23328447 - 14417775 (ζ₅² + ζ₅³) = -8910672 - 14417775 θ`, proves infinite order of `W₅₄`
     (and every `σ_a^k(W₅₄)`, including `k = 1` giving `W₆₄ = A₅ B₅⁻¹`) via alternating Chebyshev
     trace growth in `ℤ[θ]`, and proves in `GL₆(ℤ[ζ₅])` (`G₄`) that `Φ₆(W₅₄)` is a pure translation
     matrix of infinite order whose `(0, 5)` entry `-3 - 6 ζ₅ - 4 ζ₅² - 2 ζ₅³` survives in
     `GL₆(ℤ[ζ₅] / (5))` with exact order `5`.
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Section 1: Mal'cev Two-Sided Stabilizer Normality & `PartnerEdges.md` §§1–2 -/

/-- Left multiplication stabilizer `{r ∈ G | ∀ y : G, y ∈ Y ↔ r * y ∈ Y}` of a subset `Y ⊆ G`. -/
def malcevLeftStab {G : Type*} [Group G] (Y : Set G) : Subgroup G where
  carrier := {r : G | ∀ y : G, y ∈ Y ↔ r * y ∈ Y}
  one_mem' y := by simp
  mul_mem' {a b} ha hb y := by rw [mul_assoc, ← ha, ← hb]
  inv_mem' {a} ha y := by
    refine ⟨fun hy ↦ (ha (a⁻¹ * y)).mpr (by rwa [mul_inv_cancel_left]), fun hy ↦ ?_⟩
    have h := (ha (a⁻¹ * y)).mp hy
    rwa [mul_inv_cancel_left] at h

/-- Right multiplication stabilizer `{r ∈ G | ∀ y : G, y ∈ Y ↔ y * r ∈ Y}` of a subset `Y ⊆ G`. -/
def malcevRightStab {G : Type*} [Group G] (Y : Set G) : Subgroup G where
  carrier := {r : G | ∀ y : G, y ∈ Y ↔ y * r ∈ Y}
  one_mem' y := by simp
  mul_mem' {a b} ha hb y := by rw [← mul_assoc, ← hb, ← ha]
  inv_mem' {a} ha y := by
    refine ⟨fun hy ↦ (ha (y * a⁻¹)).mpr (by rwa [inv_mul_cancel_right]), fun hy ↦ ?_⟩
    have h := (ha (y * a⁻¹)).mp hy
    rwa [inv_mul_cancel_right] at h

/-- **`ShortAxes.md` §1 / `PartnerEdges.md` §1 Mal'cev Two-Sided Stabilizer Normality Theorem:**
For any subset `Y ⊆ G` containing `1` and closed under `s * t⁻¹ * s`, `Y` is inverse-closed,
`malcevLeftStab Y = malcevRightStab Y ≤ Subgroup.closure Y`, `(malcevLeftStab Y : Set G) ⊆ Y`, and
`Subgroup.closure Y` normalizes `malcevLeftStab Y`. -/
theorem malcev_twoSided_mulStabilizer_normal {G : Type*} [Group G] (Y : Set G)
    (h1 : (1 : G) ∈ Y) (hmal : ∀ s ∈ Y, ∀ t ∈ Y, s * t⁻¹ * s ∈ Y) :
    (∀ y : G, y ∈ Y ↔ y⁻¹ ∈ Y) ∧
    malcevLeftStab Y = malcevRightStab Y ∧
    (malcevLeftStab Y : Set G) ⊆ Y ∧
    malcevLeftStab Y ≤ Subgroup.closure Y ∧
    (∀ g ∈ Subgroup.closure Y, ∀ r ∈ malcevLeftStab Y, g * r * g⁻¹ ∈ malcevLeftStab Y) := by
  have hinv_imp : ∀ y ∈ Y, y⁻¹ ∈ Y := fun y hy ↦ by
    simpa using hmal 1 h1 y hy
  have hinv : ∀ y : G, y ∈ Y ↔ y⁻¹ ∈ Y := fun y ↦
    ⟨fun hy ↦ hinv_imp y hy, fun hy ↦ by simpa using hinv_imp y⁻¹ hy⟩
  have hLR : malcevLeftStab Y = malcevRightStab Y := by
    ext r
    constructor
    · intro hr y
      rw [hinv y, hinv (y * r), mul_inv_rev]
      exact (inv_mem hr) y⁻¹
    · intro hr y
      rw [hinv y, hinv (r * y), mul_inv_rev]
      exact (inv_mem hr) y⁻¹
  have hsubY : (malcevLeftStab Y : Set G) ⊆ Y := fun r hr ↦ by
    simpa using (hr 1).mp h1
  have hle_cl : malcevLeftStab Y ≤ Subgroup.closure Y :=
    fun r hr ↦ Subgroup.subset_closure (hsubY hr)
  have hconj_step : ∀ s ∈ Y, ∀ r ∈ malcevLeftStab Y, s * r * s⁻¹ ∈ malcevLeftStab Y := by
    intro s hs r hr
    have hmul_mem : ∀ u ∈ malcevLeftStab Y, ∀ y ∈ Y, (s * u * s⁻¹) * y ∈ Y := by
      intro u hu y hy
      have ht0 : s * y⁻¹ * s ∈ Y := hmal s hs y hy
      have huR : u ∈ malcevRightStab Y := hLR ▸ hu
      have ht1 : (s * y⁻¹ * s) * u⁻¹ ∈ Y := ((inv_mem huR) _).mp ht0
      have ht2 : s * ((s * y⁻¹ * s) * u⁻¹)⁻¹ * s ∈ Y := hmal s hs _ ht1
      have heq : s * ((s * y⁻¹ * s) * u⁻¹)⁻¹ * s = (s * u * s⁻¹) * y := by group
      rwa [heq] at ht2
    intro y
    refine ⟨fun hy ↦ hmul_mem r hr y hy, fun hy ↦ ?_⟩
    have hback := hmul_mem r⁻¹ (inv_mem hr) ((s * r * s⁻¹) * y) hy
    have heq : (s * r⁻¹ * s⁻¹) * ((s * r * s⁻¹) * y) = y := by group
    rwa [heq] at hback
  have hboth : ∀ g ∈ Subgroup.closure Y,
      (∀ r ∈ malcevLeftStab Y, g * r * g⁻¹ ∈ malcevLeftStab Y) ∧
      (∀ r ∈ malcevLeftStab Y, g⁻¹ * r * g ∈ malcevLeftStab Y) := by
    intro g hg
    refine Subgroup.closure_induction
      (fun s hs ↦ ⟨hconj_step s hs, fun r hr ↦ by
        simpa using hconj_step s⁻¹ ((hinv s).mp hs) r hr⟩)
      ⟨fun r hr ↦ by simpa using hr, fun r hr ↦ by simpa using hr⟩
      (fun g₁ g₂ _ _ ih₁ ih₂ ↦ ⟨fun r hr ↦ by
          have heq : (g₁ * g₂) * r * (g₁ * g₂)⁻¹ = g₁ * (g₂ * r * g₂⁻¹) * g₁⁻¹ := by group
          rw [heq]; exact ih₁.1 _ (ih₂.1 r hr),
        fun r hr ↦ by
          have heq : (g₁ * g₂)⁻¹ * r * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * r * g₁) * g₂ := by group
          rw [heq]; exact ih₂.2 _ (ih₁.2 r hr)⟩)
      (fun g₁ _ ih ↦ ⟨fun r hr ↦ by simpa using ih.2 r hr,
        fun r hr ↦ by simpa using ih.1 r hr⟩) hg
  exact ⟨hinv, hLR, hsubY, hle_cl, fun g hg ↦ (hboth g hg).1⟩

/-- **`PartnerEdges.md` §1 / `ShortAxes.md` §1 Perfect-Subgroup Centralizer Propagation:**
In any `2`-generated group `G = ⟨x, y⟩` of exponent dividing `5`, if `K ≤ G` is perfect (`⁅K, K⁆ = K`)
and normalized by `x`, and if both `z` and `y⁻¹ z y` centralize `K`, then `z` centralizes
`Subgroup.normalClosure (K : Set G)`. -/
theorem perfect_centralizer_two_gen_propagation {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x y : G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (K : Subgroup G) (hKperf : ⁅K, K⁆ = K)
    (hx_norm : ∀ k ∈ K, x * k * x⁻¹ ∈ K ∧ x⁻¹ * k * x ∈ K)
    (z : G)
    (hz : ∀ k ∈ K, Commute z k)
    (hzy : ∀ k ∈ K, Commute (y⁻¹ * z * y) k) :
    ∀ u ∈ Subgroup.normalClosure (K : Set G), Commute z u := by
  let Y : Set G := {g : G | ∀ k ∈ K, Commute (g⁻¹ * z * g) k}
  have h1 : (1 : G) ∈ Y := fun k hk ↦ by simpa using hz k hk
  have hmal : ∀ s ∈ Y, ∀ t ∈ Y, s * t⁻¹ * s ∈ Y :=
    fun s hs t ht ↦ exponent_five_centralizer_conjugators_malcev_closed
      h5 K hKperf z s t hs ht
  rcases malcev_twoSided_mulStabilizer_normal Y h1 hmal with
    ⟨hinv, hLR, hsubY, _, hnormL⟩
  have hx_R : x ∈ malcevRightStab Y := by
    intro g
    constructor
    · intro hg k hk
      have hcm := hg (x * k * x⁻¹) (hx_norm k hk).1
      change ((g * x)⁻¹ * z * (g * x)) * k = k * ((g * x)⁻¹ * z * (g * x))
      calc ((g * x)⁻¹ * z * (g * x)) * k
          = x⁻¹ * ((g⁻¹ * z * g) * (x * k * x⁻¹)) * x := by group
        _ = x⁻¹ * ((x * k * x⁻¹) * (g⁻¹ * z * g)) * x := by rw [hcm.eq]
        _ = k * ((g * x)⁻¹ * z * (g * x)) := by group
    · intro hgx k hk
      have hcm := hgx (x⁻¹ * k * x) (hx_norm k hk).2
      change (g⁻¹ * z * g) * k = k * (g⁻¹ * z * g)
      calc (g⁻¹ * z * g) * k
          = x * (((g * x)⁻¹ * z * (g * x)) * (x⁻¹ * k * x)) * x⁻¹ := by group
        _ = x * ((x⁻¹ * k * x) * ((g * x)⁻¹ * z * (g * x))) * x⁻¹ := by rw [hcm.eq]
        _ = k * (g⁻¹ * z * g) := by group
  have hx_L : x ∈ malcevLeftStab Y := hLR.symm ▸ hx_R
  have hy_Y : y ∈ Y := hzy
  have hy_inv_Y : y⁻¹ ∈ Y := (hinv y).mp hy_Y
  have hy2_Y : y ^ 2 ∈ Y := by
    have h := hmal y hy_Y 1 h1
    have heq : y * (1 : G)⁻¹ * y = y ^ 2 := by simp [pow_two]
    rwa [heq] at h
  have hy3_Y : y ^ 3 ∈ Y := by
    have h := hmal y hy_Y y⁻¹ hy_inv_Y
    have heq : y * (y⁻¹)⁻¹ * y = y ^ 3 := by simp [pow_succ]
    rwa [heq] at h
  have hy4_Y : y ^ 4 ∈ Y := by
    have h := hmal (y ^ 2) hy2_Y 1 h1
    have heq : y ^ 2 * (1 : G)⁻¹ * y ^ 2 = y ^ 4 := by simp [pow_succ, mul_assoc]
    rwa [heq] at h
  have hypow_Y : ∀ i : Fin 5, y ^ i.1 ∈ Y := by
    intro i; fin_cases i <;> simp [h1, hy_Y, hy2_Y, hy3_Y, hy4_Y]
  have hclY_top : Subgroup.closure Y = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine Subgroup.closure_mono ?_
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hsubY hx_L
    · rw [Set.mem_singleton_iff.mp hu]; exact hy_Y
  have hL_norm : (malcevLeftStab Y).Normal :=
    ⟨fun r hr g ↦ hnormL g (by rw [hclY_top]; trivial) r hr⟩
  let S : Subgroup G :=
    { carrier := {g : G | ∃ r ∈ malcevLeftStab Y, ∃ i : Fin 5, g = r * y ^ i.1}
      one_mem' := ⟨1, one_mem _, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨r₁, hr₁, i₁, rfl⟩ ⟨r₂, hr₂, i₂, rfl⟩
        refine ⟨r₁ * (y ^ i₁.1 * r₂ * (y ^ i₁.1)⁻¹),
          mul_mem hr₁ (hL_norm.conj_mem r₂ hr₂ (y ^ i₁.1)),
          ⟨(i₁.1 + i₂.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        calc (r₁ * y ^ i₁.1) * (r₂ * y ^ i₂.1)
            = (r₁ * (y ^ i₁.1 * r₂ * (y ^ i₁.1)⁻¹)) * (y ^ i₁.1 * y ^ i₂.1) := by group
          _ = (r₁ * (y ^ i₁.1 * r₂ * (y ^ i₁.1)⁻¹)) * y ^ (i₁.1 + i₂.1) := by rw [← pow_add]
          _ = (r₁ * (y ^ i₁.1 * r₂ * (y ^ i₁.1)⁻¹)) * y ^ ((i₁.1 + i₂.1) % 5) := by
                rw [← pow_mod_five_eq y (h5 y) (i₁.1 + i₂.1)]
      inv_mem' := by
        rintro _ ⟨r, hr, i, rfl⟩
        refine ⟨(y ^ i.1)⁻¹ * r⁻¹ * y ^ i.1,
          by simpa using hL_norm.conj_mem r⁻¹ (inv_mem hr) (y ^ i.1)⁻¹,
          ⟨(4 * i.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        have hyinv : (y ^ i.1)⁻¹ = y ^ (4 * i.1) := by
          apply mul_left_cancel (a := y ^ i.1)
          rw [mul_inv_cancel, ← pow_add, show i.1 + 4 * i.1 = 5 * i.1 from by omega,
            pow_mul, h5 y, one_pow]
        calc (r * y ^ i.1)⁻¹
            = ((y ^ i.1)⁻¹ * r⁻¹ * y ^ i.1) * (y ^ i.1)⁻¹ := by group
          _ = ((y ^ i.1)⁻¹ * r⁻¹ * y ^ i.1) * y ^ (4 * i.1) := by rw [hyinv]
          _ = ((y ^ i.1)⁻¹ * r⁻¹ * y ^ i.1) * y ^ ((4 * i.1) % 5) := by
                rw [← pow_mod_five_eq y (h5 y) (4 * i.1)] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with hu_eq | hu
    · rw [hu_eq]; exact ⟨x, hx_L, 0, by simp⟩
    · rw [Set.mem_singleton_iff.mp hu]; exact ⟨1, one_mem _, 1, by simp⟩
  have hall_Y : ∀ g : G, g ∈ Y := by
    intro g
    have hgS : g ∈ S := by rw [hS_top]; trivial
    rcases hgS with ⟨r, hr, i, rfl⟩
    exact (hr (y ^ i.1)).mp (hypow_Y i)
  intro u hu
  let C : Subgroup G :=
    { carrier := {w : G | ∀ g : G, Commute z (g * w * g⁻¹)}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {a b} ha hb g ↦ by
        have heq : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
        rw [heq]; exact (ha g).mul_right (hb g)
      inv_mem' := fun {a} ha g ↦ by
        have heq : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
        rw [heq]; exact (ha g).inv_right }
  have _ : C.Normal := ⟨fun w hw t g ↦ by
    have heq : g * (t * w * t⁻¹) * g⁻¹ = (g * t) * w * (g * t)⁻¹ := by group
    rw [heq]; exact hw (g * t)⟩
  have hle : Subgroup.normalClosure (K : Set G) ≤ C := by
    apply Subgroup.normalClosure_le_normal
    intro k hk g
    have hcm := hall_Y g k hk
    change z * (g * k * g⁻¹) = (g * k * g⁻¹) * z
    calc z * (g * k * g⁻¹)
        = g * ((g⁻¹ * z * g) * k) * g⁻¹ := by group
      _ = g * (k * (g⁻¹ * z * g)) * g⁻¹ := by rw [hcm.eq]
      _ = (g * k * g⁻¹) * z := by group
  simpa using hle hu 1

/-- The `25` indexed words `x^a y x^{-b}` (`a, b : Fin 5`) of `PartnerEdges.md`. -/
def partnerGridWord {G : Type*} [Group G] (x y : G) (a b : Fin 5) : G :=
  x ^ a.1 * y * (x ^ b.1)⁻¹

private lemma sq_cube_eq_self_pes {G : Type*} [Group G] (h5 : IsExponentFive G) (u : G) :
    (u ^ 2) ^ 3 = u := by
  calc (u ^ 2) ^ 3 = u ^ 5 * u := by group
    _ = u := by rw [h5 u, one_mul]

private lemma exp5_pow_gen_loc {G : Type*} [Group G] (h5 : IsExponentFive G) (c : G)
    (ℓ : Fin 5) (hℓ : ℓ ≠ 0) :
    ∃ m : ℕ, (c ^ ℓ.1) ^ m = c := by
  have hpos : 1 ≤ ℓ.1 := Nat.one_le_iff_ne_zero.mpr fun h ↦ hℓ (Fin.ext h)
  have hle : ℓ.1 ≤ 4 := Nat.le_sub_one_of_lt ℓ.2
  generalize ℓ.1 = r at hpos hle
  interval_cases r
  · exact ⟨1, by simp⟩
  · exact ⟨3, by
      calc (c ^ 2) ^ 3 = c ^ 5 * c := by group
        _ = c := by rw [h5 c, one_mul]⟩
  · exact ⟨2, by
      calc (c ^ 3) ^ 2 = c ^ 5 * c := by group
        _ = c := by rw [h5 c, one_mul]⟩
  · exact ⟨4, by
      calc (c ^ 4) ^ 4 = (c ^ 5) ^ 3 * c := by simp only [pow_succ, pow_zero, one_mul]; group
        _ = c := by rw [h5 c, one_pow, one_mul]⟩

private lemma finite_singleton_pes {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x : G) : Finite ↥(Subgroup.closure ({x} : Set G)) := by
  let S : Subgroup G := Subgroup.closure ({x} : Set G)
  have hmem : ∀ z ∈ S, ∃ i : Fin 5, z = x ^ i.1 := by
    intro z hz
    refine Subgroup.closure_induction
      (fun y hy ↦ ⟨⟨1, by decide⟩, by rw [Set.mem_singleton_iff.mp hy, pow_one]⟩)
      ⟨⟨0, by decide⟩, (pow_zero x).symm⟩
      (fun a b _ _ ⟨i, ha⟩ ⟨j, hb⟩ ↦
        ⟨⟨(i.1 + j.1) % 5, Nat.mod_lt _ (by decide)⟩, by
          rw [ha, hb, ← pow_add, ← pow_mod_five_eq x (h5 x)]⟩)
      (fun a _ ⟨i, ha⟩ ↦
        ⟨⟨(4 * i.1) % 5, Nat.mod_lt _ (by decide)⟩, by
          rw [ha, ← pow_mod_five_eq x (h5 x) (4 * i.1)]
          apply mul_left_cancel (a := x ^ i.1)
          rw [mul_inv_cancel, ← pow_add, show i.1 + 4 * i.1 = 5 * i.1 from by omega,
            pow_mul, h5 x, one_pow]⟩)
      hz
  refine @Finite.of_surjective (Fin 5) ↥S inferInstance
    (fun i ↦ ⟨x ^ i.1, pow_mem (Subgroup.subset_closure (Set.mem_singleton x)) i.1⟩) ?_
  rintro ⟨z, hz⟩
  obtain ⟨i, hi⟩ := hmem z hz
  exact ⟨i, Subtype.ext hi.symm⟩

private lemma finite_comm_pair_pes {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x y : G) (hcomm : Commute x y) :
    Finite ↥(Subgroup.closure ({x, y} : Set G)) := by
  let L := Subgroup.closure ({x, y} : Set G)
  let xL : ↥L := ⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩
  let yL : ↥L := ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  have hgenL : Subgroup.closure ({xL, yL} : Set ↥L) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    let S := Subgroup.closure ({xL, yL} : Set ↥L)
    have hmap : z ∈ S.map L.subtype := by
      rw [MonoidHom.map_closure, Set.image_pair]; exact hz
    rcases hmap with ⟨w, hw, hwz⟩
    have heq : w = ⟨z, hz⟩ := Subtype.ext hwz
    rwa [← heq]
  have hcommL : Commute xL yL := Subtype.ext hcomm.eq
  have h5L : IsExponentFive ↥L := fun u ↦ Subtype.ext (h5 u.1)
  have habel : ∀ a b : ↥L, Commute a b := by
    have h1 : ∀ z : ↥L, Commute xL z := by
      intro z
      have hz : z ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
      induction hz using Subgroup.closure_induction with
      | mem w hw =>
        rcases Set.mem_insert_iff.mp hw with hw_eq | hw
        · rw [hw_eq]
        · rw [Set.mem_singleton_iff.mp hw]; exact hcommL
      | one => exact Commute.one_right xL
      | mul _ _ _ _ ha hb => exact ha.mul_right hb
      | inv _ _ ha => exact ha.inv_right
    have h2 : ∀ z : ↥L, Commute yL z := by
      intro z
      have hz : z ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
      induction hz using Subgroup.closure_induction with
      | mem w hw =>
        rcases Set.mem_insert_iff.mp hw with hw_eq | hw
        · rw [hw_eq]; exact hcommL.symm
        · rw [Set.mem_singleton_iff.mp hw]
      | one => exact Commute.one_right yL
      | mul _ _ _ _ ha hb => exact ha.mul_right hb
      | inv _ _ ha => exact ha.inv_right
    intro a b
    have ha : a ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
    induction ha using Subgroup.closure_induction with
    | mem w hw =>
      rcases Set.mem_insert_iff.mp hw with hw_eq | hw
      · rw [hw_eq]; exact h1 b
      · rw [Set.mem_singleton_iff.mp hw]; exact h2 b
    | one => exact Commute.one_left b
    | mul _ _ _ _ ha₁ ha₂ => exact ha₁.mul_left ha₂
    | inv _ _ ha₁ => exact ha₁.inv_left
  let S : Subgroup ↥L :=
    { carrier := {q : ↥L | ∃ i j : Fin 5, q = xL ^ i.1 * yL ^ j.1}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i1, j1, rfl⟩ ⟨i2, j2, rfl⟩
        refine ⟨⟨(i1.1 + i2.1) % 5, Nat.mod_lt _ (by decide)⟩,
                ⟨(j1.1 + j2.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        calc (xL ^ i1.1 * yL ^ j1.1) * (xL ^ i2.1 * yL ^ j2.1)
            = xL ^ i1.1 * (yL ^ j1.1 * xL ^ i2.1) * yL ^ j2.1 := by group
          _ = xL ^ i1.1 * (xL ^ i2.1 * yL ^ j1.1) * yL ^ j2.1 := by
                rw [(habel (yL ^ j1.1) (xL ^ i2.1)).eq]
          _ = (xL ^ i1.1 * xL ^ i2.1) * (yL ^ j1.1 * yL ^ j2.1) := by group
          _ = xL ^ (i1.1 + i2.1) * yL ^ (j1.1 + j2.1) := by rw [← pow_add, ← pow_add]
          _ = xL ^ ((i1.1 + i2.1) % 5) * yL ^ ((j1.1 + j2.1) % 5) := by
                rw [← pow_mod_five_eq xL (h5L xL) (i1.1 + i2.1),
                    ← pow_mod_five_eq yL (h5L yL) (j1.1 + j2.1)]
      inv_mem' := by
        rintro _ ⟨i, j, rfl⟩
        refine ⟨⟨(4 * i.1) % 5, Nat.mod_lt _ (by decide)⟩,
                ⟨(4 * j.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        have hxi : (xL ^ i.1)⁻¹ = xL ^ (4 * i.1) := by
          apply mul_left_cancel (a := xL ^ i.1)
          rw [mul_inv_cancel, ← pow_add, show i.1 + 4 * i.1 = 5 * i.1 from by omega,
            pow_mul, h5L xL, one_pow]
        have hyj : (yL ^ j.1)⁻¹ = yL ^ (4 * j.1) := by
          apply mul_left_cancel (a := yL ^ j.1)
          rw [mul_inv_cancel, ← pow_add, show j.1 + 4 * j.1 = 5 * j.1 from by omega,
            pow_mul, h5L yL, one_pow]
        calc (xL ^ i.1 * yL ^ j.1)⁻¹ = (yL ^ j.1)⁻¹ * (xL ^ i.1)⁻¹ := by group
          _ = xL ^ (4 * i.1) * yL ^ (4 * j.1) := by rw [hxi, hyj, (habel _ _).eq]
          _ = xL ^ ((4 * i.1) % 5) * yL ^ ((4 * j.1) % 5) := by
                rw [← pow_mod_five_eq xL (h5L xL) (4 * i.1),
                    ← pow_mod_five_eq yL (h5L yL) (4 * j.1)] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hgenL, Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simp⟩
    · rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by simp⟩
  refine Finite.of_surjective (fun p : Fin 5 × Fin 5 ↦ xL ^ p.1.1 * yL ^ p.2.1) ?_
  intro q
  have hq : q ∈ S := by rw [hS_top]; trivial
  rcases hq with ⟨i, j, hij⟩
  exact ⟨(i, j), hij.symm⟩

private lemma map_finiteResidual_le_pes {A B : Type*} [Group A] [Group B] (f : A →* B) :
    (finiteResidual A).map f ≤ finiteResidual B := by
  rintro _ ⟨a, ha, rfl⟩
  refine Subgroup.mem_sInf.mpr fun N ⟨hN_norm, hN_fi⟩ ↦ ?_
  have : N.Normal := hN_norm
  have : N.FiniteIndex := hN_fi
  have : (N.comap f).Normal := inferInstance
  have hQ_fin : Finite (B ⧸ N) := Subgroup.finiteIndex_iff_finite_quotient.mp hN_fi
  let liftHom : A ⧸ N.comap f →* B ⧸ N :=
    QuotientGroup.lift (N.comap f) ((QuotientGroup.mk' N).comp f) (fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr hx)
  have hinj : Function.Injective liftHom := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MonoidHom.mem_ker] at hq
    have hfx : f x ∈ N := (QuotientGroup.eq_one_iff (f x)).mp hq
    exact (QuotientGroup.eq_one_iff x).mpr hfx
  have hA_fin : Finite (A ⧸ N.comap f) := Finite.of_injective liftHom hinj
  exact Subgroup.mem_sInf.mp ha (N.comap f)
    ⟨inferInstance, Subgroup.finiteIndex_iff_finite_quotient.mpr hA_fin⟩

private lemma fg_closure_pair_pes {G : Type*} [Group G] (x y : G) :
    Group.FG ↥(Subgroup.closure ({x, y} : Set G)) := by
  let M := Subgroup.closure ({x, y} : Set G)
  let xM : ↥M := ⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩
  let yM : ↥M := ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  have htop : Subgroup.closure ({xM, yM} : Set ↥M) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    let S := Subgroup.closure ({xM, yM} : Set ↥M)
    have hmap : z ∈ S.map M.subtype := by
      rw [MonoidHom.map_closure, Set.image_pair]; exact hz
    rcases hmap with ⟨w, hw, hwz⟩
    have heq : w = ⟨z, hz⟩ := Subtype.ext hwz
    rwa [← heq]
  exact Group.fg_iff.mpr ⟨{xM, yM}, htop, (Set.finite_singleton yM).insert xM⟩

/-- **`PartnerEdges.md` §1 Repeated-Difference Residual Centralization & Incoming/Outgoing FC
Theorem:** In any `2`-generated group `G = ⟨x, y⟩` of exponent dividing `5` with `ps : PartnerSystem G`
and `hfi`, put `L_- = ⟨x, y x y⁻¹⟩` and `L_+ = ⟨x, y⁻¹ x y⟩`.
1. A repeated nonzero difference `(u, v)` (`u ≠ 0`, `v ≠ 0`, `a₁ ≠ a₂`) of source ratios in
   `ps.F (g⁻¹ h g)` forces `g⁻¹ h g` (and every `x`-orbit translate `(g x^r)⁻¹ h (g x^r)`) to
   centralize `K_{L_-}`.
2. A repeated nonzero difference `(u, v)` (`b₁ ≠ b₂`) of target ratios in `ps.F (g⁻¹ h g)` forces
   `g⁻¹ h g` (and every `x`-orbit translate) to centralize `K_{L_+}`.
3. If at some `g : G`, `g⁻¹ h g` centralizes both `K_{L_-}` and `K_{L_+}`, then `h ∈ fcCenter G`. -/
theorem partnerEdges_repeated_diff_centralizes_residuals {G : Type*} [Group G]
    (h5 : IsExponentFive G) (ps : PartnerSystem G) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hfi : ∀ u v : G, (finiteResidual ↥(Subgroup.closure ({u, v} : Set G))).FiniteIndex)
    (h : G) :
    let Lminus := Subgroup.closure ({x, y * x * y⁻¹} : Set G)
    let Lplus := Subgroup.closure ({x, y⁻¹ * x * y} : Set G)
    (∀ (g : G) (u v a₁ b₁ a₂ b₂ : Fin 5),
      u ≠ 0 → v ≠ 0 → a₁ ≠ a₂ →
      partnerGridWord x y a₁ b₁ * (partnerGridWord x y (a₁ + u) (b₁ + v))⁻¹ ∈
        ps.F (g⁻¹ * h * g) →
      partnerGridWord x y a₂ b₂ * (partnerGridWord x y (a₂ + u) (b₂ + v))⁻¹ ∈
        ps.F (g⁻¹ * h * g) →
      ∀ (r : Fin 5), ∀ k ∈ finiteResidual ↥Lminus,
        Commute ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1)) (k : G)) ∧
    (∀ (g : G) (u v a₁ b₁ a₂ b₂ : Fin 5),
      u ≠ 0 → v ≠ 0 → b₁ ≠ b₂ →
      (partnerGridWord x y a₁ b₁)⁻¹ * partnerGridWord x y (a₁ + u) (b₁ + v) ∈
        ps.F (g⁻¹ * h * g) →
      (partnerGridWord x y a₂ b₂)⁻¹ * partnerGridWord x y (a₂ + u) (b₂ + v) ∈
        ps.F (g⁻¹ * h * g) →
      ∀ (r : Fin 5), ∀ k ∈ finiteResidual ↥Lplus,
        Commute ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1)) (k : G)) ∧
    (∀ g : G,
      (∀ k ∈ finiteResidual ↥Lminus, Commute (g⁻¹ * h * g) (k : G)) →
      (∀ k ∈ finiteResidual ↥Lplus, Commute (g⁻¹ * h * g) (k : G)) →
      h ∈ fcCenter G) := by
  intro Lminus Lplus
  have hpow_add_fin5 : ∀ (c d : Fin 5), x ^ (c + d).1 = x ^ c.1 * x ^ d.1 := fun c d ↦ by
    have hv : (c + d).1 = (c.1 + d.1) % 5 := rfl
    rw [hv, ← pow_mod_five_eq x (h5 x), pow_add]
  refine ⟨?_, ?_, ?_⟩
  · intro g u v a₁ b₁ a₂ b₂ hu hv ha hR₁ hR₂ r k hk
    set R₁ := partnerGridWord x y a₁ b₁ * (partnerGridWord x y (a₁ + u) (b₁ + v))⁻¹
    set R₂ := partnerGridWord x y a₂ b₂ * (partnerGridWord x y (a₂ + u) (b₂ + v))⁻¹
    set d : Fin 5 := a₁ - a₂
    have hd : d ≠ 0 := sub_ne_zero.mpr ha
    have hR₁_formula : R₁ = x ^ a₁.1 * (y * x ^ v.1 * y⁻¹ * (x ^ u.1)⁻¹) * (x ^ a₁.1)⁻¹ := by
      dsimp [R₁, partnerGridWord]
      rw [hpow_add_fin5 a₁ u, hpow_add_fin5 b₁ v]
      group
    have hR₂_formula : R₂ = x ^ a₂.1 * (y * x ^ v.1 * y⁻¹ * (x ^ u.1)⁻¹) * (x ^ a₂.1)⁻¹ := by
      dsimp [R₂, partnerGridWord]
      rw [hpow_add_fin5 a₂ u, hpow_add_fin5 b₂ v]
      group
    have hR₂_conj : (x ^ d.1)⁻¹ * R₁ * x ^ d.1 = R₂ := by
      have ha₁_eq : a₂ + d = a₁ := add_sub_cancel a₂ a₁
      have hx_eq : x ^ a₁.1 = x ^ a₂.1 * x ^ d.1 := by
        rw [← ha₁_eq, hpow_add_fin5 a₂ d]
      rw [hR₁_formula, hR₂_formula, hx_eq]
      group
    have hcl_eq : Subgroup.closure ({R₁, x ^ d.1} : Set G) = Lminus := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro w hw
        have hxm : x ∈ Lminus := Subgroup.subset_closure (Set.mem_insert x _)
        have hyxm : y * x * y⁻¹ ∈ Lminus :=
          Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton _))
        have hyx_pow : y * x ^ v.1 * y⁻¹ = (y * x * y⁻¹) ^ v.1 := by
          clear * -
          induction v.1 with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, ← ih]; group
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · rw [hR₁_formula, hyx_pow]
          exact Lminus.mul_mem (Lminus.mul_mem (Lminus.pow_mem hxm _)
            (Lminus.mul_mem (Lminus.pow_mem hyxm _) (Lminus.inv_mem (Lminus.pow_mem hxm _))))
            (Lminus.inv_mem (Lminus.pow_mem hxm _))
        · rw [Set.mem_singleton_iff.mp hw]; exact Lminus.pow_mem hxm _
      · rw [Subgroup.closure_le]
        intro w hw
        let S := Subgroup.closure ({R₁, x ^ d.1} : Set G)
        have hR₁S : R₁ ∈ S := Subgroup.subset_closure (Set.mem_insert _ _)
        have hxdS : x ^ d.1 ∈ S :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rcases exp5_pow_gen_loc h5 x d hd with ⟨m, hm⟩
        have hxS : x ∈ S := hm ▸ S.pow_mem hxdS m
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact hxS
        · rw [Set.mem_singleton_iff.mp hw]
          have hcore : y * x ^ v.1 * y⁻¹ ∈ S := by
            have heq : (x ^ a₁.1)⁻¹ * R₁ * x ^ a₁.1 * x ^ u.1 = y * x ^ v.1 * y⁻¹ := by
              rw [hR₁_formula]; group
            rw [← heq]
            exact S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem (S.pow_mem hxS _)) hR₁S)
              (S.pow_mem hxS _)) (S.pow_mem hxS _)
          rcases exp5_pow_gen_loc h5 (y * x * y⁻¹) v hv with ⟨mv, hmv⟩
          have hyx_pow : (y * x * y⁻¹) ^ v.1 = y * x ^ v.1 * y⁻¹ := by
            clear * -
            induction v.1 with
            | zero => simp
            | succ n ih => rw [pow_succ, pow_succ, ih]; group
          rw [← hmv, hyx_pow]
          exact S.pow_mem hcore mv
    let iso : ↥(Subgroup.closure ({R₁, x ^ d.1} : Set G)) ≃* ↥Lminus :=
      MulEquiv.subgroupCongr hcl_eq
    have hx_in_Lm : x ∈ Lminus := Subgroup.subset_closure (Set.mem_insert x _)
    let xLm : ↥Lminus := ⟨x, hx_in_Lm⟩
    have hk_rot : xLm ^ r.1 * k * (xLm ^ r.1)⁻¹ ∈ finiteResidual ↥Lminus :=
      (finiteResidual_normal ↥Lminus).conj_mem k hk (xLm ^ r.1)
    have hk' : iso.symm (xLm ^ r.1 * k * (xLm ^ r.1)⁻¹) ∈
        finiteResidual ↥(Subgroup.closure ({R₁, x ^ d.1} : Set G)) := by
      simpa using map_finiteResidual_le_pes iso.symm.toMonoidHom ⟨_, hk_rot, rfl⟩
    have hcm0 := ps.adj_cent (g⁻¹ * h * g) R₁ (x ^ d.1) hR₁ (hR₂_conj.symm ▸ hR₂) _ hk'
    have hval : (iso.symm (xLm ^ r.1 * k * (xLm ^ r.1)⁻¹) : G) =
        x ^ r.1 * (k : G) * (x ^ r.1)⁻¹ := rfl
    rw [hval] at hcm0
    change ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1)) * (k : G) =
      (k : G) * ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1))
    calc ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1)) * (k : G)
        = (x ^ r.1)⁻¹ * ((g⁻¹ * h * g) * (x ^ r.1 * (k : G) * (x ^ r.1)⁻¹)) * x ^ r.1 := by group
      _ = (x ^ r.1)⁻¹ * ((x ^ r.1 * (k : G) * (x ^ r.1)⁻¹) * (g⁻¹ * h * g)) * x ^ r.1 := by
            rw [hcm0.eq]
      _ = (k : G) * ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1)) := by group
  · intro g u v a₁ b₁ a₂ b₂ hu hv hb hT₁ hT₂ r k hk
    set T₁ := (partnerGridWord x y a₁ b₁)⁻¹ * partnerGridWord x y (a₁ + u) (b₁ + v)
    set T₂ := (partnerGridWord x y a₂ b₂)⁻¹ * partnerGridWord x y (a₂ + u) (b₂ + v)
    set d : Fin 5 := b₁ - b₂
    have hd : d ≠ 0 := sub_ne_zero.mpr hb
    have hT₁_formula : T₁ = x ^ b₁.1 * (y⁻¹ * x ^ u.1 * y * (x ^ v.1)⁻¹) * (x ^ b₁.1)⁻¹ := by
      dsimp [T₁, partnerGridWord]
      rw [hpow_add_fin5 a₁ u, hpow_add_fin5 b₁ v]
      group
    have hT₂_formula : T₂ = x ^ b₂.1 * (y⁻¹ * x ^ u.1 * y * (x ^ v.1)⁻¹) * (x ^ b₂.1)⁻¹ := by
      dsimp [T₂, partnerGridWord]
      rw [hpow_add_fin5 a₂ u, hpow_add_fin5 b₂ v]
      group
    have hT₂_conj : (x ^ d.1)⁻¹ * T₁ * x ^ d.1 = T₂ := by
      have hb₁_eq : b₂ + d = b₁ := add_sub_cancel b₂ b₁
      have hx_eq : x ^ b₁.1 = x ^ b₂.1 * x ^ d.1 := by
        rw [← hb₁_eq, hpow_add_fin5 b₂ d]
      rw [hT₁_formula, hT₂_formula, hx_eq]
      group
    have hcl_eq : Subgroup.closure ({T₁, x ^ d.1} : Set G) = Lplus := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro w hw
        have hxm : x ∈ Lplus := Subgroup.subset_closure (Set.mem_insert x _)
        have hyxm : y⁻¹ * x * y ∈ Lplus :=
          Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton _))
        have hyx_pow : y⁻¹ * x ^ u.1 * y = (y⁻¹ * x * y) ^ u.1 := by
          clear * -
          induction u.1 with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, ← ih]; group
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · rw [hT₁_formula, hyx_pow]
          exact Lplus.mul_mem (Lplus.mul_mem (Lplus.pow_mem hxm _)
            (Lplus.mul_mem (Lplus.pow_mem hyxm _) (Lplus.inv_mem (Lplus.pow_mem hxm _))))
            (Lplus.inv_mem (Lplus.pow_mem hxm _))
        · rw [Set.mem_singleton_iff.mp hw]; exact Lplus.pow_mem hxm _
      · rw [Subgroup.closure_le]
        intro w hw
        let S := Subgroup.closure ({T₁, x ^ d.1} : Set G)
        have hT₁S : T₁ ∈ S := Subgroup.subset_closure (Set.mem_insert _ _)
        have hxdS : x ^ d.1 ∈ S :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rcases exp5_pow_gen_loc h5 x d hd with ⟨m, hm⟩
        have hxS : x ∈ S := hm ▸ S.pow_mem hxdS m
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact hxS
        · rw [Set.mem_singleton_iff.mp hw]
          have hcore : y⁻¹ * x ^ u.1 * y ∈ S := by
            have heq : (x ^ b₁.1)⁻¹ * T₁ * x ^ b₁.1 * x ^ v.1 = y⁻¹ * x ^ u.1 * y := by
              rw [hT₁_formula]; group
            rw [← heq]
            exact S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem (S.pow_mem hxS _)) hT₁S)
              (S.pow_mem hxS _)) (S.pow_mem hxS _)
          rcases exp5_pow_gen_loc h5 (y⁻¹ * x * y) u hu with ⟨mu, hmu⟩
          have hyx_pow : (y⁻¹ * x * y) ^ u.1 = y⁻¹ * x ^ u.1 * y := by
            clear * -
            induction u.1 with
            | zero => simp
            | succ n ih => rw [pow_succ, pow_succ, ih]; group
          rw [← hmu, hyx_pow]
          exact S.pow_mem hcore mu
    let iso : ↥(Subgroup.closure ({T₁, x ^ d.1} : Set G)) ≃* ↥Lplus :=
      MulEquiv.subgroupCongr hcl_eq
    have hx_in_Lp : x ∈ Lplus := Subgroup.subset_closure (Set.mem_insert x _)
    let xLp : ↥Lplus := ⟨x, hx_in_Lp⟩
    have hk_rot : xLp ^ r.1 * k * (xLp ^ r.1)⁻¹ ∈ finiteResidual ↥Lplus :=
      (finiteResidual_normal ↥Lplus).conj_mem k hk (xLp ^ r.1)
    have hk' : iso.symm (xLp ^ r.1 * k * (xLp ^ r.1)⁻¹) ∈
        finiteResidual ↥(Subgroup.closure ({T₁, x ^ d.1} : Set G)) := by
      simpa using map_finiteResidual_le_pes iso.symm.toMonoidHom ⟨_, hk_rot, rfl⟩
    have hcm0 := ps.adj_cent (g⁻¹ * h * g) T₁ (x ^ d.1) hT₁ (hT₂_conj.symm ▸ hT₂) _ hk'
    have hval : (iso.symm (xLp ^ r.1 * k * (xLp ^ r.1)⁻¹) : G) =
        x ^ r.1 * (k : G) * (x ^ r.1)⁻¹ := rfl
    rw [hval] at hcm0
    change ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1)) * (k : G) =
      (k : G) * ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1))
    calc ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1)) * (k : G)
        = (x ^ r.1)⁻¹ * ((g⁻¹ * h * g) * (x ^ r.1 * (k : G) * (x ^ r.1)⁻¹)) * x ^ r.1 := by group
      _ = (x ^ r.1)⁻¹ * ((x ^ r.1 * (k : G) * (x ^ r.1)⁻¹) * (g⁻¹ * h * g)) * x ^ r.1 := by
            rw [hcm0.eq]
      _ = (k : G) * ((g * x ^ r.1)⁻¹ * h * (g * x ^ r.1)) := by group
  · intro g hcent_m hcent_p
    set z := g⁻¹ * h * g
    let K : Subgroup G := (finiteResidual ↥Lplus).map Lplus.subtype
    have hFG_Lp : Group.FG ↥Lplus := fg_closure_pair_pes x (y⁻¹ * x * y)
    have hfi_Lp : (finiteResidual ↥Lplus).FiniteIndex := hfi x (y⁻¹ * x * y)
    have h5Lp : IsExponentFive ↥Lplus := fun u ↦ Subtype.ext (h5 u.1)
    have hperf_sub : ⁅finiteResidual ↥Lplus, finiteResidual ↥Lplus⁆ = finiteResidual ↥Lplus :=
      @exponent_five_finiteResidual_perfect ↥Lplus _ hFG_Lp h5Lp hfi_Lp
    have hKperf : ⁅K, K⁆ = K := by
      dsimp [K]
      rw [← Subgroup.map_commutator, hperf_sub]
    have hx_in_Lp : x ∈ Lplus := Subgroup.subset_closure (Set.mem_insert x _)
    let xLp : ↥Lplus := ⟨x, hx_in_Lp⟩
    have hx_norm : ∀ k ∈ K, x * k * x⁻¹ ∈ K ∧ x⁻¹ * k * x ∈ K := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨⟨xLp * k * xLp⁻¹, (finiteResidual_normal ↥Lplus).conj_mem k hk xLp, rfl⟩,
             ⟨xLp⁻¹ * k * xLp, by
               simpa using (finiteResidual_normal ↥Lplus).conj_mem k hk xLp⁻¹, rfl⟩⟩
    have hz_K : ∀ k ∈ K, Commute z k := by
      rintro _ ⟨k, hk, rfl⟩; exact hcent_p k hk
    have hLp_conj : Lplus.map (MulAut.conj y).toMonoidHom = Lminus := by
      rw [MonoidHom.map_closure, Set.image_pair]
      change Subgroup.closure ({y * x * y⁻¹, y * (y⁻¹ * x * y) * y⁻¹} : Set G) = Lminus
      have h2 : y * (y⁻¹ * x * y) * y⁻¹ = x := by group
      rw [h2, Set.pair_comm]
    let isoPM : ↥Lplus ≃* ↥Lminus :=
      (Subgroup.equivMapOfInjective Lplus _ (MulAut.conj y).injective).trans
        (MulEquiv.subgroupCongr hLp_conj)
    have hzy_K : ∀ k ∈ K, Commute (y⁻¹ * z * y) k := by
      rintro _ ⟨k, hk, rfl⟩
      have hk_m : isoPM k ∈ finiteResidual ↥Lminus :=
        map_finiteResidual_le_pes isoPM.toMonoidHom ⟨k, hk, rfl⟩
      have hcm := hcent_m (isoPM k) hk_m
      have hval : (isoPM k : G) = y * (k : G) * y⁻¹ := rfl
      rw [hval] at hcm
      change (y⁻¹ * z * y) * (k : G) = (k : G) * (y⁻¹ * z * y)
      calc (y⁻¹ * z * y) * (k : G)
          = y⁻¹ * (z * (y * (k : G) * y⁻¹)) * y := by group
        _ = y⁻¹ * ((y * (k : G) * y⁻¹) * z) * y := by rw [hcm.eq]
        _ = (k : G) * (y⁻¹ * z * y) := by group
    let N : Subgroup G := Subgroup.normalClosure (K : Set G)
    have hz_cent_N : ∀ u ∈ N, Commute z u :=
      perfect_centralizer_two_gen_propagation h5 x y hgen K hKperf hx_norm z hz_K hzy_K
    let Q := G ⧸ N
    let π : G →* Q := QuotientGroup.mk' N
    have h5Q : IsExponentFive Q := by
      intro q; obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, h5 w, QuotientGroup.mk_one]
    have hQ_Lp_fin : Finite (↥Lplus ⧸ finiteResidual ↥Lplus) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp hfi_Lp
    let descLp : ↥Lplus ⧸ finiteResidual ↥Lplus →* Q :=
      QuotientGroup.lift (finiteResidual ↥Lplus) (π.comp Lplus.subtype) (fun k hk ↦
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨k, hk, rfl⟩))
    have hclQ_le : Subgroup.closure ({π x, (π y)⁻¹ * π x * π y} : Set Q) ≤ descLp.range := by
      rw [Subgroup.closure_le]
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact ⟨QuotientGroup.mk ⟨x, Subgroup.subset_closure (Set.mem_insert x _)⟩, rfl⟩
      · rw [Set.mem_singleton_iff.mp hq]
        refine ⟨QuotientGroup.mk
          ⟨y⁻¹ * x * y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton _))⟩,
          ?_⟩
        change π (y⁻¹ * x * y) = (π y)⁻¹ * π x * π y
        simp
    have hrange_fin : Finite ↥descLp.range :=
      @Finite.of_surjective _ _ hQ_Lp_fin descLp.rangeRestrict descLp.rangeRestrict_surjective
    have hadjQ_fin : Finite ↥(Subgroup.closure ({π x, (π y)⁻¹ * π x * π y} : Set Q)) :=
      @Finite.of_injective _ _ hrange_fin (Subgroup.inclusion hclQ_le)
        (Subgroup.inclusion_injective hclQ_le)
    rw [exponent_five_adjacent_finite_iff h5Q (π x) (π y)] at hadjQ_fin
    have htopQ : Subgroup.closure ({π x, π y} : Set Q) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)
    rw [htopQ] at hadjQ_fin
    have hQ_fin : Finite Q := @Finite.of_equiv _ _ hadjQ_fin Subgroup.topEquiv.toEquiv
    have hN_fi : N.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hQ_fin
    have : N.FiniteIndex := hN_fi
    have hN_le_Cz : N ≤ Subgroup.centralizer ({z} : Set G) := by
      intro u hu
      refine Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_
      rw [Set.mem_singleton_iff.mp hw]
      exact (hz_cent_N u hu).eq
    have hz_FC : z ∈ fcCenter G := Subgroup.finiteIndex_of_le hN_le_Cz
    have hh_eq : g * z * g⁻¹ = h := by dsimp [z]; group
    rw [← hh_eq]
    exact (fcCenter_normal G).conj_mem z hz_FC g

private def fin3PtPes (p₁ p₂ p₃ : Fin 5 × Fin 5) : Fin 3 → Fin 5 × Fin 5
  | 0 => p₁ | 1 => p₂ | 2 => p₃

private def slopes23OkPes (p q : Fin 5 × Fin 5) : Bool :=
  (q.1 - p.1 != 0) && ((q.2 - p.2 == 2 * (q.1 - p.1)) || (q.2 - p.2 == 3 * (q.1 - p.1)))

private def repeatDiff3OkPes (p₁ p₂ p₃ : Fin 5 × Fin 5) (i₁ j₁ i₂ j₂ : Fin 3) : Bool :=
  let q₁ := fin3PtPes p₁ p₂ p₃ i₁
  let r₁ := fin3PtPes p₁ p₂ p₃ j₁
  let q₂ := fin3PtPes p₁ p₂ p₃ i₂
  let r₂ := fin3PtPes p₁ p₂ p₃ j₂
  (r₁.1 - q₁.1 != 0) && (r₁.2 - q₁.2 != 0) &&
  (q₁.1 != q₂.1) && (q₁.2 != q₂.2) &&
  (r₁.1 - q₁.1 == r₂.1 - q₂.1) && (r₁.2 - q₁.2 == r₂.2 - q₂.2)

private def allFin3Pes : List (Fin 3) := [0, 1, 2]
private def allFin5Pes : List (Fin 5) := [0, 1, 2, 3, 4]

private def checkAllSlopes23Pes : Bool :=
  allFin5Pes.all fun u₂ ↦ allFin5Pes.all fun v₂ ↦
  allFin5Pes.all fun u₃ ↦ allFin5Pes.all fun v₃ ↦
    let p₁ : Fin 5 × Fin 5 := (0, 0)
    let p₂ : Fin 5 × Fin 5 := (u₂, v₂)
    let p₃ : Fin 5 × Fin 5 := (u₃, v₃)
    if (p₁ != p₂) && (p₁ != p₃) && (p₂ != p₃) &&
       slopes23OkPes p₁ p₂ && slopes23OkPes p₁ p₃ && slopes23OkPes p₂ p₃ then
      allFin3Pes.any fun i₁ ↦ allFin3Pes.any fun j₁ ↦
      allFin3Pes.any fun i₂ ↦ allFin3Pes.any fun j₂ ↦
        repeatDiff3OkPes p₁ p₂ p₃ i₁ j₁ i₂ j₂
    else true

private lemma checkAllSlopes23Pes_true : checkAllSlopes23Pes = true := by decide +kernel

private lemma fin5_three_points_slopes23_repeat_diff :
    ∀ p₁ p₂ p₃ : Fin 5 × Fin 5,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      (p₂.1 - p₁.1 ≠ 0 ∧ (p₂.2 - p₁.2 = 2 * (p₂.1 - p₁.1) ∨ p₂.2 - p₁.2 = 3 * (p₂.1 - p₁.1))) →
      (p₃.1 - p₁.1 ≠ 0 ∧ (p₃.2 - p₁.2 = 2 * (p₃.1 - p₁.1) ∨ p₃.2 - p₁.2 = 3 * (p₃.1 - p₁.1))) →
      (p₃.1 - p₂.1 ≠ 0 ∧ (p₃.2 - p₂.2 = 2 * (p₃.1 - p₂.1) ∨ p₃.2 - p₂.2 = 3 * (p₃.1 - p₂.1))) →
      ∃ q₁ r₁ q₂ r₂ : Fin 5 × Fin 5,
        q₁ ∈ ({p₁, p₂, p₃} : Finset (Fin 5 × Fin 5)) ∧
        r₁ ∈ ({p₁, p₂, p₃} : Finset (Fin 5 × Fin 5)) ∧
        q₂ ∈ ({p₁, p₂, p₃} : Finset (Fin 5 × Fin 5)) ∧
        r₂ ∈ ({p₁, p₂, p₃} : Finset (Fin 5 × Fin 5)) ∧
        r₁.1 - q₁.1 ≠ 0 ∧ r₁.2 - q₁.2 ≠ 0 ∧
        q₁.1 ≠ q₂.1 ∧ q₁.2 ≠ q₂.2 ∧
        r₁.1 - q₁.1 = r₂.1 - q₂.1 ∧ r₁.2 - q₁.2 = r₂.2 - q₂.2 := by
  intro p₁ p₂ p₃ h12 h13 h23 hs12 hs13 hs23
  let u₂ := p₂.1 - p₁.1
  let v₂ := p₂.2 - p₁.2
  let u₃ := p₃.1 - p₁.1
  let v₃ := p₃.2 - p₁.2
  have hmem5 : ∀ z : Fin 5, z ∈ allFin5Pes := by decide
  have hu2_mem : u₂ ∈ allFin5Pes := hmem5 u₂
  have hv2_mem : v₂ ∈ allFin5Pes := hmem5 v₂
  have hu3_mem : u₃ ∈ allFin5Pes := hmem5 u₃
  have hv3_mem : v₃ ∈ allFin5Pes := hmem5 v₃
  have hall := checkAllSlopes23Pes_true
  unfold checkAllSlopes23Pes at hall
  have h1 := ((List.all_eq_true.mp hall) u₂ hu2_mem)
  have h2 := ((List.all_eq_true.mp h1) v₂ hv2_mem)
  have h3 := ((List.all_eq_true.mp h2) u₃ hu3_mem)
  have h4 := ((List.all_eq_true.mp h3) v₃ hv3_mem)
  let q₁' : Fin 5 × Fin 5 := (0, 0)
  let q₂' : Fin 5 × Fin 5 := (u₂, v₂)
  let q₃' : Fin 5 × Fin 5 := (u₃, v₃)
  have hne12' : (q₁' != q₂') = true := bne_iff_ne.mpr fun h ↦ h12 <|
    Prod.ext (eq_of_sub_eq_zero (Prod.mk.inj h).1.symm).symm
             (eq_of_sub_eq_zero (Prod.mk.inj h).2.symm).symm
  have hne13' : (q₁' != q₃') = true := bne_iff_ne.mpr fun h ↦ h13 <|
    Prod.ext (eq_of_sub_eq_zero (Prod.mk.inj h).1.symm).symm
             (eq_of_sub_eq_zero (Prod.mk.inj h).2.symm).symm
  have hne23' : (q₂' != q₃') = true := bne_iff_ne.mpr fun h ↦ h23 <|
    Prod.ext (sub_left_inj.mp (Prod.mk.inj h).1) (sub_left_inj.mp (Prod.mk.inj h).2)
  have hsl12' : slopes23OkPes q₁' q₂' = true := by
    dsimp [slopes23OkPes, q₁', q₂', u₂, v₂]
    simp only [sub_zero, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
    exact hs12
  have hsl13' : slopes23OkPes q₁' q₃' = true := by
    dsimp [slopes23OkPes, q₁', q₃', u₃, v₃]
    simp only [sub_zero, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
    exact hs13
  have hsl23' : slopes23OkPes q₂' q₃' = true := by
    dsimp [slopes23OkPes, q₂', q₃', u₂, v₂, u₃, v₃]
    have hd1 : p₃.1 - p₁.1 - (p₂.1 - p₁.1) = p₃.1 - p₂.1 := sub_sub_sub_cancel_right _ _ _
    have hd2 : p₃.2 - p₁.2 - (p₂.2 - p₁.2) = p₃.2 - p₂.2 := sub_sub_sub_cancel_right _ _ _
    rw [hd1, hd2]
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
    exact hs23
  have hcond : ((q₁' != q₂') && (q₁' != q₃') && (q₂' != q₃') &&
      slopes23OkPes q₁' q₂' && slopes23OkPes q₁' q₃' && slopes23OkPes q₂' q₃') = true := by
    simp [hne12', hne13', hne23', hsl12', hsl13', hsl23']
  dsimp only at h4
  change (if ((q₁' != q₂') && (q₁' != q₃') && (q₂' != q₃') &&
      slopes23OkPes q₁' q₂' && slopes23OkPes q₁' q₃' && slopes23OkPes q₂' q₃') then _ else true) =
      true at h4
  rw [hcond] at h4
  simp only [↓reduceIte] at h4
  obtain ⟨i₁, _, hi₁⟩ := List.any_eq_true.mp h4
  obtain ⟨j₁, _, hj₁⟩ := List.any_eq_true.mp hi₁
  obtain ⟨i₂, _, hi₂⟩ := List.any_eq_true.mp hj₁
  obtain ⟨j₂, _, hj₂⟩ := List.any_eq_true.mp hi₂
  have hpt_add : ∀ idx : Fin 3,
      (fin3PtPes p₁ p₂ p₃ idx).1 = p₁.1 + (fin3PtPes q₁' q₂' q₃' idx).1 ∧
      (fin3PtPes p₁ p₂ p₃ idx).2 = p₁.2 + (fin3PtPes q₁' q₂' q₃' idx).2 := by
    intro idx; fin_cases idx
    · simp [fin3PtPes, q₁']
    · simp [fin3PtPes, q₂', u₂, v₂, add_sub_cancel]
    · simp [fin3PtPes, q₃', u₃, v₃, add_sub_cancel]
  have hpt_mem : ∀ idx : Fin 3, fin3PtPes p₁ p₂ p₃ idx ∈ ({p₁, p₂, p₃} : Finset (Fin 5 × Fin 5)) := by
    intro idx; fin_cases idx <;> simp [fin3PtPes]
  refine ⟨fin3PtPes p₁ p₂ p₃ i₁, fin3PtPes p₁ p₂ p₃ j₁,
          fin3PtPes p₁ p₂ p₃ i₂, fin3PtPes p₁ p₂ p₃ j₂,
          hpt_mem i₁, hpt_mem j₁, hpt_mem i₂, hpt_mem j₂, ?_⟩
  dsimp [repeatDiff3OkPes] at hj₂
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hj₂
  rcases hj₂ with ⟨⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩, h6'⟩
  have hdiff1 : ∀ a b : Fin 3,
      (fin3PtPes p₁ p₂ p₃ a).1 - (fin3PtPes p₁ p₂ p₃ b).1 =
        (fin3PtPes q₁' q₂' q₃' a).1 - (fin3PtPes q₁' q₂' q₃' b).1 := fun a b ↦ by
    rw [(hpt_add a).1, (hpt_add b).1, add_sub_add_left_eq_sub]
  have hdiff2 : ∀ a b : Fin 3,
      (fin3PtPes p₁ p₂ p₃ a).2 - (fin3PtPes p₁ p₂ p₃ b).2 =
        (fin3PtPes q₁' q₂' q₃' a).2 - (fin3PtPes q₁' q₂' q₃' b).2 := fun a b ↦ by
    rw [(hpt_add a).2, (hpt_add b).2, add_sub_add_left_eq_sub]
  rw [hdiff1 j₁ i₁, hdiff2 j₁ i₁, hdiff1 j₂ i₂, hdiff2 j₂ i₂]
  refine ⟨h1', h2', ?_, ?_, h5', h6'⟩
  · intro heq; apply h3'; have := hdiff1 i₁ i₂; rw [heq, sub_self] at this; exact sub_eq_zero.mp this.symm
  · intro heq; apply h4'; have := hdiff2 i₁ i₂; rw [heq, sub_self] at this; exact sub_eq_zero.mp this.symm

private lemma fc_of_two_gen_partners_pes {G : Type*} [Group G] (ps : PartnerSystem G)
    (u v : G) (huv_top : Subgroup.closure ({u, v} : Set G) = ⊤)
    (hfi : ∀ a b : G, (finiteResidual ↥(Subgroup.closure ({a, b} : Set G))).FiniteIndex)
    (z : G) (hu : u ∈ ps.F z) (hv : v ∈ ps.F z) :
    z ∈ fcCenter G := by
  let S := Subgroup.closure ({u, v} : Set G)
  let isoS : ↥S ≃* G := (MulEquiv.subgroupCongr huv_top).trans Subgroup.topEquiv
  let KS : Subgroup G := (finiteResidual ↥S).map S.subtype
  have : (finiteResidual ↥S).FiniteIndex := hfi u v
  have hKS_fi : KS.FiniteIndex := by
    have hQ : Finite (↥S ⧸ finiteResidual ↥S) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
    let fQ : (↥S ⧸ finiteResidual ↥S) → G ⧸ KS :=
      Quotient.lift (fun w ↦ QuotientGroup.mk w.1) (fun w1 w2 h12 ↦ by
        apply Quotient.sound
        exact QuotientGroup.leftRel_apply.mpr ⟨w1⁻¹ * w2, QuotientGroup.leftRel_apply.mp h12, rfl⟩)
    have hsurj : Function.Surjective fQ := by
      intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk (isoS.symm g), by
        change QuotientGroup.mk (isoS.symm g).1 = QuotientGroup.mk g
        have hv' : (isoS.symm g).1 = g := congrArg id (isoS.apply_symm_apply g)
        rw [hv']⟩
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
  have : KS.FiniteIndex := hKS_fi
  have hle : KS ≤ Subgroup.centralizer ({z} : Set G) := by
    rintro _ ⟨k, hk, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_
    rw [Set.mem_singleton_iff.mp hw]
    exact (ps.two_cent z u v hu hv k hk).eq
  exact Subgroup.finiteIndex_of_le hle

/-- **`PartnerEdges.md` Theorem & §2 (`25`-Grid `≤ 2` Partners & Slope `{2, 3}` Theorem):**
In any `2`-generated group `G = ⟨x, y⟩` of exponent dividing `5` with `ps : PartnerSystem G` and
`hfi`, for any `h ∉ fcCenter G`:
1. Each row `a` and each column `b` of `x^a y x^{-b}` (`a, b : Fin 5`) contains at most `1` element
   of `ps.F h`.
2. Any two distinct matches `(a₁, b₁) ≠ (a₂, b₂)` in `ps.F h` have slope `2` or `3` in `Fin 5`
   (`b₂ - b₁ = 2 * (a₂ - a₁) ∨ b₂ - b₁ = 3 * (a₂ - a₁)`).
3. At most `2` of the `25` indexed words `x^a y x^{-b}` belong to `ps.F h`. -/
theorem partnerEdges_grid25_at_most_two_and_slope {G : Type*} [Group G]
    (h5 : IsExponentFive G) (ps : PartnerSystem G) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hfi : ∀ u v : G, (finiteResidual ↥(Subgroup.closure ({u, v} : Set G))).FiniteIndex)
    (h : G) (hh_not_fc : h ∉ fcCenter G) :
    (∀ a b₁ b₂ : Fin 5,
      partnerGridWord x y a b₁ ∈ ps.F h → partnerGridWord x y a b₂ ∈ ps.F h → b₁ = b₂) ∧
    (∀ a₁ a₂ b : Fin 5,
      partnerGridWord x y a₁ b ∈ ps.F h → partnerGridWord x y a₂ b ∈ ps.F h → a₁ = a₂) ∧
    (∀ p₁ p₂ : Fin 5 × Fin 5, p₁ ≠ p₂ →
      partnerGridWord x y p₁.1 p₁.2 ∈ ps.F h →
      partnerGridWord x y p₂.1 p₂.2 ∈ ps.F h →
      p₂.1 - p₁.1 ≠ 0 ∧
      (p₂.2 - p₁.2 = 2 * (p₂.1 - p₁.1) ∨ p₂.2 - p₁.2 = 3 * (p₂.1 - p₁.1))) ∧
    (∀ S : Finset (Fin 5 × Fin 5),
      (∀ p ∈ S, partnerGridWord x y p.1 p.2 ∈ ps.F h) → S.card ≤ 2) := by
  have hpow_add_fin5 : ∀ (c d : Fin 5), x ^ (c + d).1 = x ^ c.1 * x ^ d.1 := fun c d ↦ by
    have hv : (c + d).1 = (c.1 + d.1) % 5 := rfl
    rw [hv, ← pow_mod_five_eq x (h5 x), pow_add]
  have hxy_fc : ∀ (g : G) (a b : Fin 5),
      x ∈ ps.F (g⁻¹ * h * g) → partnerGridWord x y a b ∈ ps.F (g⁻¹ * h * g) → False := by
    intro g a b hxF hwF
    have hyF : y ∈ ps.F (g⁻¹ * h * g) := by
      have heq : (x ^ a.1)⁻¹ * partnerGridWord x y a b * x ^ b.1 = y := by
        dsimp [partnerGridWord]; group
      rw [← heq]
      exact mul_mem (mul_mem (inv_mem (pow_mem hxF _)) hwF) (pow_mem hxF _)
    have hz_fc := fc_of_two_gen_partners_pes ps x y hgen hfi (g⁻¹ * h * g) hxF hyF
    have hh_eq : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
    exact hh_not_fc (hh_eq ▸ (fcCenter_normal G).conj_mem _ hz_fc g)
  have hconj_F : ∀ (w g : G), w ∈ ps.F h → g⁻¹ * w * g ∈ ps.F (g⁻¹ * h * g) := by
    intro w g hw
    rw [ps.mem_F] at hw ⊢
    let iso : ↥(Subgroup.closure ({h, w} : Set G)) ≃*
        ↥((Subgroup.closure ({h, w} : Set G)).map (MulAut.conj g⁻¹).toMonoidHom) :=
      Subgroup.equivMapOfInjective _ _ (MulAut.conj g⁻¹).injective
    have hf := @Finite.of_equiv _ _ hw iso.toEquiv
    rw [MonoidHom.map_closure, Set.image_pair] at hf
    simpa [MulAut.conj_apply] using hf
  have hrow : ∀ a b₁ b₂ : Fin 5,
      partnerGridWord x y a b₁ ∈ ps.F h → partnerGridWord x y a b₂ ∈ ps.F h → b₁ = b₂ := by
    intro a b₁ b₂ h₁ h₂
    by_contra hne
    set d : Fin 5 := b₁ - b₂
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hprod : (partnerGridWord x y a b₁)⁻¹ * partnerGridWord x y a b₂ = x ^ d.1 := by
      have hb₁_eq : b₂ + d = b₁ := add_sub_cancel b₂ b₁
      have hx_eq : x ^ b₁.1 = x ^ b₂.1 * x ^ d.1 := by rw [← hb₁_eq, hpow_add_fin5]
      dsimp [partnerGridWord]
      rw [hx_eq]; group
    have hxd : x ^ d.1 ∈ ps.F h := hprod ▸ mul_mem (inv_mem h₁) h₂
    rcases exp5_pow_gen_loc h5 x d hd with ⟨m, hm⟩
    have hxF : x ∈ ps.F ((1 : G)⁻¹ * h * 1) := by simpa using (hm ▸ pow_mem hxd m)
    exact hxy_fc 1 a b₁ hxF (by simpa using h₁)
  have hcol : ∀ a₁ a₂ b : Fin 5,
      partnerGridWord x y a₁ b ∈ ps.F h → partnerGridWord x y a₂ b ∈ ps.F h → a₁ = a₂ := by
    intro a₁ a₂ b h₁ h₂
    by_contra hne
    set d : Fin 5 := a₁ - a₂
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hprod : partnerGridWord x y a₁ b * (partnerGridWord x y a₂ b)⁻¹ = x ^ d.1 := by
      have ha₁_eq : a₂ + d = a₁ := add_sub_cancel a₂ a₁
      have hx_eq : x ^ a₁.1 = x ^ a₂.1 * x ^ d.1 := by rw [← ha₁_eq, hpow_add_fin5]
      dsimp [partnerGridWord]
      rw [hx_eq]; group
    have hxd : x ^ d.1 ∈ ps.F h := hprod ▸ mul_mem h₁ (inv_mem h₂)
    rcases exp5_pow_gen_loc h5 x d hd with ⟨m, hm⟩
    have hxF : x ∈ ps.F ((1 : G)⁻¹ * h * 1) := by simpa using (hm ▸ pow_mem hxd m)
    exact hxy_fc 1 a₁ b hxF (by simpa using h₁)
  have hslope : ∀ p₁ p₂ : Fin 5 × Fin 5, p₁ ≠ p₂ →
      partnerGridWord x y p₁.1 p₁.2 ∈ ps.F h →
      partnerGridWord x y p₂.1 p₂.2 ∈ ps.F h →
      p₂.1 - p₁.1 ≠ 0 ∧
      (p₂.2 - p₁.2 = 2 * (p₂.1 - p₁.1) ∨ p₂.2 - p₁.2 = 3 * (p₂.1 - p₁.1)) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne h₁ h₂
    dsimp at *
    set u : Fin 5 := a₂ - a₁
    set v : Fin 5 := b₂ - b₁
    have hu : u ≠ 0 := by
      intro hu0
      have ha : a₂ = a₁ := sub_eq_zero.mp hu0
      subst ha
      exact hne (Prod.ext rfl (hrow a₂ b₁ b₂ h₁ h₂))
    have hv : v ≠ 0 := by
      intro hv0
      have hb : b₂ = b₁ := sub_eq_zero.mp hv0
      subst hb
      exact hne (Prod.ext (hcol a₁ a₂ b₂ h₁ h₂) rfl)
    set g := x ^ a₁.1
    set Y := y * (x ^ b₁.1)⁻¹ * x ^ a₁.1
    have hY_F : Y ∈ ps.F (g⁻¹ * h * g) := by
      have hc := hconj_F (partnerGridWord x y a₁ b₁) g h₁
      have heq : g⁻¹ * partnerGridWord x y a₁ b₁ * g = Y := by
        dsimp [g, Y, partnerGridWord]; group
      rwa [heq] at hc
    have hY₂_F : x ^ u.1 * Y * (x ^ v.1)⁻¹ ∈ ps.F (g⁻¹ * h * g) := by
      have hc := hconj_F (partnerGridWord x y a₂ b₂) g h₂
      have ha₂ : a₁ + u = a₂ := add_sub_cancel a₁ a₂
      have hb₂ : b₁ + v = b₂ := add_sub_cancel b₁ b₂
      have hxa₂ : x ^ a₂.1 = x ^ a₁.1 * x ^ u.1 := by rw [← ha₂, hpow_add_fin5]
      have hxb₂ : x ^ b₂.1 = x ^ b₁.1 * x ^ v.1 := by rw [← hb₂, hpow_add_fin5]
      have heq : g⁻¹ * partnerGridWord x y a₂ b₂ * g = x ^ u.1 * Y * (x ^ v.1)⁻¹ := by
        dsimp [g, Y, partnerGridWord]
        rw [hxa₂, hxb₂]; group
      rwa [heq] at hc
    have hvu : v ≠ u := by
      intro hvu_eq
      rw [hvu_eq] at hY₂_F
      have hcl_top : Subgroup.closure ({Y, (x ^ u.1)⁻¹} : Set G) = ⊤ := by
        rw [← hgen]
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro w hw
          let C := Subgroup.closure ({x, y} : Set G)
          have hxm : x ∈ C := Subgroup.subset_closure (Set.mem_insert x {y})
          have hym : y ∈ C := Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
          rcases Set.mem_insert_iff.mp hw with rfl | hw
          · exact C.mul_mem (C.mul_mem hym (C.inv_mem (C.pow_mem hxm _))) (C.pow_mem hxm _)
          · rw [Set.mem_singleton_iff.mp hw]; exact C.inv_mem (C.pow_mem hxm _)
        · rw [Subgroup.closure_le]
          intro w hw
          let S := Subgroup.closure ({Y, (x ^ u.1)⁻¹} : Set G)
          have hYS : Y ∈ S := Subgroup.subset_closure (Set.mem_insert _ _)
          have hxuS : x ^ u.1 ∈ S := by
            have hm := S.inv_mem
              (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            rwa [inv_inv] at hm
          rcases exp5_pow_gen_loc h5 x u hu with ⟨m, hm⟩
          have hxS : x ∈ S := hm ▸ S.pow_mem hxuS m
          rcases Set.mem_insert_iff.mp hw with rfl | hw
          · exact hxS
          · rw [Set.mem_singleton_iff.mp hw]
            have heq : Y * (x ^ a₁.1)⁻¹ * x ^ b₁.1 = y := by dsimp [Y]; group
            rw [← heq]
            exact S.mul_mem (S.mul_mem hYS (S.inv_mem (S.pow_mem hxS _))) (S.pow_mem hxS _)
      have hadj_F : ((x ^ u.1)⁻¹)⁻¹ * Y * (x ^ u.1)⁻¹ ∈ ps.F (g⁻¹ * h * g) := by
        simpa using hY₂_F
      let S := Subgroup.closure ({Y, (x ^ u.1)⁻¹} : Set G)
      let isoS : ↥S ≃* G := (MulEquiv.subgroupCongr hcl_top).trans Subgroup.topEquiv
      let KS : Subgroup G := (finiteResidual ↥S).map S.subtype
      have : (finiteResidual ↥S).FiniteIndex := hfi Y (x ^ u.1)⁻¹
      have hKS_fi : KS.FiniteIndex := by
        have hQ : Finite (↥S ⧸ finiteResidual ↥S) :=
          Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
        let fQ : (↥S ⧸ finiteResidual ↥S) → G ⧸ KS :=
          Quotient.lift (fun w ↦ QuotientGroup.mk w.1) (fun w1 w2 h12 ↦ by
            apply Quotient.sound
            exact QuotientGroup.leftRel_apply.mpr
              ⟨w1⁻¹ * w2, QuotientGroup.leftRel_apply.mp h12, rfl⟩)
        have hsurj : Function.Surjective fQ := by
          intro q; obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
          exact ⟨QuotientGroup.mk (isoS.symm w), by
            change QuotientGroup.mk (isoS.symm w).1 = QuotientGroup.mk w
            have hv' : (isoS.symm w).1 = w := congrArg id (isoS.apply_symm_apply w)
            rw [hv']⟩
        exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
      have : KS.FiniteIndex := hKS_fi
      have hle : KS ≤ Subgroup.centralizer ({g⁻¹ * h * g} : Set G) := by
        rintro _ ⟨k, hk, rfl⟩
        refine Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_
        rw [Set.mem_singleton_iff.mp hw]
        exact (ps.adj_cent (g⁻¹ * h * g) Y (x ^ u.1)⁻¹ hY_F hadj_F k hk).eq
      have hz_fc : g⁻¹ * h * g ∈ fcCenter G := Subgroup.finiteIndex_of_le hle
      have hh_eq : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
      exact hh_not_fc (hh_eq ▸ (fcCenter_normal G).conj_mem _ hz_fc g)
    have hv_neg_u : v ≠ -u := by
      intro hv_eq
      rw [hv_eq] at hY₂_F
      have hinv_u : (x ^ (-u).1)⁻¹ = x ^ u.1 := by
        have hsum : ((-u).1 + u.1) % 5 = 0 := by
          have hv0 : (-u + u).1 = 0 := by simp
          exact hv0
        apply mul_left_cancel (a := x ^ (-u).1)
        rw [mul_inv_cancel, ← pow_add, pow_mod_five_eq x (h5 x), hsum, pow_zero]
      rw [hinv_u] at hY₂_F
      have hsq : (x ^ u.1 * Y) ^ 2 ∈ ps.F (g⁻¹ * h * g) := by
        have heq : (x ^ u.1 * Y * x ^ u.1) * Y = (x ^ u.1 * Y) ^ 2 := by simp only [pow_two]; group
        rw [← heq]; exact mul_mem hY₂_F hY_F
      have hcube : ((x ^ u.1 * Y) ^ 2) ^ 3 = x ^ u.1 * Y := sq_cube_eq_self_pes h5 _
      have hxuY : x ^ u.1 * Y ∈ ps.F (g⁻¹ * h * g) := hcube ▸ pow_mem hsq 3
      have hxu : x ^ u.1 ∈ ps.F (g⁻¹ * h * g) := by
        have heq : (x ^ u.1 * Y) * Y⁻¹ = x ^ u.1 := by group
        exact heq ▸ mul_mem hxuY (inv_mem hY_F)
      rcases exp5_pow_gen_loc h5 x u hu with ⟨m, hm⟩
      have hxF : x ∈ ps.F (g⁻¹ * h * g) := hm ▸ pow_mem hxu m
      have hyF : y ∈ ps.F (g⁻¹ * h * g) := by
        have heq : Y * (x ^ a₁.1)⁻¹ * x ^ b₁.1 = y := by dsimp [Y]; group
        exact heq ▸ mul_mem (mul_mem hY_F (inv_mem (pow_mem hxF _))) (pow_mem hxF _)
      have hz_fc := fc_of_two_gen_partners_pes ps x y hgen hfi (g⁻¹ * h * g) hxF hyF
      have hh_eq : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
      exact hh_not_fc (hh_eq ▸ (fcCenter_normal G).conj_mem _ hz_fc g)
    have hfin_check : ∀ u' v' : Fin 5,
        u' ≠ 0 → v' ≠ 0 → v' ≠ u' → v' ≠ -u' → (v' = 2 * u' ∨ v' = 3 * u') := by
      decide
    exact ⟨hu, hfin_check u v hu hv hvu hv_neg_u⟩
  refine ⟨hrow, hcol, hslope, ?_⟩
  intro S hS
  by_contra hgt
  have hcard3 : 2 < S.card := Nat.lt_of_not_ge hgt
  obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard3)
  obtain ⟨p₁, t₁, hp₁_not, rfl, ht₁_card⟩ :
      ∃ p₁ t₁, p₁ ∉ t₁ ∧ insert p₁ t₁ = s₁ ∧ t₁.card = 2 := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < s₁.card)
    refine ⟨p₁, s₁.erase p₁, Finset.notMem_erase p₁ s₁, Finset.insert_erase hp₁, ?_⟩
    have hc := Finset.card_erase_of_mem hp₁
    omega
  obtain ⟨p₂, t₂, hp₂_not, rfl, ht₂_card⟩ :
      ∃ p₂ t₂, p₂ ∉ t₂ ∧ insert p₂ t₂ = t₁ ∧ t₂.card = 1 := by
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < t₁.card)
    refine ⟨p₂, t₁.erase p₂, Finset.notMem_erase p₂ t₁, Finset.insert_erase hp₂, ?_⟩
    have hc := Finset.card_erase_of_mem hp₂
    omega
  obtain ⟨p₃, rfl⟩ := Finset.card_eq_one.mp ht₂_card
  have hp₁₂ : p₁ ≠ p₂ := fun h' ↦ hp₁_not (h' ▸ Finset.mem_insert_self _ _)
  have hp₁₃ : p₁ ≠ p₃ :=
    fun h' ↦ hp₁_not (h' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hp₂₃ : p₂ ≠ p₃ := fun h' ↦ hp₂_not (h' ▸ Finset.mem_singleton_self _)
  have htriple_in_S : ∀ q ∈ ({p₁, p₂, p₃} : Finset (Fin 5 × Fin 5)),
      partnerGridWord x y q.1 q.2 ∈ ps.F h :=
    fun q hq ↦ hS q (hs₁_sub hq)
  have hm₁ := htriple_in_S p₁ (by simp)
  have hm₂ := htriple_in_S p₂ (by simp)
  have hm₃ := htriple_in_S p₃ (by simp)
  obtain ⟨q₁, r₁, q₂, r₂, hq₁, hr₁, hq₂, hr₂, hu_ne, hv_ne, hqa, hqb, hu_eq, hv_eq⟩ :=
    fin5_three_points_slopes23_repeat_diff p₁ p₂ p₃ hp₁₂ hp₁₃ hp₂₃
      (hslope p₁ p₂ hp₁₂ hm₁ hm₂) (hslope p₁ p₃ hp₁₃ hm₁ hm₃) (hslope p₂ p₃ hp₂₃ hm₂ hm₃)
  set u := r₁.1 - q₁.1
  set v := r₁.2 - q₁.2
  have hr₁_1 : q₁.1 + u = r₁.1 := add_sub_cancel q₁.1 r₁.1
  have hr₁_2 : q₁.2 + v = r₁.2 := add_sub_cancel q₁.2 r₁.2
  have hr₂_1 : q₂.1 + u = r₂.1 := by rw [hu_eq]; exact add_sub_cancel q₂.1 r₂.1
  have hr₂_2 : q₂.2 + v = r₂.2 := by rw [hv_eq]; exact add_sub_cancel q₂.2 r₂.2
  rcases partnerEdges_repeated_diff_centralizes_residuals h5 ps x y hgen hfi h with
    ⟨hsrc, htgt, hboth⟩
  have hsrc1 : partnerGridWord x y q₁.1 q₁.2 *
      (partnerGridWord x y (q₁.1 + u) (q₁.2 + v))⁻¹ ∈ ps.F ((1 : G)⁻¹ * h * 1) := by
    rw [hr₁_1, hr₁_2]
    simpa using mul_mem (htriple_in_S q₁ hq₁) (inv_mem (htriple_in_S r₁ hr₁))
  have hsrc2 : partnerGridWord x y q₂.1 q₂.2 *
      (partnerGridWord x y (q₂.1 + u) (q₂.2 + v))⁻¹ ∈ ps.F ((1 : G)⁻¹ * h * 1) := by
    rw [hr₂_1, hr₂_2]
    simpa using mul_mem (htriple_in_S q₂ hq₂) (inv_mem (htriple_in_S r₂ hr₂))
  have htgt1 : (partnerGridWord x y q₁.1 q₁.2)⁻¹ *
      partnerGridWord x y (q₁.1 + u) (q₁.2 + v) ∈ ps.F ((1 : G)⁻¹ * h * 1) := by
    rw [hr₁_1, hr₁_2]
    simpa using mul_mem (inv_mem (htriple_in_S q₁ hq₁)) (htriple_in_S r₁ hr₁)
  have htgt2 : (partnerGridWord x y q₂.1 q₂.2)⁻¹ *
      partnerGridWord x y (q₂.1 + u) (q₂.2 + v) ∈ ps.F ((1 : G)⁻¹ * h * 1) := by
    rw [hr₂_1, hr₂_2]
    simpa using mul_mem (inv_mem (htriple_in_S q₂ hq₂)) (htriple_in_S r₂ hr₂)
  have hcm_m := hsrc 1 u v q₁.1 q₁.2 q₂.1 q₂.2 hu_ne hv_ne hqa hsrc1 hsrc2 0
  have hcm_p := htgt 1 u v q₁.1 q₁.2 q₂.1 q₂.2 hu_ne hv_ne hqb htgt1 htgt2 0
  have hfc := hboth 1 (by simpa using hcm_m) (by simpa using hcm_p)
  exact hh_not_fc hfc

private def fin4PtPes (a₀ a₁ a₂ a₃ : Fin 5) : Fin 4 → Fin 5
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃

private def allFin4Pes : List (Fin 4) := [0, 1, 2, 3]

private def repeatDiff4OkPes (xs ys : Fin 4 → Fin 5) (i₁ j₁ i₂ j₂ : Fin 4) : Bool :=
  (xs j₁ - xs i₁ != 0) && (ys j₁ - ys i₁ != 0) &&
  (xs i₁ != xs i₂) && (ys i₁ != ys i₂) &&
  (xs j₁ - xs i₁ == xs j₂ - xs i₂) && (ys j₁ - ys i₁ == ys j₂ - ys i₂)

private def checkAll4InjPes : Bool :=
  allFin5Pes.all fun y₀ ↦ allFin5Pes.all fun y₁ ↦
  allFin5Pes.all fun y₂ ↦ allFin5Pes.all fun y₃ ↦
    if (y₀ != y₁) && (y₀ != y₂) && (y₀ != y₃) &&
       (y₁ != y₂) && (y₁ != y₃) && (y₂ != y₃) then
      let xs := fin4PtPes 1 2 3 4
      let ys := fin4PtPes y₀ y₁ y₂ y₃
      allFin4Pes.any fun i₁ ↦ allFin4Pes.any fun j₁ ↦
      allFin4Pes.any fun i₂ ↦ allFin4Pes.any fun j₂ ↦
        repeatDiff4OkPes xs ys i₁ j₁ i₂ j₂
    else true

private lemma checkAll4InjPes_true : checkAll4InjPes = true := by decide +kernel

private lemma fin5_partial_matching_card4_repeat_diff :
    ∀ (S : Finset (Fin 5)) (f : Fin 5 → Fin 5),
      4 ≤ S.card →
      (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) →
      ∃ a₁ a₁' a₂ a₂' : Fin 5,
        a₁ ∈ S ∧ a₁' ∈ S ∧ a₂ ∈ S ∧ a₂' ∈ S ∧
        a₁' - a₁ ≠ 0 ∧ f a₁' - f a₁ ≠ 0 ∧
        a₁ ≠ a₂ ∧ f a₁ ≠ f a₂ ∧
        a₁' - a₁ = a₂' - a₂ ∧ f a₁' - f a₁ = f a₂' - f a₂ := by
  intro S f hS hinj
  have hex_o : ∃ o : Fin 5, ∀ idx : Fin 4, o + fin4PtPes 1 2 3 4 idx ∈ S := by
    by_cases hall_in : ∀ o : Fin 5, o ∈ S
    · exact ⟨0, fun idx ↦ hall_in _⟩
    · have hex_not : ∃ o : Fin 5, o ∉ S := by
        by_contra hno
        exact hall_in fun o ↦ by by_contra ho; exact hno ⟨o, ho⟩
      rcases hex_not with ⟨o, ho⟩
      have hsub : S ⊆ Finset.univ.erase o := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxo ↦ ho (hxo ▸ hx), Finset.mem_univ x⟩
      have hcard_er : (Finset.univ.erase o).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ o)]; decide
      have hS_eq : S = Finset.univ.erase o :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      refine ⟨o, fun idx ↦ ?_⟩
      rw [hS_eq, Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      have hne : ∀ (z : Fin 5) (d : Fin 4), z + fin4PtPes 1 2 3 4 d ≠ z := by decide
      exact hne o idx
  rcases hex_o with ⟨o, hoS⟩
  let xs : Fin 4 → Fin 5 := fun idx ↦ o + fin4PtPes 1 2 3 4 idx
  let ys : Fin 4 → Fin 5 := fun idx ↦ f (xs idx)
  have hxs_inj : ∀ a b : Fin 4, a ≠ b → xs a ≠ xs b := by
    have h0 : ∀ (z : Fin 5) (a b : Fin 4), a ≠ b →
        z + fin4PtPes 1 2 3 4 a ≠ z + fin4PtPes 1 2 3 4 b := by decide
    exact h0 o
  have hys_inj : ∀ a b : Fin 4, a ≠ b → ys a ≠ ys b :=
    fun a b hab heq ↦ hxs_inj a b hab (hinj (xs a) (hoS a) (xs b) (hoS b) heq)
  have hmem5 : ∀ z : Fin 5, z ∈ allFin5Pes := by decide
  have hy0 : ys 0 ∈ allFin5Pes := hmem5 (ys 0)
  have hy1 : ys 1 ∈ allFin5Pes := hmem5 (ys 1)
  have hy2 : ys 2 ∈ allFin5Pes := hmem5 (ys 2)
  have hy3 : ys 3 ∈ allFin5Pes := hmem5 (ys 3)
  have hall := checkAll4InjPes_true
  unfold checkAll4InjPes at hall
  have h1 := (List.all_eq_true.mp hall) (ys 0) hy0
  have h2 := (List.all_eq_true.mp h1) (ys 1) hy1
  have h3 := (List.all_eq_true.mp h2) (ys 2) hy2
  have h4 := (List.all_eq_true.mp h3) (ys 3) hy3
  have hcond : ((ys 0 != ys 1) && (ys 0 != ys 2) && (ys 0 != ys 3) &&
      (ys 1 != ys 2) && (ys 1 != ys 3) && (ys 2 != ys 3)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨hys_inj 0 1 (by decide), hys_inj 0 2 (by decide)⟩, hys_inj 0 3 (by decide)⟩,
      hys_inj 1 2 (by decide)⟩, hys_inj 1 3 (by decide)⟩, hys_inj 2 3 (by decide)⟩
  dsimp only at h4
  rw [hcond] at h4
  simp only [↓reduceIte] at h4
  obtain ⟨i₁, _, hi₁⟩ := List.any_eq_true.mp h4
  obtain ⟨j₁, _, hj₁⟩ := List.any_eq_true.mp hi₁
  obtain ⟨i₂, _, hi₂⟩ := List.any_eq_true.mp hj₁
  obtain ⟨j₂, _, hj₂⟩ := List.any_eq_true.mp hi₂
  refine ⟨xs i₁, xs j₁, xs i₂, xs j₂, hoS i₁, hoS j₁, hoS i₂, hoS j₂, ?_⟩
  dsimp [repeatDiff4OkPes] at hj₂
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hj₂
  rcases hj₂ with ⟨⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩, h6'⟩
  have hys_eq : ∀ d : Fin 4, fin4PtPes (ys 0) (ys 1) (ys 2) (ys 3) d = f (xs d) := by
    intro d; fin_cases d <;> rfl
  have hxs_diff : ∀ a b : Fin 4, xs a - xs b = fin4PtPes 1 2 3 4 a - fin4PtPes 1 2 3 4 b :=
    fun a b ↦ add_sub_add_left_eq_sub _ _ o
  rw [hxs_diff j₁ i₁, hxs_diff j₂ i₂, ← hys_eq j₁, ← hys_eq i₁, ← hys_eq j₂, ← hys_eq i₂]
  refine ⟨h1', h2', ?_, h4', h5', h6'⟩
  intro heq; apply h3'; have := hxs_diff i₁ i₂; rw [heq, sub_self] at this
  exact sub_eq_zero.mp this.symm

/-- **`PartnerEdges.md` Consecutive Four-Arrow Obstruction Theorem:**
On the right coset space `ps.F h \ G` of `G = ⟨x, y⟩` (exponent dividing `5`, under `PartnerSystem G`
and `hfi`), if `4` distinct cosets `{ps.F h * g₁ x^a : a ∈ S₁}` map under `y` into `g₂`'s `x`-orbit
and `4` distinct cosets `{ps.F h * g₂ x^a : a ∈ S₂}` map under `y` into `g₃`'s `x`-orbit, then
`h ∈ fcCenter G`. -/
theorem partnerEdges_no_consecutive_four_arrows {G : Type*} [Group G]
    (h5 : IsExponentFive G) (ps : PartnerSystem G) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hfi : ∀ u v : G, (finiteResidual ↥(Subgroup.closure ({u, v} : Set G))).FiniteIndex)
    (h g₁ g₂ g₃ : G)
    (S₁ S₂ : Finset (Fin 5)) (hS₁ : 4 ≤ S₁.card) (hS₂ : 4 ≤ S₂.card)
    (hdist₁ : ∀ a ∈ S₁, ∀ b ∈ S₁, (g₁ * x ^ a.1) * (g₁ * x ^ b.1)⁻¹ ∈ ps.F h → a = b)
    (hdist₂ : ∀ a ∈ S₂, ∀ b ∈ S₂, (g₂ * x ^ a.1) * (g₂ * x ^ b.1)⁻¹ ∈ ps.F h → a = b)
    (f₁ f₂ : Fin 5 → Fin 5)
    (hm₁ : ∀ a ∈ S₁, (g₁ * x ^ a.1 * y) * (g₂ * x ^ (f₁ a).1)⁻¹ ∈ ps.F h)
    (hm₂ : ∀ a ∈ S₂, (g₂ * x ^ a.1 * y) * (g₃ * x ^ (f₂ a).1)⁻¹ ∈ ps.F h) :
    h ∈ fcCenter G := by
  have hconj_F : ∀ (w g : G), w ∈ ps.F h → g⁻¹ * w * g ∈ ps.F (g⁻¹ * h * g) := by
    intro w g hw
    rw [ps.mem_F] at hw ⊢
    let iso : ↥(Subgroup.closure ({h, w} : Set G)) ≃*
        ↥((Subgroup.closure ({h, w} : Set G)).map (MulAut.conj g⁻¹).toMonoidHom) :=
      Subgroup.equivMapOfInjective _ _ (MulAut.conj g⁻¹).injective
    have hf := @Finite.of_equiv _ _ hw iso.toEquiv
    rw [MonoidHom.map_closure, Set.image_pair] at hf
    simpa [MulAut.conj_apply] using hf
  have hinj₁ : ∀ a ∈ S₁, ∀ b ∈ S₁, f₁ a = f₁ b → a = b := by
    intro a ha b hb hfab
    have hprod := mul_mem (hm₁ a ha) (inv_mem (hm₁ b hb))
    rw [hfab] at hprod
    have heq : (g₁ * x ^ a.1 * y) * (g₂ * x ^ (f₁ b).1)⁻¹ *
        ((g₁ * x ^ b.1 * y) * (g₂ * x ^ (f₁ b).1)⁻¹)⁻¹ =
        (g₁ * x ^ a.1) * (g₁ * x ^ b.1)⁻¹ := by group
    rw [heq] at hprod
    exact hdist₁ a ha b hb hprod
  have hinj₂ : ∀ a ∈ S₂, ∀ b ∈ S₂, f₂ a = f₂ b → a = b := by
    intro a ha b hb hfab
    have hprod := mul_mem (hm₂ a ha) (inv_mem (hm₂ b hb))
    rw [hfab] at hprod
    have heq : (g₂ * x ^ a.1 * y) * (g₃ * x ^ (f₂ b).1)⁻¹ *
        ((g₂ * x ^ b.1 * y) * (g₃ * x ^ (f₂ b).1)⁻¹)⁻¹ =
        (g₂ * x ^ a.1) * (g₂ * x ^ b.1)⁻¹ := by group
    rw [heq] at hprod
    exact hdist₂ a ha b hb hprod
  rcases partnerEdges_repeated_diff_centralizes_residuals h5 ps x y hgen hfi h with
    ⟨hsrc, htgt, hboth⟩
  obtain ⟨a₁, a₁', a₂, a₂', ha₁, ha₁', ha₂, ha₂', hu₁, hv₁, _, hfb₁₂, hueq₁, hveq₁⟩ :=
    fin5_partial_matching_card4_repeat_diff S₁ f₁ hS₁ hinj₁
  set u₁ := a₁' - a₁
  set v₁ := f₁ a₁' - f₁ a₁
  have ha₁'_eq : a₁ + u₁ = a₁' := add_sub_cancel a₁ a₁'
  have hfa₁'_eq : f₁ a₁ + v₁ = f₁ a₁' := add_sub_cancel (f₁ a₁) (f₁ a₁')
  have ha₂'_eq : a₂ + u₁ = a₂' := by rw [hueq₁]; exact add_sub_cancel a₂ a₂'
  have hfa₂'_eq : f₁ a₂ + v₁ = f₁ a₂' := by rw [hveq₁]; exact add_sub_cancel (f₁ a₂) (f₁ a₂')
  have htgt_in1 : (partnerGridWord x y a₁ (f₁ a₁))⁻¹ *
      partnerGridWord x y (a₁ + u₁) (f₁ a₁ + v₁) ∈ ps.F (g₂⁻¹ * h * g₂) := by
    rw [ha₁'_eq, hfa₁'_eq]
    have hm := mul_mem (inv_mem (hm₁ a₁ ha₁)) (hm₁ a₁' ha₁')
    have hc := hconj_F _ g₂ hm
    have heq : g₂⁻¹ * (((g₁ * x ^ a₁.1 * y) * (g₂ * x ^ (f₁ a₁).1)⁻¹)⁻¹ *
        ((g₁ * x ^ a₁'.1 * y) * (g₂ * x ^ (f₁ a₁').1)⁻¹)) * g₂ =
        (partnerGridWord x y a₁ (f₁ a₁))⁻¹ * partnerGridWord x y a₁' (f₁ a₁') := by
      dsimp [partnerGridWord]; group
    rwa [heq] at hc
  have htgt_in2 : (partnerGridWord x y a₂ (f₁ a₂))⁻¹ *
      partnerGridWord x y (a₂ + u₁) (f₁ a₂ + v₁) ∈ ps.F (g₂⁻¹ * h * g₂) := by
    rw [ha₂'_eq, hfa₂'_eq]
    have hm := mul_mem (inv_mem (hm₁ a₂ ha₂)) (hm₁ a₂' ha₂')
    have hc := hconj_F _ g₂ hm
    have heq : g₂⁻¹ * (((g₁ * x ^ a₂.1 * y) * (g₂ * x ^ (f₁ a₂).1)⁻¹)⁻¹ *
        ((g₁ * x ^ a₂'.1 * y) * (g₂ * x ^ (f₁ a₂').1)⁻¹)) * g₂ =
        (partnerGridWord x y a₂ (f₁ a₂))⁻¹ * partnerGridWord x y a₂' (f₁ a₂') := by
      dsimp [partnerGridWord]; group
    rwa [heq] at hc
  have hcent_p := htgt g₂ u₁ v₁ a₁ (f₁ a₁) a₂ (f₁ a₂) hu₁ hv₁ hfb₁₂ htgt_in1 htgt_in2 0
  obtain ⟨c₁, c₁', c₂, c₂', hc₁, hc₁', hc₂, hc₂', hu₂, hv₂, hc₁₂, _, hueq₂, hveq₂⟩ :=
    fin5_partial_matching_card4_repeat_diff S₂ f₂ hS₂ hinj₂
  set u₂ := c₁' - c₁
  set v₂ := f₂ c₁' - f₂ c₁
  have hc₁'_eq : c₁ + u₂ = c₁' := add_sub_cancel c₁ c₁'
  have hfc₁'_eq : f₂ c₁ + v₂ = f₂ c₁' := add_sub_cancel (f₂ c₁) (f₂ c₁')
  have hc₂'_eq : c₂ + u₂ = c₂' := by rw [hueq₂]; exact add_sub_cancel c₂ c₂'
  have hfc₂'_eq : f₂ c₂ + v₂ = f₂ c₂' := by rw [hveq₂]; exact add_sub_cancel (f₂ c₂) (f₂ c₂')
  have hsrc_out1 : partnerGridWord x y c₁ (f₂ c₁) *
      (partnerGridWord x y (c₁ + u₂) (f₂ c₁ + v₂))⁻¹ ∈ ps.F (g₂⁻¹ * h * g₂) := by
    rw [hc₁'_eq, hfc₁'_eq]
    have hm := mul_mem (hm₂ c₁ hc₁) (inv_mem (hm₂ c₁' hc₁'))
    have hc := hconj_F _ g₂ hm
    have heq : g₂⁻¹ * (((g₂ * x ^ c₁.1 * y) * (g₃ * x ^ (f₂ c₁).1)⁻¹) *
        ((g₂ * x ^ c₁'.1 * y) * (g₃ * x ^ (f₂ c₁').1)⁻¹)⁻¹) * g₂ =
        partnerGridWord x y c₁ (f₂ c₁) * (partnerGridWord x y c₁' (f₂ c₁'))⁻¹ := by
      dsimp [partnerGridWord]; group
    rwa [heq] at hc
  have hsrc_out2 : partnerGridWord x y c₂ (f₂ c₂) *
      (partnerGridWord x y (c₂ + u₂) (f₂ c₂ + v₂))⁻¹ ∈ ps.F (g₂⁻¹ * h * g₂) := by
    rw [hc₂'_eq, hfc₂'_eq]
    have hm := mul_mem (hm₂ c₂ hc₂) (inv_mem (hm₂ c₂' hc₂'))
    have hc := hconj_F _ g₂ hm
    have heq : g₂⁻¹ * (((g₂ * x ^ c₂.1 * y) * (g₃ * x ^ (f₂ c₂).1)⁻¹) *
        ((g₂ * x ^ c₂'.1 * y) * (g₃ * x ^ (f₂ c₂').1)⁻¹)⁻¹) * g₂ =
        partnerGridWord x y c₂ (f₂ c₂) * (partnerGridWord x y c₂' (f₂ c₂'))⁻¹ := by
      dsimp [partnerGridWord]; group
    rwa [heq] at hc
  have hcent_m := hsrc g₂ u₂ v₂ c₁ (f₂ c₁) c₂ (f₂ c₂) hu₂ hv₂ hc₁₂ hsrc_out1 hsrc_out2 0
  exact hboth g₂ (by simpa using hcent_m) (by simpa using hcent_p)

private lemma not_fc_generator_of_infinite_two_gen {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x y : G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) (hinf : ¬ Finite G) :
    y ∉ fcCenter G := by
  intro hy_fc
  have : Group.FG G := Group.fg_iff.mpr ⟨{x, y}, hgen, by simp⟩
  let Q := G ⧸ fcCenter G
  let π : G →* Q := QuotientGroup.mk' (fcCenter G)
  have h5Q : IsExponentFive Q := by
    intro q; obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5 w, QuotientGroup.mk_one]
  have hyQ : π y = 1 := (QuotientGroup.eq_one_iff _).mpr hy_fc
  have hQ_cyc : Subgroup.closure ({π x} : Set Q) = ⊤ := by
    have htop : Subgroup.closure ({π x, π y} : Set Q) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (fcCenter G))
    rw [hyQ] at htop
    rw [eq_top_iff, ← htop, Subgroup.closure_le]
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact Subgroup.subset_closure (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff.mp hq]; exact one_mem _
  have hQ_fin : Finite Q := by
    have hf := finite_singleton_pes h5Q (π x)
    rw [hQ_cyc] at hf
    exact @Finite.of_equiv _ _ hf Subgroup.topEquiv.toEquiv
  exact hinf (exponent_five_fg_finite_of_fc_quotient_finite h5 hQ_fin)

/-- **`PartnerEdges.md` §2 Five Distinct `y`-Orbits Theorem (`At the origin of the S135 action`):**
In an infinite `2`-generated group `G = ⟨x, y⟩` of exponent dividing `5` with `ps : PartnerSystem G`,
`hfi`, and an automorphism `φ : G ≃* G` sending `φ x = x ^ 2` and `φ y = y` (satisfied automatically
on `Burnside25`), the `5` cosets `ps.F y * x^i` (`i : Fin 5`) lie in `5` distinct `y`-orbits, with
`i = 0` fixed by `y` and each `i ≠ 0` having a `5`-element `y`-orbit:
`x ^ i.1 * y ^ c.1 * (x ^ j.1)⁻¹ ∈ ps.F y → i = j ∧ (i ≠ 0 → c = 0)`. -/
theorem partnerEdges_five_distinct_y_orbits {G : Type*} [Group G]
    (h5 : IsExponentFive G) (ps : PartnerSystem G) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hfi : ∀ u v : G, (finiteResidual ↥(Subgroup.closure ({u, v} : Set G))).FiniteIndex)
    (φ : G ≃* G) (hφx : φ x = x ^ 2) (hφy : φ y = y)
    (hinf : ¬ Finite G)
    (i j c : Fin 5)
    (hmem : x ^ i.1 * y ^ c.1 * (x ^ j.1)⁻¹ ∈ ps.F y) :
    i = j ∧ (i ≠ 0 → c = 0) := by
  have hy_not_fc : y ∉ fcCenter G := not_fc_generator_of_infinite_two_gen h5 x y hgen hinf
  have hφ_pres : ∀ w ∈ ps.F y, φ w ∈ ps.F y := by
    intro w hw
    rw [ps.mem_F] at hw ⊢
    let iso : ↥(Subgroup.closure ({y, w} : Set G)) ≃*
        ↥((Subgroup.closure ({y, w} : Set G)).map φ.toMonoidHom) :=
      Subgroup.equivMapOfInjective _ _ φ.injective
    have hf := @Finite.of_equiv _ _ hw iso.toEquiv
    rw [MonoidHom.map_closure, Set.image_pair] at hf
    simpa [hφy] using hf
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Fin.val_zero, pow_zero, mul_one] at hmem
    by_contra hne
    have hij : i ≠ j := fun h' ↦ hne ⟨h', fun _ ↦ rfl⟩
    set d : Fin 5 := i - j
    have hd : d ≠ 0 := sub_ne_zero.mpr hij
    have hpow_eq : x ^ i.1 * (x ^ j.1)⁻¹ = x ^ d.1 := by
      have hi_eq : j + d = i := add_sub_cancel j i
      have hv : (j + d).1 = (j.1 + d.1) % 5 := rfl
      have hxi : x ^ i.1 = x ^ j.1 * x ^ d.1 := by
        rw [← hi_eq, hv, ← pow_mod_five_eq x (h5 x), pow_add]
      rw [hxi]; group
    rw [hpow_eq] at hmem
    rcases exp5_pow_gen_loc h5 x d hd with ⟨m, hm⟩
    have hx_Fy : x ∈ ps.F y := hm ▸ pow_mem hmem m
    have hxy_fin : Finite ↥(Subgroup.closure ({y, x} : Set G)) := (ps.mem_F y x).mp hx_Fy
    rw [Set.pair_comm, hgen] at hxy_fin
    exact hinf (@Finite.of_equiv _ _ hxy_fin Subgroup.topEquiv.toEquiv)
  · have hgen_yc : Subgroup.closure ({x, y ^ c.1} : Set G) = ⊤ := by
      rw [← hgen]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with hu_eq | hu
        · rw [hu_eq]; exact Subgroup.subset_closure (Set.mem_insert x {y})
        · rw [Set.mem_singleton_iff.mp hu]
          exact pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))) _
      · rw [Subgroup.closure_le]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with hu_eq | hu
        · rw [hu_eq]; exact Subgroup.subset_closure (Set.mem_insert x _)
        · rw [Set.mem_singleton_iff.mp hu]
          have hyc_mem : y ^ c.1 ∈ Subgroup.closure ({x, y ^ c.1} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton (y ^ c.1)))
          rcases exp5_pow_gen_loc h5 y c hc0 with ⟨m, hm⟩
          have hpow_in : (y ^ c.1) ^ m ∈ Subgroup.closure ({x, y ^ c.1} : Set G) :=
            pow_mem hyc_mem m
          rwa [hm] at hpow_in
    rcases partnerEdges_grid25_at_most_two_and_slope h5 ps x (y ^ c.1) hgen_yc hfi y hy_not_fc with
      ⟨_, _, _, hcard_le2⟩
    by_cases hij0 : i = 0 ∧ j = 0
    · exact ⟨hij0.1.trans hij0.2.symm, fun hi ↦ (hi hij0.1).elim⟩
    · exfalso
      have hφ_grid : ∀ a b : Fin 5,
          partnerGridWord x (y ^ c.1) a b ∈ ps.F y →
          partnerGridWord x (y ^ c.1) (2 * a) (2 * b) ∈ ps.F y := by
        intro a b hab
        have himg := hφ_pres _ hab
        dsimp [partnerGridWord] at himg ⊢
        simp only [map_mul, map_inv, map_pow, hφx, hφy] at himg
        have hxa : (x ^ 2) ^ a.1 = x ^ (2 * a).1 := by
          have hv : (2 * a).1 = (2 * a.1) % 5 := rfl
          rw [← pow_mul, hv, ← pow_mod_five_eq x (h5 x)]
        have hxb : (x ^ 2) ^ b.1 = x ^ (2 * b).1 := by
          have hv : (2 * b).1 = (2 * b.1) % 5 := rfl
          rw [← pow_mul, hv, ← pow_mod_five_eq x (h5 x)]
        rwa [hxa, hxb] at himg
      have hm1 : partnerGridWord x (y ^ c.1) i j ∈ ps.F y := hmem
      have hm2 : partnerGridWord x (y ^ c.1) (2 * i) (2 * j) ∈ ps.F y := hφ_grid i j hm1
      have hm4 : partnerGridWord x (y ^ c.1) (4 * i) (4 * j) ∈ ps.F y := by
        have h := hφ_grid (2 * i) (2 * j) hm2
        have h22 : ∀ k : Fin 5, (2 : Fin 5) * (2 * k) = 4 * k := by decide
        rwa [h22 i, h22 j] at h
      have hm3 : partnerGridWord x (y ^ c.1) (3 * i) (3 * j) ∈ ps.F y := by
        have h := hφ_grid (4 * i) (4 * j) hm4
        have h24 : ∀ k : Fin 5, (2 : Fin 5) * (4 * k) = 3 * k := by decide
        rwa [h24 i, h24 j] at h
      let S : Finset (Fin 5 × Fin 5) := {(i, j), (2 * i, 2 * j), (3 * i, 3 * j), (4 * i, 4 * j)}
      have hS_in : ∀ p ∈ S, partnerGridWord x (y ^ c.1) p.1 p.2 ∈ ps.F y := by
        intro p hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hm1
        · exact hm2
        · exact hm3
        · exact hm4
      have hcard4 : ∀ a b : Fin 5, ¬ (a = 0 ∧ b = 0) →
          ({(a, b), (2 * a, 2 * b), (3 * a, 3 * b), (4 * a, 4 * b)} :
            Finset (Fin 5 × Fin 5)).card = 4 := by
        decide
      have hle2 := hcard_le2 S hS_in
      have heq4 := hcard4 i j hij0
      dsimp [S] at hle2
      omega

/-! ## Section 2: `S135` (`ADIANMOVEMENT.md`), `PartnerReturns.md` §5, and `S136` (`ADIANLIFT.md`) -/

/-- Iterated right-Engel word `E_0(g, y) = g`, `E_{n+1}(g, y) = (E_n(g, y))⁻¹ y⁻¹ E_n(g, y) y`
(`S135` §1 / `PartnerReturns.md` §5 / `S137` §1). -/
def rightEngelIter {G : Type*} [Group G] (y : G) : ℕ → G → G
  | 0, g => g
  | n + 1, g =>
    let u := rightEngelIter y n g
    u⁻¹ * y⁻¹ * u * y

/-- **`S135` §3 & `S137` §1 Unique `y`-Fixed Coset & Arbitrary-Depth Engel Partner Equivalence:**
1. For **any** subgroup `P ≤ G` with `y ∈ P` and unique `y`-fixed coset (`∀ u, u⁻¹ y u ∈ P ↔ u ∈ P`),
   `rightEngelIter y n g ∈ P ↔ g ∈ P` holds at every Engel depth `n : ℕ`.
2. In any group `G` of exponent dividing `5`, any subgroup `Fy ≤ G` characterizing finite pairs
   with `y` (`∀ g, g ∈ Fy ↔ Finite ↥⟨y, g⟩`, e.g. `ps.F y`) satisfies `g⁻¹ y g ∈ Fy ↔ g ∈ Fy` and
   `rightEngelIter y n g ∈ Fy ↔ g ∈ Fy` for all `n : ℕ` and `g : G` (`0` centralization axioms). -/
theorem engel_iter_mem_partner_iff {G : Type*} [Group G] (y : G) :
    (∀ (P : Subgroup G), y ∈ P → (∀ u : G, u⁻¹ * y * u ∈ P ↔ u ∈ P) →
      ∀ (n : ℕ) (g : G), rightEngelIter y n g ∈ P ↔ g ∈ P) ∧
    (IsExponentFive G → ∀ (Fy : Subgroup G),
      (∀ g : G, g ∈ Fy ↔ Finite ↥(Subgroup.closure ({y, g} : Set G))) →
      (∀ g : G, g⁻¹ * y * g ∈ Fy ↔ g ∈ Fy) ∧
      (∀ (n : ℕ) (g : G), rightEngelIter y n g ∈ Fy ↔ g ∈ Fy)) := by
  have hpart1 : ∀ (P : Subgroup G), y ∈ P → (∀ u : G, u⁻¹ * y * u ∈ P ↔ u ∈ P) →
      ∀ (n : ℕ) (g : G), rightEngelIter y n g ∈ P ↔ g ∈ P := by
    intro P hyP hfix n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      dsimp [rightEngelIter]
      set u := rightEngelIter y n g
      have hstep : u⁻¹ * y⁻¹ * u * y ∈ P ↔ u⁻¹ * y * u ∈ P := by
        have heq : (u⁻¹ * y⁻¹ * u * y) * y⁻¹ = (u⁻¹ * y * u)⁻¹ := by group
        have heq2 : (u⁻¹ * y * u)⁻¹ * y = u⁻¹ * y⁻¹ * u * y := by group
        exact ⟨fun h ↦ by
            have hm := inv_mem (mul_mem h (inv_mem hyP))
            rwa [heq, inv_inv] at hm,
          fun h ↦ heq2 ▸ mul_mem (inv_mem h) hyP⟩
      exact hstep.trans ((hfix u).trans (ih g))
  refine ⟨hpart1, fun h5 Fy hFy ↦ ?_⟩
  have hy_Fy : y ∈ Fy := by
    rw [hFy, Set.pair_eq_singleton]
    exact finite_singleton_pes h5 y
  have hfix : ∀ g : G, g⁻¹ * y * g ∈ Fy ↔ g ∈ Fy := by
    intro g
    rw [hFy, hFy]
    exact exponent_five_adjacent_finite_iff h5 y g
  exact ⟨hfix, hpart1 Fy hy_Fy hfix⟩

/-- Explicit generator-swap involution `b25A ↔ b25B` on `Burnside25`. -/
def burnside25Swap : Burnside25 ≃* Burnside25 where
  toFun := burnside25Lift burnside25_exponent_five b25B b25A
  invFun := burnside25Lift burnside25_exponent_five b25B b25A
  left_inv x := DFunLike.congr_fun
    (burnside25_hom_ext (by simp) (by simp) :
      (burnside25Lift burnside25_exponent_five b25B b25A).comp
        (burnside25Lift burnside25_exponent_five b25B b25A) = MonoidHom.id _) x
  right_inv x := DFunLike.congr_fun
    (burnside25_hom_ext (by simp) (by simp) :
      (burnside25Lift burnside25_exponent_five b25B b25A).comp
        (burnside25Lift burnside25_exponent_five b25B b25A) = MonoidHom.id _) x
  map_mul' := (burnside25Lift burnside25_exponent_five b25B b25A).map_mul

/-- **`PartnerReturns.md` §5 Dual Conjugating-Path Symmetry (`g a g⁻¹ ∈ F(b) ↔ s(g)⁻¹ a s(g) ∈ F(b)`):**
For every signed word `w : List SignLetter` on `Burnside25`, `g a g⁻¹` (`g = evalWord b25A b25B w`)
forms a finite subgroup with `b` if and only if the dual path `s(g)⁻¹` (`s(g) = evalWord b25B b25A w`)
satisfies `s(g)⁻¹ a s(g) ∈ F(b)`. -/
theorem partnerReturns_dual_conj_symm (w : List SignLetter) :
    Finite ↥(Subgroup.closure
      ({b25B, evalWord b25A b25B w * b25A * (evalWord b25A b25B w)⁻¹} : Set Burnside25)) ↔
    Finite ↥(Subgroup.closure
      ({b25B, (evalWord b25B b25A w)⁻¹ * b25A * evalWord b25B b25A w} : Set Burnside25)) := by
  have hswap_word : ∀ u : List SignLetter,
      burnside25Swap (evalWord b25A b25B u) = evalWord b25B b25A u := by
    intro u
    induction u with
    | nil => simp [evalWord]
    | cons c cs ih =>
      change burnside25Swap (evalLetter b25A b25B c * evalWord b25A b25B cs) =
        evalLetter b25B b25A c * evalWord b25B b25A cs
      rw [map_mul, ih]
      cases c <;> simp [evalLetter, burnside25Swap]
  set g := evalWord b25A b25B w
  set sg := evalWord b25B b25A w
  let aut : Burnside25 ≃* Burnside25 :=
    burnside25Swap.trans (MulAut.conj sg⁻¹)
  have haut_b : aut b25B = sg⁻¹ * b25A * sg := by
    change sg⁻¹ * burnside25Swap b25B * sg⁻¹⁻¹ = _
    have hb : burnside25Swap b25B = b25A := by simp [burnside25Swap]
    rw [hb, inv_inv]
  have haut_gag : aut (g * b25A * g⁻¹) = b25B := by
    change sg⁻¹ * burnside25Swap (g * b25A * g⁻¹) * sg⁻¹⁻¹ = b25B
    have ha : burnside25Swap b25A = b25B := by simp [burnside25Swap]
    rw [map_mul, map_mul, map_inv, hswap_word w, ha]
    change sg⁻¹ * (sg * b25B * sg⁻¹) * sg⁻¹⁻¹ = b25B
    group
  have hmap : (Subgroup.closure ({b25B, g * b25A * g⁻¹} : Set Burnside25)).map aut.toMonoidHom =
      Subgroup.closure ({b25B, sg⁻¹ * b25A * sg} : Set Burnside25) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    change Subgroup.closure ({aut b25B, aut (g * b25A * g⁻¹)} : Set Burnside25) = _
    rw [haut_b, haut_gag, Set.pair_comm]
  let iso : ↥(Subgroup.closure ({b25B, g * b25A * g⁻¹} : Set Burnside25)) ≃*
      ↥(Subgroup.closure ({b25B, sg⁻¹ * b25A * sg} : Set Burnside25)) :=
    (Subgroup.equivMapOfInjective _ _ aut.injective).trans (MulEquiv.subgroupCongr hmap)
  exact ⟨fun hf ↦ @Finite.of_equiv _ _ hf iso.toEquiv,
         fun hf ↦ @Finite.of_equiv _ _ hf iso.symm.toEquiv⟩

private lemma rightEngelIter_finite_descent_pes {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x : G) :
    ∀ (n : ℕ) (w : G),
      Finite ↥(Subgroup.closure ({rightEngelIter x n w, x} : Set G)) →
        Finite ↥(Subgroup.closure ({w, x} : Set G))
  | 0, _, h => h
  | n + 1, w, h => by
    set u := rightEngelIter x n w
    have hstep : rightEngelIter x (n + 1) w = u⁻¹ * x⁻¹ * u * x := rfl
    rw [hstep] at h
    have hcl : Subgroup.closure ({u⁻¹ * x⁻¹ * u * x, x} : Set G) =
        Subgroup.closure ({x, u⁻¹ * x * u} : Set G) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · have hxm : x ∈ Subgroup.closure ({x, u⁻¹ * x * u} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert x _)
          have huxm : u⁻¹ * x * u ∈ Subgroup.closure ({x, u⁻¹ * x * u} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton _))
          have hm := mul_mem (inv_mem huxm) hxm
          have heq : (u⁻¹ * x * u)⁻¹ * x = u⁻¹ * x⁻¹ * u * x := by group
          rwa [heq] at hm
        · rw [Set.mem_singleton_iff.mp hz]; exact Subgroup.subset_closure (Set.mem_insert x _)
      · rw [Subgroup.closure_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with hz_eq | hz
        · rw [hz_eq]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton x))
        · rw [Set.mem_singleton_iff.mp hz]
          have hbrm : u⁻¹ * x⁻¹ * u * x ∈ Subgroup.closure ({u⁻¹ * x⁻¹ * u * x, x} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert _ _)
          have hxm : x ∈ Subgroup.closure ({u⁻¹ * x⁻¹ * u * x, x} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton x))
          have hm := mul_mem hxm (inv_mem hbrm)
          have heq : x * (u⁻¹ * x⁻¹ * u * x)⁻¹ = u⁻¹ * x * u := by group
          rwa [heq] at hm
    rw [hcl, exponent_five_adjacent_finite_iff h5 x u, Set.pair_comm x u] at h
    exact rightEngelIter_finite_descent_pes h5 x n w h

/-- **`S135` §6 (`ADIANMOVEMENT.md`) Adjacent-Substitution Single-Coset Finiteness Theorem (`0` HWW,
`0` Kostrikin):** On `Burnside25` (`x = b25A`, `y = b25B`), put `z = y⁻¹ x y`, `A = ⟨x, z⟩`, and
`e = rightEngelIter x n y` for any depth `n ≥ 1` (e.g. `n = 6`). For any `b_i ∈ A` and any subgroup
`H_* ≤ A`, put `Q_i = b_i z b_i⁻¹` and `m_i = b_i (y⁻¹ e y) b_i⁻¹`. Then unconditionally:
1. `m_i ∈ A → Finite Burnside25` (hence `m_i ∈ H_* → Finite Burnside25`), and
2. `m_i⁻¹ * Q_i * m_i ∈ A → Finite Burnside25` (hence `Q_i m_i H_* = m_i H_* → Finite Burnside25`);
and under `Finite Burnside25 → e = 1 ∧ Q_i ∈ H_*`, all three conditions are equivalent. -/
theorem s135_adjacent_subst_coset_fix_imp_finite (n : ℕ) (hn : 1 ≤ n)
    (bi : Burnside25)
    (hbi : bi ∈ Subgroup.closure ({b25A, b25B⁻¹ * b25A * b25B} : Set Burnside25))
    (Hstar : Subgroup Burnside25)
    (hHstar : Hstar ≤ Subgroup.closure ({b25A, b25B⁻¹ * b25A * b25B} : Set Burnside25)) :
    let x := b25A
    let y := b25B
    let z := y⁻¹ * x * y
    let A := Subgroup.closure ({x, z} : Set Burnside25)
    let e := rightEngelIter x n y
    let Qi := bi * z * bi⁻¹
    let mi := bi * (y⁻¹ * e * y) * bi⁻¹
    (mi ∈ A → Finite Burnside25) ∧
    (mi⁻¹ * Qi * mi ∈ A → Finite Burnside25) ∧
    ((Finite Burnside25 → e = 1 ∧ Qi ∈ Hstar) →
      (Finite Burnside25 ↔ mi ∈ Hstar) ∧
      (Finite Burnside25 ↔ mi⁻¹ * Qi * mi ∈ Hstar)) := by
  intro x y z A e Qi mi
  let σ : Burnside25 →* Burnside25 :=
    burnside25Lift burnside25_exponent_five x (x * y)
  have hσ_x : σ x = x := burnside25Lift_a _ _ _
  have hσ_y : σ y = x * y := burnside25Lift_b _ _ _
  have hσ_z : σ z = z := by
    change σ (y⁻¹ * x * y) = y⁻¹ * x * y
    rw [map_mul, map_mul, map_inv, hσ_x, hσ_y]
    group
  have hσ_fix_A : ∀ u ∈ A, σ u = u := by
    intro u hu
    refine Subgroup.closure_induction
      (fun w hw ↦ by
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact hσ_x
        · rw [Set.mem_singleton_iff.mp hw]; exact hσ_z)
      (map_one σ)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by rw [map_mul, h₁, h₂])
      (fun g₁ _ h₁ ↦ by rw [map_inv, h₁]) hu
  have he_in_A : e ∈ A := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    clear hn mi Qi
    induction k with
    | zero =>
      change y⁻¹ * x⁻¹ * y * x ∈ A
      have hxm : x ∈ A := Subgroup.subset_closure (Set.mem_insert x {z})
      have hzm : z ∈ A := Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton z))
      have heq : z⁻¹ * x = y⁻¹ * x⁻¹ * y * x := by dsimp [z]; group
      exact heq ▸ A.mul_mem (A.inv_mem hzm) hxm
    | succ k ih =>
      set u := rightEngelIter x (k + 1) y
      change u⁻¹ * x⁻¹ * u * x ∈ A
      have hxm : x ∈ A := Subgroup.subset_closure (Set.mem_insert x {z})
      exact A.mul_mem (A.mul_mem (A.mul_mem (A.inv_mem ih) (A.inv_mem hxm)) ih) hxm
  have hσ_e : σ e = e := hσ_fix_A e he_in_A
  have hfin_of_mi : mi ∈ A → Finite Burnside25 := by
    intro hmi
    have hyey_A : y⁻¹ * e * y ∈ A := by
      have heq : bi⁻¹ * mi * bi = y⁻¹ * e * y := by dsimp [mi]; group
      exact heq ▸ A.mul_mem (A.mul_mem (A.inv_mem hbi) hmi) hbi
    have hfix := hσ_fix_A (y⁻¹ * e * y) hyey_A
    rw [map_mul, map_mul, map_inv, hσ_y, hσ_e] at hfix
    have hcomm : Commute e x := by
      change e * x = x * e
      have h1 : x⁻¹ * e * x = e := by
        calc x⁻¹ * e * x = y * ((x * y)⁻¹ * e * (x * y)) * y⁻¹ := by group
          _ = y * (y⁻¹ * e * y) * y⁻¹ := by rw [hfix]
          _ = e := by group
      calc e * x = x * (x⁻¹ * e * x) := by group
        _ = x * e := by rw [h1]
    have hex_fin : Finite ↥(Subgroup.closure ({e, x} : Set Burnside25)) :=
      finite_comm_pair_pes burnside25_exponent_five e x hcomm
    have hyx_fin : Finite ↥(Subgroup.closure ({y, x} : Set Burnside25)) :=
      rightEngelIter_finite_descent_pes burnside25_exponent_five x n y hex_fin
    rw [Set.pair_comm, burnside25_closure_ab] at hyx_fin
    exact @Finite.of_equiv _ _ hyx_fin Subgroup.topEquiv.toEquiv
  have hfin_of_coset : mi⁻¹ * Qi * mi ∈ A → Finite Burnside25 := by
    intro hcos
    have hcore_A : y⁻¹ * (e⁻¹ * x * e) * y ∈ A := by
      have heq : bi⁻¹ * (mi⁻¹ * Qi * mi) * bi = y⁻¹ * (e⁻¹ * x * e) * y := by
        dsimp [mi, Qi, z]; group
      exact heq ▸ A.mul_mem (A.mul_mem (A.inv_mem hbi) hcos) hbi
    have hfix := hσ_fix_A (y⁻¹ * (e⁻¹ * x * e) * y) hcore_A
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hσ_y, hσ_x, hσ_e] at hfix
    have hcomm : Commute x (e⁻¹ * x * e) := by
      change x * (e⁻¹ * x * e) = (e⁻¹ * x * e) * x
      have h1 : x⁻¹ * (e⁻¹ * x * e) * x = e⁻¹ * x * e := by
        calc x⁻¹ * (e⁻¹ * x * e) * x
            = y * ((x * y)⁻¹ * (e⁻¹ * x * e) * (x * y)) * y⁻¹ := by group
          _ = y * (y⁻¹ * (e⁻¹ * x * e) * y) * y⁻¹ := by rw [hfix]
          _ = e⁻¹ * x * e := by group
      calc x * (e⁻¹ * x * e) = x * (x⁻¹ * (e⁻¹ * x * e) * x) := by rw [h1]
        _ = (e⁻¹ * x * e) * x := by group
    have hadj_fin : Finite ↥(Subgroup.closure ({x, e⁻¹ * x * e} : Set Burnside25)) :=
      finite_comm_pair_pes burnside25_exponent_five x (e⁻¹ * x * e) hcomm
    rw [exponent_five_adjacent_finite_iff burnside25_exponent_five x e, Set.pair_comm x e] at hadj_fin
    have hyx_fin : Finite ↥(Subgroup.closure ({y, x} : Set Burnside25)) :=
      rightEngelIter_finite_descent_pes burnside25_exponent_five x n y hadj_fin
    rw [Set.pair_comm, burnside25_closure_ab] at hyx_fin
    exact @Finite.of_equiv _ _ hyx_fin Subgroup.topEquiv.toEquiv
  refine ⟨hfin_of_mi, hfin_of_coset, fun hfin_hyp ↦ ?_⟩
  have hmi_one : ∀ hf : Finite Burnside25, mi = 1 := fun hf ↦ by
    dsimp [mi]; rw [(hfin_hyp hf).1]; group
  exact ⟨⟨fun hf ↦ by rw [hmi_one hf]; exact one_mem _, fun hm ↦ hfin_of_mi (hHstar hm)⟩,
         ⟨fun hf ↦ by rw [hmi_one hf]; simpa using (hfin_hyp hf).2,
          fun hm ↦ hfin_of_coset (hHstar hm)⟩⟩

/-- Two-term norm word `V_y(t) = (t⁻¹ y t)(t⁻² y t²)` of `S136` (`ADIANLIFT.md`) and `PartnerEdges.md` §3. -/
def normVy {G : Type*} [Group G] (y t : G) : G :=
  (t⁻¹ * y * t) * ((t ^ 2)⁻¹ * y * t ^ 2)

/-- **`S136` §4 (`ADIANLIFT.md`) & `PartnerEdges.md` §3 Norm-Partner Equivalence (`V_y(t) ∈ F(y) ↔
t ∈ F(y)`):** In any group `G` of exponent dividing `5`, for any set or subgroup `Fy` characterizing
finite pairs with `y` (`∀ g, g ∈ Fy ↔ Finite ↥⟨y, g⟩`, `0` centralization axioms required),
`y * V_y(t) * ((t²)⁻¹ V_y(t) t²) = 1` and `normVy y t ∈ Fy ↔ t ∈ Fy`. -/
theorem s136_norm_Vy_mem_partner_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (y t : G) (Fy : Set G)
    (hFy : ∀ g : G, g ∈ Fy ↔ Finite ↥(Subgroup.closure ({y, g} : Set G))) :
    y * normVy y t * ((t ^ 2)⁻¹ * normVy y t * t ^ 2) = 1 ∧
    (normVy y t ∈ Fy ↔ t ∈ Fy) := by
  have hnorm : y * normVy y t * ((t ^ 2)⁻¹ * normVy y t * t ^ 2) = 1 := by
    calc y * normVy y t * ((t ^ 2)⁻¹ * normVy y t * t ^ 2)
        = (y * t⁻¹) ^ 5 * t ^ 5 := by
            dsimp [normVy]; simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [h5 (y * t⁻¹), h5 t, one_mul]
  refine ⟨hnorm, ?_⟩
  constructor
  · intro hV
    let L₀ := Subgroup.closure ({y, normVy y t} : Set G)
    have hL₀_fin : Finite ↥L₀ := (hFy (normVy y t)).mp hV
    have hpair_le_L₀ :
        Subgroup.closure ({normVy y t, (t ^ 2)⁻¹ * normVy y t * t ^ 2} : Set G) ≤ L₀ := by
      rw [Subgroup.closure_le]
      intro u hu
      have hym : y ∈ L₀ := Subgroup.subset_closure (Set.mem_insert y _)
      have hVm : normVy y t ∈ L₀ :=
        Subgroup.subset_closure (Set.mem_insert_of_mem y (Set.mem_singleton _))
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact hVm
      · rw [Set.mem_singleton_iff.mp hu]
        have heq : (y * normVy y t)⁻¹ = (t ^ 2)⁻¹ * normVy y t * t ^ 2 :=
          inv_eq_of_mul_eq_one_right hnorm
        exact heq ▸ L₀.inv_mem (L₀.mul_mem hym hVm)
    have hpair_fin :
        Finite ↥(Subgroup.closure ({normVy y t, (t ^ 2)⁻¹ * normVy y t * t ^ 2} : Set G)) :=
      @Finite.of_injective _ _ hL₀_fin (Subgroup.inclusion hpair_le_L₀)
        (Subgroup.inclusion_injective hpair_le_L₀)
    rw [exponent_five_adjacent_finite_iff h5 (normVy y t) (t ^ 2)] at hpair_fin
    let L₁ := Subgroup.closure ({normVy y t, t ^ 2} : Set G)
    have hyt_le_L₁ : Subgroup.closure ({y, t} : Set G) ≤ L₁ := by
      rw [Subgroup.closure_le]
      intro u hu
      have hVm : normVy y t ∈ L₁ := Subgroup.subset_closure (Set.mem_insert _ _)
      have ht2m : t ^ 2 ∈ L₁ :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases Set.mem_insert_iff.mp hu with hu_eq | hu
      · rw [hu_eq]
        have hy_eq : (normVy y t * ((t ^ 2)⁻¹ * normVy y t * t ^ 2))⁻¹ = y := by
          apply inv_eq_of_mul_eq_one_left
          simpa only [mul_assoc] using hnorm
        rw [← hy_eq]
        exact L₁.inv_mem (L₁.mul_mem hVm (L₁.mul_mem (L₁.mul_mem (L₁.inv_mem ht2m) hVm) ht2m))
      · rw [Set.mem_singleton_iff.mp hu]
        exact (sq_cube_eq_self_pes h5 t) ▸ L₁.pow_mem ht2m 3
    rw [hFy]
    exact @Finite.of_injective _ _ hpair_fin (Subgroup.inclusion hyt_le_L₁)
      (Subgroup.inclusion_injective hyt_le_L₁)
  · intro ht
    have hyt_fin : Finite ↥(Subgroup.closure ({y, t} : Set G)) := (hFy t).mp ht
    have hle : Subgroup.closure ({y, normVy y t} : Set G) ≤ Subgroup.closure ({y, t} : Set G) := by
      rw [Subgroup.closure_le]
      intro u hu
      have hym : y ∈ Subgroup.closure ({y, t} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert y {t})
      have htm : t ∈ Subgroup.closure ({y, t} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem y (Set.mem_singleton t))
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact hym
      · rw [Set.mem_singleton_iff.mp hu]
        dsimp [normVy]
        exact mul_mem (mul_mem (mul_mem (inv_mem htm) hym) htm)
          (mul_mem (mul_mem (inv_mem (pow_mem htm 2)) hym) (pow_mem htm 2))
    rw [hFy]
    exact @Finite.of_injective _ _ hyt_fin (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)

/-- Symmetric involution-fixing step `symmFix ι z = (z * (ι z)⁻¹)² * z` of `S136` §3 (`ADIANLIFT.md`). -/
def s136SymmFix {G : Type*} [Group G] (ι : G →* G) (z : G) : G :=
  (z * (ι z)⁻¹) ^ 2 * z

/-- Four-step `(ψ, θ)` anti-invariant projection of `S136` §3 (`ADIANLIFT.md` lines 121–136). -/
def s136AntiInvProj {G : Type*} [Group G] (ψ θ : G →* G) (z : G) : G :=
  let z₁ := s136SymmFix (ψ.comp ψ) z
  let z₂ := s136SymmFix (θ.comp θ) z₁
  let z₃ := s136SymmFix (ψ.comp θ) z₂
  (z₃ * (ψ z₃)⁻¹) ^ 3

/-- **`S136` §3 (`ADIANLIFT.md`) Four-Step `(ψ, θ)` Anti-Invariant Projection Theorem:**
In any group `G` of exponent dividing `5`:
1. `(a * b⁻¹)² * a = (b * a⁻¹)² * b` holds identically for all `a, b : G`.
2. For any commuting order-`4` endomorphisms `ψ, θ : G →* G` (`ψ ∘ θ = θ ∘ ψ`, `ψ⁴ = id`,
   `θ⁴ = id`) and any `z : G`, `p = s136AntiInvProj ψ θ z` satisfies `ψ p = p⁻¹` and `θ p = p⁻¹`
   (and belongs to any `(ψ, θ)`-invariant subgroup `P ∋ z`). -/
theorem s136_antiInvariant_projection {G : Type*} [Group G] (h5 : IsExponentFive G) :
    (∀ a b : G, (a * b⁻¹) ^ 2 * a = (b * a⁻¹) ^ 2 * b) ∧
    (∀ (ψ θ : G →* G),
      ψ.comp θ = θ.comp ψ →
      (∀ g : G, ψ (ψ (ψ (ψ g))) = g) →
      (∀ g : G, θ (θ (θ (θ g))) = g) →
      ∀ z : G,
        let p := s136AntiInvProj ψ θ z
        ψ p = p⁻¹ ∧ θ p = p⁻¹ ∧
        (∀ P : Subgroup G, (∀ u ∈ P, ψ u ∈ P ∧ θ u ∈ P) → z ∈ P → p ∈ P)) := by
  have hsymm : ∀ a b : G, (a * b⁻¹) ^ 2 * a = (b * a⁻¹) ^ 2 * b := by
    intro a b
    apply mul_right_cancel (b := ((b * a⁻¹) ^ 2 * b)⁻¹)
    rw [mul_inv_cancel]
    calc ((a * b⁻¹) ^ 2 * a) * ((b * a⁻¹) ^ 2 * b)⁻¹
        = (a * b⁻¹) ^ 5 := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := h5 (a * b⁻¹)
  refine ⟨hsymm, fun ψ θ hcomm hψ4 hθ4 z ↦ ?_⟩
  have hfix_inv : ∀ (ι : G →* G), (∀ g, ι (ι g) = g) → ∀ u : G,
      ι (s136SymmFix ι u) = s136SymmFix ι u := by
    intro ι hι u
    dsimp [s136SymmFix]
    rw [map_mul, map_pow, map_mul, map_inv, hι u]
    exact hsymm (ι u) u
  have hpres_fix : ∀ (ι τ : G →* G), τ.comp ι = ι.comp τ → ∀ u : G,
      τ u = u → τ (s136SymmFix ι u) = s136SymmFix ι u := by
    intro ι τ hτ u hu
    dsimp [s136SymmFix]
    have hτι : τ (ι u) = ι u := by
      calc τ (ι u) = (τ.comp ι) u := rfl
        _ = (ι.comp τ) u := by rw [hτ]
        _ = ι (τ u) := rfl
        _ = ι u := by rw [hu]
    rw [map_mul, map_pow, map_mul, map_inv, hu, hτι]
  have hψθ_apply : ∀ g : G, ψ (θ g) = θ (ψ g) := fun g ↦ DFunLike.congr_fun hcomm g
  set ι₁ := ψ.comp ψ
  set ι₂ := θ.comp θ
  set ι₃ := ψ.comp θ
  set z₁ := s136SymmFix ι₁ z
  set z₂ := s136SymmFix ι₂ z₁
  set z₃ := s136SymmFix ι₃ z₂
  have hz₁_ι₁ : ι₁ z₁ = z₁ := hfix_inv ι₁ (fun g ↦ hψ4 g) z
  have hz₂_ι₂ : ι₂ z₂ = z₂ := hfix_inv ι₂ (fun g ↦ hθ4 g) z₁
  have hz₂_ι₁ : ι₁ z₂ = z₂ := hpres_fix ι₂ ι₁
    (by ext g; change ψ (ψ (θ (θ g))) = θ (θ (ψ (ψ g))); simp only [hψθ_apply]) z₁ hz₁_ι₁
  have hι₃_inv_on_z₂ : ι₃ (ι₃ z₂) = z₂ := by
    change ψ (θ (ψ (θ z₂))) = z₂
    rw [← hψθ_apply (θ z₂)]
    change ι₁ (ι₂ z₂) = z₂
    rw [hz₂_ι₂, hz₂_ι₁]
  have hz₃_ι₃ : ι₃ z₃ = z₃ := by
    dsimp [z₃, s136SymmFix]
    rw [map_mul, map_pow, map_mul, map_inv, hι₃_inv_on_z₂]
    exact hsymm (ι₃ z₂) z₂
  have hz₃_ι₁ : ι₁ z₃ = z₃ := hpres_fix ι₃ ι₁
    (by ext g; change ψ (ψ (ψ (θ g))) = ψ (θ (ψ (ψ g))); simp only [hψθ_apply]) z₂ hz₂_ι₁
  have hψ2_z₃ : ψ (ψ z₃) = z₃ := hz₃_ι₁
  have hθ_eq_ψ_z₃ : θ z₃ = ψ z₃ := by
    have h1 : ψ (θ z₃) = z₃ := hz₃_ι₃
    calc θ z₃ = ψ (ψ (ψ (ψ (θ z₃)))) := (hψ4 (θ z₃)).symm
      _ = ψ (ψ (ψ z₃)) := by rw [h1]
      _ = ψ z₃ := by rw [hψ2_z₃]
  set p := (z₃ * (ψ z₃)⁻¹) ^ 3
  have hψ_p : ψ p = p⁻¹ := by
    dsimp [p]
    rw [map_pow, map_mul, map_inv, hψ2_z₃]
    have hinv : (ψ z₃ * z₃⁻¹) = (z₃ * (ψ z₃)⁻¹)⁻¹ := by group
    rw [hinv, inv_pow]
  have hθ_p : θ p = p⁻¹ := by
    dsimp [p]
    have hθ_ψz₃ : θ (ψ z₃) = z₃ := by rw [← hψθ_apply]; exact hz₃_ι₃
    rw [map_pow, map_mul, map_inv, hθ_eq_ψ_z₃, hθ_ψz₃]
    have hinv : (ψ z₃ * z₃⁻¹) = (z₃ * (ψ z₃)⁻¹)⁻¹ := by group
    rw [hinv, inv_pow]
  refine ⟨hψ_p, hθ_p, fun P hP hzP ↦ ?_⟩
  have hsymm_P : ∀ (ι : G →* G), (∀ u ∈ P, ι u ∈ P) → ∀ u ∈ P, s136SymmFix ι u ∈ P :=
    fun ι hι u hu ↦ P.mul_mem (P.pow_mem (P.mul_mem hu (P.inv_mem (hι u hu))) 2) hu
  have hz₁P : z₁ ∈ P := hsymm_P ι₁ (fun u hu ↦ (hP _ (hP u hu).1).1) z hzP
  have hz₂P : z₂ ∈ P := hsymm_P ι₂ (fun u hu ↦ (hP _ (hP u hu).2).2) z₁ hz₁P
  have hz₃P : z₃ ∈ P := hsymm_P ι₃ (fun u hu ↦ (hP _ (hP u hu).2).1) z₂ hz₂P
  exact P.pow_mem (P.mul_mem hz₃P (P.inv_mem (hP z₃ hz₃P).1)) 3

/-! ## Section 3: `S140` (`ADIANNORMAL.md`), `PartnerAttachments.md` §2, and `S139` Farkas Bound -/

/-- Level-`0` common-triple Adian tuple `(xy, xyx, xyyx; xy, xyx, xyyx)` of `S123` / `S140` §1. -/
def s140Level0Tuple {G : Type*} [Mul G] (x y : G) : AdianTuple G where
  p i := match i with
    | 0 => x * y
    | 1 => x * y * x
    | 2 => x * y * y * x
  q j := match j with
    | 0 => x * y
    | 1 => x * y * x
    | 2 => x * y * y * x

/-- The `5` ordered level-`2` Adian basis words `(A₁, A₂, B₀, B₁, B₂)` of `S140` §1 (`ADIANNORMAL.md`
eq. on line 46). -/
def s140Level2FiveMarks {G : Type*} [Group G] (x y : G) : Fin 5 → G :=
  let t₁ := adianNext (s140Level0Tuple x y)
  let t₂ := adianNext t₁
  let w := t₂.p 0
  fun k ↦ match k with
    | 0 => t₂.p 1 * w⁻¹
    | 1 => t₂.p 2 * w⁻¹
    | 2 => w * t₂.q 0
    | 3 => w * t₂.q 1
    | 4 => w * t₂.q 2

private lemma finite_adianPairSubgroup_of_fourSet_one {G : Type*} [Group G] (h5 : IsExponentFive G)
    (t : AdianTuple G) (hS : ∀ s ∈ adianFourSet t, s = 1) :
    Finite ↥(adianPairSubgroup t) := by
  set H := adianPairSubgroup t
  set NS : Subgroup ↥H := Subgroup.normalClosure ((adianFourSet t).preimage H.subtype)
  rcases adianLevels_quotient_S_card_le_3125 h5 t with ⟨hQ_fin, _⟩
  have hNS_bot : NS = ⊥ := by
    rw [← le_bot_iff]
    apply Subgroup.normalClosure_le_normal
    intro y hy
    change y = 1
    exact Subtype.ext (hS y.1 hy)
  let e : (↥H ⧸ NS) ≃* ↥H :=
    (QuotientGroup.quotientMulEquivOfEq hNS_bot).trans QuotientGroup.quotientBot
  exact @Finite.of_equiv _ _ hQ_fin e.toEquiv

private def adianRotTuple {G : Type*} (t : AdianTuple G) (k : Fin 3) : AdianTuple G where
  p i := t.p (i + k)
  q j := t.q (j + k)

private lemma adianRotTuple_pairSubgroup_eq {G : Type*} [Group G] (t : AdianTuple G) (k : Fin 3) :
    adianPairSubgroup (adianRotTuple t k) = adianPairSubgroup t := by
  unfold adianPairSubgroup
  congr 1
  ext g
  constructor
  · rintro ⟨i, j, rfl⟩; exact ⟨i + k, j + k, rfl⟩
  · rintro ⟨i, j, rfl⟩
    refine ⟨i - k, j - k, ?_⟩
    dsimp [adianRotTuple]
    rw [sub_add_cancel, sub_add_cancel]

private lemma adianNext_rotTuple {G : Type*} [Mul G] (t : AdianTuple G) (k : Fin 3) :
    adianNext (adianRotTuple t k) = adianRotTuple (adianNext t) k := by
  cases t
  simp only [adianNext, adianRotTuple, AdianTuple.mk.injEq]
  have h1 : ∀ a b : Fin 3, a + 1 + b = a + b + 1 := by decide
  have h2 : ∀ a b : Fin 3, a + 2 + b = a + b + 2 := by decide
  constructor
  · funext i; rw [h1 i k, h2 i k]
  · funext j; rw [h2 j k, h1 j k]

private def adianSwapRevTuple {G : Type*} (t : AdianTuple G) : AdianTuple G where
  p i := t.q (2 - i)
  q j := t.p (2 - j)

private lemma adianNext_swapRevTuple {G : Type*} [Mul G] (t : AdianTuple G) :
    (∀ i : Fin 3, (adianNext (adianSwapRevTuple t)).p i = (adianNext t).q (-i)) ∧
    (∀ j : Fin 3, (adianNext (adianSwapRevTuple t)).q j = (adianNext t).p (-j)) := by
  constructor
  · intro i
    fin_cases i <;> rfl
  · intro j
    fin_cases j <;> rfl

/-- **`S140` §1 (`ADIANNORMAL.md`) Any-Four-Marks Ambient Finiteness Theorem:**
In any `2`-generated group `G = ⟨x, y⟩` of exponent dividing `5` equipped with
`QuotientMixedPartnerSystem (adianPairSubgroup (s140Level0Tuple x y))`, if **any `4` of the `5`**
level-`2` Adian basis words `(A₁, A₂, B₀, B₁, B₂)` (`s140Level2FiveMarks x y`) equal `1` in `G`
(omitting `omitIdx : Fin 5`), then `Finite G`. -/
theorem s140_any_four_level2_marks_trivial_imp_finite {G : Type*} [Group G]
    (h5 : IsExponentFive G) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (qm : QuotientMixedPartnerSystem (adianPairSubgroup (s140Level0Tuple x y)))
    (omitIdx : Fin 5)
    (hfour : ∀ i : Fin 5, i ≠ omitIdx → s140Level2FiveMarks x y i = 1) :
    Finite G := by
  set t₀ := s140Level0Tuple x y
  set t₁ := adianNext t₀
  set t₂ := adianNext t₁
  set w := t₂.p 0
  have hH₁_fin : Finite ↥(adianPairSubgroup t₁) := by
    have hfour_rot_B : ∀ (u : AdianTuple G),
        (adianNext u).p 1 * ((adianNext u).p 0)⁻¹ = 1 →
        (adianNext u).p 2 * ((adianNext u).p 0)⁻¹ = 1 →
        ∀ k : Fin 3,
          (adianNext u).p 0 * (adianNext u).q k = 1 →
          (adianNext u).p 0 * (adianNext u).q (2 + k) = 1 →
          Finite ↥(adianPairSubgroup u) := by
      intro u hp1 hp2 k hqk hq2k
      rw [← adianRotTuple_pairSubgroup_eq u k]
      apply finite_adianPairSubgroup_of_fourSet_one h5 (adianRotTuple u k)
      have hp_eq : ∀ i : Fin 3, (adianNext u).p i = (adianNext u).p 0 := by
        intro i
        fin_cases i
        · rfl
        · exact mul_inv_eq_one.mp hp1
        · exact mul_inv_eq_one.mp hp2
      intro s hs
      dsimp [adianFourSet] at hs
      rw [adianNext_rotTuple] at hs
      dsimp [adianRotTuple] at hs
      have hw_k : (adianNext u).p (0 + k) = (adianNext u).p 0 := hp_eq (0 + k)
      rcases hs with rfl | rfl | rfl | hlast
      · rw [hp_eq (1 + k), hw_k, mul_inv_cancel]
      · rw [hp_eq (2 + k), hw_k, mul_inv_cancel]
      · rw [hw_k]; simpa using hqk
      · rw [Set.mem_singleton_iff.mp hlast, hw_k]; exact hq2k
    have hconj_swap : Finite ↥(adianPairSubgroup (adianSwapRevTuple t₁)) →
        Finite ↥(adianPairSubgroup t₁) := by
      intro hswap_fin
      have hmap_le : (adianPairSubgroup t₁).map (MulAut.conj (t₁.p 0)⁻¹).toMonoidHom ≤
          adianPairSubgroup (adianSwapRevTuple t₁) := by
        dsimp [adianPairSubgroup]
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨i, j, rfl⟩, rfl⟩
        change (t₁.p 0)⁻¹ * (t₁.p i * t₁.q j) * (t₁.p 0)⁻¹⁻¹ ∈
          adianPairSubgroup (adianSwapRevTuple t₁)
        have hqp : ∀ a b : Fin 3, t₁.q a * t₁.p b ∈ adianPairSubgroup (adianSwapRevTuple t₁) := by
          intro a b
          refine Subgroup.subset_closure ⟨2 - a, 2 - b, ?_⟩
          dsimp [adianSwapRevTuple]
          have hsub2 : ∀ c : Fin 3, 2 - (2 - c) = c := by decide
          rw [hsub2 a, hsub2 b]
        have heq : (t₁.p 0)⁻¹ * (t₁.p i * t₁.q j) * (t₁.p 0)⁻¹⁻¹ =
            (t₁.q 0 * t₁.p 0)⁻¹ * (t₁.q 0 * t₁.p i) * (t₁.q j * t₁.p 0) := by group
        rw [heq]
        exact mul_mem (mul_mem (inv_mem (hqp 0 0)) (hqp 0 i)) (hqp j 0)
      let e1 := Subgroup.equivMapOfInjective (adianPairSubgroup t₁)
        (MulAut.conj (t₁.p 0)⁻¹).toMonoidHom (MulAut.conj (t₁.p 0)⁻¹).injective
      have hmap_fin : Finite ↥((adianPairSubgroup t₁).map (MulAut.conj (t₁.p 0)⁻¹).toMonoidHom) :=
        @Finite.of_injective _ _ hswap_fin (Subgroup.inclusion hmap_le)
          (Subgroup.inclusion_injective hmap_le)
      exact @Finite.of_equiv _ _ hmap_fin e1.symm.toEquiv
    fin_cases omitIdx
    · apply hconj_swap
      have hA₂ : t₂.p 2 * w⁻¹ = 1 := hfour 1 (by decide)
      have hB₀ : w * t₂.q 0 = 1 := hfour 2 (by decide)
      have hB₁ : w * t₂.q 1 = 1 := hfour 3 (by decide)
      have hB₂ : w * t₂.q 2 = 1 := hfour 4 (by decide)
      rcases adianNext_swapRevTuple t₁ with ⟨hsp, hsq⟩
      have hq_all : ∀ i : Fin 3, t₂.q i = w⁻¹ := by
        intro i
        fin_cases i
        · exact eq_inv_of_mul_eq_one_right hB₀
        · exact eq_inv_of_mul_eq_one_right hB₁
        · exact eq_inv_of_mul_eq_one_right hB₂
      refine hfour_rot_B (adianSwapRevTuple t₁) ?_ ?_ 1 ?_ ?_
      · rw [hsp 1, hsp 0, hq_all (-1), hq_all (-0), mul_inv_cancel]
      · rw [hsp 2, hsp 0, hq_all (-2), hq_all (-0), mul_inv_cancel]
      · rw [hsp 0, hsq 1, hq_all (-0)]
        change w⁻¹ * t₂.p 2 = 1
        rw [mul_inv_eq_one.mp hA₂, inv_mul_cancel]
      · rw [hsp 0, hsq (2 + 1), hq_all (-0)]
        change w⁻¹ * t₂.p 0 = 1
        exact inv_mul_cancel w
    · apply hconj_swap
      have hA₁ : t₂.p 1 * w⁻¹ = 1 := hfour 0 (by decide)
      have hB₀ : w * t₂.q 0 = 1 := hfour 2 (by decide)
      have hB₁ : w * t₂.q 1 = 1 := hfour 3 (by decide)
      have hB₂ : w * t₂.q 2 = 1 := hfour 4 (by decide)
      rcases adianNext_swapRevTuple t₁ with ⟨hsp, hsq⟩
      have hq_all : ∀ i : Fin 3, t₂.q i = w⁻¹ := by
        intro i
        fin_cases i
        · exact eq_inv_of_mul_eq_one_right hB₀
        · exact eq_inv_of_mul_eq_one_right hB₁
        · exact eq_inv_of_mul_eq_one_right hB₂
      refine hfour_rot_B (adianSwapRevTuple t₁) ?_ ?_ 0 ?_ ?_
      · rw [hsp 1, hsp 0, hq_all (-1), hq_all (-0), mul_inv_cancel]
      · rw [hsp 2, hsp 0, hq_all (-2), hq_all (-0), mul_inv_cancel]
      · rw [hsp 0, hsq 0, hq_all (-0)]
        change w⁻¹ * t₂.p 0 = 1
        exact inv_mul_cancel w
      · rw [hsp 0, hsq (2 + 0), hq_all (-0)]
        change w⁻¹ * t₂.p 1 = 1
        rw [mul_inv_eq_one.mp hA₁, inv_mul_cancel]
    · exact hfour_rot_B t₁ (hfour 0 (by decide)) (hfour 1 (by decide)) 2
        (hfour 4 (by decide)) (hfour 3 (by decide))
    · exact hfour_rot_B t₁ (hfour 0 (by decide)) (hfour 1 (by decide)) 0
        (hfour 2 (by decide)) (hfour 4 (by decide))
    · exact hfour_rot_B t₁ (hfour 0 (by decide)) (hfour 1 (by decide)) 1
        (hfour 3 (by decide)) (hfour 2 (by decide))
  have hP_H₁ : AllPairsFinite (adianPairSubgroup t₁) := by
    intro u hu v hv
    have hle : Subgroup.closure ({u, v} : Set G) ≤ adianPairSubgroup t₁ := by
      rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact hu
      · rw [Set.mem_singleton_iff.mp hz]; exact hv
    exact @Finite.of_injective _ _ hH₁_fin (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
  have hP_H₀ : AllPairsFinite (adianPairSubgroup t₀) :=
    (adianDescent_six_tests_iff h5 (x * y) (x * y * x) (x * y * y * x) qm).1.mpr hP_H₁
  have hxy_in_H₀ : x * y ∈ adianPairSubgroup t₀ ∧ x * y * x ∈ adianPairSubgroup t₀ := by
    have h0sq : (x * y) ^ 2 ∈ adianPairSubgroup t₀ := by
      rw [pow_two]; exact Subgroup.subset_closure ⟨0, 0, rfl⟩
    have h1sq : (x * y * x) ^ 2 ∈ adianPairSubgroup t₀ := by
      rw [pow_two]; exact Subgroup.subset_closure ⟨1, 1, rfl⟩
    have hc0 : ((x * y) ^ 2) ^ 3 = x * y := sq_cube_eq_self_pes h5 (x * y)
    have hc1 : ((x * y * x) ^ 2) ^ 3 = x * y * x := sq_cube_eq_self_pes h5 (x * y * x)
    exact ⟨hc0 ▸ pow_mem h0sq 3, hc1 ▸ pow_mem h1sq 3⟩
  have hx_H₀ : x ∈ adianPairSubgroup t₀ := by
    have heq : (x * y)⁻¹ * (x * y * x) = x := by group
    exact heq ▸ mul_mem (inv_mem hxy_in_H₀.1) hxy_in_H₀.2
  have hy_H₀ : y ∈ adianPairSubgroup t₀ := by
    have heq : x⁻¹ * (x * y) = y := by group
    exact heq ▸ mul_mem (inv_mem hx_H₀) hxy_in_H₀.1
  have hxy_fin : Finite ↥(Subgroup.closure ({x, y} : Set G)) := hP_H₀ x hx_H₀ y hy_H₀
  rw [hgen] at hxy_fin
  exact @Finite.of_equiv _ _ hxy_fin Subgroup.topEquiv.toEquiv

/-- The `S138` / `S140` direction vector `(2, 1, 2, 2, 1)` in `Fin 5 → ZMod 5`. -/
def s140RelCoeff : Fin 5 → ZMod 5
  | 0 => 2
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 1

/-- **`S140` §3 (`ADIANNORMAL.md`) Five-Kernel Dichotomy on a `5`-Generator Exponent-`5` Subgroup:**
Let `H` be a group of exponent dividing `5` generated by `5` elements `b : Fin 5 → H`
(`Subgroup.closure (Set.range b) = ⊤`), put `H' = ⁅⊤, ⊤⁆`, `wChi = b₀² b₁ b₂² b₃² b₄`, and
`K_j = Subgroup.normalClosure {b i | i ≠ j}`.
1. For every `j : Fin 5`, `H' ≤ K_j`.
2. **Non-descent alternative (`wChi ∈ H'`):** If `wChi ∈ H'`, then `K_j = ⊤` (`= H`) for all five
   `j : Fin 5`.
3. **Descent alternative (`Φ : H →* (Fin 5 → Multiplicative (ZMod 5))` with `ker Φ = H'`):** If all
   `5` coordinate characters descend (`Φ (b i) k = ofAdd (if i = k then 1 else 0)`, `ker Φ = H'`)
   and `MH ≤ H` maps into the line `ℤ/5ℤ · (2, 1, 2, 2, 1)` (`∀ m ∈ MH, ∃ c : ZMod 5, ∀ k,
   Φ m k = ofAdd (c * s140RelCoeff k)`), then all `5` normal subgroups `K_j` have exact index `5`
   (`Nat.card (H ⧸ K_j) = 5`), are pairwise distinct (`i ≠ j → b j ∈ K_i ∧ b j ∉ K_j`), and share
   the exact same residual intersection `K_j ⊓ MH = H' ⊓ MH`. -/
theorem s140_five_kernels_dichotomy {H : Type*} [Group H] (h5 : IsExponentFive H)
    (b : Fin 5 → H) (hgen : Subgroup.closure (Set.range b) = ⊤) :
    let H' : Subgroup H := ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆
    let wChi : H := (b 0) ^ 2 * b 1 * (b 2) ^ 2 * (b 3) ^ 2 * b 4
    let K : Fin 5 → Subgroup H := fun j ↦ Subgroup.normalClosure {x : H | ∃ i ≠ j, x = b i}
    (∀ j : Fin 5, H' ≤ K j) ∧
    (wChi ∈ H' → ∀ j : Fin 5, K j = ⊤) ∧
    (∀ (Φ : H →* (Fin 5 → Multiplicative (ZMod 5))) (MH : Subgroup H),
      Φ.ker = H' →
      (∀ i k : Fin 5, Φ (b i) k = Multiplicative.ofAdd (if i = k then (1 : ZMod 5) else 0)) →
      (∀ m ∈ MH, ∃ c : ZMod 5, ∀ k : Fin 5, Φ m k = Multiplicative.ofAdd (c * s140RelCoeff k)) →
      (∀ j : Fin 5, Nat.card (H ⧸ K j) = 5) ∧
      (∀ i j : Fin 5, i ≠ j → b j ∈ K i ∧ b j ∉ K j) ∧
      (∀ j : Fin 5, K j ⊓ MH = H' ⊓ MH)) := by
  intro H' wChi K
  have hKj_cyc : ∀ j : Fin 5, Subgroup.closure ({QuotientGroup.mk' (K j) (b j)} : Set (H ⧸ K j)) =
      ⊤ := by
    intro j
    let π := QuotientGroup.mk' (K j)
    have htop : Subgroup.closure (π '' Set.range b) = ⊤ := by
      rw [← MonoidHom.map_closure, hgen, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (K j))
    rw [eq_top_iff, ← htop, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    by_cases hij : i = j
    · subst hij; exact Subgroup.subset_closure (Set.mem_singleton _)
    · have h1 : π (b i) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, hij, rfl⟩)
      rw [h1]; exact one_mem _
  have hH'_le : ∀ j : Fin 5, H' ≤ K j := by
    intro j
    let Q := H ⧸ K j
    let π := QuotientGroup.mk' (K j)
    have habelQ : ∀ x y : Q, Commute x y := by
      set g := π (b j)
      have h1 : ∀ y : Q, Commute g y := by
        intro y
        have hy : y ∈ Subgroup.closure ({g} : Set Q) := by rw [hKj_cyc j]; trivial
        induction hy using Subgroup.closure_induction with
        | mem w hw => rw [Set.mem_singleton_iff.mp hw]
        | one => exact Commute.one_right g
        | mul _ _ _ _ ha hb => exact ha.mul_right hb
        | inv _ _ ha => exact ha.inv_right
      intro x y
      have hx : x ∈ Subgroup.closure ({g} : Set Q) := by rw [hKj_cyc j]; trivial
      induction hx using Subgroup.closure_induction with
      | mem w hw => rw [Set.mem_singleton_iff.mp hw]; exact h1 y
      | one => exact Commute.one_left y
      | mul _ _ _ _ ha hb => exact ha.mul_left hb
      | inv _ _ ha => exact ha.inv_left
    dsimp [H']
    rw [Subgroup.commutator_le]
    intro u _ v _
    apply (QuotientGroup.eq_one_iff _).mp
    change π (u * v * u⁻¹ * v⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, (habelQ (π u) (π v)).eq]
    group
  refine ⟨hH'_le, ?_, ?_⟩
  · intro hwChi j
    have hw_Kj : wChi ∈ K j := hH'_le j hwChi
    let π := QuotientGroup.mk' (K j)
    have hπw : π wChi = 1 := (QuotientGroup.eq_one_iff _).mpr hw_Kj
    have hbi_triv : ∀ i : Fin 5, i ≠ j → π (b i) = 1 := fun i hij ↦
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, hij, rfl⟩)
    have hbj_one : π (b j) = 1 := by
      dsimp [wChi] at hπw
      simp only [map_mul, map_pow] at hπw
      have h5Q : IsExponentFive (H ⧸ K j) := by
        intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_pow, h5 u, QuotientGroup.mk_one]
      fin_cases j
      · change π (b 0) = 1
        rw [hbi_triv 1 (by decide), hbi_triv 2 (by decide), hbi_triv 3 (by decide),
            hbi_triv 4 (by decide)] at hπw
        simp only [one_pow, mul_one] at hπw
        rw [← sq_cube_eq_self_pes h5Q (π (b 0)), hπw, one_pow]
      · change π (b 1) = 1
        rw [hbi_triv 0 (by decide), hbi_triv 2 (by decide), hbi_triv 3 (by decide),
            hbi_triv 4 (by decide)] at hπw
        simpa using hπw
      · change π (b 2) = 1
        rw [hbi_triv 0 (by decide), hbi_triv 1 (by decide), hbi_triv 3 (by decide),
            hbi_triv 4 (by decide)] at hπw
        simp only [one_pow, mul_one, one_mul] at hπw
        rw [← sq_cube_eq_self_pes h5Q (π (b 2)), hπw, one_pow]
      · change π (b 3) = 1
        rw [hbi_triv 0 (by decide), hbi_triv 1 (by decide), hbi_triv 2 (by decide),
            hbi_triv 4 (by decide)] at hπw
        simp only [one_pow, mul_one, one_mul] at hπw
        rw [← sq_cube_eq_self_pes h5Q (π (b 3)), hπw, one_pow]
      · change π (b 4) = 1
        rw [hbi_triv 0 (by decide), hbi_triv 1 (by decide), hbi_triv 2 (by decide),
            hbi_triv 3 (by decide)] at hπw
        simpa using hπw
    have hcyc := hKj_cyc j
    change Subgroup.closure ({π (b j)} : Set (H ⧸ K j)) = ⊤ at hcyc
    rw [hbj_one] at hcyc
    rw [eq_top_iff]
    intro x _
    apply (QuotientGroup.eq_one_iff _).mp
    have hx_bot : π x ∈ (⊥ : Subgroup (H ⧸ K j)) := by
      have hbot : Subgroup.closure ({(1 : H ⧸ K j)} : Set (H ⧸ K j)) = ⊥ := by simp
      rw [← hbot, hcyc]; trivial
    exact Subgroup.mem_bot.mp hx_bot
  · intro Φ MH hker hΦb hMH
    let proj : Fin 5 → H →* Multiplicative (ZMod 5) := fun j ↦
      { toFun := fun x ↦ Φ x j
        map_one' := by simp
        map_mul' := fun x y ↦ by simp }
    have hKj_le_ker : ∀ j : Fin 5, K j ≤ (proj j).ker := by
      intro j
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, hij, rfl⟩
      change Φ (b i) j = 1
      simp [hΦb, hij]
    have hcard5 : ∀ j : Fin 5, Nat.card (H ⧸ K j) = 5 := by
      intro j
      let Q := H ⧸ K j
      let π := QuotientGroup.mk' (K j)
      have h5Q : IsExponentFive Q := by
        intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_pow, h5 u, QuotientGroup.mk_one]
      have hQ_fin : Finite Q := by
        have hf := finite_singleton_pes h5Q (π (b j))
        rw [hKj_cyc j] at hf
        exact @Finite.of_equiv _ _ hf Subgroup.topEquiv.toEquiv
      let _ : Fintype Q := Fintype.ofFinite Q
      have hsurj_pow : Function.Surjective (fun r : Fin 5 ↦ (π (b j)) ^ r.1) := by
        intro q
        have hq : q ∈ Subgroup.closure ({π (b j)} : Set Q) := by rw [hKj_cyc j]; trivial
        refine Subgroup.closure_induction
          (fun w hw ↦ ⟨⟨1, by decide⟩, by dsimp; rw [Set.mem_singleton_iff.mp hw, pow_one]⟩)
          ⟨⟨0, by decide⟩, pow_zero _⟩
          (fun x y _ _ ⟨r1, hr1⟩ ⟨r2, hr2⟩ ↦
            ⟨⟨(r1.1 + r2.1) % 5, Nat.mod_lt _ (by decide)⟩, by
              dsimp; rw [← hr1, ← hr2, ← pow_add, ← pow_mod_five_eq _ (h5Q _) (r1.1 + r2.1)]⟩)
          (fun x _ ⟨r, hr⟩ ↦
            ⟨⟨(4 * r.1) % 5, Nat.mod_lt _ (by decide)⟩, by
              dsimp at hr ⊢
              rw [← pow_mod_five_eq _ (h5Q _) (4 * r.1), ← hr]
              apply mul_left_cancel (a := (π (b j)) ^ r.1)
              rw [mul_inv_cancel, ← pow_add, show r.1 + 4 * r.1 = 5 * r.1 from by omega,
                pow_mul, h5Q _, one_pow]⟩) hq
      have hle5 : Fintype.card Q ≤ 5 := by
        have hle := Fintype.card_le_of_surjective _ hsurj_pow
        simpa using hle
      let desc : Q →* Multiplicative (ZMod 5) :=
        QuotientGroup.lift (K j) (proj j) (fun x hx ↦ hKj_le_ker j hx)
      have hsurj_desc : Function.Surjective desc := by
        intro z
        let a : ZMod 5 := Multiplicative.toAdd z
        refine ⟨(π (b j)) ^ a.val, ?_⟩
        rw [map_pow]
        have h1 : desc (π (b j)) = Multiplicative.ofAdd (1 : ZMod 5) := by
          change Φ (b j) j = _; simp [hΦb]
        rw [h1]
        have hp : ∀ r : ZMod 5, (Multiplicative.ofAdd (1 : ZMod 5)) ^ r.val =
            Multiplicative.ofAdd r := fun r ↦ by fin_cases r <;> rfl
        rw [hp a]
        rfl
      have hge5 : 5 ≤ Fintype.card Q := by
        have hle := Fintype.card_le_of_surjective desc hsurj_desc
        have hc : Fintype.card (Multiplicative (ZMod 5)) = 5 := by decide
        rw [hc] at hle
        exact hle
      rw [Nat.card_eq_fintype_card]
      exact le_antisymm hle5 hge5
    have hdist : ∀ i j : Fin 5, i ≠ j → b j ∈ K i ∧ b j ∉ K j := by
      intro i j hij
      refine ⟨Subgroup.subset_normalClosure ⟨j, hij.symm, rfl⟩, fun hmem ↦ ?_⟩
      have h1 : Φ (b j) j = 1 := hKj_le_ker j hmem
      simp [hΦb] at h1
      have hne : Multiplicative.ofAdd (1 : ZMod 5) ≠ 1 := by decide
      exact hne h1
    refine ⟨hcard5, hdist, fun j ↦ ?_⟩
    apply le_antisymm
    · rintro m ⟨hmK, hmM⟩
      refine ⟨?_, hmM⟩
      rw [← hker]
      change Φ m = 1
      rcases hMH m hmM with ⟨c, hc⟩
      have hmj : Φ m j = 1 := hKj_le_ker j hmK
      rw [hc j] at hmj
      have hcj_zero : c * s140RelCoeff j = 0 := by
        have h0 : Multiplicative.toAdd (Multiplicative.ofAdd (c * s140RelCoeff j)) =
            Multiplicative.toAdd (1 : Multiplicative (ZMod 5)) := congrArg _ hmj
        exact h0
      have hc_zero : c = 0 := by
        have hcancel : ∀ (z : ZMod 5) (r : Fin 5), z * s140RelCoeff r = 0 → z = 0 := by decide
        exact hcancel c j hcj_zero
      funext k
      rw [hc k, hc_zero, zero_mul]
      rfl
    · exact inf_le_inf_right MH (hH'_le j)

/-- **`PartnerAttachments.md` §2 (`#651`) Periodic Alternating Half-Period Inverse-Reflection
Obstruction:** Let `1 ≤ k` (`m = 2k`) and let `s : ℤ → ZMod 5` be a `2k`-periodic sequence of
nonzero `ZMod 5` exponents (`∀ n, s (n + 2 * k) = s n`, `∀ n, s n ≠ 0`).
1. **(Odd reflection center `h`):** For any alternating color assignment `col : ℤ → Bool`
   (`∀ n, col (n + 1) = !col n`), an odd reflection center `h = 2 * c + 1` flips colors at every
   index (`col (2 * c + 1 - n) ≠ col n`).
2. **(Even reflection center `h = 2 * c`):** No length-`k` (`m / 2`) forward window starting at
   `i₀ : ℤ` can match its inverted reflection
   (`¬ ∀ j : ℕ, j < k → s (i₀ + j) + s (2 * c - (i₀ + j)) = 0`). -/
theorem periodic_alternating_no_halfPeriod_inv_match (k : ℕ) (hk : 1 ≤ k)
    (s : ℤ → ZMod 5) (hper : ∀ n : ℤ, s (n + 2 * (k : ℤ)) = s n)
    (hnz : ∀ n : ℤ, s n ≠ 0) :
    (∀ (col : ℤ → Bool), (∀ n : ℤ, col (n + 1) = !col n) →
      ∀ c n : ℤ, col (2 * c + 1 - n) ≠ col n) ∧
    (∀ c i₀ : ℤ, ¬ (∀ j : ℕ, j < k → s (i₀ + (j : ℤ)) + s (2 * c - (i₀ + (j : ℤ))) = 0)) := by
  have hper_mul : ∀ (n q : ℤ), s (n + (2 * (k : ℤ)) * q) = s n := by
    intro n q
    induction q using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have heq : n + (2 * (k : ℤ)) * ((m : ℤ) + 1) =
          (n + (2 * (k : ℤ)) * (m : ℤ)) + 2 * (k : ℤ) := by ring
      rw [heq, hper, ih]
    | pred m ih =>
      have heq : (n + (2 * (k : ℤ)) * (-(m : ℤ) - 1)) + 2 * (k : ℤ) =
          n + (2 * (k : ℤ)) * (-(m : ℤ)) := by ring
      have h1 := hper (n + (2 * (k : ℤ)) * (-(m : ℤ) - 1))
      rw [heq] at h1
      exact h1.symm.trans ih
  refine ⟨?_, ?_⟩
  · intro col hcol c n
    have hstep2 : ∀ m : ℤ, col (m + 2) = col m := fun m ↦ by
      have h1 : m + 2 = (m + 1) + 1 := by ring
      rw [h1, hcol, hcol, Bool.not_not]
    have hmul2 : ∀ (m q : ℤ), col (m + 2 * q) = col m := by
      intro m q
      induction q using Int.induction_on with
      | zero => simp
      | succ r ih =>
        have heq : m + 2 * ((r : ℤ) + 1) = (m + 2 * (r : ℤ)) + 2 := by ring
        rw [heq, hstep2, ih]
      | pred r ih =>
        have heq : (m + 2 * (-(r : ℤ) - 1)) + 2 = m + 2 * (-(r : ℤ)) := by ring
        have h1 := hstep2 (m + 2 * (-(r : ℤ) - 1))
        rw [heq] at h1
        exact h1.symm.trans ih
    have hshift : 2 * c + 1 - n = (n + 1) + 2 * (c - n) := by ring
    rw [hshift, hmul2, hcol]
    cases col n <;> decide
  · intro c i₀ hmatch
    have hkZ : (0 : ℤ) < (k : ℤ) := by omega
    let r : ℤ := (c - i₀) % (k : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg (c - i₀) (by omega)
    have hr_lt : r < (k : ℤ) := Int.emod_lt_of_pos (c - i₀) hkZ
    let j₀ : ℕ := r.toNat
    have hj₀_Z : (j₀ : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hj₀_lt : j₀ < k := by omega
    let q : ℤ := (c - i₀) / (k : ℤ)
    have hdiv : (k : ℤ) * q + r = c - i₀ := Int.mul_ediv_add_emod (c - i₀) (k : ℤ)
    have hrefl : 2 * c - (i₀ + (j₀ : ℤ)) = (i₀ + (j₀ : ℤ)) + (2 * (k : ℤ)) * q := by
      rw [hj₀_Z]; linarith
    have hm0 := hmatch j₀ hj₀_lt
    rw [hrefl, hper_mul] at hm0
    have h2zero : (2 : ZMod 5) * s (i₀ + (j₀ : ℤ)) = 0 := by
      calc (2 : ZMod 5) * s (i₀ + (j₀ : ℤ))
          = s (i₀ + (j₀ : ℤ)) + s (i₀ + (j₀ : ℤ)) := two_mul _
        _ = 0 := hm0
    have h32 : (3 : ZMod 5) * 2 = 1 := by decide
    have hsz : s (i₀ + (j₀ : ℤ)) = 0 := by
      calc s (i₀ + (j₀ : ℤ))
          = (3 : ZMod 5) * ((2 : ZMod 5) * s (i₀ + (j₀ : ℤ))) := by
              rw [← mul_assoc, h32, one_mul]
        _ = 0 := by rw [h2zero, mul_zero]
    exact hnz (i₀ + (j₀ : ℤ)) hsz

/-- Left cyclic shift `σ^k(p)` of an `S139` oriented phase `p : List ℕ` (`ADIANANGLES.md` §3). -/
def s139Shift (p : List ℕ) (k : ℕ) : List ℕ :=
  p.drop (k % p.length) ++ p.take (k % p.length)

/-- Color-preserving reverse inverse `p̄_j = 5 - p_{-j}` of an `S139` oriented phase `p : List ℕ`
(`adian-angles.py` line 17: `tuple(5 - p[-i] for i in range(len(p)))`). -/
def s139Rev : List ℕ → List ℕ
  | [] => []
  | a :: tl => (5 - a) :: tl.reverse.map (5 - ·)

/-- **`S139` (`ADIANANGLES.md` §3) Exact `6`-Vertex, `10`-Arc Farkas Dual Obstruction (`396 > 360`):**
Over **every** linearly ordered commutative ring `R` (`ℤ`, `ℚ` at every scale/denominator, `ℝ`), if
a phase set `P : Set (List ℕ)` contains the `8` two-turn phases `[1, 1], [1, 4], [2, 1], [2, 4],
[3, 1], [3, 4], [4, 1], [4, 4]` and the `4` commutator-fifth phases `[1, 1, 4, 4], [1, 4, 4, 1],
[4, 4, 1, 1], [4, 1, 1, 4]` (`[x, y]⁵`), then **no** symmetric S-S arm endpoint table
`A : List ℕ → List ℕ → R` (`∀ p q, A p q = A q p`) can simultaneously satisfy `S139` §3's S-S arc
inequalities and trivalent vertex budget `≤ 30` (even without integrality, color-flip symmetry,
`A ≤ 18`, or degree-`4` bounds). -/
theorem s139_commutator_fifth_endpoint_farkas_obstruction
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (P : Set (List ℕ))
    (h11 : [1, 1] ∈ P) (h14 : [1, 4] ∈ P) (h21 : [2, 1] ∈ P) (h24 : [2, 4] ∈ P)
    (h31 : [3, 1] ∈ P) (h34 : [3, 4] ∈ P) (h41 : [4, 1] ∈ P) (_h44 : [4, 4] ∈ P)
    (hc0 : [1, 1, 4, 4] ∈ P) (hc1 : [1, 4, 4, 1] ∈ P)
    (hc2 : [4, 4, 1, 1] ∈ P) (hc3 : [4, 1, 1, 4] ∈ P)
    (A : List ℕ → List ℕ → R)
    (hsym : ∀ p q : List ℕ, A p q = A q p)
    (harc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (∀ j : ℕ, 1 ≤ j → j < k → (s139Shift p j).headD 0 = (s139Shift q j).headD 0) →
      ((k * (12 / p.length + 12 / q.length) : ℕ) : R) ≤
        A p q + A (s139Rev (s139Shift p k)) (s139Rev (s139Shift q k)))
    (hvert3 : ∀ p ∈ P, ∀ r ∈ P, ∀ q ∈ P,
      p ≠ s139Rev r → r ≠ s139Rev q → q ≠ s139Rev p →
      (p.headD 0 + r.headD 0 + q.headD 0) % 5 = 0 →
      A p (s139Rev r) + A r (s139Rev q) + A q (s139Rev p) ≤ (30 : R)) :
    False := by
  have hv1 := hvert3 [1, 4] h14 [3, 1] h31 [1, 1, 4, 4] hc0
    (by decide) (by decide) (by decide) (by decide)
  have hv2 := hvert3 [1, 1] h11 [1, 1, 4, 4] hc0 [3, 4] h34
    (by decide) (by decide) (by decide) (by decide)
  have hv3 := hvert3 [1, 1] h11 [3, 4] h34 [1, 4, 4, 1] hc1
    (by decide) (by decide) (by decide) (by decide)
  have hv4 := hvert3 [1, 4] h14 [1, 4, 4, 1] hc1 [3, 1] h31
    (by decide) (by decide) (by decide) (by decide)
  have hv5 := hvert3 [2, 1] h21 [2, 4] h24 [1, 4, 4, 1] hc1
    (by decide) (by decide) (by decide) (by decide)
  have hv6 := hvert3 [2, 1] h21 [1, 1, 4, 4] hc0 [2, 4] h24
    (by decide) (by decide) (by decide) (by decide)
  simp only [s139Rev, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil] at hv1 hv2 hv3 hv4 hv5 hv6
  have ha1 := harc [1, 1] h11 [2, 1] h21 (by decide) 2 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j; rfl)
  have ha2 := harc [1, 1] h11 [4, 1, 1, 4] hc3 (by decide) 3 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j <;> rfl)
  have ha3 := harc [1, 1, 4, 4] hc0 [2, 1] h21 (by decide) 2 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j; rfl)
  have ha4 := harc [1, 1, 4, 4] hc0 [3, 1] h31 (by decide) 2 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j; rfl)
  have ha5 := harc [1, 4] h14 [2, 4] h24 (by decide) 2 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j; rfl)
  have ha6 := harc [2, 1] h21 [3, 1] h31 (by decide) 2 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j; rfl)
  have ha7 := harc [2, 1] h21 [4, 1, 1, 4] hc3 (by decide) 2 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j; rfl)
  have ha8 := harc [2, 4] h24 [4, 4, 1, 1] hc2 (by decide) 2 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j; rfl)
  have ha9 := harc [1, 4] h14 [4, 4, 1, 1] hc2 (by decide) 3 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j <;> rfl)
  have ha10 := harc [4, 1] h41 [1, 1, 4, 4] hc0 (by decide) 3 (by decide) (by decide)
    (fun j hj1 hj2 ↦ by interval_cases j <;> rfl)
  dsimp [s139Shift, s139Rev] at ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10
  norm_num at ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10
  have s1 := hsym [4, 4] [3, 4]
  have s2 := hsym [4, 4] [1, 4, 4, 1]
  have s3 := hsym [1, 4, 4, 1] [3, 4]
  have s4 := hsym [1, 4, 4, 1] [2, 4]
  have s5 := hsym [4, 1] [3, 1]
  have s6 := hsym [3, 4] [2, 4]
  have s7 := hsym [3, 1] [1, 1, 4, 4]
  have s8 := hsym [4, 1] [1, 1, 4, 4]
  have s9 := hsym [2, 1] [1, 1, 4, 4]
  have s10 := hsym [2, 4] [1, 4, 4, 1]
  have s11 := hsym [3, 4] [1, 4, 4, 1]
  have s12 := hsym [3, 1] [4, 1, 1, 4]
  have s13 := hsym [3, 4] [4, 4, 1, 1]
  linarith

/-! ## Section 4: Whitehead `a`-Shear Intertwiner `S₁ ∈ M₃(ℤ[ζ₅])` & Infinite Order of `W₅₄` -/

/-- Explicit denominator-free Whitehead `a`-shear intertwiner `S₁ ∈ M₃(ℤ[ζ₅])` satisfying
`U₃ S₁ = S₁ (U₃ V₃)` and `V₃ S₁ = S₁ V₃` (`det(S₁) = -3 - 6 ζ₅ - 4 ζ₅² - 2 ζ₅³`, norm `+125`). -/
def mat3ShearS1 : Mat3Z5
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => ⟨0, 1, 1, 0⟩
  | 1, 0 => ⟨0, 1, 0, 0⟩
  | 1, 1 => 1
  | 1, 2 => ⟨0, -1, -1, -1⟩
  | 2, 0 => ⟨0, 0, -1, 0⟩
  | 2, 1 => ⟨1, 1, 1, 1⟩
  | 2, 2 => ⟨0, -1, 0, -1⟩

/-- Fifth-power scalar `c = 10 + 20 ζ₅ + 15 ζ₅² + 5 ζ₅³` (`S₁⁵ = c I₃`) and Galois cofactor
`c̄ = -3 - 6 ζ₅ + ζ₅² - 7 ζ₅³` satisfying `c * c̄ = 25` in `ℤ[ζ₅]`. -/
def shearScalar5 : Zeta5Int := ⟨10, 20, 15, 5⟩
def shearScalarConj : Zeta5Int := ⟨-3, -6, 1, -7⟩

private lemma mat3_mul_scale_right (A B : Mat3Z5) (s : Zeta5Int) :
    mat3Mul A (mat3Scale s B) = mat3Scale s (mat3Mul A B) := by
  funext i j; dsimp [mat3Mul, mat3Scale]; ring

/-- **Whitehead `a`-Shear Intertwining & Two-Sided Cancellation Theorem on `M₃(ℤ[ζ₅])`:**
`mat3ShearS1` intertwines `(mat3U, mat3V)` with `(mat3U * mat3V, mat3V)`, has scalar fifth power
`S₁⁵ = (10 + 20 ζ₅ + 15 ζ₅² + 5 ζ₅³) I₃`, and is both left- and right-cancellative on `Mat3Z5`. -/
theorem g3_mat3_shear_intertwiner :
    mat3Mul mat3U mat3ShearS1 = mat3Mul mat3ShearS1 (mat3Mul mat3U mat3V) ∧
    mat3Mul mat3V mat3ShearS1 = mat3Mul mat3ShearS1 mat3V ∧
    mat3Pow mat3ShearS1 5 = mat3Scale shearScalar5 mat3Id ∧
    shearScalar5 * shearScalarConj = Zeta5Int.ofInt 25 ∧
    (∀ X Y : Mat3Z5, mat3Mul mat3ShearS1 X = mat3Mul mat3ShearS1 Y → X = Y) ∧
    (∀ X Y : Mat3Z5, mat3Mul X mat3ShearS1 = mat3Mul Y mat3ShearS1 → X = Y) := by
  have hU : mat3Mul mat3U mat3ShearS1 = mat3Mul mat3ShearS1 (mat3Mul mat3U mat3V) :=
    (mat3Eq_iff _ _).mp (by decide +kernel)
  have hV : mat3Mul mat3V mat3ShearS1 = mat3Mul mat3ShearS1 mat3V :=
    (mat3Eq_iff _ _).mp (by decide +kernel)
  have hS5 : mat3Pow mat3ShearS1 5 = mat3Scale shearScalar5 mat3Id :=
    (mat3Eq_iff _ _).mp (by decide +kernel)
  have hnorm : shearScalar5 * shearScalarConj = Zeta5Int.ofInt 25 := by decide +kernel
  let T : Mat3Z5 := mat3Scale shearScalarConj (mat3Pow mat3ShearS1 4)
  have hTS : mat3Mul T mat3ShearS1 = mat3Scale (Zeta5Int.ofInt 25) mat3Id :=
    (mat3Eq_iff _ _).mp (by decide +kernel)
  have hST : mat3Mul mat3ShearS1 T = mat3Scale (Zeta5Int.ofInt 25) mat3Id :=
    (mat3Eq_iff _ _).mp (by decide +kernel)
  have hscale25_inj : ∀ X Y : Mat3Z5,
      mat3Scale (Zeta5Int.ofInt 25) X = mat3Scale (Zeta5Int.ofInt 25) Y → X = Y := by
    intro X Y heq
    funext i j
    have hij := congrFun (congrFun heq i) j
    dsimp [mat3Scale] at hij
    have hc0 := congrArg Zeta5Int.c0 hij
    have hc1 := congrArg Zeta5Int.c1 hij
    have hc2 := congrArg Zeta5Int.c2 hij
    have hc3 := congrArg Zeta5Int.c3 hij
    simp only [Zeta5Int.mul_c0, Zeta5Int.mul_c1, Zeta5Int.mul_c2, Zeta5Int.mul_c3,
      Zeta5Int.ofInt_c0, Zeta5Int.ofInt_c1, Zeta5Int.ofInt_c2, Zeta5Int.ofInt_c3] at hc0 hc1 hc2 hc3
    ext <;> omega
  refine ⟨hU, hV, hS5, hnorm, ?_, ?_⟩
  · intro X Y hXY
    apply hscale25_inj
    have h1 := congrArg (mat3Mul T) hXY
    rw [← mat3Mul_assoc, ← mat3Mul_assoc, hTS, mat3Scale_mul, mat3Scale_mul,
      mat3Mul_id_left, mat3Mul_id_left] at h1
    exact h1
  · intro X Y hXY
    apply hscale25_inj
    have h1 := congrArg (fun M ↦ mat3Mul M T) hXY
    rw [mat3Mul_assoc, mat3Mul_assoc, hST, mat3_mul_scale_right, mat3_mul_scale_right,
      mat3Mul_id_right, mat3Mul_id_right] at h1
    exact h1

/-- Iterated Whitehead `a`-shear `(a, b) ↦ (a b, b)` on signed words. -/
def iterShearA : ℕ → List SignLetter → List SignLetter
  | 0, w => w
  | k + 1, w => substWord [.a, .b] [.b] (iterShearA k w)

private lemma evalWord_subst_ab_val (w : List SignLetter) :
    evalWord gl3U gl3V (substWord [.a, .b] [.b] w) = evalWord (gl3U * gl3V) gl3V w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    dsimp [substWord]
    have happ : ∀ u v : List SignLetter,
        evalWord gl3U gl3V (u ++ v) = evalWord gl3U gl3V u * evalWord gl3U gl3V v := by
      intro u v; simp only [evalWord, List.map_append, List.prod_append]
    rw [happ, ih]
    cases c
    · simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalLetter]
    · rw [show invWord [.a, .b] = [.B, .A] from rfl]
      simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalLetter, mul_inv_rev]
    · simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalLetter]
    · rw [show invWord [.b] = [.B] from rfl]
      simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalLetter]

private lemma mat3_word_shear_once (w : List SignLetter) :
    mat3Mul (evalWord gl3U gl3V w).val mat3ShearS1 =
      mat3Mul mat3ShearS1 (evalWord (gl3U * gl3V) gl3V w).val := by
  rcases g3_mat3_shear_intertwiner with ⟨hU, hV, _, _, _, _⟩
  have hUinv : mat3Mul gl3U⁻¹.val mat3ShearS1 = mat3Mul mat3ShearS1 (gl3U * gl3V)⁻¹.val :=
    (mat3Eq_iff _ _).mp (by decide +kernel)
  have hVinv : mat3Mul gl3V⁻¹.val mat3ShearS1 = mat3Mul mat3ShearS1 gl3V⁻¹.val :=
    (mat3Eq_iff _ _).mp (by decide +kernel)
  induction w with
  | nil =>
    change mat3Mul mat3Id mat3ShearS1 = mat3Mul mat3ShearS1 mat3Id
    rw [mat3Mul_id_left, mat3Mul_id_right]
  | cons c cs ih =>
    change mat3Mul (mat3Mul (evalLetter gl3U gl3V c).val (evalWord gl3U gl3V cs).val) mat3ShearS1 =
      mat3Mul mat3ShearS1
        (mat3Mul (evalLetter (gl3U * gl3V) gl3V c).val (evalWord (gl3U * gl3V) gl3V cs).val)
    rw [mat3Mul_assoc, ih, ← mat3Mul_assoc, ← mat3Mul_assoc]
    congr 1
    cases c
    · exact hU
    · exact hUinv
    · exact hV
    · exact hVinv

private lemma mat3_word_shear_iter : ∀ (k : ℕ) (w : List SignLetter),
    mat3Mul (evalWord gl3U gl3V w).val (mat3Pow mat3ShearS1 k) =
      mat3Mul (mat3Pow mat3ShearS1 k) (evalWord gl3U gl3V (iterShearA k w)).val
  | 0, w => by
    dsimp [iterShearA, mat3Pow]
    rw [mat3Mul_id_right, mat3Mul_id_left]
  | k + 1, w => by
    dsimp [iterShearA, mat3Pow]
    rw [← mat3Mul_assoc, mat3_word_shear_iter k w, mat3Mul_assoc,
      evalWord_subst_ab_val (iterShearA k w), mat3_word_shear_once (iterShearA k w),
      ← mat3Mul_assoc]

private lemma mat3_pow_intertwine (M S N : Mat3Z5) (h : mat3Mul M S = mat3Mul S N) :
    ∀ m : ℕ, mat3Mul (mat3Pow M m) S = mat3Mul S (mat3Pow N m)
  | 0 => by dsimp [mat3Pow]; rw [mat3Mul_id_left, mat3Mul_id_right]
  | m + 1 => by
    rw [mat3Pow_add_one, mat3Mul_assoc, h, ← mat3Mul_assoc,
      mat3_pow_intertwine M S N h m, mat3Mul_assoc, ← mat3Pow_add_one]

private lemma mat3Pow_shearS1_left_cancel : ∀ (k : ℕ) (X Y : Mat3Z5),
    mat3Mul (mat3Pow mat3ShearS1 k) X = mat3Mul (mat3Pow mat3ShearS1 k) Y → X = Y
  | 0, _, _, h => by simpa [mat3Pow, mat3Mul_id_left] using h
  | k + 1, X, Y, h => by
    dsimp [mat3Pow] at h
    rw [mat3Mul_assoc, mat3Mul_assoc] at h
    exact g3_mat3_shear_intertwiner.2.2.2.2.1 X Y (mat3Pow_shearS1_left_cancel k _ _ h)

/-- **Whitehead `a`-Shear Orbit Fifth-Power & Order-Preservation Theorem on `GL₃(ℤ[ζ₅])`:**
1. For every `k : ℕ` and signed word `w`, `ρ₃(w) S₁^k = S₁^k ρ₃(σ_a^k(w))`, and
   `(evalWord gl3U gl3V w) ^ m = 1 ↔ (evalWord gl3U gl3V (iterShearA k w)) ^ m = 1` for all `m : ℕ`.
2. In particular, for all `k : ℕ` and every `w ∈ reducedWordsUpTo 3` (plus `[a, b]`, `a b a b`, and
   `a b⁻¹ a b⁻¹`), `(evalWord gl3U gl3V (iterShearA k w)) ^ 5 = 1`, so `ρ₃` factors through the
   infinite-relator `a`-shear-orbit presentation `G_{3, σ_a}`. -/
theorem g3_mat3_shear_orbit_fifth_power_laws :
    (∀ (k : ℕ) (w : List SignLetter),
      mat3Mul (evalWord gl3U gl3V w).val (mat3Pow mat3ShearS1 k) =
        mat3Mul (mat3Pow mat3ShearS1 k) (evalWord gl3U gl3V (iterShearA k w)).val) ∧
    (∀ (k m : ℕ) (w : List SignLetter),
      (evalWord gl3U gl3V w) ^ m = 1 ↔ (evalWord gl3U gl3V (iterShearA k w)) ^ m = 1) ∧
    (∀ (k : ℕ),
      (∀ w ∈ reducedWordsUpTo 3, (evalWord gl3U gl3V (iterShearA k w)) ^ 5 = 1) ∧
      (evalWord gl3U gl3V (iterShearA k [.a, .b, .A, .B])) ^ 5 = 1 ∧
      (evalWord gl3U gl3V (iterShearA k [.a, .b, .a, .b])) ^ 5 = 1 ∧
      (evalWord gl3U gl3V (iterShearA k [.a, .B, .a, .B])) ^ 5 = 1) := by
  have hiff : ∀ (k m : ℕ) (w : List SignLetter),
      (evalWord gl3U gl3V w) ^ m = 1 ↔ (evalWord gl3U gl3V (iterShearA k w)) ^ m = 1 := by
    intro k m w
    have hint := mat3_pow_intertwine _ _ _ (mat3_word_shear_iter k w) m
    constructor
    · intro h1
      apply GL3Z5.ext
      rw [gl3Z5_pow_val]
      have hm1 : mat3Pow (evalWord gl3U gl3V w).val m = mat3Id := by
        rw [← gl3Z5_pow_val, h1]; rfl
      rw [hm1, mat3Mul_id_left] at hint
      change _ = mat3Id
      exact (mat3Pow_shearS1_left_cancel k _ _
        (by rw [mat3Mul_id_right]; exact hint)).symm
    · intro h2
      apply GL3Z5.ext
      rw [gl3Z5_pow_val]
      have hm2 : mat3Pow (evalWord gl3U gl3V (iterShearA k w)).val m = mat3Id := by
        rw [← gl3Z5_pow_val, h2]; rfl
      rw [hm2, mat3Mul_id_right] at hint
      have hrc : ∀ (r : ℕ) (X Y : Mat3Z5),
          mat3Mul X (mat3Pow mat3ShearS1 r) = mat3Mul Y (mat3Pow mat3ShearS1 r) → X = Y := by
        intro r
        induction r with
        | zero => intro X Y h; simpa [mat3Pow, mat3Mul_id_right] using h
        | succ r ih =>
          intro X Y h
          dsimp [mat3Pow] at h
          rw [← mat3Mul_assoc, ← mat3Mul_assoc] at h
          exact ih _ _ (g3_mat3_shear_intertwiner.2.2.2.2.2 _ _ h)
      change _ = mat3Id
      exact hrc k _ _ (by rw [mat3Mul_id_left]; exact hint)
  refine ⟨mat3_word_shear_iter, hiff, fun k ↦ ?_⟩
  rcases g3_mat3_extra_length4_laws with ⟨hc, hab, haB⟩
  exact ⟨fun w hw ↦ (hiff k 5 w).mp (g3_mat3_fifth_power_laws w hw),
    (hiff k 5 _).mp hc, (hiff k 5 _).mp hab, (hiff k 5 _).mp haB⟩

/-- Exact trace `T = -23328447 - 14417775 (ζ₅² + ζ₅³) = -8910672 - 14417775 θ` of `ρ₃(W₅₄)`. -/
def w54Mat3TraceTheta : ZTheta := ⟨-8910672, -14417775⟩
def w54Mat3Trace : Zeta5Int := ZTheta.embed w54Mat3TraceTheta
def w54Mat3 : Mat3Z5 := (evalWord gl3U gl3V w54Word).val

/-- **Cayley–Hamilton Theorem for `ρ₃(W₅₄)` in `M₃(ℤ[ζ₅])`:**
`M³ - T M² + T M - I₃ = 0` and `tr(M) = T = -23328447 - 14417775 (ζ₅² + ζ₅³)`. -/
theorem g3_mat3_w54_cayley_hamilton :
    mat3Sub
      (mat3Add
        (mat3Sub (mat3Pow w54Mat3 3) (mat3Scale w54Mat3Trace (mat3Pow w54Mat3 2)))
        (mat3Scale w54Mat3Trace w54Mat3))
      mat3Id = mat3Zero ∧
    mat3Tr w54Mat3 = w54Mat3Trace := by
  refine ⟨(mat3Eq_iff _ _).mp (by decide +kernel), by decide +kernel⟩

/-- Positive-coordinate alternating Chebyshev multiplier `S' = 1 - T = 8910673 + 14417775 θ` and
sequence `t_k` satisfying `tr₃(ρ₃(W₅₄)^k) = 1 + (-1)^k t_k` in `ℤ[θ]`. -/
def w54AbsChebS : ZTheta := ⟨8910673, 14417775⟩

def w54AbsCheb : ℕ → ZTheta
  | 0 => ⟨2, 0⟩
  | 1 => w54AbsChebS
  | k + 2 => ZTheta.sub (ZTheta.mul w54AbsChebS (w54AbsCheb (k + 1))) (w54AbsCheb k)

private lemma w54Mat3_trace_recurrence (k : ℕ) :
    mat3Tr (mat3Pow w54Mat3 (k + 3)) - w54Mat3Trace * mat3Tr (mat3Pow w54Mat3 (k + 2)) +
      w54Mat3Trace * mat3Tr (mat3Pow w54Mat3 (k + 1)) - mat3Tr (mat3Pow w54Mat3 k) = 0 := by
  have hch := g3_mat3_w54_cayley_hamilton.1
  have hmul :
      mat3Mul
        (mat3Sub
          (mat3Add
            (mat3Sub (mat3Pow w54Mat3 3) (mat3Scale w54Mat3Trace (mat3Pow w54Mat3 2)))
            (mat3Scale w54Mat3Trace w54Mat3))
          mat3Id)
        (mat3Pow w54Mat3 k) = mat3Zero := by
    rw [hch]; funext i j; dsimp [mat3Mul, mat3Zero]; ring
  rw [mat3Sub_mul, mat3Add_mul, mat3Sub_mul, mat3Scale_mul, mat3Scale_mul, mat3Mul_id_left,
    mat3Mul_pow_comm w54Mat3 3 k, mat3Mul_pow_comm w54Mat3 2 k,
    mat3Mul_self_pow w54Mat3 k] at hmul
  have htr := congrArg mat3Tr hmul
  rw [mat3Tr_sub, mat3Tr_add, mat3Tr_sub, mat3Tr_scale, mat3Tr_scale] at htr
  have hz : mat3Tr mat3Zero = 0 := by decide +kernel
  rw [hz, show 3 + k = k + 3 from by omega, show 2 + k = k + 2 from by omega] at htr
  exact htr

private lemma w54Mat3_trace_eq_cheb : ∀ k : ℕ,
    mat3Tr (mat3Pow w54Mat3 k) =
      ZTheta.embed (if k % 2 = 0 then ZTheta.add ⟨1, 0⟩ (w54AbsCheb k)
                    else ZTheta.sub ⟨1, 0⟩ (w54AbsCheb k))
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | k + 3 => by
    have hrec := w54Mat3_trace_recurrence k
    have ih0 := w54Mat3_trace_eq_cheb k
    have ih1 := w54Mat3_trace_eq_cheb (k + 1)
    have ih2 := w54Mat3_trace_eq_cheb (k + 2)
    have htarget :
        mat3Tr (mat3Pow w54Mat3 (k + 3)) =
          w54Mat3Trace * mat3Tr (mat3Pow w54Mat3 (k + 2)) -
            w54Mat3Trace * mat3Tr (mat3Pow w54Mat3 (k + 1)) +
            mat3Tr (mat3Pow w54Mat3 k) := by
      calc mat3Tr (mat3Pow w54Mat3 (k + 3))
          = (mat3Tr (mat3Pow w54Mat3 (k + 3)) - w54Mat3Trace * mat3Tr (mat3Pow w54Mat3 (k + 2)) +
              w54Mat3Trace * mat3Tr (mat3Pow w54Mat3 (k + 1)) - mat3Tr (mat3Pow w54Mat3 k)) +
            (w54Mat3Trace * mat3Tr (mat3Pow w54Mat3 (k + 2)) -
              w54Mat3Trace * mat3Tr (mat3Pow w54Mat3 (k + 1)) +
              mat3Tr (mat3Pow w54Mat3 k)) := by ring
        _ = _ := by rw [hrec, zero_add]
    rw [htarget, ih0, ih1, ih2]
    have hstep : w54AbsCheb (k + 3) =
        ZTheta.sub (ZTheta.mul w54AbsChebS (w54AbsCheb (k + 2))) (w54AbsCheb (k + 1)) := rfl
    have hstepPrev : w54AbsCheb (k + 2) =
        ZTheta.sub (ZTheta.mul w54AbsChebS (w54AbsCheb (k + 1))) (w54AbsCheb k) := rfl
    rw [hstep, hstepPrev]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hm1 : (k + 1) % 2 = 1 := by omega
      have hm2 : (k + 2) % 2 = 0 := by omega
      have hm3 : (k + 3) % 2 = 1 := by omega
      simp only [hk0, hm1, hm2, hm3, ↓reduceIte, one_ne_zero]
      ext <;> simp [w54Mat3Trace, w54Mat3TraceTheta, w54AbsChebS, ZTheta.embed, ZTheta.add,
        ZTheta.sub, ZTheta.mul] <;> ring
    · have hm1 : (k + 1) % 2 = 0 := by omega
      have hm2 : (k + 2) % 2 = 1 := by omega
      have hm3 : (k + 3) % 2 = 0 := by omega
      simp only [hk1, hm1, hm2, hm3, ↓reduceIte, one_ne_zero]
      ext <;> simp [w54Mat3Trace, w54Mat3TraceTheta, w54AbsChebS, ZTheta.embed, ZTheta.add,
        ZTheta.sub, ZTheta.mul] <;> ring

private lemma w54AbsCheb_strict_growth : ∀ k : ℕ,
    2 ≤ (w54AbsCheb k).a ∧ 0 ≤ (w54AbsCheb k).b ∧
    8910671 ≤ (w54AbsCheb (k + 1)).a - (w54AbsCheb k).a ∧
    14417775 ≤ (w54AbsCheb (k + 1)).b - (w54AbsCheb k).b
  | 0 => by decide
  | k + 1 => by
    obtain ⟨ha, hb, hda, hdb⟩ := w54AbsCheb_strict_growth k
    have ha1 : 8910673 ≤ (w54AbsCheb (k + 1)).a := by linarith
    have hb1 : 14417775 ≤ (w54AbsCheb (k + 1)).b := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have hdef : (w54AbsCheb (k + 2)).a - (w54AbsCheb (k + 1)).a =
          8910671 * (w54AbsCheb (k + 1)).a + 14417775 * (w54AbsCheb (k + 1)).b +
            ((w54AbsCheb (k + 1)).a - (w54AbsCheb k).a) := by
        change (ZTheta.sub (ZTheta.mul w54AbsChebS (w54AbsCheb (k + 1))) (w54AbsCheb k)).a -
            (w54AbsCheb (k + 1)).a = _
        dsimp [ZTheta.sub, ZTheta.mul, w54AbsChebS]; ring
      rw [hdef]; nlinarith
    · have hdef : (w54AbsCheb (k + 2)).b - (w54AbsCheb (k + 1)).b =
          14417775 * (w54AbsCheb (k + 1)).a + 23328446 * (w54AbsCheb (k + 1)).b +
            ((w54AbsCheb (k + 1)).b - (w54AbsCheb k).b) := by
        change (ZTheta.sub (ZTheta.mul w54AbsChebS (w54AbsCheb (k + 1))) (w54AbsCheb k)).b -
            (w54AbsCheb (k + 1)).b = _
        dsimp [ZTheta.sub, ZTheta.mul, w54AbsChebS]; ring
      rw [hdef]; nlinarith

/-- **Infinite Order of `W₅₄` (and Every Shear Iterate `σ_a^k(W₅₄)`, Including `W₆₄`) in `G_{3, σ_a}`:**
1. In `GL₃(ℤ[ζ₅])`, `(evalWord gl3U gl3V (iterShearA k w54Word)) ^ n ≠ 1` for every `k : ℕ` and
   `n ≥ 1` (`k = 0` is `W₅₄`, and `k = 1` reduces freely to `W₆₄ = A₅ B₅⁻¹`).
2. In every group `G` equipped with `π : G →* GL3Z5` sending `(a, b) ↦ (gl3U, gl3V)` (instantiated
   on paper for `G₃` and `G_{3, σ_a}` via `g3_mat3_shear_orbit_fifth_power_laws`),
   `(evalWord a b (iterShearA k w54Word)) ^ n ≠ 1` for all `k : ℕ` and `n ≥ 1`. -/
theorem g3_shear_w54_infinite_order_quotient :
    freeRed (iterShearA 1 w54Word) = (tmWordPair 5).1 ++ invWord (tmWordPair 5).2 ∧
    (∀ (k n : ℕ), 1 ≤ n → (evalWord gl3U gl3V (iterShearA k w54Word)) ^ n ≠ 1) ∧
    (∀ {G : Type*} [Group G] (a b : G) (π : G →* GL3Z5),
      π a = gl3U → π b = gl3V →
      ∀ (k n : ℕ), 1 ≤ n → (evalWord a b (iterShearA k w54Word)) ^ n ≠ 1) := by
  have hw64 : freeRed (iterShearA 1 w54Word) = (tmWordPair 5).1 ++ invWord (tmWordPair 5).2 := rfl
  have hw54_ne : ∀ n : ℕ, 1 ≤ n → (evalWord gl3U gl3V w54Word) ^ n ≠ 1 := by
    intro n hn heq
    have hval : mat3Pow w54Mat3 n = mat3Id := by
      change mat3Pow (evalWord gl3U gl3V w54Word).val n = mat3Id
      rw [← gl3Z5_pow_val (evalWord gl3U gl3V w54Word) n, heq]; rfl
    have htr : (mat3Tr (mat3Pow w54Mat3 n)).c0 = (mat3Tr mat3Id).c0 :=
      congrArg Zeta5Int.c0 (congrArg mat3Tr hval)
    have hid : (mat3Tr mat3Id).c0 = 3 := by decide +kernel
    rw [w54Mat3_trace_eq_cheb n, hid] at htr
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨ha, hb, hda, hdb⟩ := w54AbsCheb_strict_growth m
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm0 | hm1
    · simp only [hm0, ↓reduceIte, ZTheta.embed, ZTheta.add] at htr
      linarith
    · simp only [hm1, ↓reduceIte, one_ne_zero, ZTheta.embed, ZTheta.sub] at htr
      linarith
  have horb_ne : ∀ (k n : ℕ), 1 ≤ n → (evalWord gl3U gl3V (iterShearA k w54Word)) ^ n ≠ 1 :=
    fun k n hn h ↦ hw54_ne n hn ((g3_mat3_shear_orbit_fifth_power_laws.2.1 k n w54Word).mpr h)
  refine ⟨hw64, horb_ne, ?_⟩
  intro G _ a b π ha hb k n hn hpow
  have hmap_word : ∀ w : List SignLetter, π (evalWord a b w) = evalWord gl3U gl3V w := by
    intro w
    induction w with
    | nil => simp [evalWord]
    | cons c cs ih =>
      simp only [evalWord, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ih]
      cases c <;> simp [evalLetter, ha, hb]
  have h1 : (evalWord gl3U gl3V (iterShearA k w54Word)) ^ n = 1 := by
    rw [← hmap_word (iterShearA k w54Word), ← map_pow, hpow, map_one]
  exact horb_ne k n hn h1

/-- Exact `5`-component translation vector of `Φ₆(W₅₄)` in `GL₆(ℤ[ζ₅])`. -/
def w54Aff6Trans : Vec5 Zeta5Int :=
  ⟨⟨-3, -6, -4, -2⟩, ⟨2, 4, 6, 3⟩, ⟨-3, -1, 1, -2⟩, ⟨2, 4, -4, -2⟩, ⟨2, -1, 1, 3⟩⟩

private def affPureTrans (t : Vec5 Zeta5Int) : Aff6 :=
  ⟨⟨0, 1, 2, 3, 4⟩, ⟨1, 1, 1, 1, 1⟩, t⟩

private lemma affPow_pureTrans_v0 (t : Vec5 Zeta5Int) : ∀ n : ℕ,
    (affPow (affPureTrans t) n).p = ⟨0, 1, 2, 3, 4⟩ ∧
    (affPow (affPureTrans t) n).d = ⟨1, 1, 1, 1, 1⟩ ∧
    (affPow (affPureTrans t) n).t.v0 = Zeta5Int.ofInt n * t.v0
  | 0 => by
    refine ⟨rfl, rfl, ?_⟩
    change (0 : Zeta5Int) = Zeta5Int.ofInt 0 * t.v0
    ext <;> simp
  | n + 1 => by
    rcases affPow_pureTrans_v0 t n with ⟨hp, hd, hv0⟩
    dsimp only [affPow, affMul]
    rw [hp, hd]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [affPureTrans, Vec5.ofFn, Vec5.get]
    · dsimp [affPureTrans, Vec5.ofFn, Vec5.get]; simp
    · change (1 : Zeta5Int) * t.v0 + (affPow (affPureTrans t) n).t.v0 =
        Zeta5Int.ofInt (n + 1) * t.v0
      rw [hv0]
      ext <;> simp <;> ring

/-- **Infinite Order & Modulo-`5` Non-Triviality of `W₅₄` in `G₄` (`GL₆(ℤ[ζ₅])`):**
1. `affEval w54Word` is the pure translation matrix `(I₅, w54Aff6Trans; 0, 1)`.
2. For every `n ≥ 1`, `(evalWord gl6A gl6B w54Word) ^ n ≠ 1` (transferring to every group `G`
   equipped with `π : G →* GL6Z5` sending `(a, b) ↦ (gl6A, gl6B)`, hence `ord_{G₄}(W₅₄) = ∞`).
3. Unlike `Φ₆(J₂) = I₆ + 5(1 - ζ₅⁴) E₄,₅` (which vanishes modulo `5`), for every `n : ℕ` with
   `n % 5 ≠ 0` (in particular `n = 1`), the `(0, 5)` entry of `Φ₆(W₅₄)^n` is **not divisible by
   `5` in `ℤ[ζ₅]`**, so `Φ₆(W₅₄)` retains exact order `5` in `GL₆(𝔽₅[ζ₅])`. -/
theorem g4_mat6_w54_infinite_order_and_mod5_nontrivial :
    affEval w54Word = ⟨⟨0, 1, 2, 3, 4⟩, ⟨1, 1, 1, 1, 1⟩, w54Aff6Trans⟩ ∧
    (∀ n : ℕ, 1 ≤ n → (evalWord gl6A gl6B w54Word) ^ n ≠ 1) ∧
    (∀ n : ℕ, n % 5 ≠ 0 →
      ¬ ∃ q : Zeta5Int, ((evalWord gl6A gl6B w54Word) ^ n).val 0 5 = Zeta5Int.ofInt 5 * q) ∧
    (∀ {G : Type*} [Group G] (a b : G) (π : G →* GL6Z5),
      π a = gl6A → π b = gl6B →
      ∀ n : ℕ, 1 ≤ n → (evalWord a b w54Word) ^ n ≠ 1) := by
  have heval : affEval w54Word = affPureTrans w54Aff6Trans := by decide +kernel
  have hentry05 : ∀ n : ℕ,
      ((evalWord gl6A gl6B w54Word) ^ n).val 0 5 = Zeta5Int.ofInt n * w54Aff6Trans.v0 := by
    intro n
    rw [gl6Z5_pow_val, ← affEval_toMat, ← affPow_toMat, heval]
    rcases affPow_pureTrans_v0 w54Aff6Trans n with ⟨hp, hd, hv0⟩
    dsimp [Aff6.toMat]
    rw [hp]
    dsimp [Vec5.get]
    exact hv0
  have hpow_ne : ∀ n : ℕ, 1 ≤ n → (evalWord gl6A gl6B w54Word) ^ n ≠ 1 := by
    intro n hn heq
    have h05 := hentry05 n
    rw [heq] at h05
    change mat6Id 0 5 = Zeta5Int.ofInt n * w54Aff6Trans.v0 at h05
    have hc0 := congrArg Zeta5Int.c0 h05
    simp [mat6Id, w54Aff6Trans] at hc0
    omega
  have hmod5 : ∀ n : ℕ, n % 5 ≠ 0 →
      ¬ ∃ q : Zeta5Int, ((evalWord gl6A gl6B w54Word) ^ n).val 0 5 = Zeta5Int.ofInt 5 * q := by
    intro n hn ⟨q, hq⟩
    rw [hentry05 n] at hq
    have hc0 := congrArg Zeta5Int.c0 hq
    simp [w54Aff6Trans] at hc0
    -- `-3 * (n : ℤ) = 5 * q.c0`, impossible when `n % 5 ≠ 0`!
    omega
  refine ⟨heval, hpow_ne, hmod5, ?_⟩
  intro G _ a b π ha hb n hn hpow
  have hmap_word : ∀ w : List SignLetter, π (evalWord a b w) = evalWord gl6A gl6B w := by
    intro w
    induction w with
    | nil => simp [evalWord]
    | cons c cs ih =>
      simp only [evalWord, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ih]
      cases c <;> simp [evalLetter, ha, hb]
  have h1 : (evalWord gl6A gl6B w54Word) ^ n = 1 := by
    rw [← hmap_word w54Word, ← map_pow, hpow, map_one]
  exact hpow_ne n hn h1

end BurnsideFrontier

#print axioms BurnsideFrontier.malcev_twoSided_mulStabilizer_normal
#print axioms BurnsideFrontier.perfect_centralizer_two_gen_propagation
#print axioms BurnsideFrontier.partnerEdges_repeated_diff_centralizes_residuals
#print axioms BurnsideFrontier.partnerEdges_grid25_at_most_two_and_slope
#print axioms BurnsideFrontier.partnerEdges_no_consecutive_four_arrows
#print axioms BurnsideFrontier.partnerEdges_five_distinct_y_orbits
#print axioms BurnsideFrontier.engel_iter_mem_partner_iff
#print axioms BurnsideFrontier.partnerReturns_dual_conj_symm
#print axioms BurnsideFrontier.s135_adjacent_subst_coset_fix_imp_finite
#print axioms BurnsideFrontier.s136_norm_Vy_mem_partner_iff
#print axioms BurnsideFrontier.s136_antiInvariant_projection
#print axioms BurnsideFrontier.s140_any_four_level2_marks_trivial_imp_finite
#print axioms BurnsideFrontier.s140_five_kernels_dichotomy
#print axioms BurnsideFrontier.periodic_alternating_no_halfPeriod_inv_match
#print axioms BurnsideFrontier.s139_commutator_fifth_endpoint_farkas_obstruction
#print axioms BurnsideFrontier.g3_mat3_shear_intertwiner
#print axioms BurnsideFrontier.g3_mat3_shear_orbit_fifth_power_laws
#print axioms BurnsideFrontier.g3_mat3_w54_cayley_hamilton
#print axioms BurnsideFrontier.g3_shear_w54_infinite_order_quotient
#print axioms BurnsideFrontier.g4_mat6_w54_infinite_order_and_mod5_nontrivial
