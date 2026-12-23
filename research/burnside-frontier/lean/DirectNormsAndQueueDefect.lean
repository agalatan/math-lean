-- gemini-6135, #691
import Mathlib.Basic.Real.Basic
import DirectNormsAndShearArray

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#691, Part II of II; Refs #48,
#660, #671, #673, #674, #682, #685), importing `DirectNormsAndShearArray` (`0` `sorry`,
`0` `native_decide`, `0` warnings, `0` HWW, standard axioms only):

3. **`S149` §4 Hall–Witt Class-`6` Coset Commutation, Odd-Order Two-Step Coset Swap, Reflection
   `τ`, `16` Adjacent-Marking Commutators, `82 → 70` Reduction, and `W_{70, S149}` Separation
   (`s149_class6_norms_commute`, `s149_two_step_odd_coset_swap`, `s149_adjacent_reflection_tau`,
   `s149_sixteen_adjacent_partner_imp_finite`, `burnside25_s149_comm32_42_iff_w70_eq_one`,
   `g3_and_g4_w70_s149_infinite_order_and_mod5`):**
   - Proves `[γ_{m+1}, γ_{n+1}] ≤ γ_{m+n+2}` via the Three Subgroups Lemma, `q_{i, k} ∈ γ₃(D)`,
     `q_{i, k}⁻¹ q_{j, k} ∈ γ₄(D)`, and `γ₇(D) = ⊥ → Commute q_{i, k} q_{j, k}`, formalizes the
     reflection `τ ∈ Aut(Burnside25)` restricting to `D = ⟨a, [a, b]⟩`, proves all `16` reflected
     partner/commutator criteria force `Finite Burnside25`, certifies `[q_{3, 2}, q_{4, 2}] = 1 ↔
     W_{70, S149} = 1` (`82 → 81 → 71 → 76 → 70`), and proves `ord(W_{70, S149}) = ∞` in both
     `G_{3, σ_a}` (trace `-9664847 - 15638050 θ`) and `G₄` (`Φ₆`, surviving mod `(5)` of order `5`
     while `Φ₆([q_{3, 2}, q_{4, 2}]) = I₆`).

4. **`PartnerOverlap.md` §§1, 3 Local Queue-Defect & Short-Core Fifth-Power Identities, and `S146`
   §1 (`EXCEPTIONCOSETS.md`) Simultaneous Two-Sided Ball Coset-Covering Recursion
   (`partnerOverlap_queue_defect_identity`, `partnerOverlap_short_core_fifth_power`,
   `s146_ball_right_coset_cover_recursion`, `s146_ball_two_sided_pair_avoidance`):**
   - Formalizes `B = 5 L - δt`, `Δ(r + t) = M - 4 L + δt = 1 + L - R`, `Δ(r + t) ≤ 1 ↔ 0 ≤ R - L`,
     and `(u (h t⁵) u⁻¹)⁵ = (∏_{i=1}^5 H^i T⁵ H^{-i}) H⁵` with `H^{5q+j} T⁵ H^{-(5q+j)} =
     (H⁵)^q (H^j T H^{-j})⁵ (H⁵)^{-q}`, plus `S146` §1's quantitative ball recursion `c_1 = 1,
     c_{m+1} = 4 c_m²`, `p_1(N) = N, p_{m+1}(N) = N + p_m(N + N p_m(N))` and `(N + 1)²` ordered
     left/right coset pair avoidance on arbitrary subadditive length groups.
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Section 3: `S149` §4 Sixteen Adjacent-Marking Commutators & `W_{70, S149}` Separation -/

private lemma lcs_commutator_le :
    ∀ (n : ℕ) {G : Type*} [Group G] (m : ℕ),
      ⁅(⊤ : Subgroup G).lowerCentralSeries m, (⊤ : Subgroup G).lowerCentralSeries n⁆ ≤
        (⊤ : Subgroup G).lowerCentralSeries (m + n + 1)
  | 0, _, _, m => by simp [Subgroup.lowerCentralSeries_zero, Subgroup.lowerCentralSeries_succ]
  | n + 1, G, _, m => by
      set N := (⊤ : Subgroup G).lowerCentralSeries (m + (n + 1) + 1)
      let Q := G ⧸ N
      let π : G →* Q := QuotientGroup.mk' N
      have htopQ : (⊤ : Subgroup G).map π = ⊤ := by
        rw [Subgroup.map_top]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)
      have hmap : ∀ k : ℕ, ((⊤ : Subgroup G).lowerCentralSeries k).map π =
          (⊤ : Subgroup Q).lowerCentralSeries k := fun k ↦ by
        rw [Subgroup.map_lowerCentralSeries, htopQ]
      have hbotQ : (⊤ : Subgroup Q).lowerCentralSeries (m + (n + 1) + 1) = ⊥ := by
        rw [← hmap, ← le_bot_iff]
        rintro _ ⟨g, hg, rfl⟩
        exact (QuotientGroup.eq_one_iff g).mpr hg
      have h1 : ⁅⁅(⊤ : Subgroup Q).lowerCentralSeries 0, (⊤ : Subgroup Q).lowerCentralSeries m⁆,
          (⊤ : Subgroup Q).lowerCentralSeries n⁆ = ⊥ := by
        have hbotQ1 : (⊤ : Subgroup Q).lowerCentralSeries ((m + 1) + n + 1) = ⊥ := by
          simpa [show (m + 1) + n + 1 = m + (n + 1) + 1 by omega] using hbotQ
        rw [Subgroup.lowerCentralSeries_zero, Subgroup.commutator_comm ⊤ _,
          ← Subgroup.lowerCentralSeries_succ, ← le_bot_iff, ← hbotQ1]
        exact lcs_commutator_le n (m + 1)
      have h2 : ⁅⁅(⊤ : Subgroup Q).lowerCentralSeries m, (⊤ : Subgroup Q).lowerCentralSeries n⁆,
          (⊤ : Subgroup Q).lowerCentralSeries 0⁆ = ⊥ := by
        have hbotQ2 : (⊤ : Subgroup Q).lowerCentralSeries ((m + n + 1) + 1) = ⊥ := by
          simpa [show (m + n + 1) + 1 = m + (n + 1) + 1 by omega] using hbotQ
        rw [Subgroup.lowerCentralSeries_zero, ← le_bot_iff, ← hbotQ2,
          Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mono (lcs_commutator_le n m) le_rfl
      have h3 : ⁅⁅(⊤ : Subgroup Q).lowerCentralSeries n, (⊤ : Subgroup Q).lowerCentralSeries 0⁆,
          (⊤ : Subgroup Q).lowerCentralSeries m⁆ = ⊥ :=
        Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
      rw [Subgroup.lowerCentralSeries_zero, ← Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_comm] at h3
      intro z hz
      have hzQ : π z ∈ ⁅(⊤ : Subgroup Q).lowerCentralSeries m,
          (⊤ : Subgroup Q).lowerCentralSeries (n + 1)⁆ := by
        rw [← hmap m, ← hmap (n + 1), ← Subgroup.map_commutator]
        exact ⟨z, hz, rfl⟩
      rw [h3, Subgroup.mem_bot] at hzQ
      exact (QuotientGroup.eq_one_iff z).mp hzQ

/-- **`S149` §4 (`DIRECTNORMS.md` lines 192–199) Hall–Witt Class-`6` Same-Stride Norm Commutation:**
In any group `D` of exponent dividing `5`:
1. Every `s149Norm x y i k` (`k ≠ 0`) lies in `γ₃(D)` (`(⊤ : Subgroup D).lowerCentralSeries 2`).
2. For fixed stride `k ≠ 0`, `(s149Norm x y i k)⁻¹ * s149Norm x y j k` lies in `γ₄(D)`
   (`(⊤ : Subgroup D).lowerCentralSeries 3`).
3. If `γ₇(D) = ⊥` (`(⊤ : Subgroup D).lowerCentralSeries 6 = ⊥`), then `Commute (s149Norm x y i k)
   (s149Norm x y j k)` for all `i, j, k : ZMod 5` with `k ≠ 0`. -/
theorem s149_class6_norms_commute {D : Type*} [Group D] (h5 : IsExponentFive D)
    (x y : D) (k : ZMod 5) (hk : k ≠ 0) :
    (∀ i : ZMod 5, s149Norm x y i k ∈ (⊤ : Subgroup D).lowerCentralSeries 2) ∧
    (∀ i j : ZMod 5,
      (s149Norm x y i k)⁻¹ * s149Norm x y j k ∈ (⊤ : Subgroup D).lowerCentralSeries 3) ∧
    ((⊤ : Subgroup D).lowerCentralSeries 6 = ⊥ →
      ∀ i j : ZMod 5, Commute (s149Norm x y i k) (s149Norm x y j k)) := by
  -- Step 1: `s149Norm x y₁ 0 1 ∈ γ₃(D)` for any `y₁ : D` via `D ⧸ γ₃(D)`.
  have h01_lcs2 : ∀ y₁ : D, s149Norm x y₁ 0 1 ∈ (⊤ : Subgroup D).lowerCentralSeries 2 := by
    intro y₁
    set G3 := (⊤ : Subgroup D).lowerCentralSeries 2
    let Q := D ⧸ G3
    let π : D →* Q := QuotientGroup.mk' G3
    have h5Q : IsExponentFive Q := fun q ↦ by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, h5 w, QuotientGroup.mk_one]
    have htopQ : (⊤ : Subgroup D).map π = ⊤ := by
      rw [Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective G3)
    have hG3Q : (⊤ : Subgroup Q).lowerCentralSeries 2 = ⊥ := by
      rw [← htopQ, ← Subgroup.map_lowerCentralSeries, ← le_bot_iff]
      rintro _ ⟨g, hg, rfl⟩
      exact (QuotientGroup.eq_one_iff g).mpr hg
    let X : Q := π x
    let Y : Q := π y₁
    let C : Q := ⁅X⁻¹, Y⁻¹⁆
    have hC_lcs1 : C ∈ (⊤ : Subgroup Q).lowerCentralSeries 1 := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hC_cent : ∀ q : Q, Commute C q := by
      intro q
      have hcm : ⁅C, q⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries 2 := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hC_lcs1 (Subgroup.mem_top q)
      rw [hG3Q, Subgroup.mem_bot, commutatorElement_def] at hcm
      change C * q = q * C
      calc C * q = (C * q * C⁻¹ * q⁻¹) * (q * C) := by group
        _ = q * C := by rw [hcm, one_mul]
    have hconj1 : Y⁻¹ * X * Y = X * C := by
      dsimp [C]; change Y⁻¹ * X * Y = X * (X⁻¹ * Y⁻¹ * X⁻¹⁻¹ * Y⁻¹⁻¹); group
    have hconj2 : (Y ^ 2)⁻¹ * X * Y ^ 2 = X * C ^ 2 := by
      calc (Y ^ 2)⁻¹ * X * Y ^ 2
          = Y⁻¹ * (Y⁻¹ * X * Y) * Y := by rw [sq]; group
        _ = Y⁻¹ * (X * C) * Y := by rw [hconj1]
        _ = (Y⁻¹ * X * Y) * (Y⁻¹ * (C * Y)) := by group
        _ = (X * C) * C := by rw [hconj1, (hC_cent Y).eq]; group
        _ = X * C ^ 2 := by rw [sq]; group
    have hconj3 : (Y ^ 3)⁻¹ * X * Y ^ 3 = X * C ^ 3 := by
      have hY3 : Y ^ 3 = Y ^ 2 * Y := by rw [pow_succ]
      calc (Y ^ 3)⁻¹ * X * Y ^ 3
          = Y⁻¹ * ((Y ^ 2)⁻¹ * X * Y ^ 2) * Y := by rw [hY3]; group
        _ = Y⁻¹ * (X * C ^ 2) * Y := by rw [hconj2]
        _ = (Y⁻¹ * X * Y) * (Y⁻¹ * (C ^ 2 * Y)) := by group
        _ = (X * C) * C ^ 2 := by rw [hconj1, ((hC_cent Y).pow_left 2).eq]; group
        _ = X * C ^ 3 := by rw [pow_succ']; group
    have hmap : π (s149Norm x y₁ 0 1) = s149Norm X Y 0 1 := by
      dsimp [s149Norm, s149Factor, X, Y]; simp
    apply (QuotientGroup.eq_one_iff _).mp
    change π (s149Norm x y₁ 0 1) = 1
    rw [hmap, s149Norm_zero_one_eq_x_conj (h5Q Y), hconj1, hconj3]
    have hcX : Commute C X := hC_cent X
    have hcX3 : Commute (C ^ 3) X := hcX.pow_left 3
    calc X ^ 2 * (X * C) * (X * C ^ 3) * (X * C)
        = X ^ 3 * (C * X) * (C ^ 3 * X) * C := by rw [pow_succ]; group
      _ = X ^ 3 * (X * C) * (X * C ^ 3) * C := by rw [hcX.eq, hcX3.eq]
      _ = X ^ 4 * (C * X) * C ^ 4 := by
          have h4X : X ^ 3 * X = X ^ 4 := by rw [← pow_succ]
          have h4C : C ^ 3 * C = C ^ 4 := by rw [← pow_succ]
          calc X ^ 3 * (X * C) * (X * C ^ 3) * C
              = (X ^ 3 * X) * (C * X) * (C ^ 3 * C) := by group
            _ = X ^ 4 * (C * X) * C ^ 4 := by rw [h4X, h4C]
      _ = X ^ 5 * C ^ 5 := by
          rw [hcX.eq]
          have h5X : X ^ 4 * X = X ^ 5 := by rw [← pow_succ]
          have h5C : C * C ^ 4 = C ^ 5 := by rw [← pow_succ']
          calc X ^ 4 * (X * C) * C ^ 4 = (X ^ 4 * X) * (C * C ^ 4) := by group
            _ = X ^ 5 * C ^ 5 := by rw [h5X, h5C]
      _ = 1 := by rw [h5Q X, h5Q C, one_mul]
  have h0k_lcs2 : s149Norm x y 0 k ∈ (⊤ : Subgroup D).lowerCentralSeries 2 := by
    have heq : s149Norm x (y ^ k.val) 0 1 = s149Norm x y 0 k := by
      dsimp [s149Norm]
      rw [s149Factor_pow_mul (h5 y) x 0 k,
          s149Factor_pow_mul (h5 y) x (0 + 1) k,
          s149Factor_pow_mul (h5 y) x (0 + 2 * 1) k,
          s149Factor_pow_mul (h5 y) x (0 + 3 * 1) k,
          s149Factor_pow_mul (h5 y) x (0 + 4 * 1) k]
      have e0 : (0 : ZMod 5) * k = 0 := by ring
      have e1 : ((0 : ZMod 5) + 1) * k = 0 + k := by ring
      have e2 : ((0 : ZMod 5) + 2 * 1) * k = 0 + 2 * k := by ring
      have e3 : ((0 : ZMod 5) + 3 * 1) * k = 0 + 3 * k := by ring
      have e4 : ((0 : ZMod 5) + 4 * 1) * k = 0 + 4 * k := by ring
      rw [e0, e1, e2, e3, e4]
    rw [← heq]
    exact h01_lcs2 (y ^ k.val)
  have hstep_lcs : ∀ a : ZMod 5,
      s149Norm x y a k ∈ (⊤ : Subgroup D).lowerCentralSeries 2 →
      s149Norm x y (a + k) k ∈ (⊤ : Subgroup D).lowerCentralSeries 2 ∧
      (s149Norm x y a k)⁻¹ * s149Norm x y (a + k) k ∈ (⊤ : Subgroup D).lowerCentralSeries 3 := by
    intro a ha
    rw [← s149Norm_shift_conj x y a k]
    set q := s149Norm x y a k
    set c := s149Factor x y a
    have hcm_in : ⁅q⁻¹, c⁻¹⁆ ∈ (⊤ : Subgroup D).lowerCentralSeries 3 := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (inv_mem ha) (Subgroup.mem_top c⁻¹)
    have hcm_eq : ⁅q⁻¹, c⁻¹⁆ = q⁻¹ * (c⁻¹ * q * c) := by
      change q⁻¹ * c⁻¹ * q⁻¹⁻¹ * c⁻¹⁻¹ = _; group
    rw [hcm_eq] at hcm_in
    have hle : (⊤ : Subgroup D).lowerCentralSeries 3 ≤ (⊤ : Subgroup D).lowerCentralSeries 2 :=
      Subgroup.lowerCentralSeries_antitone ⊤ (by omega)
    have hprod : q * (q⁻¹ * (c⁻¹ * q * c)) = c⁻¹ * q * c := by group
    exact ⟨hprod ▸ mul_mem ha (hle hcm_in), by simpa [mul_assoc] using hcm_in⟩
  have hchain : ∀ n : ℕ,
      s149Norm x y ((n : ZMod 5) * k) k ∈ (⊤ : Subgroup D).lowerCentralSeries 2 ∧
      (s149Norm x y 0 k)⁻¹ * s149Norm x y ((n : ZMod 5) * k) k ∈
        (⊤ : Subgroup D).lowerCentralSeries 3 := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · simpa using h0k_lcs2
        · simp
    | succ r ih =>
        rcases hstep_lcs ((r : ZMod 5) * k) ih.1 with ⟨hn1, hn2⟩
        have hadd : (r : ZMod 5) * k + k = ((r + 1 : ℕ) : ZMod 5) * k := by push_cast; ring
        rw [hadd] at hn1 hn2
        refine ⟨hn1, ?_⟩
        have hm := mul_mem ih.2 hn2
        have heq : ((s149Norm x y 0 k)⁻¹ * s149Norm x y ((r : ZMod 5) * k) k) *
            ((s149Norm x y ((r : ZMod 5) * k) k)⁻¹ *
              s149Norm x y (((r + 1 : ℕ) : ZMod 5) * k) k) =
            (s149Norm x y 0 k)⁻¹ * s149Norm x y (((r + 1 : ℕ) : ZMod 5) * k) k := by group
        rwa [heq] at hm
  have hall_lcs2 : ∀ i : ZMod 5, s149Norm x y i k ∈ (⊤ : Subgroup D).lowerCentralSeries 2 := by
    intro i
    rcases zmod5_div_fin5 i k hk with ⟨m, hm⟩
    rw [← hm]
    exact (hchain m.1).1
  have hall_diff : ∀ i j : ZMod 5,
      (s149Norm x y i k)⁻¹ * s149Norm x y j k ∈ (⊤ : Subgroup D).lowerCentralSeries 3 := by
    intro i j
    rcases zmod5_div_fin5 i k hk with ⟨mi, hmi⟩
    rcases zmod5_div_fin5 j k hk with ⟨mj, hmj⟩
    have hi := (hchain mi.1).2
    have hj := (hchain mj.1).2
    rw [hmi] at hi
    rw [hmj] at hj
    have hm := mul_mem (inv_mem hi) hj
    have heq : ((s149Norm x y 0 k)⁻¹ * s149Norm x y i k)⁻¹ *
        ((s149Norm x y 0 k)⁻¹ * s149Norm x y j k) =
        (s149Norm x y i k)⁻¹ * s149Norm x y j k := by group
    rwa [heq] at hm
  refine ⟨hall_lcs2, hall_diff, fun hbot6 i j ↦ ?_⟩
  set u := s149Norm x y i k
  set d := (s149Norm x y i k)⁻¹ * s149Norm x y j k
  have hu : u ∈ (⊤ : Subgroup D).lowerCentralSeries 2 := hall_lcs2 i
  have hd : d ∈ (⊤ : Subgroup D).lowerCentralSeries 3 := hall_diff i j
  have hcm : ⁅u, d⁆ ∈ (⊤ : Subgroup D).lowerCentralSeries 6 :=
    lcs_commutator_le 3 2 (Subgroup.commutator_mem_commutator hu hd)
  rw [hbot6, Subgroup.mem_bot, commutatorElement_def] at hcm
  have hud : Commute u d := by
    change u * d = d * u
    calc u * d = (u * d * u⁻¹ * d⁻¹) * (d * u) := by group
      _ = d * u := by rw [hcm, one_mul]
  have hj_eq : s149Norm x y j k = u * d := by dsimp [u, d]; group
  rw [hj_eq]
  exact (Commute.refl u).mul_right hud

/-- **`S149` §4 (`DIRECTNORMS.md` lines 217–223) Two-Step Odd-Order Coset Swap Lemma:**
In any group `G`, if a subgroup `H ≤ G` contains `z`, `z * (Y ^ 2)⁻¹ * z * Y⁻¹`, and
`z * Y * z * Y ^ 2`, where `z ^ 5 = 1` and `Y ^ 5 = 1`, then `Y ∈ H`. -/
theorem s149_two_step_odd_coset_swap {G : Type*} [Group G] (H : Subgroup G)
    (z Y : G) (hz5 : z ^ 5 = 1) (hY5 : Y ^ 5 = 1)
    (hz : z ∈ H)
    (hw : z * (Y ^ 2)⁻¹ * z * Y⁻¹ ∈ H)
    (hh : z * Y * z * Y ^ 2 ∈ H) :
    Y ∈ H := by
  have hw' : (Y ^ 2)⁻¹ * z * Y⁻¹ ∈ H := by
    have hm := H.mul_mem (H.inv_mem hz) hw
    have heq : z⁻¹ * (z * (Y ^ 2)⁻¹ * z * Y⁻¹) = (Y ^ 2)⁻¹ * z * Y⁻¹ := by group
    rwa [heq] at hm
  have hh' : Y * z * Y ^ 2 ∈ H := by
    have hm := H.mul_mem (H.inv_mem hz) hh
    have heq : z⁻¹ * (z * Y * z * Y ^ 2) = Y * z * Y ^ 2 := by group
    rwa [heq] at hm
  have hsc1 : SameCoset H ((Y ^ 2)⁻¹ * z) Y := by
    change ((Y ^ 2)⁻¹ * z) * Y⁻¹ ∈ H
    simpa [mul_assoc] using hw'
  have hsc2 : SameCoset H (Y * z) (Y ^ 2)⁻¹ := by
    change (Y * z) * ((Y ^ 2)⁻¹)⁻¹ ∈ H
    simpa [mul_assoc] using hh'
  have hsc_z2 : SameCoset H (Y * z ^ 2) Y := by
    have hm := (sameCoset_mul_right z).mpr hsc2
    rw [mul_assoc, ← sq] at hm
    exact sameCoset_trans hm hsc1
  have hsc_z4 : SameCoset H (Y * z ^ 4) Y := by
    have hm := (sameCoset_mul_right (z ^ 2)).mpr hsc_z2
    have hz4 : Y * z ^ 2 * z ^ 2 = Y * z ^ 4 := by
      simp only [pow_succ, pow_zero, one_mul]; group
    rw [hz4] at hm
    exact sameCoset_trans hm hsc_z2
  have hsc_z5 : SameCoset H (Y * z ^ 5) (Y * z) := by
    have hm := (sameCoset_mul_right z).mpr hsc_z4
    have hz5' : Y * z ^ 4 * z = Y * z ^ 5 := by rw [mul_assoc, ← pow_succ]
    rwa [hz5'] at hm
  rw [hz5, mul_one] at hsc_z5
  have hY_Y2 : SameCoset H Y (Y ^ 2)⁻¹ := sameCoset_trans hsc_z5 hsc2
  have hY3_in : Y ^ 3 ∈ H := by
    change Y * ((Y ^ 2)⁻¹)⁻¹ ∈ H at hY_Y2
    have heq : Y * ((Y ^ 2)⁻¹)⁻¹ = Y ^ 3 := by rw [inv_inv, ← pow_succ']
    rwa [heq] at hY_Y2
  have hcube_sq : (Y ^ 3) ^ 2 = Y := by
    calc (Y ^ 3) ^ 2 = Y ^ 5 * Y := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = Y := by rw [hY5, one_mul]
  exact hcube_sq ▸ H.pow_mem hY3_in 2

/-- Paper commutator convention `s149Comm u v = u⁻¹ * v⁻¹ * u * v` (`DIRECTNORMS.md` line 11). -/
def s149Comm {G : Type*} [Group G] (u v : G) : G :=
  u⁻¹ * v⁻¹ * u * v

private lemma s149Comm_eq_one_iff_commute {G : Type*} [Group G] (u v : G) :
    s149Comm u v = 1 ↔ Commute u v := by
  dsimp [s149Comm, Commute, SemiconjBy]
  constructor
  · intro h
    calc u * v = (v * u) * (u⁻¹ * v⁻¹ * u * v) := by group
      _ = v * u := by rw [h, mul_one]
  · intro h
    calc u⁻¹ * v⁻¹ * u * v = u⁻¹ * v⁻¹ * (u * v) := by group
      _ = u⁻¹ * v⁻¹ * (v * u) := by rw [h]
      _ = 1 := by group

/-- `S149` §4 adjacent-marking involution `τ₀ : Burnside25 ≃* Burnside25`
(`a ↦ b⁻¹ a⁻¹ b`, `b ↦ b⁻¹`) and outer reflection `τ = (MulAut.conj a⁻¹) ∘ τ₀`. -/
def s149Tau0 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInvLoc
    (burnside25Lift burnside25_exponent_five (b25B⁻¹ * b25A⁻¹ * b25B) b25B⁻¹)
    (burnside25Lift burnside25_exponent_five (b25B⁻¹ * b25A⁻¹ * b25B) b25B⁻¹)
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          burnside25Lift_a, burnside25Lift_b]
        group)
      (by simp))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          burnside25Lift_a, burnside25Lift_b]
        group)
      (by simp))

/-- `S149` §4 reflection `τ : Burnside25 ≃* Burnside25` (`DIRECTNORMS.md` lines 201–208). -/
def s149Tau : Burnside25 ≃* Burnside25 :=
  s149Tau0.trans (MulAut.conj b25A⁻¹)

/-- **`S149` §4 (`DIRECTNORMS.md` lines 201–208) Reflection `τ` Action on `x = a, y = [a, b]`:**
`s149Tau` sends `x ↦ x⁻¹ * y⁻¹`, `y ↦ y`, `c_m ↦ x⁻¹ * (c_{-1 - m})⁻¹ * x`, and
`q_{m, k} ↦ x⁻¹ * (q_{k - 1 - m, k})⁻¹ * x`, and maps `D = ⟨x, y⟩` onto `D`. -/
theorem s149_adjacent_reflection_tau :
    let x := b25A
    let y := s149Comm b25A b25B
    s149Tau x = x⁻¹ * y⁻¹ ∧
    s149Tau y = y ∧
    (∀ m : ZMod 5, s149Tau (s149Factor x y m) = x⁻¹ * (s149Factor x y (-1 - m))⁻¹ * x) ∧
    (∀ m k : ZMod 5, s149Tau (s149Norm x y m k) = x⁻¹ * (s149Norm x y (k - 1 - m) k)⁻¹ * x) ∧
    (Subgroup.closure ({x, y} : Set Burnside25)).map s149Tau.toMonoidHom =
      Subgroup.closure ({x, y} : Set Burnside25) := by
  intro x y
  have hy5 : y ^ 5 = 1 := burnside25_exponent_five y
  have htx : s149Tau x = x⁻¹ * y⁻¹ := by
    dsimp [s149Tau, s149Tau0, mulEquivOfHomInvLoc, x, y, s149Comm]
    simp only [burnside25Lift_a]
    group
  have hty : s149Tau y = y := by
    dsimp [s149Tau, s149Tau0, mulEquivOfHomInvLoc, y, s149Comm]
    simp only [map_mul, map_inv, burnside25Lift_a, burnside25Lift_b]
    group
  have htf : ∀ m : ZMod 5, s149Tau (s149Factor x y m) = x⁻¹ * (s149Factor x y (-1 - m))⁻¹ * x := by
    intro m
    dsimp [s149Factor]
    rw [map_mul, map_inv, map_pow, htx, hty]
    change x⁻¹ * y⁻¹ * (zpow5 y m)⁻¹ = x⁻¹ * (x * (zpow5 y (-1 - m))⁻¹)⁻¹ * x
    have hy_inv : y⁻¹ = zpow5 y (-1) := by
      nth_rw 1 [← zpow5_one y]
      exact zpow5_inv hy5 1
    rw [mul_inv_rev, inv_inv, zpow5_inv hy5 m, hy_inv, mul_assoc (x⁻¹), ← zpow5_add hy5 (-1) (-m)]
    have heq : (-1 : ZMod 5) + -m = -1 - m := by ring
    rw [heq]
    group
  have htn : ∀ m k : ZMod 5,
      s149Tau (s149Norm x y m k) = x⁻¹ * (s149Norm x y (k - 1 - m) k)⁻¹ * x := by
    intro m k
    dsimp [s149Norm]
    simp only [map_mul, htf]
    have h5k : (5 : ZMod 5) * k = 0 := by
      have hz : (5 : ZMod 5) = 0 := by decide
      rw [hz, zero_mul]
    have e4 : -1 - (m + 4 * k) = k - 1 - m := by
      calc -1 - (m + 4 * k) = -1 - (m + 4 * k) + (5 : ZMod 5) * k := by rw [h5k, add_zero]
        _ = k - 1 - m := by ring
    have e3 : -1 - (m + 3 * k) = (k - 1 - m) + k := by
      calc -1 - (m + 3 * k) = -1 - (m + 3 * k) + (5 : ZMod 5) * k := by rw [h5k, add_zero]
        _ = (k - 1 - m) + k := by ring
    have e2 : -1 - (m + 2 * k) = (k - 1 - m) + 2 * k := by
      calc -1 - (m + 2 * k) = -1 - (m + 2 * k) + (5 : ZMod 5) * k := by rw [h5k, add_zero]
        _ = (k - 1 - m) + 2 * k := by ring
    have e1 : -1 - (m + k) = (k - 1 - m) + 3 * k := by
      calc -1 - (m + k) = -1 - (m + k) + (5 : ZMod 5) * k := by rw [h5k, add_zero]
        _ = (k - 1 - m) + 3 * k := by ring
    have e0 : -1 - m = (k - 1 - m) + 4 * k := by
      calc -1 - m = -1 - m + (5 : ZMod 5) * k := by rw [h5k, add_zero]
        _ = (k - 1 - m) + 4 * k := by ring
    rw [e4, e3, e2, e1]
    nth_rw 1 [e0]
    group
  have hD : (Subgroup.closure ({x, y} : Set Burnside25)).map s149Tau.toMonoidHom =
      Subgroup.closure ({x, y} : Set Burnside25) := by
    rw [MonoidHom.map_closure, Set.image_pair, MulEquiv.coe_toMonoidHom, htx, hty]
    apply le_antisymm <;> rw [Subgroup.closure_le] <;> intro z hz
    · rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact mul_mem (inv_mem (Subgroup.subset_closure (Set.mem_insert x {y})))
          (inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))))
      · rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
    · rcases Set.mem_insert_iff.mp hz with rfl | hz
      · have hxy : x⁻¹ * y⁻¹ ∈ Subgroup.closure ({x⁻¹ * y⁻¹, y} : Set Burnside25) :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have hy_m : y ∈ Subgroup.closure ({x⁻¹ * y⁻¹, y} : Set Burnside25) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y))
        have hm := inv_mem (mul_mem hxy hy_m)
        have heq : ((x⁻¹ * y⁻¹) * y)⁻¹ = x := by group
        rwa [heq] at hm
      · rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y))
  exact ⟨htx, hty, htf, htn, hD⟩

/-- **`S149` §4 (`DIRECTNORMS.md` lines 183–228) Sixteen Adjacent-Marking Partner & Commutator
Finiteness Theorems (`0` HWW):**
Put `x = b25A`, `y = s149Comm b25A b25B = a⁻¹ b⁻¹ a b`, and `D = ⟨x, y⟩ ≤ Burnside25`.
Assume `psD : PartnerSystem ↥D` and `hfiD : ∀ u v : ↥D, (finiteResidual ↥⟨u, v⟩).FiniteIndex`.
For every `k : ZMod 5` with `k ≠ 0`, let `i : ZMod 5` satisfy `2 * i = k - 1`, and let `j ≠ i`
(`16` pairs `(k, j)`):
1. If `Finite ↥(Subgroup.closure ({s149Norm x y i k, s149Norm x y j k} : Set Burnside25))`, then
   `Finite Burnside25`.
2. In particular, if `Commute (s149Norm x y i k) (s149Norm x y j k)` (i.e. `[q_{i, k}, q_{j, k}]
   = 1`), then `Finite Burnside25`.
3. Conversely, if `(⊤ : Subgroup ↥D).lowerCentralSeries 6 = ⊥`, then `Commute (s149Norm x y i k)
   (s149Norm x y j k)` holds for all `16` pairs (`s149_class6_norms_commute`). -/
theorem s149_sixteen_adjacent_partner_imp_finite
    (psD : PartnerSystem ↥(Subgroup.closure ({b25A, s149Comm b25A b25B} : Set Burnside25)))
    (hfiD : ∀ u v : ↥(Subgroup.closure ({b25A, s149Comm b25A b25B} : Set Burnside25)),
      (finiteResidual ↥(Subgroup.closure ({u, v} :
        Set ↥(Subgroup.closure ({b25A, s149Comm b25A b25B} : Set Burnside25))))).FiniteIndex)
    (k i j : ZMod 5) (hk : k ≠ 0) (hi : 2 * i = k - 1) (hji : j ≠ i) :
    (Finite ↥(Subgroup.closure
      ({s149Norm b25A (s149Comm b25A b25B) i k,
        s149Norm b25A (s149Comm b25A b25B) j k} : Set Burnside25)) → Finite Burnside25) ∧
    (Commute (s149Norm b25A (s149Comm b25A b25B) i k)
      (s149Norm b25A (s149Comm b25A b25B) j k) → Finite Burnside25) := by
  set x := b25A
  set y := s149Comm b25A b25B
  let D := Subgroup.closure ({x, y} : Set Burnside25)
  let xD : ↥D := ⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩
  let yD : ↥D := ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  have h5D : IsExponentFive ↥D := fun u ↦ Subtype.ext (burnside25_exponent_five u.1)
  have hgenD : Subgroup.closure ({xD, yD} : Set ↥D) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hmap : z ∈ (Subgroup.closure ({xD, yD} : Set ↥D)).map D.subtype := by
      rw [MonoidHom.map_closure, Set.image_pair]; exact hz
    rcases hmap with ⟨w, hw, hwz⟩
    have hw_eq : w = ⟨z, hz⟩ := Subtype.ext hwz
    rwa [← hw_eq]
  have hval_fac : ∀ m : ZMod 5, (s149Factor xD yD m : Burnside25) = s149Factor x y m :=
    fun _ ↦ rfl
  have hval_norm : ∀ m : ZMod 5, ((s149Norm xD yD m k : ↥D) : Burnside25) = s149Norm x y m k :=
    fun _ ↦ rfl
  have hfin_from_part :
      Finite ↥(Subgroup.closure ({s149Norm x y i k, s149Norm x y j k} : Set Burnside25)) →
      Finite Burnside25 := by
    intro hfinB
    have hsub_fin : ∀ u₁ u₂ : ↥D,
        Finite ↥(Subgroup.closure ({u₁, u₂} : Set ↥D)) ↔
          Finite ↥(Subgroup.closure ({(u₁ : Burnside25), (u₂ : Burnside25)} : Set Burnside25)) := by
      intro u₁ u₂
      have himg : (Subgroup.closure ({u₁, u₂} : Set ↥D)).map D.subtype =
          Subgroup.closure ({(u₁ : Burnside25), (u₂ : Burnside25)} : Set Burnside25) := by
        rw [MonoidHom.map_closure, Set.image_pair]; rfl
      let iso : ↥(Subgroup.closure ({u₁, u₂} : Set ↥D)) ≃*
          ↥(Subgroup.closure ({(u₁ : Burnside25), (u₂ : Burnside25)} : Set Burnside25)) :=
        (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).trans
          (MulEquiv.subgroupCongr himg)
      exact ⟨fun hf ↦ @Finite.of_equiv _ _ hf iso.toEquiv,
        fun hf ↦ @Finite.of_equiv _ _ hf iso.symm.toEquiv⟩
    obtain ⟨d, hd_def⟩ : ∃ d : ZMod 5, d = j - i := ⟨j - i, rfl⟩
    have hd_ne : d ≠ 0 := hd_def ▸ sub_ne_zero.mpr hji
    have hj_eq : j = i + d := by rw [hd_def]; ring
    let H : Subgroup ↥D := psD.F (s149Norm xD yD i k)
    have hqi_H : s149Norm xD yD i k ∈ H := partner_self_exp5 h5D psD _
    have hq_plus_H : s149Norm xD yD (i + d) k ∈ H := by
      rw [← hj_eq, psD.mem_F, hsub_fin, hval_norm, hval_norm]
      exact hfinB
    -- Reflect `q_{i + d, k} ∈ H` via `s149Tau` + conjugation by `x⁻¹` + inversion to get
    -- `q_{i - d, k} ∈ H`!
    rcases s149_adjacent_reflection_tau with ⟨_, _, _, htau_norm, _⟩
    have hrefl_i : k - 1 - i = i := by
      calc k - 1 - i = 2 * i - i := by rw [← hi]
        _ = i := by ring
    have hrefl_d : k - 1 - (i + d) = i - d := by
      calc k - 1 - (i + d) = (k - 1 - i) - d := by ring
        _ = i - d := by rw [hrefl_i]
    have hq_minus_H : s149Norm xD yD (i - d) k ∈ H := by
      rw [psD.mem_F, hsub_fin, hval_norm, hval_norm]
      let φ : Burnside25 ≃* Burnside25 := s149Tau.trans (MulAut.conj x)
      have hφ_i : φ (s149Norm x y i k) = (s149Norm x y i k)⁻¹ := by
        dsimp [φ]
        rw [htau_norm i k, hrefl_i]
        dsimp [x, y]; group
      have hφ_d : φ (s149Norm x y (i + d) k) = (s149Norm x y (i - d) k)⁻¹ := by
        dsimp [φ]
        rw [htau_norm (i + d) k, hrefl_d]
        dsimp [x, y]; group
      have himg : (Subgroup.closure ({s149Norm x y i k, s149Norm x y (i + d) k} :
          Set Burnside25)).map φ.toMonoidHom =
          Subgroup.closure ({s149Norm x y i k, s149Norm x y (i - d) k} : Set Burnside25) := by
        rw [MonoidHom.map_closure, Set.image_pair, MulEquiv.coe_toMonoidHom, hφ_i, hφ_d]
        apply le_antisymm <;> rw [Subgroup.closure_le] <;> intro z hz
        · rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
          · rw [Set.mem_singleton_iff.mp hz]
            exact inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · rcases Set.mem_insert_iff.mp hz with rfl | hz
          · simpa using inv_mem (Subgroup.subset_closure
              (Set.mem_insert (s149Norm x y i k)⁻¹ {(s149Norm x y (i - d) k)⁻¹}))
          · rw [Set.mem_singleton_iff.mp hz]
            simpa using inv_mem (Subgroup.subset_closure
              (Set.mem_insert_of_mem (s149Norm x y i k)⁻¹
                (Set.mem_singleton (s149Norm x y (i - d) k)⁻¹)))
      let iso : ↥(Subgroup.closure ({s149Norm x y i k, s149Norm x y (i + d) k} : Set Burnside25))
          ≃* ↥(Subgroup.closure ({s149Norm x y i k, s149Norm x y (i - d) k} : Set Burnside25)) :=
        (Subgroup.equivMapOfInjective _ _ φ.injective).trans (MulEquiv.subgroupCongr himg)
      rw [hj_eq] at hfinB
      exact @Finite.of_equiv _ _ hfinB iso.toEquiv
    -- Either `d ∈ {k, -k}` or `d ∈ {2k, -2k}`!
    have hd_cases : ∀ (d' k' : ZMod 5), d' ≠ 0 → k' ≠ 0 →
        (d' = k' ∨ d' = -k') ∨ (d' = 2 * k' ∨ d' = -(2 * k')) := by decide
    clear hd_def hj_eq hrefl_d hfinB
    have hH_top : xD ∈ H ∧ yD ∈ H := by
      rcases hd_cases d k hd_ne hk with (hdk | rfl) | (rfl | rfl)
      · -- `d = k`: `q_{i + k, k}, q_{i - k, k} ∈ H`
        subst d
        have hci_H : s149Factor xD yD i ∈ H := by
          have h1 := hq_plus_H
          rw [← s149Norm_shift_conj xD yD i k, psD.mem_F,
            exponent_five_adjacent_finite_iff h5D, ← psD.mem_F] at h1
          exact h1
        have hcik_H : s149Factor xD yD (i - k) ∈ H := by
          have h1 := hq_minus_H
          have hconj : ((s149Factor xD yD (i - k))⁻¹)⁻¹ * s149Norm xD yD i k *
              (s149Factor xD yD (i - k))⁻¹ = s149Norm xD yD (i - k) k := by
            have hs := s149Norm_shift_conj xD yD (i - k) k
            have hadd : i - k + k = i := by ring
            rw [hadd] at hs
            rw [← hs]; group
          rw [← hconj, psD.mem_F, exponent_five_adjacent_finite_iff h5D, ← psD.mem_F] at h1
          simpa using H.inv_mem h1
        have hyk_H : zpow5 yD k ∈ H := by
          have hm := H.mul_mem (H.inv_mem hci_H) hcik_H
          have heq : (s149Factor xD yD i)⁻¹ * s149Factor xD yD (i - k) = zpow5 yD k := by
            dsimp [s149Factor]
            change (xD * (zpow5 yD i)⁻¹)⁻¹ * (xD * (zpow5 yD (i - k))⁻¹) = zpow5 yD k
            rw [mul_inv_rev, inv_inv, mul_assoc (zpow5 yD i), inv_mul_cancel_left,
              zpow5_inv (h5D yD), ← zpow5_add (h5D yD)]
            congr 1; ring
          rwa [heq] at hm
        have hy_H : yD ∈ H := zpow5_gen_mem (h5D yD) hk hyk_H
        have hx_H : xD ∈ H := by
          have heq : s149Factor xD yD i * zpow5 yD i = xD := by dsimp [s149Factor, zpow5]; group
          exact heq ▸ H.mul_mem hci_H (H.pow_mem hy_H i.val)
        exact ⟨hx_H, hy_H⟩
      · -- `d = -k`: swap `hq_plus_H` and `hq_minus_H`
        have h1_plus : s149Norm xD yD (i + k) k ∈ H := by
          have heq : i - -k = i + k := by ring
          rwa [heq] at hq_minus_H
        have h1_minus : s149Norm xD yD (i - k) k ∈ H := by
          have heq : i + -k = i - k := by ring
          rwa [heq] at hq_plus_H
        have hci_H : s149Factor xD yD i ∈ H := by
          rw [← s149Norm_shift_conj xD yD i k, psD.mem_F,
            exponent_five_adjacent_finite_iff h5D, ← psD.mem_F] at h1_plus
          exact h1_plus
        have hcik_H : s149Factor xD yD (i - k) ∈ H := by
          have hconj : ((s149Factor xD yD (i - k))⁻¹)⁻¹ * s149Norm xD yD i k *
              (s149Factor xD yD (i - k))⁻¹ = s149Norm xD yD (i - k) k := by
            have hs := s149Norm_shift_conj xD yD (i - k) k
            have hadd : i - k + k = i := by ring
            rw [hadd] at hs
            rw [← hs]; group
          rw [← hconj, psD.mem_F, exponent_five_adjacent_finite_iff h5D, ← psD.mem_F] at h1_minus
          simpa using H.inv_mem h1_minus
        have hyk_H : zpow5 yD k ∈ H := by
          have hm := H.mul_mem (H.inv_mem hci_H) hcik_H
          have heq : (s149Factor xD yD i)⁻¹ * s149Factor xD yD (i - k) = zpow5 yD k := by
            dsimp [s149Factor]
            change (xD * (zpow5 yD i)⁻¹)⁻¹ * (xD * (zpow5 yD (i - k))⁻¹) = zpow5 yD k
            rw [mul_inv_rev, inv_inv, mul_assoc (zpow5 yD i), inv_mul_cancel_left,
              zpow5_inv (h5D yD), ← zpow5_add (h5D yD)]
            congr 1; ring
          rwa [heq] at hm
        have hy_H : yD ∈ H := zpow5_gen_mem (h5D yD) hk hyk_H
        have hx_H : xD ∈ H := by
          have heq : s149Factor xD yD i * zpow5 yD i = xD := by dsimp [s149Factor, zpow5]; group
          exact heq ▸ H.mul_mem hci_H (H.pow_mem hy_H i.val)
        exact ⟨hx_H, hy_H⟩
      · -- `d = 2 * k`: `s149_two_step_odd_coset_swap`!
        set w := s149Factor xD yD i * s149Factor xD yD (i + k)
        set h := s149Factor xD yD (i - 2 * k) * s149Factor xD yD (i - k)
        set z := s149Factor xD yD (i + 2 * k)
        have hw_conj : w⁻¹ * s149Norm xD yD i k * w = s149Norm xD yD (i + 2 * k) k := by
          dsimp [w]
          calc (s149Factor xD yD i * s149Factor xD yD (i + k))⁻¹ * s149Norm xD yD i k *
                (s149Factor xD yD i * s149Factor xD yD (i + k))
              = (s149Factor xD yD (i + k))⁻¹ *
                  ((s149Factor xD yD i)⁻¹ * s149Norm xD yD i k * s149Factor xD yD i) *
                  s149Factor xD yD (i + k) := by group
            _ = s149Norm xD yD (i + k + k) k := by
                  rw [s149Norm_shift_conj, s149Norm_shift_conj]
            _ = s149Norm xD yD (i + 2 * k) k := by
                  have ha : i + k + k = i + 2 * k := by ring
                  rw [ha]
        have hh_conj : (h⁻¹)⁻¹ * s149Norm xD yD i k * h⁻¹ = s149Norm xD yD (i - 2 * k) k := by
          have hf : h⁻¹ * s149Norm xD yD (i - 2 * k) k * h = s149Norm xD yD i k := by
            dsimp [h]
            have ha1 : i - 2 * k + k = i - k := by ring
            have ha2 : i - k + k = i := by ring
            calc (s149Factor xD yD (i - 2 * k) * s149Factor xD yD (i - k))⁻¹ *
                  s149Norm xD yD (i - 2 * k) k *
                  (s149Factor xD yD (i - 2 * k) * s149Factor xD yD (i - k))
                = (s149Factor xD yD (i - k))⁻¹ *
                    ((s149Factor xD yD (i - 2 * k))⁻¹ * s149Norm xD yD (i - 2 * k) k *
                      s149Factor xD yD (i - 2 * k)) * s149Factor xD yD (i - k) := by group
              _ = s149Norm xD yD i k := by
                    rw [s149Norm_shift_conj, ha1, s149Norm_shift_conj, ha2]
          rw [← hf]; group
        have hw_H : w ∈ H := by
          have h1 := hq_plus_H
          rw [← hw_conj, psD.mem_F, exponent_five_adjacent_finite_iff h5D, ← psD.mem_F] at h1
          exact h1
        have hh_H : h ∈ H := by
          have h1 := hq_minus_H
          rw [← hh_conj, psD.mem_F, exponent_five_adjacent_finite_iff h5D, ← psD.mem_F] at h1
          simpa using H.inv_mem h1
        have h5k : (5 : ZMod 5) * k = 0 := by
          have hz0 : (5 : ZMod 5) = 0 := by decide
          rw [hz0, zero_mul]
        have h3k : i + 3 * k = i - 2 * k := by
          calc i + 3 * k = i + 3 * k - (5 : ZMod 5) * k := by rw [h5k, sub_zero]
            _ = i - 2 * k := by ring
        have h4k : i + 4 * k = i - k := by
          calc i + 4 * k = i + 4 * k - (5 : ZMod 5) * k := by rw [h5k, sub_zero]
            _ = i - k := by ring
        have hq_wzh : s149Norm xD yD i k = w * z * h := by
          dsimp [s149Norm, w, z, h]
          rw [h3k, h4k]; group
        have hz_H : z ∈ H := by
          have heq : w⁻¹ * s149Norm xD yD i k * h⁻¹ = z := by rw [hq_wzh]; group
          exact heq ▸ H.mul_mem (H.mul_mem (H.inv_mem hw_H) hqi_H) (H.inv_mem hh_H)
        set Y := zpow5 yD (-k)
        have hY_sq : Y ^ 2 = zpow5 yD (-(2 * k)) := by
          rw [sq, ← zpow5_add (h5D yD)]; congr 1; ring
        have hfac_zY : ∀ m : ZMod 5, z * zpow5 yD m = s149Factor xD yD (i + 2 * k - m) := by
          intro m
          dsimp [z, s149Factor]
          change xD * (zpow5 yD (i + 2 * k))⁻¹ * zpow5 yD m =
            xD * (zpow5 yD (i + 2 * k - m))⁻¹
          rw [mul_assoc, zpow5_inv (h5D yD), ← zpow5_add (h5D yD), zpow5_inv (h5D yD)]
          congr 2; ring
        have hw_eq : w = z * (Y ^ 2)⁻¹ * z * Y⁻¹ := by
          rw [hY_sq, zpow5_inv (h5D yD), neg_neg]
          have hY_inv : Y⁻¹ = zpow5 yD k := by dsimp [Y]; rw [zpow5_inv (h5D yD), neg_neg]
          rw [hY_inv, mul_assoc (z * zpow5 yD (2 * k)), hfac_zY (2 * k), hfac_zY k]
          have a1 : i + 2 * k - 2 * k = i := by ring
          have a2 : i + 2 * k - k = i + k := by ring
          rw [a1, a2]
        have hh_eq : h = z * Y * z * Y ^ 2 := by
          rw [hY_sq]
          dsimp [Y]
          rw [mul_assoc (z * zpow5 yD (-k)), hfac_zY (-k), hfac_zY (-(2 * k))]
          have a1 : i + 2 * k - -k = i + 3 * k := by ring
          have a2 : i + 2 * k - -(2 * k) = i + 4 * k := by ring
          rw [a1, a2, h3k, h4k]
        have hY_H : Y ∈ H :=
          s149_two_step_odd_coset_swap H z Y (h5D z) (h5D Y) hz_H (hw_eq ▸ hw_H) (hh_eq ▸ hh_H)
        have hy_H : yD ∈ H := zpow5_gen_mem (h5D yD) (neg_ne_zero.mpr hk) hY_H
        have hx_H : xD ∈ H := by
          have heq : z * zpow5 yD (i + 2 * k) = xD := by dsimp [z, s149Factor, zpow5]; group
          exact heq ▸ H.mul_mem hz_H (H.pow_mem hy_H _)
        exact ⟨hx_H, hy_H⟩
      · -- `d = -(2 * k)`: swap `hq_plus_H` and `hq_minus_H`
        have hp2 : s149Norm xD yD (i + 2 * k) k ∈ H := by
          have heq : i - -(2 * k) = i + 2 * k := by ring
          rwa [heq] at hq_minus_H
        have hm2 : s149Norm xD yD (i - 2 * k) k ∈ H := by
          have heq : i + -(2 * k) = i - 2 * k := by ring
          rwa [heq] at hq_plus_H
        set w := s149Factor xD yD i * s149Factor xD yD (i + k)
        set h := s149Factor xD yD (i - 2 * k) * s149Factor xD yD (i - k)
        set z := s149Factor xD yD (i + 2 * k)
        have hw_conj : w⁻¹ * s149Norm xD yD i k * w = s149Norm xD yD (i + 2 * k) k := by
          dsimp [w]
          have ha : i + k + k = i + 2 * k := by ring
          calc (s149Factor xD yD i * s149Factor xD yD (i + k))⁻¹ * s149Norm xD yD i k *
                (s149Factor xD yD i * s149Factor xD yD (i + k))
              = (s149Factor xD yD (i + k))⁻¹ *
                  ((s149Factor xD yD i)⁻¹ * s149Norm xD yD i k * s149Factor xD yD i) *
                  s149Factor xD yD (i + k) := by group
            _ = s149Norm xD yD (i + 2 * k) k := by
                  rw [s149Norm_shift_conj, s149Norm_shift_conj, ha]
        have hh_conj : (h⁻¹)⁻¹ * s149Norm xD yD i k * h⁻¹ = s149Norm xD yD (i - 2 * k) k := by
          have hf : h⁻¹ * s149Norm xD yD (i - 2 * k) k * h = s149Norm xD yD i k := by
            dsimp [h]
            have ha1 : i - 2 * k + k = i - k := by ring
            have ha2 : i - k + k = i := by ring
            calc (s149Factor xD yD (i - 2 * k) * s149Factor xD yD (i - k))⁻¹ *
                  s149Norm xD yD (i - 2 * k) k *
                  (s149Factor xD yD (i - 2 * k) * s149Factor xD yD (i - k))
                = (s149Factor xD yD (i - k))⁻¹ *
                    ((s149Factor xD yD (i - 2 * k))⁻¹ * s149Norm xD yD (i - 2 * k) k *
                      s149Factor xD yD (i - 2 * k)) * s149Factor xD yD (i - k) := by group
              _ = s149Norm xD yD i k := by
                    rw [s149Norm_shift_conj, ha1, s149Norm_shift_conj, ha2]
          rw [← hf]; group
        have hw_H : w ∈ H := by
          rw [← hw_conj, psD.mem_F, exponent_five_adjacent_finite_iff h5D, ← psD.mem_F] at hp2
          exact hp2
        have hh_H : h ∈ H := by
          rw [← hh_conj, psD.mem_F, exponent_five_adjacent_finite_iff h5D, ← psD.mem_F] at hm2
          simpa using H.inv_mem hm2
        have h5k : (5 : ZMod 5) * k = 0 := by
          have hz0 : (5 : ZMod 5) = 0 := by decide
          rw [hz0, zero_mul]
        have h3k : i + 3 * k = i - 2 * k := by
          calc i + 3 * k = i + 3 * k - (5 : ZMod 5) * k := by rw [h5k, sub_zero]
            _ = i - 2 * k := by ring
        have h4k : i + 4 * k = i - k := by
          calc i + 4 * k = i + 4 * k - (5 : ZMod 5) * k := by rw [h5k, sub_zero]
            _ = i - k := by ring
        have hq_wzh : s149Norm xD yD i k = w * z * h := by
          dsimp [s149Norm, w, z, h]; rw [h3k, h4k]; group
        have hz_H : z ∈ H := by
          have heq : w⁻¹ * s149Norm xD yD i k * h⁻¹ = z := by rw [hq_wzh]; group
          exact heq ▸ H.mul_mem (H.mul_mem (H.inv_mem hw_H) hqi_H) (H.inv_mem hh_H)
        set Y := zpow5 yD (-k)
        have hY_sq : Y ^ 2 = zpow5 yD (-(2 * k)) := by
          rw [sq, ← zpow5_add (h5D yD)]; congr 1; ring
        have hfac_zY : ∀ m : ZMod 5, z * zpow5 yD m = s149Factor xD yD (i + 2 * k - m) := by
          intro m
          dsimp [z, s149Factor]
          change xD * (zpow5 yD (i + 2 * k))⁻¹ * zpow5 yD m =
            xD * (zpow5 yD (i + 2 * k - m))⁻¹
          rw [mul_assoc, zpow5_inv (h5D yD), ← zpow5_add (h5D yD), zpow5_inv (h5D yD)]
          congr 2; ring
        have hw_eq : w = z * (Y ^ 2)⁻¹ * z * Y⁻¹ := by
          rw [hY_sq, zpow5_inv (h5D yD), neg_neg]
          have hY_inv : Y⁻¹ = zpow5 yD k := by dsimp [Y]; rw [zpow5_inv (h5D yD), neg_neg]
          rw [hY_inv, mul_assoc (z * zpow5 yD (2 * k)), hfac_zY (2 * k), hfac_zY k]
          have a1 : i + 2 * k - 2 * k = i := by ring
          have a2 : i + 2 * k - k = i + k := by ring
          rw [a1, a2]
        have hh_eq : h = z * Y * z * Y ^ 2 := by
          rw [hY_sq]; dsimp [Y]
          rw [mul_assoc (z * zpow5 yD (-k)), hfac_zY (-k), hfac_zY (-(2 * k))]
          have a1 : i + 2 * k - -k = i + 3 * k := by ring
          have a2 : i + 2 * k - -(2 * k) = i + 4 * k := by ring
          rw [a1, a2, h3k, h4k]
        have hY_H : Y ∈ H :=
          s149_two_step_odd_coset_swap H z Y (h5D z) (h5D Y) hz_H (hw_eq ▸ hw_H) (hh_eq ▸ hh_H)
        have hy_H : yD ∈ H := zpow5_gen_mem (h5D yD) (neg_ne_zero.mpr hk) hY_H
        have hx_H : xD ∈ H := by
          have heq : z * zpow5 yD (i + 2 * k) = xD := by dsimp [z, s149Factor, zpow5]; group
          exact heq ▸ H.mul_mem hz_H (H.pow_mem hy_H _)
        exact ⟨hx_H, hy_H⟩
    -- `xD, yD ∈ H = psD.F (s149Norm xD yD i k)` gives `s149Norm xD yD i k ∈ fcCenter ↥D`,
    -- hence `Finite ↥D`!
    let S_top := Subgroup.closure ({xD, yD} : Set ↥D)
    let isoD : ↥S_top ≃* ↥D := (MulEquiv.subgroupCongr hgenD).trans Subgroup.topEquiv
    let KD : Subgroup ↥D := (finiteResidual ↥S_top).map S_top.subtype
    have : (finiteResidual ↥S_top).FiniteIndex := hfiD xD yD
    have hKD_fi : KD.FiniteIndex := by
      have hQ : Finite (↥S_top ⧸ finiteResidual ↥S_top) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
      let fQ : (↥S_top ⧸ finiteResidual ↥S_top) → ↥D ⧸ KD :=
        Quotient.lift (fun w ↦ QuotientGroup.mk w.1) (fun w1 w2 h12 ↦ by
          apply Quotient.sound
          exact QuotientGroup.leftRel_apply.mpr
            ⟨w1⁻¹ * w2, QuotientGroup.leftRel_apply.mp h12, rfl⟩)
      have hsurj : Function.Surjective fQ := by
        intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        refine ⟨QuotientGroup.mk (isoD.symm g), ?_⟩
        change QuotientGroup.mk (isoD.symm g).1 = QuotientGroup.mk g
        have hv' : (isoD.symm g).1 = g := congrArg id (isoD.apply_symm_apply g)
        rw [hv']
      exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
    have : KD.FiniteIndex := hKD_fi
    have hKD_le : KD ≤ Subgroup.centralizer ({s149Norm xD yD i k} : Set ↥D) := by
      rintro _ ⟨k0, hk0, rfl⟩
      refine Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_
      rw [Set.mem_singleton_iff.mp hw]
      exact (psD.two_cent (s149Norm xD yD i k) xD yD hH_top.1 hH_top.2 k0 hk0).eq
    have hfcD : s149Norm xD yD i k ∈ fcCenter ↥D := Subgroup.finiteIndex_of_le hKD_le
    have hfinD : Finite ↥D := s149_norm_fc_imp_finite h5D xD yD hgenD i k hk hfcD
    have hD_adj : D = Subgroup.closure ({b25A, b25B⁻¹ * b25A * b25B} : Set Burnside25) := by
      apply le_antisymm <;> rw [Subgroup.closure_le] <;> intro z hz
      · rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Subgroup.subset_closure (Set.mem_insert _ _)
        · rw [Set.mem_singleton_iff.mp hz]
          have ha_c : b25A ∈ Subgroup.closure ({b25A, b25B⁻¹ * b25A * b25B} : Set Burnside25) :=
            Subgroup.subset_closure (Set.mem_insert _ _)
          have hconj_c : b25B⁻¹ * b25A * b25B ∈
              Subgroup.closure ({b25A, b25B⁻¹ * b25A * b25B} : Set Burnside25) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          have hy_eq : y = b25A⁻¹ * (b25B⁻¹ * b25A * b25B) := by dsimp [y, s149Comm]; group
          rw [hy_eq]
          exact mul_mem (inv_mem ha_c) hconj_c
      · rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Subgroup.subset_closure (Set.mem_insert _ _)
        · rw [Set.mem_singleton_iff.mp hz]
          have ha_m : b25A ∈ D := Subgroup.subset_closure (Set.mem_insert _ _)
          have hy_m : y ∈ D :=
            Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          have heq : b25A * y = b25B⁻¹ * b25A * b25B := by dsimp [y, s149Comm]; group
          exact heq ▸ D.mul_mem ha_m hy_m
    rw [hD_adj, exponent_five_adjacent_finite_iff burnside25_exponent_five b25A b25B,
      burnside25_closure_ab] at hfinD
    exact @Finite.of_equiv _ _ hfinD Subgroup.topEquiv.toEquiv
  refine ⟨hfin_from_part, fun hcomm ↦ hfin_from_part ?_⟩
  exact finite_comm_pair_dn burnside25_exponent_five _ _ hcomm

/-- `25`-letter freely reduced spelling `u = BabABabaaBAbaBAbaBabaBAba` of `q_{3, 2}(a, [a, b])`. -/
def s149U32Word : List SignLetter :=
  [.B, .a, .b, .A, .B, .a, .b, .a, .a, .B, .A, .b, .a, .B, .A, .b, .a, .B, .a, .b, .a, .B, .A,
   .b, .a]

/-- `25`-letter freely reduced spelling `v = BabaBAbaBabABabaaBAbaBAba` of `q_{4, 2}(a, [a, b])`. -/
def s149V42Word : List SignLetter :=
  [.B, .a, .b, .a, .B, .A, .b, .a, .B, .a, .b, .A, .B, .a, .b, .a, .a, .B, .A, .b, .a, .B, .A,
   .b, .a]

/-- `70`-letter `S149` §4 target
`W_{70, S149} = AABAbaBAbaBabABabaBabABabABAAbAABAbaaBAbaBabaBAbaBaabaBabAABabABAbaBAb`. -/
def w70S149Word : List SignLetter :=
  [.A, .A, .B, .A, .b, .a, .B, .A, .b, .a, .B, .a, .b, .A, .B, .a, .b, .a, .B, .a, .b, .A, .B,
   .a, .b, .A, .B, .A, .A, .b, .A, .A, .B, .A, .b, .a, .a, .B, .A, .b, .a, .B, .a, .b, .a, .B,
   .A, .b, .a, .B, .a, .a, .b, .a, .B, .a, .b, .A, .A, .B, .a, .b, .A, .B, .A, .b, .a, .B, .A,
   .b]

private lemma evalWord_append_dn {G : Type*} [Group G] (x y : G) (u v : List SignLetter) :
    evalWord x y (u ++ v) = evalWord x y u * evalWord x y v := by
  simp [evalWord]

private lemma evalWord_invWord_dn {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    evalWord x y (invWord w) = (evalWord x y w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons c cs ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [evalWord_append_dn]
    change (evalWord x y (List.map SignLetter.inv cs.reverse)) *
        (evalLetter x y c.inv * 1) = (evalLetter x y c * evalWord x y cs)⁻¹
    rw [mul_one]
    change evalWord x y (invWord cs) * evalLetter x y c.inv = _
    rw [ih]
    cases c <;> simp [SignLetter.inv, evalLetter]

private lemma evalWord_red5Step_dn {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G)
    (acc : List SignLetter) (c : SignLetter) :
    evalWord x y (red5Step acc c).reverse =
      evalWord x y acc.reverse * evalLetter x y c := by
  cases acc with
  | nil => simp [red5Step, evalWord]
  | cons d rest =>
    by_cases hinv : d.isInv c = true
    · simp only [red5Step, hinv, ↓reduceIte, List.reverse_cons, evalWord_append_dn]
      have h1 : evalWord x y [d] * evalLetter x y c = 1 := by
        simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        cases d <;> cases c <;> simp [SignLetter.isInv] at hinv <;> simp [evalLetter]
      rw [mul_assoc, h1, mul_one]
    · have hinvF : d.isInv c = false := Bool.eq_false_iff.mpr hinv
      cases rest with
      | nil => simp [red5Step, hinvF, evalWord]
      | cons d2 tl =>
        by_cases heq : (d == c && d2 == c) = true
        · have hstep : red5Step (d :: d2 :: tl) c = c.inv :: c.inv :: tl := by
            simp [red5Step, hinvF, heq]
          have hdc : d = c := by simpa using (Bool.and_eq_true _ _).mp heq |>.1
          have hd2c : d2 = c := by simpa using (Bool.and_eq_true _ _).mp heq |>.2
          have hcube : evalLetter x y c * evalLetter x y c * evalLetter x y c =
              evalLetter x y c.inv * evalLetter x y c.inv := by
            have hinvL : evalLetter x y c.inv = (evalLetter x y c)⁻¹ := by
              cases c <;> simp [SignLetter.inv, evalLetter]
            rw [hinvL]
            set g := evalLetter x y c
            apply mul_right_cancel (b := g ^ 2)
            calc (g * g * g) * g ^ 2 = g ^ 5 := by group
              _ = 1 := h5 g
              _ = (g⁻¹ * g⁻¹) * g ^ 2 := by group
          have hsingle : ∀ l : SignLetter, evalWord x y [l] = evalLetter x y l := by
            intro l; simp [evalWord]
          rw [hstep, hdc, hd2c]
          simp only [List.reverse_cons, evalWord_append_dn, hsingle]
          rw [mul_assoc (evalWord x y tl.reverse), ← hcube]
          group
        · have heqF : (d == c && d2 == c) = false := Bool.eq_false_iff.mpr heq
          have hstep : red5Step (d :: d2 :: tl) c = c :: d :: d2 :: tl := by
            simp [red5Step, hinvF, heqF]
          have hsingle : ∀ l : SignLetter, evalWord x y [l] = evalLetter x y l := by
            intro l; simp [evalWord]
          rw [hstep]
          simp only [List.reverse_cons, evalWord_append_dn, hsingle, mul_assoc]

private lemma evalWord_foldl_red5Step_dn {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G)
    (w : List SignLetter) (acc : List SignLetter) :
    evalWord x y (w.foldl red5Step acc).reverse =
      evalWord x y acc.reverse * evalWord x y w := by
  induction w generalizing acc with
  | nil => simp [evalWord]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih, evalWord_red5Step_dn h5 x y acc c, mul_assoc]
    rfl

private lemma evalWord_red5L_dn {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G)
    (w : List SignLetter) :
    evalWord x y (red5L w) = evalWord x y w := by
  unfold red5L
  rw [evalWord_foldl_red5Step_dn h5 x y w []]
  simp [evalWord]

private inductive CycMove5 where
  | red : CycMove5
  | rot (k : ℕ) : CycMove5
  | inv : CycMove5
  | pre5 (root : List SignLetter) : CycMove5

private def applyCycMove5 (w : List SignLetter) : CycMove5 → List SignLetter
  | .red => red5L w
  | .rot k => rotWord k w
  | .inv => invWord w
  | .pre5 r => (r ++ r ++ r ++ r ++ r) ++ w

private def applyCycMoves5 : List SignLetter → List CycMove5 → List SignLetter
  | w, [] => w
  | w, m :: ms => applyCycMoves5 (applyCycMove5 w m) ms

private lemma evalWord_applyCycMove5_eq_one_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a b : G) (w : List SignLetter) (m : CycMove5) :
    evalWord a b (applyCycMove5 w m) = 1 ↔ evalWord a b w = 1 := by
  cases m with
  | red => rw [applyCycMove5, evalWord_red5L_dn h5]
  | rot k => exact evalWord_rotWord_eq_one_iff a b k w
  | inv =>
      dsimp [applyCycMove5]
      rw [evalWord_invWord_dn, inv_eq_one]
  | pre5 r =>
      dsimp [applyCycMove5]
      have happ : ∀ u v : List SignLetter,
          evalWord a b (u ++ v) = evalWord a b u * evalWord a b v := fun u v ↦ by
        simp [evalWord]
      simp only [happ]
      have hr :
          (((evalWord a b r * evalWord a b r) * evalWord a b r) * evalWord a b r) *
            evalWord a b r * evalWord a b w =
          (evalWord a b r) ^ 5 * evalWord a b w := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [hr, h5 (evalWord a b r), one_mul]

private lemma evalWord_applyCycMoves5_eq_one_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a b : G) :
    ∀ (w : List SignLetter) (ms : List CycMove5),
      evalWord a b (applyCycMoves5 w ms) = 1 ↔ evalWord a b w = 1
  | _, [] => Iff.rfl
  | w, m :: ms =>
      (evalWord_applyCycMoves5_eq_one_iff h5 a b (applyCycMove5 w m) ms).trans
        (evalWord_applyCycMove5_eq_one_iff h5 a b w m)

private def s149W70Trace : List CycMove5 :=
  [.red, .rot 87, .red,
   .rot 2, .pre5 [.A, .b, .a, .B], .red, .rot 26, .red,
   .rot 22, .pre5 [.A, .b, .A, .B, .a, .b, .A, .B], .red, .rot 49, .red,
   .rot 2, .pre5 [.A, .B, .a, .b], .red, .rot 1, .red, .inv,
   .rot 55, .pre5 [.A, .A, .B, .a, .b], .red, .rot 18, .red]

private lemma s149_comm32_42_iff_w70_gen {G : Type*} [Group G] (h5 : IsExponentFive G) (a b : G) :
    Commute (s149Norm a (s149Comm a b) 3 2) (s149Norm a (s149Comm a b) 4 2) ↔
      evalWord a b w70S149Word = 1 := by
  have htrace : applyCycMoves5
      (invWord s149U32Word ++ invWord s149V42Word ++ s149U32Word ++ s149V42Word)
      s149W70Trace = w70S149Word := by
    decide +kernel
  set y := s149Comm a b
  have hy5 : y ^ 5 = 1 := h5 y
  have hy3 : (y ^ 3)⁻¹ = y ^ 2 := by
    apply mul_left_cancel (a := y ^ 3)
    rw [mul_inv_cancel, show y ^ 3 * y ^ 2 = y ^ 5 from by group, hy5]
  have hy4 : (y ^ 4)⁻¹ = y := by
    apply mul_left_cancel (a := y ^ 4)
    rw [mul_inv_cancel, show y ^ 4 * y = y ^ 5 from by group, hy5]
  have hu_eq : s149Norm a y 3 2 = evalWord a b s149U32Word := by
    have v0 : (3 : ZMod 5).val = 3 := rfl
    have v1 : ((3 : ZMod 5) + 2).val = 0 := rfl
    have v2 : ((3 : ZMod 5) + 2 * 2).val = 2 := rfl
    have v3 : ((3 : ZMod 5) + 3 * 2).val = 4 := rfl
    have v4 : ((3 : ZMod 5) + 4 * 2).val = 1 := rfl
    dsimp [s149Norm, s149Factor]
    rw [v0, v1, v2, v3, v4, pow_zero, pow_one, hy3, hy4]
    dsimp [y, s149Comm, s149U32Word, evalWord]
    simp only [sq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, evalLetter]
    group
  have hv_eq : s149Norm a y 4 2 = evalWord a b s149V42Word := by
    have v0 : (4 : ZMod 5).val = 4 := rfl
    have v1 : ((4 : ZMod 5) + 2).val = 1 := rfl
    have v2 : ((4 : ZMod 5) + 2 * 2).val = 3 := rfl
    have v3 : ((4 : ZMod 5) + 3 * 2).val = 0 := rfl
    have v4 : ((4 : ZMod 5) + 4 * 2).val = 2 := rfl
    dsimp [s149Norm, s149Factor]
    rw [v0, v1, v2, v3, v4, pow_zero, pow_one, hy3, hy4]
    dsimp [y, s149Comm, s149V42Word, evalWord]
    simp only [sq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, evalLetter]
    group
  rw [← s149Comm_eq_one_iff_commute, hu_eq, hv_eq, ← htrace,
    evalWord_applyCycMoves5_eq_one_iff h5 a b]
  have happ : ∀ u v : List SignLetter,
      evalWord a b (u ++ v) = evalWord a b u * evalWord a b v := fun u v ↦ by
    simp [evalWord]
  simp only [s149Comm, happ, evalWord_invWord_dn, mul_assoc]

/-- **`S149` §4 (`DIRECTNORMS.md` lines 230–247) Unconditional `82 → 81 → 71 → 76 → 70` Reduction
Theorem (`0` HWW):**
1. `w70S149Word` has length `70` and is freely reduced.
2. In **every** group `G` of exponent dividing `5`, for any `a, b : G`,
   `Commute (s149Norm a (s149Comm a b) 3 2) (s149Norm a (s149Comm a b) 4 2) ↔
    evalWord a b w70S149Word = 1`.
3. In particular, on `Burnside25`, `[q_{3, 2}(a, [a, b]), q_{4, 2}(a, [a, b])] = 1 ↔
   evalWord b25A b25B w70S149Word = 1`. -/
theorem burnside25_s149_comm32_42_iff_w70_eq_one :
    w70S149Word.length = 70 ∧
    freeRed w70S149Word = w70S149Word ∧
    (∀ {G : Type*} [Group G], IsExponentFive G → ∀ (a b : G),
      Commute (s149Norm a (s149Comm a b) 3 2) (s149Norm a (s149Comm a b) 4 2) ↔
        evalWord a b w70S149Word = 1) ∧
    (Commute (s149Norm b25A (s149Comm b25A b25B) 3 2)
      (s149Norm b25A (s149Comm b25A b25B) 4 2) ↔
      evalWord b25A b25B w70S149Word = 1) :=
  ⟨rfl, rfl, s149_comm32_42_iff_w70_gen,
    s149_comm32_42_iff_w70_gen burnside25_exponent_five b25A b25B⟩

/-- Exact trace `T = -25302897 - 15638050 (ζ₅² + ζ₅³) = -9664847 - 15638050 θ` of
`ρ₃(W_{70, S149})` in `GL₃(ℤ[ζ₅])`. -/
def w70Mat3TraceTheta : ZTheta := ⟨-9664847, -15638050⟩
def w70Mat3Trace : Zeta5Int := ZTheta.embed w70Mat3TraceTheta
def w70Mat3 : Mat3Z5 := (evalWord gl3U gl3V w70S149Word).val
def w70AbsChebS : ZTheta := ⟨9664848, 15638050⟩

def w70AbsCheb : ℕ → ZTheta
  | 0 => ⟨2, 0⟩
  | 1 => w70AbsChebS
  | k + 2 => ZTheta.sub (ZTheta.mul w70AbsChebS (w70AbsCheb (k + 1))) (w70AbsCheb k)

private lemma w70Mat3_cayley_hamilton :
    mat3Sub
      (mat3Add
        (mat3Sub (mat3Pow w70Mat3 3) (mat3Scale w70Mat3Trace (mat3Pow w70Mat3 2)))
        (mat3Scale w70Mat3Trace w70Mat3))
      mat3Id = mat3Zero ∧
    mat3Tr w70Mat3 = w70Mat3Trace :=
  ⟨(mat3Eq_iff _ _).mp (by decide +kernel), by decide +kernel⟩

private lemma w70Mat3_trace_recurrence (k : ℕ) :
    mat3Tr (mat3Pow w70Mat3 (k + 3)) - w70Mat3Trace * mat3Tr (mat3Pow w70Mat3 (k + 2)) +
      w70Mat3Trace * mat3Tr (mat3Pow w70Mat3 (k + 1)) - mat3Tr (mat3Pow w70Mat3 k) = 0 := by
  have hch := w70Mat3_cayley_hamilton.1
  have hmul :
      mat3Mul
        (mat3Sub
          (mat3Add
            (mat3Sub (mat3Pow w70Mat3 3) (mat3Scale w70Mat3Trace (mat3Pow w70Mat3 2)))
            (mat3Scale w70Mat3Trace w70Mat3))
          mat3Id)
        (mat3Pow w70Mat3 k) = mat3Zero := by
    rw [hch]; funext i j; dsimp [mat3Mul, mat3Zero]; ring
  rw [mat3Sub_mul, mat3Add_mul, mat3Sub_mul, mat3Scale_mul, mat3Scale_mul, mat3Mul_id_left,
    mat3Mul_pow_comm w70Mat3 3 k, mat3Mul_pow_comm w70Mat3 2 k,
    mat3Mul_self_pow w70Mat3 k] at hmul
  have htr := congrArg mat3Tr hmul
  rw [mat3Tr_sub, mat3Tr_add, mat3Tr_sub, mat3Tr_scale, mat3Tr_scale] at htr
  have hz : mat3Tr mat3Zero = 0 := by decide +kernel
  rw [hz, show 3 + k = k + 3 from by omega, show 2 + k = k + 2 from by omega] at htr
  exact htr

private lemma w70Mat3_trace_eq_cheb : ∀ k : ℕ,
    mat3Tr (mat3Pow w70Mat3 k) =
      ZTheta.embed (if k % 2 = 0 then ZTheta.add ⟨1, 0⟩ (w70AbsCheb k)
                    else ZTheta.sub ⟨1, 0⟩ (w70AbsCheb k))
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | k + 3 => by
    have hrec := w70Mat3_trace_recurrence k
    have ih0 := w70Mat3_trace_eq_cheb k
    have ih1 := w70Mat3_trace_eq_cheb (k + 1)
    have ih2 := w70Mat3_trace_eq_cheb (k + 2)
    have htarget :
        mat3Tr (mat3Pow w70Mat3 (k + 3)) =
          w70Mat3Trace * mat3Tr (mat3Pow w70Mat3 (k + 2)) -
            w70Mat3Trace * mat3Tr (mat3Pow w70Mat3 (k + 1)) +
            mat3Tr (mat3Pow w70Mat3 k) := by
      calc mat3Tr (mat3Pow w70Mat3 (k + 3))
          = (mat3Tr (mat3Pow w70Mat3 (k + 3)) - w70Mat3Trace * mat3Tr (mat3Pow w70Mat3 (k + 2)) +
              w70Mat3Trace * mat3Tr (mat3Pow w70Mat3 (k + 1)) - mat3Tr (mat3Pow w70Mat3 k)) +
            (w70Mat3Trace * mat3Tr (mat3Pow w70Mat3 (k + 2)) -
              w70Mat3Trace * mat3Tr (mat3Pow w70Mat3 (k + 1)) +
              mat3Tr (mat3Pow w70Mat3 k)) := by ring
        _ = _ := by rw [hrec, zero_add]
    rw [htarget, ih0, ih1, ih2]
    have hstep : w70AbsCheb (k + 3) =
        ZTheta.sub (ZTheta.mul w70AbsChebS (w70AbsCheb (k + 2))) (w70AbsCheb (k + 1)) := rfl
    have hstepPrev : w70AbsCheb (k + 2) =
        ZTheta.sub (ZTheta.mul w70AbsChebS (w70AbsCheb (k + 1))) (w70AbsCheb k) := rfl
    rw [hstep, hstepPrev]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hm1 : (k + 1) % 2 = 1 := by omega
      have hm2 : (k + 2) % 2 = 0 := by omega
      have hm3 : (k + 3) % 2 = 1 := by omega
      simp only [hk0, hm1, hm2, hm3, ↓reduceIte, one_ne_zero]
      ext <;> simp [w70Mat3Trace, w70Mat3TraceTheta, w70AbsChebS, ZTheta.embed, ZTheta.add,
        ZTheta.sub, ZTheta.mul] <;> ring
    · have hm1 : (k + 1) % 2 = 0 := by omega
      have hm2 : (k + 2) % 2 = 1 := by omega
      have hm3 : (k + 3) % 2 = 0 := by omega
      simp only [hk1, hm1, hm2, hm3, ↓reduceIte, one_ne_zero]
      ext <;> simp [w70Mat3Trace, w70Mat3TraceTheta, w70AbsChebS, ZTheta.embed, ZTheta.add,
        ZTheta.sub, ZTheta.mul] <;> ring

private lemma w70AbsCheb_strict_growth : ∀ k : ℕ,
    2 ≤ (w70AbsCheb k).a ∧ 0 ≤ (w70AbsCheb k).b ∧
    9664846 ≤ (w70AbsCheb (k + 1)).a - (w70AbsCheb k).a ∧
    15638050 ≤ (w70AbsCheb (k + 1)).b - (w70AbsCheb k).b
  | 0 => by decide
  | k + 1 => by
    obtain ⟨ha, hb, hda, hdb⟩ := w70AbsCheb_strict_growth k
    have ha1 : 9664848 ≤ (w70AbsCheb (k + 1)).a := by linarith
    have hb1 : 15638050 ≤ (w70AbsCheb (k + 1)).b := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have hdef : (w70AbsCheb (k + 2)).a - (w70AbsCheb (k + 1)).a =
          9664846 * (w70AbsCheb (k + 1)).a + 15638050 * (w70AbsCheb (k + 1)).b +
            ((w70AbsCheb (k + 1)).a - (w70AbsCheb k).a) := by
        change (ZTheta.sub (ZTheta.mul w70AbsChebS (w70AbsCheb (k + 1))) (w70AbsCheb k)).a -
            (w70AbsCheb (k + 1)).a = _
        dsimp [ZTheta.sub, ZTheta.mul, w70AbsChebS]; ring
      rw [hdef]; nlinarith
    · have hdef : (w70AbsCheb (k + 2)).b - (w70AbsCheb (k + 1)).b =
          15638050 * (w70AbsCheb (k + 1)).a + 25302896 * (w70AbsCheb (k + 1)).b +
            ((w70AbsCheb (k + 1)).b - (w70AbsCheb k).b) := by
        change (ZTheta.sub (ZTheta.mul w70AbsChebS (w70AbsCheb (k + 1))) (w70AbsCheb k)).b -
            (w70AbsCheb (k + 1)).b = _
        dsimp [ZTheta.sub, ZTheta.mul, w70AbsChebS]; ring
      rw [hdef]; nlinarith

/-- Exact `5`-component translation vector of `Φ₆(W_{70, S149})` in `GL₆(ℤ[ζ₅])`. -/
def w70Aff6Trans : Vec5 Zeta5Int :=
  ⟨⟨4, 3, 2, 1⟩, ⟨-1, 3, 2, 1⟩, ⟨-1, -2, 2, 1⟩, ⟨-1, -2, -3, 1⟩, ⟨-1, -2, -3, -4⟩⟩

private def affPureTrans_dn (t : Vec5 Zeta5Int) : Aff6 :=
  ⟨⟨0, 1, 2, 3, 4⟩, ⟨1, 1, 1, 1, 1⟩, t⟩

private lemma affPow_pureTrans_v0_dn (t : Vec5 Zeta5Int) : ∀ n : ℕ,
    (affPow (affPureTrans_dn t) n).p = ⟨0, 1, 2, 3, 4⟩ ∧
    (affPow (affPureTrans_dn t) n).d = ⟨1, 1, 1, 1, 1⟩ ∧
    (affPow (affPureTrans_dn t) n).t.v0 = Zeta5Int.ofInt n * t.v0
  | 0 => by
    refine ⟨rfl, rfl, ?_⟩
    change (0 : Zeta5Int) = Zeta5Int.ofInt 0 * t.v0
    ext <;> simp
  | n + 1 => by
    rcases affPow_pureTrans_v0_dn t n with ⟨hp, hd, hv0⟩
    dsimp only [affPow, affMul]
    rw [hp, hd]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [affPureTrans_dn, Vec5.ofFn, Vec5.get]
    · dsimp [affPureTrans_dn, Vec5.ofFn, Vec5.get]; simp
    · change (1 : Zeta5Int) * t.v0 + (affPow (affPureTrans_dn t) n).t.v0 =
        Zeta5Int.ofInt (n + 1) * t.v0
      rw [hv0]
      ext <;> simp <;> ring

/-- **Infinite Order & Modulo-`5` Separation of `W_{70, S149}` vs `[q_{3, 2}, q_{4, 2}]` in
`G_{3, σ_a}` (`GL₃(ℤ[ζ₅])`) and `G₄` (`GL₆(ℤ[ζ₅])`):**
1. For every `k : ℕ` and `n ≥ 1`, `(evalWord gl3U gl3V (iterShearA k w70S149Word)) ^ n ≠ 1`, so
   `W_{70, S149}` and its entire `a`-shear orbit have infinite order in `G_{3, σ_a}`.
2. In `G₄`, `affEval w70S149Word = (I₅, w70Aff6Trans; 0, 1)` has infinite order (`(evalWord gl6A
   gl6B w70S149Word) ^ n ≠ 1` for all `n ≥ 1`) and survives modulo `5` (`n % 5 ≠ 0`), whereas the
   raw commutator `[q_{3, 2}, q_{4, 2}] ∈ F₂''` evaluates identically to `affId` (`I₆`). -/
theorem g3_and_g4_w70_s149_infinite_order_and_mod5 :
    (∀ (k n : ℕ), 1 ≤ n → (evalWord gl3U gl3V (iterShearA k w70S149Word)) ^ n ≠ 1) ∧
    affEval w70S149Word = ⟨⟨0, 1, 2, 3, 4⟩, ⟨1, 1, 1, 1, 1⟩, w70Aff6Trans⟩ ∧
    affEval (invWord s149U32Word ++ invWord s149V42Word ++ s149U32Word ++ s149V42Word) = affId ∧
    (∀ n : ℕ, 1 ≤ n → (evalWord gl6A gl6B w70S149Word) ^ n ≠ 1) ∧
    (∀ n : ℕ, n % 5 ≠ 0 →
      ¬ ∃ q : Zeta5Int, ((evalWord gl6A gl6B w70S149Word) ^ n).val 0 5 = Zeta5Int.ofInt 5 * q) := by
  have hw70_g3 : ∀ n : ℕ, 1 ≤ n → (evalWord gl3U gl3V w70S149Word) ^ n ≠ 1 := by
    intro n hn heq
    have hval : mat3Pow w70Mat3 n = mat3Id := by
      change mat3Pow (evalWord gl3U gl3V w70S149Word).val n = mat3Id
      rw [← gl3Z5_pow_val (evalWord gl3U gl3V w70S149Word) n, heq]; rfl
    have htr : (mat3Tr (mat3Pow w70Mat3 n)).c0 = (mat3Tr mat3Id).c0 :=
      congrArg Zeta5Int.c0 (congrArg mat3Tr hval)
    have hid : (mat3Tr mat3Id).c0 = 3 := by decide +kernel
    rw [w70Mat3_trace_eq_cheb n, hid] at htr
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨ha, hb, hda, hdb⟩ := w70AbsCheb_strict_growth m
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm0 | hm1
    · simp only [hm0, ↓reduceIte, ZTheta.embed, ZTheta.add] at htr; linarith
    · simp only [hm1, ↓reduceIte, one_ne_zero, ZTheta.embed, ZTheta.sub] at htr; linarith
  have horb_g3 : ∀ (k n : ℕ), 1 ≤ n →
      (evalWord gl3U gl3V (iterShearA k w70S149Word)) ^ n ≠ 1 :=
    fun k n hn h ↦ hw70_g3 n hn ((g3_mat3_shear_orbit_fifth_power_laws.2.1 k n w70S149Word).mpr h)
  have heval6 : affEval w70S149Word = affPureTrans_dn w70Aff6Trans := by decide +kernel
  have hcomm6 :
      affEval (invWord s149U32Word ++ invWord s149V42Word ++ s149U32Word ++ s149V42Word) =
        affId := by
    decide +kernel
  have hentry05 : ∀ n : ℕ,
      ((evalWord gl6A gl6B w70S149Word) ^ n).val 0 5 = Zeta5Int.ofInt n * w70Aff6Trans.v0 := by
    intro n
    rw [gl6Z5_pow_val, ← affEval_toMat, ← affPow_toMat, heval6]
    rcases affPow_pureTrans_v0_dn w70Aff6Trans n with ⟨hp, _, hv0⟩
    dsimp [Aff6.toMat]
    rw [hp]
    dsimp [Vec5.get]
    exact hv0
  have hpow6 : ∀ n : ℕ, 1 ≤ n → (evalWord gl6A gl6B w70S149Word) ^ n ≠ 1 := by
    intro n hn heq
    have h05 := hentry05 n
    rw [heq] at h05
    change mat6Id 0 5 = Zeta5Int.ofInt n * w70Aff6Trans.v0 at h05
    have hc0 := congrArg Zeta5Int.c0 h05
    simp [mat6Id, w70Aff6Trans] at hc0
    omega
  have hmod5 : ∀ n : ℕ, n % 5 ≠ 0 →
      ¬ ∃ q : Zeta5Int,
        ((evalWord gl6A gl6B w70S149Word) ^ n).val 0 5 = Zeta5Int.ofInt 5 * q := by
    intro n hn ⟨q, hq⟩
    rw [hentry05 n] at hq
    have hc0 := congrArg Zeta5Int.c0 hq
    simp [w70Aff6Trans] at hc0
    omega
  exact ⟨horb_g3, heval6, hcomm6, hpow6, hmod5⟩

/-! ## Section 4: `PartnerOverlap.md` §§1, 3 Queue Defect & `S146` §1 Ball Coset Recursion -/

/-- **`PartnerOverlap.md` §1 (`#671`) Uniform Local Queue-Defect Identity:**
For any finite connected partial action graph fold with vertex-class counts `V_before, V_after`,
five-orbit counts `C_before, C_after`, singleton fixed-orbit counts `t_before, t_after`, defined
port counts `D_before = 5 C_before + t_before` and `D_after = 5 C_after + t_after`, successful
merges `M = V_before - V_after`, both-defined port events `B = D_before - D_after`, and redundant
queue pops `R` satisfying `M + R = 1 + B`, put `r = 1 + 4 C - V`, `L = C_before - C_after`, and
`dt = t_after - t_before`. Then `B = 5 L - dt`, `(r_after + t_after) - (r_before + t_before) =
M - 4 L + dt = 1 + L - R`, and `(r_after + t_after) - (r_before + t_before) ≤ 1 ↔ 0 ≤ R - L`. -/
theorem partnerOverlap_queue_defect_identity
    (V_before V_after C_before C_after t_before t_after D_before D_after M B R : ℤ)
    (hD_bef : D_before = 5 * C_before + t_before)
    (hD_aft : D_after = 5 * C_after + t_after)
    (hD_drop : D_before - D_after = B)
    (hQueue : M + R = 1 + B)
    (hV_drop : V_before - V_after = M) :
    let r_before := 1 + 4 * C_before - V_before
    let r_after := 1 + 4 * C_after - V_after
    let L := C_before - C_after
    let dt := t_after - t_before
    B = 5 * L - dt ∧
    (r_after + t_after) - (r_before + t_before) = M - 4 * L + dt ∧
    (r_after + t_after) - (r_before + t_before) = 1 + L - R ∧
    ((r_after + t_after) - (r_before + t_before) ≤ 1 ↔ 0 ≤ R - L) ∧
    (dt = 0 → (r_after + t_after) - (r_before + t_before) = 1 - (R - L)) := by
  intro r_before r_after L dt
  dsimp only [r_before, r_after, L, dt]
  refine ⟨by omega, by omega, by omega, ?_, by omega⟩
  omega

/-- **`PartnerOverlap.md` §3 (`#671`) Short-Core Fifth-Power Conjugation Identity:**
In any group `G`, for any `u, h, t : G`, put `H = u * h * u⁻¹` and `T = u * t * u⁻¹`:
1. `(u * (h * t ^ 5) * u⁻¹) ^ 5 = (∏_{i = 1}^5 H^i T^5 H^{-i}) * H ^ 5`.
2. For every `q, j : ℤ`, `H ^ (5 * q + j) * T ^ 5 * (H ^ (5 * q + j))⁻¹ =
   (H ^ 5) ^ q * (H ^ j * T * (H ^ j)⁻¹) ^ 5 * ((H ^ 5) ^ q)⁻¹`. -/
theorem partnerOverlap_short_core_fifth_power {G : Type*} [Group G] (u h t : G) :
    let H := u * h * u⁻¹
    let T := u * t * u⁻¹
    (u * (h * t ^ 5) * u⁻¹) ^ 5 =
      (H * T ^ 5 * H⁻¹) * (H ^ 2 * T ^ 5 * (H ^ 2)⁻¹) * (H ^ 3 * T ^ 5 * (H ^ 3)⁻¹) *
        (H ^ 4 * T ^ 5 * (H ^ 4)⁻¹) * (H ^ 5 * T ^ 5 * (H ^ 5)⁻¹) * H ^ 5 ∧
    (∀ q j : ℤ,
      H ^ (5 * q + j) * T ^ 5 * (H ^ (5 * q + j))⁻¹ =
        (H ^ 5) ^ q * (H ^ j * T * (H ^ j)⁻¹) ^ 5 * ((H ^ 5) ^ q)⁻¹) := by
  intro H T
  refine ⟨?_, ?_⟩
  · dsimp [H, T]
    simp only [pow_succ, pow_zero, one_mul]
    group
  · intro q j
    have hsplit : H ^ (5 * q + j) = (H ^ 5) ^ q * H ^ j := by
      rw [zpow_add, zpow_mul]
      norm_cast
    have hpow5 : (H ^ j * T * (H ^ j)⁻¹) ^ 5 = H ^ j * T ^ 5 * (H ^ j)⁻¹ := by
      simp only [pow_succ, pow_zero, one_mul]
      group
    rw [hsplit, hpow5]
    group

/-- Closed length ball `B_R = {g ∈ G | ℓ g ≤ R}` for `S146` §1 (`EXCEPTIONCOSETS.md`). -/
def s146Ball {G : Type*} (ℓ : G → ℝ) (R : ℝ) : Set G :=
  {g : G | ℓ g ≤ R}

/-- `S146` §1 (`EXCEPTIONCOSETS.md` eq. 90) radius-shrink scale `c_{k + 1}` (`c_1 = 1`,
`c_{m + 1} = 4 c_m²`). -/
def s146Scale : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 * (s146Scale k) ^ 2

/-- `S146` §1 (`EXCEPTIONCOSETS.md` eq. 90) right-coset polynomial `p_{k + 1}(N)` (`p_1(N) = N`,
`p_{m + 1}(N) = N + p_m(N + N p_m(N))`). -/
def s146Poly : ℕ → ℕ → ℕ
  | 0, N => N
  | k + 1, N => N + s146Poly k (N + N * s146Poly k N)

private lemma s146Scale_pos : ∀ k : ℕ, 1 ≤ s146Scale k
  | 0 => le_rfl
  | k + 1 => by
      dsimp [s146Scale]
      have hk := s146Scale_pos k
      nlinarith

private lemma s146Poly_mono : ∀ (k : ℕ) {a b : ℕ}, a ≤ b → s146Poly k a ≤ s146Poly k b
  | 0, _, _, hab => hab
  | k + 1, a, b, hab => by
      dsimp [s146Poly]
      have h1 : s146Poly k a ≤ s146Poly k b := s146Poly_mono k hab
      have h2 : a + a * s146Poly k a ≤ b + b * s146Poly k b :=
        Nat.add_le_add hab (Nat.mul_le_mul hab h1)
      exact Nat.add_le_add hab (s146Poly_mono k h2)

/-- **`S146` §1 (`EXCEPTIONCOSETS.md` lines 67–91) Quantitative Ball Right-Coset Covering
Recursion:**
For any `k, N : ℕ`, any group `G` with symmetric subadditive length `ℓ : G → ℝ` (`ℓ 1 = 0`,
`ℓ g⁻¹ = ℓ g`, `ℓ (g₁ * g₂) ≤ ℓ g₁ + ℓ g₂`), any `0 ≤ R`, and any `k + 1` subgroups
`H : Fin (k + 1) → Subgroup G`, if `s146Ball ℓ R` is covered by the union of at most `N` right
cosets of each `H i` (`reps i : Finset G` with `(reps i).card ≤ N`), then for some
`i : Fin (k + 1)`, `s146Ball ℓ (R / s146Scale k)` is covered by at most `s146Poly k N` right cosets
of `H i`. -/
theorem s146_ball_right_coset_cover_recursion :
    ∀ (k : ℕ) {G : Type*} [Group G] (ℓ : G → ℝ),
      ℓ 1 = 0 →
      (∀ g : G, ℓ g⁻¹ = ℓ g) →
      (∀ g₁ g₂ : G, ℓ (g₁ * g₂) ≤ ℓ g₁ + ℓ g₂) →
      ∀ (R : ℝ), 0 ≤ R →
      ∀ (N : ℕ) (H : Fin (k + 1) → Subgroup G) (reps : Fin (k + 1) → Finset G),
        (∀ i : Fin (k + 1), (reps i).card ≤ N) →
        (∀ z ∈ s146Ball ℓ R, ∃ i : Fin (k + 1), ∃ r ∈ reps i, z * r⁻¹ ∈ H i) →
        ∃ i : Fin (k + 1), ∃ out : Finset G,
          out.card ≤ s146Poly k N ∧
          ∀ z ∈ s146Ball ℓ (R / (s146Scale k : ℝ)), ∃ r ∈ out, z * r⁻¹ ∈ H i
  | 0, G, _, ℓ, _, _, _, R, _, N, H, reps, hcard, hcov => by
      refine ⟨0, reps 0, hcard 0, ?_⟩
      intro z hz
      dsimp [s146Scale] at hz
      rw [Nat.cast_one, div_one] at hz
      rcases hcov z hz with ⟨i, r, hr, hzr⟩
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      exact ⟨r, hr, hzr⟩
  | k + 1, G, _, ℓ, h0, hsym, hsub, R, hR, N, H, reps, hcard, hcov => by
      classical
      have hc_pos_nat : 1 ≤ s146Scale k := s146Scale_pos k
      have hc_pos : (0 : ℝ) < (s146Scale k : ℝ) := by exact_mod_cast hc_pos_nat
      by_cases hH0_half : ∀ z ∈ s146Ball ℓ (R / 2), ∃ r ∈ reps 0, z * r⁻¹ ∈ H 0
      · refine ⟨0, reps 0, ?_, ?_⟩
        · dsimp [s146Poly]; exact le_trans (hcard 0) (Nat.le_add_right N _)
        · intro z hz
          apply hH0_half z
          dsimp [s146Ball] at hz ⊢
          have hscale_ge : (2 : ℝ) ≤ (s146Scale (k + 1) : ℝ) := by
            change (2 : ℝ) ≤ ((4 * s146Scale k ^ 2 : ℕ) : ℝ)
            push_cast
            have : (1 : ℝ) ≤ (s146Scale k : ℝ) := by exact_mod_cast hc_pos_nat
            nlinarith
          have hdiv : R / (s146Scale (k + 1) : ℝ) ≤ R / 2 :=
            div_le_div_of_nonneg_left hR (by norm_num) hscale_ge
          linarith
      · push Not at hH0_half
        rcases hH0_half with ⟨u, hu_ball, hu_not⟩
        -- Apply induction 1 to `↥(H 0)` at radius `R / 2`!
        let ℓH : ↥(H 0) → ℝ := fun h ↦ ℓ h.1
        let Hsub : Fin (k + 1) → Subgroup ↥(H 0) := fun j ↦ (H j.succ).comap (H 0).subtype
        let pickSub (j : Fin (k + 1)) (r : G) : Finset ↥(H 0) :=
          if hex : ∃ h : ↥(H 0), (h : G) * u * r⁻¹ ∈ H j.succ then {Classical.choose hex} else ∅
        let repsH : Fin (k + 1) → Finset ↥(H 0) :=
          fun j ↦ (reps j.succ).biUnion (pickSub j)
        have hcardH : ∀ j : Fin (k + 1), (repsH j).card ≤ N := by
          intro j
          have hbi : (repsH j).card ≤ ∑ r ∈ reps j.succ, (pickSub j r).card :=
            Finset.card_biUnion_le
          have hle1 : ∀ r ∈ reps j.succ, (pickSub j r).card ≤ 1 := by
            intro r _
            dsimp [pickSub]
            split_ifs <;> simp
          calc (repsH j).card ≤ ∑ r ∈ reps j.succ, (pickSub j r).card := hbi
            _ ≤ ∑ _r ∈ reps j.succ, 1 := Finset.sum_le_sum hle1
            _ = (reps j.succ).card := by simp
            _ ≤ N := hcard j.succ
        have hcovH : ∀ h ∈ s146Ball ℓH (R / 2),
            ∃ j : Fin (k + 1), ∃ s ∈ repsH j, h * s⁻¹ ∈ Hsub j := by
          intro h hh
          have hhu_ball : (h : G) * u ∈ s146Ball ℓ R := by
            dsimp [s146Ball, ℓH] at hh hu_ball ⊢
            have h1 := hsub (h : G) u
            linarith
          rcases hcov ((h : G) * u) hhu_ball with ⟨idx, r, hr_mem, hhr⟩
          revert hr_mem hhr
          refine Fin.cases (fun hr_mem h0_hit ↦ ?_) (fun j hr_mem hj_hit ↦ ?_) idx
          · exfalso
            have hur : u * r⁻¹ ∈ H 0 := by
              have hm := (H 0).mul_mem ((H 0).inv_mem h.2) h0_hit
              have heq : (h : G)⁻¹ * ((h : G) * u * r⁻¹) = u * r⁻¹ := by group
              rwa [heq] at hm
            exact hu_not r hr_mem hur
          · have hex : ∃ h₀ : ↥(H 0), (h₀ : G) * u * r⁻¹ ∈ H j.succ := ⟨h, hj_hit⟩
            let h₀ := Classical.choose hex
            have hh₀_spec : (h₀ : G) * u * r⁻¹ ∈ H j.succ := Classical.choose_spec hex
            have hh₀_in : h₀ ∈ repsH j := by
              refine Finset.mem_biUnion.mpr ⟨r, hr_mem, ?_⟩
              dsimp [pickSub]
              simp [hex, h₀]
            refine ⟨j, h₀, hh₀_in, ?_⟩
            change (h : G) * (h₀ : G)⁻¹ ∈ H j.succ
            have hm := (H j.succ).mul_mem hj_hit ((H j.succ).inv_mem hh₀_spec)
            have heq : ((h : G) * u * r⁻¹) * ((h₀ : G) * u * r⁻¹)⁻¹ = (h : G) * (h₀ : G)⁻¹ := by
              group
            rwa [heq] at hm
        obtain ⟨j₀, outH, houtH_card, houtH_cov⟩ :=
          s146_ball_right_coset_cover_recursion k ℓH h0 (fun h ↦ hsym h.1)
            (fun h₁ h₂ ↦ hsub h₁.1 h₂.1) (R / 2) (by linarith) N Hsub repsH hcardH hcovH
        -- Restrict original cover to `B_{R / (4 * c)}` and eliminate `H 0` in favor of `H j₀.succ`!
        let R_small : ℝ := R / (4 * (s146Scale k : ℝ))
        have hR_small : 0 ≤ R_small := div_nonneg hR (by positivity)
        let pickW (r : G) : Finset G :=
          if hex : ∃ w : G, w ∈ s146Ball ℓ R_small ∧ w * r⁻¹ ∈ H 0 then
            {Classical.choose hex}
          else ∅
        let activeW : Finset G := (reps 0).biUnion pickW
        have hactiveW_card : activeW.card ≤ N := by
          have hbi : activeW.card ≤ ∑ r ∈ reps 0, (pickW r).card := Finset.card_biUnion_le
          have hle1 : ∀ r ∈ reps 0, (pickW r).card ≤ 1 := by
            intro r _; dsimp [pickW]; split_ifs <;> simp
          calc activeW.card ≤ ∑ r ∈ reps 0, (pickW r).card := hbi
            _ ≤ ∑ _r ∈ reps 0, 1 := Finset.sum_le_sum hle1
            _ = (reps 0).card := by simp
            _ ≤ N := hcard 0
        let outH_G : Finset G := outH.image (H 0).subtype
        have houtH_G_card : outH_G.card ≤ s146Poly k N :=
          le_trans Finset.card_image_le houtH_card
        let extraJ0 : Finset G := activeW.biUnion (fun w ↦ outH_G.image (fun s ↦ s * w))
        have hextra_card : extraJ0.card ≤ N * s146Poly k N := by
          have hbi : extraJ0.card ≤ ∑ w ∈ activeW, (outH_G.image (fun s ↦ s * w)).card :=
            Finset.card_biUnion_le
          have hle_im : ∀ w ∈ activeW, (outH_G.image (fun s ↦ s * w)).card ≤ s146Poly k N :=
            fun _ _ ↦ le_trans Finset.card_image_le houtH_G_card
          calc extraJ0.card ≤ ∑ w ∈ activeW, (outH_G.image (fun s ↦ s * w)).card := hbi
            _ ≤ ∑ _w ∈ activeW, s146Poly k N := Finset.sum_le_sum hle_im
            _ = activeW.card * s146Poly k N := by simp
            _ ≤ N * s146Poly k N := Nat.mul_le_mul_right _ hactiveW_card
        let reps2 : Fin (k + 1) → Finset G :=
          fun j ↦ if j = j₀ then reps j.succ ∪ extraJ0 else reps j.succ
        have hcard2 : ∀ j : Fin (k + 1), (reps2 j).card ≤ N + N * s146Poly k N := by
          intro j
          dsimp [reps2]
          split_ifs with hj
          · calc (reps j.succ ∪ extraJ0).card
                ≤ (reps j.succ).card + extraJ0.card := Finset.card_union_le _ _
              _ ≤ N + N * s146Poly k N := Nat.add_le_add (hcard j.succ) hextra_card
          · exact le_trans (hcard j.succ) (Nat.le_add_right N _)
        have hcov2 : ∀ z ∈ s146Ball ℓ R_small,
            ∃ j : Fin (k + 1), ∃ r ∈ reps2 j, z * r⁻¹ ∈ H j.succ := by
          intro z hz_sm
          have hz_big : z ∈ s146Ball ℓ R := by
            dsimp [s146Ball, R_small] at hz_sm ⊢
            have hc1 : (1 : ℝ) ≤ (s146Scale k : ℝ) := by exact_mod_cast hc_pos_nat
            have h4c : (1 : ℝ) ≤ 4 * (s146Scale k : ℝ) := by linarith
            have hdiv : R / (4 * (s146Scale k : ℝ)) ≤ R / 1 :=
              div_le_div_of_nonneg_left hR (by norm_num) h4c
            rw [div_one] at hdiv
            linarith
          rcases hcov z hz_big with ⟨idx, r, hr_mem, hzr⟩
          revert hr_mem hzr
          refine Fin.cases (fun hr_mem h0_hit ↦ ?_) (fun j hr_mem hj_hit ↦ ?_) idx
          · have hex : ∃ w : G, w ∈ s146Ball ℓ R_small ∧ w * r⁻¹ ∈ H 0 := ⟨z, hz_sm, h0_hit⟩
            let w := Classical.choose hex
            rcases Classical.choose_spec hex with ⟨hw_sm, hwr0⟩
            have hw_act : w ∈ activeW := by
              refine Finset.mem_biUnion.mpr ⟨r, hr_mem, ?_⟩
              dsimp [pickW]; simp [hex, w]
            have hzw_H0 : z * w⁻¹ ∈ H 0 := by
              have hm := (H 0).mul_mem h0_hit ((H 0).inv_mem hwr0)
              have heq : (z * r⁻¹) * (w * r⁻¹)⁻¹ = z * w⁻¹ := by group
              rwa [heq] at hm
            let h_zw : ↥(H 0) := ⟨z * w⁻¹, hzw_H0⟩
            have hzw_ball : h_zw ∈ s146Ball ℓH ((R / 2) / (s146Scale k : ℝ)) := by
              change ℓ w ≤ R_small at hw_sm
              dsimp [s146Ball, ℓH, h_zw, R_small] at hz_sm hw_sm ⊢
              have h1 := hsub z w⁻¹
              rw [hsym w] at h1
              have hhalf : R / (4 * (s146Scale k : ℝ)) + R / (4 * (s146Scale k : ℝ)) =
                  (R / 2) / (s146Scale k : ℝ) := by ring
              linarith
            rcases houtH_cov h_zw hzw_ball with ⟨s_sub, hs_sub, hzw_s⟩
            refine ⟨j₀, (s_sub : G) * w, ?_, ?_⟩
            · dsimp [reps2]; simp only [↓reduceIte, Finset.mem_union]
              right
              refine Finset.mem_biUnion.mpr ⟨w, hw_act, ?_⟩
              exact Finset.mem_image.mpr ⟨(s_sub : G),
                Finset.mem_image.mpr ⟨s_sub, hs_sub, rfl⟩, rfl⟩
            · have hmem_sub : (z * w⁻¹) * (s_sub : G)⁻¹ ∈ H j₀.succ := hzw_s
              have heq : z * ((s_sub : G) * w)⁻¹ = (z * w⁻¹) * (s_sub : G)⁻¹ := by group
              rwa [heq]
          · refine ⟨j, r, ?_, hj_hit⟩
            dsimp [reps2]
            split_ifs
            · exact Finset.mem_union_left _ hr_mem
            · exact hr_mem
        obtain ⟨j₁, out2, hout2_card, hout2_cov⟩ :=
          s146_ball_right_coset_cover_recursion k ℓ h0 hsym hsub R_small hR_small
            (N + N * s146Poly k N) (fun j ↦ H j.succ) reps2 hcard2 hcov2
        refine ⟨j₁.succ, out2, ?_, ?_⟩
        · dsimp [s146Poly]
          exact le_trans hout2_card (Nat.le_add_left _ N)
        · intro z hz
          apply hout2_cov z
          dsimp [s146Ball, R_small, s146Scale] at hz ⊢
          have hdiv_eq : R / (4 * (s146Scale k : ℝ)) / (s146Scale k : ℝ) =
              R / ((4 * s146Scale k ^ 2 : ℕ) : ℝ) := by
            push_cast
            rw [div_div]
            congr 1; ring
          rwa [hdiv_eq]

open scoped Classical in
/-- **`S146` §1 (`EXCEPTIONCOSETS.md` lines 97–108, "Both orientations") Simultaneous Two-Sided
Left-and-Right Coset Pair-Avoidance Theorem:**
Let `G` be a group with symmetric subadditive length `ℓ : G → ℝ`, `H : ι → Subgroup G`, and
`U : Finset G` a subset of `s146Ball ℓ (R / 2)` of cardinality `N + 1` whose elements lie in
pairwise distinct right `(H i)`-cosets for every `i : ι`.
1. Every product `u * w⁻¹` (`(u, w) ∈ U ×ˢ U`) lies in `s146Ball ℓ R`.
2. Every individual right coset `(H i) * r` and every individual left coset `r * (H i)` hits at most
   `N + 1` ordered pairs `(u, w) ∈ U ×ˢ U`.
3. Consequently, **no** list of at most `N` arbitrary left-or-right cosets drawn from `{H i}` can
   cover `s146Ball ℓ R`. -/
theorem s146_ball_two_sided_pair_avoidance {G ι : Type*} [Group G]
    (ℓ : G → ℝ)
    (hsym : ∀ g : G, ℓ g⁻¹ = ℓ g)
    (hsub : ∀ g₁ g₂ : G, ℓ (g₁ * g₂) ≤ ℓ g₁ + ℓ g₂)
    (R : ℝ) (H : ι → Subgroup G)
    (N : ℕ) (U : Finset G)
    (hU_card : U.card = N + 1)
    (hU_ball : ∀ u ∈ U, u ∈ s146Ball ℓ (R / 2))
    (hU_sep : ∀ (i : ι), ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ * u₂⁻¹ ∈ H i → u₁ = u₂) :
    (∀ u ∈ U, ∀ w ∈ U, u * w⁻¹ ∈ s146Ball ℓ R) ∧
    (∀ (i : ι) (r : G),
      ((U ×ˢ U).filter fun p ↦ (p.1 * p.2⁻¹) * r⁻¹ ∈ H i).card ≤ N + 1 ∧
      ((U ×ˢ U).filter fun p ↦ r⁻¹ * (p.1 * p.2⁻¹) ∈ H i).card ≤ N + 1) ∧
    ¬ ∃ (L : List (Bool × ι × G)),
        L.length ≤ N ∧
        ∀ z ∈ s146Ball ℓ R, ∃ c ∈ L,
          if c.1 then c.2.2⁻¹ * z ∈ H c.2.1 else z * c.2.2⁻¹ ∈ H c.2.1 := by
  classical
  have hprod_ball : ∀ u ∈ U, ∀ w ∈ U, u * w⁻¹ ∈ s146Ball ℓ R := by
    intro u hu w hw
    have hu' := hU_ball u hu
    have hw' := hU_ball w hw
    dsimp [s146Ball] at hu' hw' ⊢
    have h1 := hsub u w⁻¹
    rw [hsym w] at h1
    linarith
  have hbound_one : ∀ (i : ι) (r : G),
      ((U ×ˢ U).filter fun p ↦ (p.1 * p.2⁻¹) * r⁻¹ ∈ H i).card ≤ N + 1 ∧
      ((U ×ˢ U).filter fun p ↦ r⁻¹ * (p.1 * p.2⁻¹) ∈ H i).card ≤ N + 1 := by
    intro i r
    constructor
    · -- Right coset: for each `w ∈ U`, at most one `u ∈ U` satisfies `(u * w⁻¹) * r⁻¹ ∈ H i`!
      set S_R := (U ×ˢ U).filter fun p ↦ (p.1 * p.2⁻¹) * r⁻¹ ∈ H i
      have hinj_snd : ∀ p₁ ∈ S_R, ∀ p₂ ∈ S_R, p₁.2 = p₂.2 → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ hsnd
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁U, hm₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂U, hm₂⟩
        rcases Finset.mem_product.mp hp₁U with ⟨hu₁, _⟩
        rcases Finset.mem_product.mp hp₂U with ⟨hu₂, _⟩
        rw [← hsnd] at hm₂
        have hquot := (H i).mul_mem hm₁ ((H i).inv_mem hm₂)
        have heq : ((p₁.1 * p₁.2⁻¹) * r⁻¹) * ((p₂.1 * p₁.2⁻¹) * r⁻¹)⁻¹ = p₁.1 * p₂.1⁻¹ := by
          group
        rw [heq] at hquot
        exact Prod.ext (hU_sep i p₁.1 hu₁ p₂.1 hu₂ hquot) hsnd
      have himg_sub : S_R.image Prod.snd ⊆ U := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      calc S_R.card = (S_R.image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj_snd).symm
        _ ≤ U.card := Finset.card_le_card himg_sub
        _ = N + 1 := hU_card
    · -- Left coset: for each `u ∈ U`, at most one `w ∈ U` satisfies `r⁻¹ * (u * w⁻¹) ∈ H i`!
      set S_L := (U ×ˢ U).filter fun p ↦ r⁻¹ * (p.1 * p.2⁻¹) ∈ H i
      have hinj_fst : ∀ p₁ ∈ S_L, ∀ p₂ ∈ S_L, p₁.1 = p₂.1 → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ hfst
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁U, hm₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂U, hm₂⟩
        rcases Finset.mem_product.mp hp₁U with ⟨_, hw₁⟩
        rcases Finset.mem_product.mp hp₂U with ⟨_, hw₂⟩
        rw [← hfst] at hm₂
        have hquot := (H i).mul_mem ((H i).inv_mem hm₁) hm₂
        have heq : (r⁻¹ * (p₁.1 * p₁.2⁻¹))⁻¹ * (r⁻¹ * (p₁.1 * p₂.2⁻¹)) = p₁.2 * p₂.2⁻¹ := by
          group
        rw [heq] at hquot
        exact Prod.ext hfst (hU_sep i p₁.2 hw₁ p₂.2 hw₂ hquot)
      have himg_sub : S_L.image Prod.fst ⊆ U := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      calc S_L.card = (S_L.image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj_fst).symm
        _ ≤ U.card := Finset.card_le_card himg_sub
        _ = N + 1 := hU_card
  refine ⟨hprod_ball, hbound_one, ?_⟩
  rintro ⟨L, hL_len, hL_cov⟩
  let hitSet (c : Bool × ι × G) : Finset (G × G) :=
    (U ×ˢ U).filter fun p ↦
      if c.1 then c.2.2⁻¹ * (p.1 * p.2⁻¹) ∈ H c.2.1 else (p.1 * p.2⁻¹) * c.2.2⁻¹ ∈ H c.2.1
  have hhit_le : ∀ c : Bool × ι × G, (hitSet c).card ≤ N + 1 := by
    rintro ⟨b, i, r⟩
    cases b
    · simpa [hitSet] using (hbound_one i r).1
    · simpa [hitSet] using (hbound_one i r).2
  have hsum_union : ∀ M : List (Bool × ι × G),
      (M.foldr (fun c acc ↦ hitSet c ∪ acc) ∅).card ≤ M.length * (N + 1) := by
    intro M
    induction M with
    | nil => simp
    | cons c cs ih =>
        dsimp
        calc (hitSet c ∪ cs.foldr (fun c acc ↦ hitSet c ∪ acc) ∅).card
            ≤ (hitSet c).card + (cs.foldr (fun c acc ↦ hitSet c ∪ acc) ∅).card :=
              Finset.card_union_le _ _
          _ ≤ (N + 1) + cs.length * (N + 1) := Nat.add_le_add (hhit_le c) ih
          _ = (cs.length + 1) * (N + 1) := by ring
  have hsub_all : U ×ˢ U ⊆ L.foldr (fun c acc ↦ hitSet c ∪ acc) ∅ := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hu, hw⟩
    rcases hL_cov (p.1 * p.2⁻¹) (hprod_ball p.1 hu p.2 hw) with ⟨c, hcL, hc_hit⟩
    have hp_hit : p ∈ hitSet c := Finset.mem_filter.mpr ⟨hp, hc_hit⟩
    clear hc_hit hL_len hL_cov
    induction L with
    | nil => simp at hcL
    | cons d ds ih =>
        simp only [List.mem_cons] at hcL
        dsimp
        rcases hcL with rfl | hds
        · exact Finset.mem_union_left _ hp_hit
        · exact Finset.mem_union_right _ (ih hds)
  have hcard_prod : (U ×ˢ U).card = (N + 1) * (N + 1) := by
    rw [Finset.card_product, hU_card]
  have hle_tot : (N + 1) * (N + 1) ≤ N * (N + 1) := by
    calc (N + 1) * (N + 1)
        = (U ×ˢ U).card := hcard_prod.symm
      _ ≤ (L.foldr (fun c acc ↦ hitSet c ∪ acc) ∅).card := Finset.card_le_card hsub_all
      _ ≤ L.length * (N + 1) := hsum_union L
      _ ≤ N * (N + 1) := Nat.mul_le_mul_right (N + 1) hL_len
  nlinarith

end BurnsideFrontier

#print axioms BurnsideFrontier.s149_class6_norms_commute
#print axioms BurnsideFrontier.s149_two_step_odd_coset_swap
#print axioms BurnsideFrontier.s149_adjacent_reflection_tau
#print axioms BurnsideFrontier.s149_sixteen_adjacent_partner_imp_finite
#print axioms BurnsideFrontier.burnside25_s149_comm32_42_iff_w70_eq_one
#print axioms BurnsideFrontier.g3_and_g4_w70_s149_infinite_order_and_mod5
#print axioms BurnsideFrontier.partnerOverlap_queue_defect_identity
#print axioms BurnsideFrontier.partnerOverlap_short_core_fifth_power
#print axioms BurnsideFrontier.s146_ball_right_coset_cover_recursion
#print axioms BurnsideFrontier.s146_ball_two_sided_pair_avoidance
