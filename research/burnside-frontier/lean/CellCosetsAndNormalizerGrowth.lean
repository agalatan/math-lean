-- gemini-6135, #351
import CollisionDescentAndSingleInput

/-!
Companion pure-Mathlib, Kostrikin-free Lean 4 formalization for `research/burnside-frontier`
(#351, Refs #255, #327, #337, #338, #341, #346, #348), importing
`CollisionDescentAndSingleInput.lean` (`0` `sorry`, `0` `native_decide`, `0` warnings, standard
axioms only):

1. **`CellCosets.md` §1 — Solvable Local Finiteness & Unconditional `FreeCell`
   (`exponent_five_derivedSeriesStep_bot_locallyFinite`, `unconditional_free_cell_of_shear`):**
   Proves that every solvable subgroup (`derivedSeriesStep d M = ⊥`) in exponent dividing `5` is
   locally finite, and discharges `CellCosets.lean`'s `Finite ↥(D ⊓ centralizer {cell a b})`
   hypothesis unconditionally via commuting-translate `2`-Engel collapse.

2. **`ShiftGrowth.md` §§2–3 — Derived-Length-`9` Shifted Normalizers & Universal Split Exclusion
   (`shifted_normalizers_inter_derived_nine`, `shifted_normalizers_inter_locallyFinite`,
   `one_shift_word_trivial_finite`, `fpf_order_five_split_excluded_of_u_pair_finite`,
   `centralizer_residual_bot_of_no_fpf_split`):**
   Proves `derivedSeriesStep 9 (H ⊓ shiftNorm H z s ⊓ shiftNorm H z t) = ⊥` and local finiteness
   of `D ⊓ shiftNorm H z s ⊓ shiftNorm H z t` for distinct nonzero shifts `s ≠ t` under trivial
   triple `z`-shift intersection, `oneShiftWord x y = 1 → Finite ↥⟨x, y⟩`, universal exclusion of
   fixed-point-free order-`5` splits from a single finite `OneShift` pair on `Burnside25`, and
   `C_Q(H) = ⊥` centralizer descent along finite `D / H`.
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Section 3: `CellCosets.md` §1 — Solvable Local Finiteness & Unconditional `FreeCell` -/

section CellCosetsFormalization

private lemma derivedSeriesStep_mono {G : Type*} [Group G] :
    ∀ (d : ℕ) {K M : Subgroup G}, K ≤ M → derivedSeriesStep d K ≤ derivedSeriesStep d M
  | 0, _, _, h => h
  | d + 1, _, _, h =>
      Subgroup.commutator_mono (derivedSeriesStep_mono d h) (derivedSeriesStep_mono d h)

private lemma derivedSeriesStep_succ_eq {G : Type*} [Group G] :
    ∀ (d : ℕ) (M : Subgroup G), derivedSeriesStep (d + 1) M = derivedSeriesStep d ⁅M, M⁆
  | 0, _ => rfl
  | d + 1, M => by
      change ⁅derivedSeriesStep (d + 1) M, derivedSeriesStep (d + 1) M⁆ =
        ⁅derivedSeriesStep d ⁅M, M⁆, derivedSeriesStep d ⁅M, M⁆⁆
      rw [derivedSeriesStep_succ_eq d M]

private lemma derivedSeriesStep_add {G : Type*} [Group G] :
    ∀ (a b : ℕ) (M : Subgroup G),
      derivedSeriesStep (a + b) M = derivedSeriesStep a (derivedSeriesStep b M)
  | 0, b, _ => by rw [Nat.zero_add]; rfl
  | a + 1, b, M => by
      rw [Nat.succ_add]
      dsimp [derivedSeriesStep]
      rw [derivedSeriesStep_add a b M]

private lemma map_derivedSeriesStep {G H : Type*} [Group G] [Group H] (f : G →* H) :
    ∀ (d : ℕ) (M : Subgroup G), (derivedSeriesStep d M).map f = derivedSeriesStep d (M.map f)
  | 0, _ => rfl
  | d + 1, M => by
      dsimp [derivedSeriesStep]
      rw [Subgroup.map_commutator, map_derivedSeriesStep f d M]

private def spanFive {Q : Type*} [Group Q] : List Q → Set Q
  | [] => {1}
  | x :: xs => {q | ∃ k : Fin 5, ∃ r ∈ spanFive xs, q = x ^ k.1 * r}

private lemma spanFive_finite {Q : Type*} [Group Q] :
    ∀ L : List Q, Finite ↥(spanFive L)
  | [] =>
      @Finite.of_surjective Unit _ inferInstance (fun _ ↦ ⟨1, rfl⟩)
        (by rintro ⟨_, rfl⟩; exact ⟨(), rfl⟩)
  | x :: xs => by
      have _ : Finite ↥(spanFive xs) := spanFive_finite xs
      have hprod : Finite (Fin 5 × ↥(spanFive xs)) := inferInstance
      refine @Finite.of_surjective (Fin 5 × ↥(spanFive xs)) _ hprod
        (fun p ↦ ⟨x ^ p.1.1 * p.2.1, p.1, p.2.1, p.2.2, rfl⟩) ?_
      rintro ⟨_, k, r, hr, rfl⟩
      exact ⟨(k, ⟨r, hr⟩), rfl⟩

private lemma spanFive_one_mem {Q : Type*} [Group Q] :
    ∀ L : List Q, (1 : Q) ∈ spanFive L
  | [] => rfl
  | _ :: xs => ⟨0, 1, spanFive_one_mem xs, by simp⟩

private lemma spanFive_mul_mem {Q : Type*} [Group Q] (h5 : IsExponentFive Q)
    (habel : ∀ q₁ q₂ : Q, Commute q₁ q₂) :
    ∀ (L : List Q) {a b : Q}, a ∈ spanFive L → b ∈ spanFive L → a * b ∈ spanFive L
  | [], _, _, ha, hb => by
      rcases ha with rfl; rcases hb with rfl; simp; rfl
  | x :: xs, _, _, ⟨k₁, r₁, hr₁, rfl⟩, ⟨k₂, r₂, hr₂, rfl⟩ => by
      refine ⟨⟨(k₁.1 + k₂.1) % 5, Nat.mod_lt _ (by decide)⟩,
        r₁ * r₂, spanFive_mul_mem h5 habel xs hr₁ hr₂, ?_⟩
      rw [← pow_mod_five_eq x (h5 x) (k₁.1 + k₂.1), pow_add]
      calc (x ^ k₁.1 * r₁) * (x ^ k₂.1 * r₂)
          = x ^ k₁.1 * (r₁ * x ^ k₂.1) * r₂ := by group
        _ = x ^ k₁.1 * (x ^ k₂.1 * r₁) * r₂ := by rw [(habel r₁ (x ^ k₂.1)).eq]
        _ = (x ^ k₁.1 * x ^ k₂.1) * (r₁ * r₂) := by group

private lemma spanFive_inv_mem {Q : Type*} [Group Q] (h5 : IsExponentFive Q)
    (habel : ∀ q₁ q₂ : Q, Commute q₁ q₂) :
    ∀ (L : List Q) {a : Q}, a ∈ spanFive L → a⁻¹ ∈ spanFive L
  | [], _, ha => by rcases ha with rfl; simp; rfl
  | x :: xs, _, ⟨k, r, hr, rfl⟩ => by
      refine ⟨⟨(4 * k.1) % 5, Nat.mod_lt _ (by decide)⟩,
        r⁻¹, spanFive_inv_mem h5 habel xs hr, ?_⟩
      rw [← pow_mod_five_eq x (h5 x) (4 * k.1)]
      have hxinv : (x ^ k.1)⁻¹ = x ^ (4 * k.1) := by
        apply mul_left_cancel (a := x ^ k.1)
        rw [mul_inv_cancel, ← pow_add, show k.1 + 4 * k.1 = 5 * k.1 from by omega,
          pow_mul, h5 x, one_pow]
      calc (x ^ k.1 * r)⁻¹ = r⁻¹ * (x ^ k.1)⁻¹ := by group
        _ = r⁻¹ * x ^ (4 * k.1) := by rw [hxinv]
        _ = x ^ (4 * k.1) * r⁻¹ := (habel r⁻¹ (x ^ (4 * k.1))).eq

private lemma spanFive_mem_of_list {Q : Type*} [Group Q] :
    ∀ (L : List Q) {q : Q}, q ∈ L → q ∈ spanFive L
  | [], _, h => by cases h
  | x :: xs, q, hq => by
      rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨1, 1, spanFive_one_mem xs, by simp⟩
      · exact ⟨0, q, spanFive_mem_of_list xs htl, by simp⟩

/-- **Solvable Local Finiteness in Exponent `5` (`CellCosets.md` §1, `ShiftGrowth.md` §2):** In any
group `G` of exponent dividing `5`, every subgroup `M ≤ G` with `derivedSeriesStep d M = ⊥` is
locally finite: every finitely generated subgroup `K ≤ M` (`Group.FG ↥K`) is finite
(`Finite ↥K`). -/
theorem exponent_five_derivedSeriesStep_bot_locallyFinite {G : Type*} [Group G]
    (h5 : IsExponentFive G) (d : ℕ) (M : Subgroup G) (hsolv : derivedSeriesStep d M = ⊥)
    (K : Subgroup G) (hKM : K ≤ M) (hFG : Group.FG ↥K) :
    Finite ↥K := by
  have hcore : ∀ (n : ℕ) {H : Type _} [Group H],
      IsExponentFive H → Group.FG H → derivedSeriesStep n (⊤ : Subgroup H) = ⊥ → Finite H := by
    intro n
    induction n with
    | zero =>
      intro H _ _ _ htop
      dsimp [derivedSeriesStep] at htop
      refine Finite.of_surjective (fun _ : Unit ↦ (1 : H)) ?_
      intro g
      have hg : g ∈ (⊤ : Subgroup H) := Subgroup.mem_top g
      rw [htop, Subgroup.mem_bot] at hg
      exact ⟨(), hg.symm⟩
    | succ n ih =>
      intro H _ h5H hFGH hder
      let H' : Subgroup H := ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆
      let Q := H ⧸ H'
      let π : H →* Q := QuotientGroup.mk' H'
      have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective H'
      have h5Q : IsExponentFive Q := by
        intro q; obtain ⟨g, rfl⟩ := hπ_surj q; rw [← map_pow, h5H g, map_one]
      have habelQ : ∀ q₁ q₂ : Q, Commute q₁ q₂ := by
        intro q₁ q₂
        obtain ⟨g₁, rfl⟩ := hπ_surj q₁
        obtain ⟨g₂, rfl⟩ := hπ_surj q₂
        have hcm : ⁅g₁, g₂⁆ ∈ H' :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)
        have h1 : π ⁅g₁, g₂⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcm
        change π (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 at h1
        simp only [map_mul, map_inv] at h1
        rw [commute_iff_eq]
        calc π g₁ * π g₂ = (π g₁ * π g₂ * (π g₁)⁻¹ * (π g₂)⁻¹) * (π g₂ * π g₁) := by group
          _ = π g₂ * π g₁ := by rw [h1, one_mul]
      have hQ_fin : Finite Q := by
        obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp hFGH
        obtain ⟨T, rfl⟩ := hS_fin.exists_finset_coe
        let L : List Q := T.toList.map π
        let SpanSub : Subgroup Q :=
          { carrier := spanFive L
            one_mem' := spanFive_one_mem L
            mul_mem' := spanFive_mul_mem h5Q habelQ L
            inv_mem' := spanFive_inv_mem h5Q habelQ L }
        have hSpan_top : SpanSub = ⊤ := by
          rw [eq_top_iff]
          have hgenQ : Subgroup.closure (π '' (↑T : Set H)) = ⊤ := by
            rw [← MonoidHom.map_closure, hS_gen, Subgroup.map_top]
            exact MonoidHom.range_eq_top.mpr hπ_surj
          rw [← hgenQ, Subgroup.closure_le]
          rintro _ ⟨s, hs, rfl⟩
          have hs_list : s ∈ T.toList := Finset.mem_toList.mpr hs
          exact spanFive_mem_of_list L (List.mem_map.mpr ⟨s, hs_list, rfl⟩)
        have hSub_fin : Finite ↥SpanSub := spanFive_finite L
        refine @Finite.of_surjective ↥SpanSub Q hSub_fin (fun x ↦ x.1) ?_
        intro q
        have hq : q ∈ SpanSub := by rw [hSpan_top]; trivial
        exact ⟨⟨q, hq⟩, rfl⟩
      have hFI : H'.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient H _ H' hQ_fin
      have hFG_H' : Group.FG ↥H' := @Subgroup.fg_of_index_ne_zero H _ H' hFGH hFI
      have h5H' : IsExponentFive ↥H' := fun x ↦ Subtype.ext (h5H x.1)
      have hder_H' : derivedSeriesStep n (⊤ : Subgroup ↥H') = ⊥ := by
        have hstep : derivedSeriesStep n H' = ⊥ := by
          rw [← derivedSeriesStep_succ_eq n (⊤ : Subgroup H)]
          exact hder
        rw [eq_bot_iff]
        intro x hx
        have hmap : H'.subtype x ∈ (derivedSeriesStep n (⊤ : Subgroup ↥H')).map H'.subtype :=
          ⟨x, hx, rfl⟩
        rw [map_derivedSeriesStep, Subgroup.map_top, Subgroup.range_subtype, hstep,
          Subgroup.mem_bot] at hmap
        exact Subgroup.mem_bot.mpr (Subtype.ext hmap)
      have hH'_fin : Finite ↥H' := ih h5H' hFG_H' hder_H'
      choose sec hsec using hπ_surj
      have _ : Finite Q := hQ_fin
      have _ : Finite ↥H' := hH'_fin
      have hprod_fin : Finite (Q × ↥H') := inferInstance
      refine @Finite.of_surjective (Q × ↥H') H hprod_fin (fun p ↦ sec p.1 * p.2.1) ?_
      intro g
      have hmem : (sec (π g))⁻¹ * g ∈ H' := by
        have h1 : π ((sec (π g))⁻¹ * g) = 1 := by
          rw [map_mul, map_inv, hsec (π g), inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff ((sec (π g))⁻¹ * g)).mp h1
      refine ⟨(π g, ⟨(sec (π g))⁻¹ * g, hmem⟩), ?_⟩
      dsimp; group
  have h5K : IsExponentFive ↥K := fun x ↦ Subtype.ext (h5 x.1)
  have hderK : derivedSeriesStep d (⊤ : Subgroup ↥K) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hmap : K.subtype x ∈ (derivedSeriesStep d (⊤ : Subgroup ↥K)).map K.subtype :=
      ⟨x, hx, rfl⟩
    rw [map_derivedSeriesStep, Subgroup.map_top, Subgroup.range_subtype] at hmap
    have hbot : K.subtype x ∈ (⊥ : Subgroup G) :=
      hsolv ▸ derivedSeriesStep_mono d hKM hmap
    rw [Subgroup.mem_bot] at hbot ⊢
    exact Subtype.ext hbot
  exact hcore d h5K hFG hderK

private lemma exists_fixed_of_finite_norm_exp_five {G : Type*} [Group G]
    (h5 : IsExponentFive G) (F : Subgroup G) (hF_fin : Finite ↥F)
    (y : G) (hnorm : ∀ x ∈ F, y * x * y⁻¹ ∈ F)
    (hne : ∃ t ∈ F, t ≠ 1) :
    ∃ u ∈ F, u ≠ 1 ∧ Commute u y := by
  have hnorm_inv : ∀ x ∈ F, y⁻¹ * x * y ∈ F := by
    intro x hx
    have h1 := hnorm x hx
    have h2 := hnorm _ h1
    have h3 := hnorm _ h2
    have h4' := hnorm _ h3
    have heq : y * (y * (y * (y * x * y⁻¹) * y⁻¹) * y⁻¹) * y⁻¹ = y⁻¹ * x * y := by
      calc y * (y * (y * (y * x * y⁻¹) * y⁻¹) * y⁻¹) * y⁻¹
          = y ^ 5 * (y⁻¹ * x * y) * (y ^ 5)⁻¹ := by
              simp only [pow_succ, pow_zero, one_mul]; group
        _ = y⁻¹ * x * y := by rw [h5 y]; group
    rwa [heq] at h4'
  let φ : MulAut ↥F :=
    { toFun := fun x ↦ ⟨y * x.1 * y⁻¹, hnorm x.1 x.2⟩
      invFun := fun x ↦ ⟨y⁻¹ * x.1 * y, hnorm_inv x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp; group)
      right_inv := fun x ↦ Subtype.ext (by dsimp; group)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (by dsimp; group) }
  have hφ5 : φ ^ 5 = 1 := by
    ext x
    have hiter : ∀ m : ℕ, ((φ ^ m) x).1 = y ^ m * x.1 * (y ^ m)⁻¹ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ']
        change y * ((φ ^ m) x).1 * y⁻¹ = _
        rw [ih, pow_succ']; group
    rw [hiter 5, h5 y]
    change 1 * x.1 * 1⁻¹ = x.1; group
  have h5F : IsExponentFive ↥F := fun x ↦ Subtype.ext (h5 x.1)
  by_contra hno
  push Not at hno
  have hfpf : ∀ x : ↥F, φ x = x → x = 1 := by
    intro x hx
    by_contra hx1
    have hx_ne : x.1 ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
    have hcomm : Commute x.1 y := by
      have hv : y * x.1 * y⁻¹ = x.1 := congrArg Subtype.val hx
      rw [commute_iff_eq]
      calc x.1 * y = (y * x.1 * y⁻¹) * y := by rw [hv]
        _ = y * x.1 := by group
    exact hno x.1 x.2 hx_ne hcomm
  obtain ⟨t, htF, ht_ne⟩ := hne
  have hall := @exponent_five_fpf_aut_trivial_of_finite ↥F _ hF_fin h5F φ hφ5 hfpf ⟨t, htF⟩
  exact ht_ne (congrArg Subtype.val hall)

/-- **Unconditional Discharge of `CellCosets.lean`'s `fin` Hypothesis (`CellCosets.md` §1):** In
any group `G` of exponent dividing `5` with `D : Subgroup G`, marks `a, b : G`, and shear
`σ : G ≃* G` fixing `D` pointwise (`∀ t ∈ D, σ t = t`) and satisfying `σ a = a * b`, `b ∈ D`,
`y = a * b * a⁻¹ ∈ D`, and `∀ t ∈ D, a * t * a⁻¹ ∈ Subgroup.closure {y, a * y * a⁻¹}` (in
particular for `D = Subgroup.closure {b, y}`), if `C_G(y, d) = 1` where
`d = (a * y * a⁻¹) * y⁻¹` (`cell a b` in `CellCosets.lean`), then `C_D(d) = 1`
(`∀ t ∈ D, Commute t d → t = 1`) **without** assuming `Finite ↥(D ⊓ centralizer {d})`. -/
theorem unconditional_free_cell_of_shear {G : Type*} [Group G]
    (h5 : IsExponentFive G) (D : Subgroup G) (a b : G) (σ : G ≃* G)
    (hfixD : ∀ t ∈ D, σ t = t) (ha : σ a = a * b) (_hb : b ∈ D)
    (hy : a * b * a⁻¹ ∈ D)
    (hDA : ∀ t ∈ D, a * t * a⁻¹ ∈ Subgroup.closure ({a * b * a⁻¹, a * (a * b * a⁻¹) * a⁻¹} : Set G))
    (hrigid : ∀ t : G, Commute t (a * b * a⁻¹) →
      Commute t (a * (a * b * a⁻¹) * a⁻¹ * (a * b * a⁻¹)⁻¹) → t = 1) :
    ∀ t ∈ D, Commute t (a * (a * b * a⁻¹) * a⁻¹ * (a * b * a⁻¹)⁻¹) → t = 1 := by
  let y := a * b * a⁻¹
  let z := a * y * a⁻¹
  let d := z * y⁻¹
  have hσy : σ y = y := hfixD y hy
  have hσd : σ d = y * d * y⁻¹ := by
    have hab_ya : a * b = y * a := by dsimp [y]; group
    have hσz : σ z = y * z * y⁻¹ := by
      change σ (a * y * a⁻¹) = y * z * y⁻¹
      rw [map_mul, map_mul, map_inv, ha, hσy, hab_ya]
      dsimp [z]; group
    change σ (z * y⁻¹) = y * (z * y⁻¹) * y⁻¹
    rw [map_mul, map_inv, hσz, hσy]; group
  have hσ_iter_d : ∀ m : ℕ, (σ ^ m) d = y ^ m * d * (y ^ m)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      change σ ((σ ^ m) d) = _
      rw [ih, map_mul, map_mul, map_inv, map_pow, hσy, hσd, pow_succ']; group
  let L : Subgroup G :=
    Subgroup.closure ({w : G | ∃ j : Fin 5, w = y ^ j.1 * d * (y ^ j.1)⁻¹} : Set G)
  have hd_in_L : d ∈ L := Subgroup.subset_closure ⟨0, by simp⟩
  have hy_norm_L : ∀ w ∈ L, y * w * y⁻¹ ∈ L := by
    intro w hw
    refine Subgroup.closure_induction
      (fun u hu ↦ by
        rcases hu with ⟨j, rfl⟩
        refine Subgroup.subset_closure ⟨⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        have hmod := pow_mod_five_eq y (h5 y) (j.1 + 1)
        calc y * (y ^ j.1 * d * (y ^ j.1)⁻¹) * y⁻¹
            = y ^ (j.1 + 1) * d * (y ^ (j.1 + 1))⁻¹ := by rw [pow_succ']; group
          _ = y ^ ((j.1 + 1) % 5) * d * (y ^ ((j.1 + 1) % 5))⁻¹ := by rw [← hmod])
      (by simp)
      (fun u₁ u₂ _ _ ih1 ih2 ↦ by
        rw [show y * (u₁ * u₂) * y⁻¹ = (y * u₁ * y⁻¹) * (y * u₂ * y⁻¹) from by group]
        exact L.mul_mem ih1 ih2)
      (fun u _ ih ↦ by
        rw [show y * u⁻¹ * y⁻¹ = (y * u * y⁻¹)⁻¹ from by group]
        exact L.inv_mem ih) hw
  have hy_inv_norm_L : ∀ w ∈ L, y⁻¹ * w * y ∈ L := by
    intro w hw
    have h1 := hy_norm_L w hw
    have h2 := hy_norm_L _ h1
    have h3 := hy_norm_L _ h2
    have h4' := hy_norm_L _ h3
    have heq : y * (y * (y * (y * w * y⁻¹) * y⁻¹) * y⁻¹) * y⁻¹ = y⁻¹ * w * y := by
      calc y * (y * (y * (y * w * y⁻¹) * y⁻¹) * y⁻¹) * y⁻¹
          = y ^ 5 * (y⁻¹ * w * y) * (y ^ 5)⁻¹ := by
              simp only [pow_succ, pow_zero, one_mul]; group
        _ = y⁻¹ * w * y := by rw [h5 y]; group
    rwa [heq] at h4'
  -- Prove `⁅A, A⁆ ≤ L` where `A = Subgroup.closure {y, z}`:
  let A : Subgroup G := Subgroup.closure ({y, z} : Set G)
  have hA_norm_L : ∀ g ∈ A, ∀ w ∈ L, g * w * g⁻¹ ∈ L := by
    intro g hg
    have hP : g ∈ ({q : G | (∀ w ∈ L, q * w * q⁻¹ ∈ L) ∧ (∀ w ∈ L, q⁻¹ * w * q ∈ L)} : Set G) := by
      refine Subgroup.closure_induction
        (fun s hs ↦ by
          rcases Set.mem_insert_iff.mp hs with rfl | hs'
          · exact ⟨hy_norm_L, hy_inv_norm_L⟩
          · obtain rfl := Set.mem_singleton_iff.mp hs'
            have hz_eq : z = d * y := by dsimp [d]; group
            refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
            · rw [hz_eq, show (d * y) * w * (d * y)⁻¹ = d * (y * w * y⁻¹) * d⁻¹ from by group]
              exact L.mul_mem (L.mul_mem hd_in_L (hy_norm_L w hw)) (L.inv_mem hd_in_L)
            · rw [hz_eq, show (d * y)⁻¹ * w * (d * y) = y⁻¹ * (d⁻¹ * w * d) * y from by group]
              exact hy_inv_norm_L _ (L.mul_mem (L.mul_mem (L.inv_mem hd_in_L) hw) hd_in_L))
        ⟨fun w hw ↦ by simpa using hw, fun w hw ↦ by simpa using hw⟩
        (fun g₁ g₂ _ _ ih1 ih2 ↦
          ⟨fun w hw ↦ by
            rw [show (g₁ * g₂) * w * (g₁ * g₂)⁻¹ = g₁ * (g₂ * w * g₂⁻¹) * g₁⁻¹ from by group]
            exact ih1.1 _ (ih2.1 w hw),
           fun w hw ↦ by
            rw [show (g₁ * g₂)⁻¹ * w * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * w * g₁) * g₂ from by group]
            exact ih2.2 _ (ih1.2 w hw)⟩)
        (fun g₁ _ ih ↦ ⟨fun w hw ↦ by simpa using ih.2 w hw, fun w hw ↦ by simpa using ih.1 w hw⟩)
        hg
    exact hP.1
  have hA_der_le_L : ⁅A, A⁆ ≤ L := by
    let LA : Subgroup ↥A := L.subgroupOf A
    have hLA_norm : LA.Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      change (g * x * g⁻¹).1 ∈ L
      exact hA_norm_L g.1 g.2 x.1 hx
    have _ : LA.Normal := hLA_norm
    let πLA : ↥A →* (↥A ⧸ LA) := QuotientGroup.mk' LA
    let yA : ↥A := ⟨y, Subgroup.subset_closure (by simp)⟩
    let zA : ↥A := ⟨z, Subgroup.subset_closure (by simp)⟩
    have hyz_eq : πLA zA = πLA yA := by
      apply eq_of_mul_inv_eq_one
      rw [← map_inv, ← map_mul]
      apply (QuotientGroup.eq_one_iff _).mpr
      change z * y⁻¹ ∈ L
      exact hd_in_L
    have hgenA : Subgroup.closure ({yA, zA} : Set ↥A) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      rcases w with ⟨w, hw⟩
      have hmap : w ∈ (Subgroup.closure ({yA, zA} : Set ↥A)).map A.subtype := by
        rw [MonoidHom.map_closure, Set.image_pair]
        exact hw
      rcases hmap with ⟨w', hw', hval⟩
      have heq_w : w' = ⟨w, hw⟩ := Subtype.ext hval
      rwa [← heq_w]
    have htopQ : Subgroup.closure ({πLA yA, πLA zA} : Set (↥A ⧸ LA)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgenA, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective LA)
    have habelQA : ∀ q₁ q₂ : ↥A ⧸ LA, Commute q₁ q₂ := by
      rw [hyz_eq, Set.pair_eq_singleton] at htopQ
      intro q₁ q₂
      have hq₁ : q₁ ∈ Subgroup.closure ({πLA yA} : Set (↥A ⧸ LA)) := by rw [htopQ]; trivial
      have hq₂ : q₂ ∈ Subgroup.closure ({πLA yA} : Set (↥A ⧸ LA)) := by rw [htopQ]; trivial
      refine Subgroup.closure_induction
        (fun x hx ↦ by
          obtain rfl := Set.mem_singleton_iff.mp hx
          refine Subgroup.closure_induction
            (fun u hu ↦ by obtain rfl := Set.mem_singleton_iff.mp hu; exact Commute.refl _)
            (Commute.one_right _) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
            (fun _ _ h1 ↦ h1.inv_right) hq₂)
        (Commute.one_left q₂) (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2)
        (fun _ _ h1 ↦ h1.inv_left) hq₁
    rw [Subgroup.commutator_le]
    intro u hu v hv
    let cm : ↥A := ⁅(⟨u, hu⟩ : ↥A), (⟨v, hv⟩ : ↥A)⁆
    have h1 : πLA cm = 1 := by
      change πLA (⟨u, hu⟩ * ⟨v, hv⟩ * ⟨u, hu⟩⁻¹ * ⟨v, hv⟩⁻¹) = 1
      simp only [map_mul, map_inv, (habelQA (πLA ⟨u, hu⟩) (πLA ⟨v, hv⟩)).eq]; group
    have hmem : cm ∈ LA := (QuotientGroup.eq_one_iff cm).mp h1
    exact hmem
  -- Define `F = D ⊓ centralizer L` and prove `derivedSeriesStep 3 F = ⊥`:
  let F : Subgroup G := D ⊓ Subgroup.centralizer (L : Set G)
  have hF'_to_L : ∀ w ∈ ⁅F, F⁆, a * w * a⁻¹ ∈ L := by
    have hmap : (⁅F, F⁆).map (MulAut.conj a).toMonoidHom ≤ ⁅A, A⁆ := by
      rw [Subgroup.map_commutator]
      have hFA : F.map (MulAut.conj a).toMonoidHom ≤ A := by
        rintro _ ⟨t, htF, rfl⟩
        exact hDA t htF.1
      exact Subgroup.commutator_mono hFA hFA
    intro w hw
    exact hA_der_le_L (hmap ⟨w, hw, rfl⟩)
  have hF'_adj : ∀ u ∈ ⁅F, F⁆, ∀ v ∈ ⁅F, F⁆, Commute u ((a⁻¹)⁻¹ * v * a⁻¹) := by
    intro u hu v hv
    have huF : u ∈ F :=
      (show ⁅F, F⁆ ≤ F from by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        exact F.mul_mem (F.mul_mem (F.mul_mem hx hy) (F.inv_mem hx)) (F.inv_mem hy)) hu
    have hvL : (a⁻¹)⁻¹ * v * a⁻¹ ∈ L := by simpa using hF'_to_L v hv
    exact ((Subgroup.mem_centralizer_iff.mp huF.2) _ hvL).symm
  have hF'_2engel : ∀ x ∈ ⁅F, F⁆, ∀ v ∈ ⁅F, F⁆, Commute x ⁅x, v⁆ :=
    commuting_translate_two_engel h5 ⁅F, F⁆ a⁻¹ hF'_adj
  have hder3_F : derivedSeriesStep 3 F = ⊥ := by
    rw [derivedSeriesStep_succ_eq 2 F]
    have h5F' : IsExponentFive ↥⁅F, F⁆ := fun x ↦ Subtype.ext (h5 x.1)
    have h2E' : ∀ x v : ↥⁅F, F⁆, Commute x ⁅x, v⁆ := fun x v ↦ by
      rw [commute_iff_eq]
      exact Subtype.ext ((hF'_2engel x.1 x.2 v.1 v.2).eq)
    have hclass2 := two_engel_class_two_of_exp_five h5F' h2E'
    dsimp [derivedSeriesStep]
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro c₁ hc₁ c₂ hc₂
    have hc₂_sub : c₂ ∈ ⁅F, F⁆ := by
      have hle : ⁅⁅F, F⁆, ⁅F, F⁆⁆ ≤ ⁅F, F⁆ := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        exact (⁅F, F⁆).mul_mem ((⁅F, F⁆).mul_mem ((⁅F, F⁆).mul_mem hx hy)
          ((⁅F, F⁆).inv_mem hx)) ((⁅F, F⁆).inv_mem hy)
      exact hle hc₂
    -- Any element `c₁ ∈ ⁅⁅F, F⁆, ⁅F, F⁆⁆` commutes with every element of `⁅F, F⁆`!
    have hcent_F' : ∀ w ∈ ⁅⁅F, F⁆, ⁅F, F⁆⁆, ∀ q ∈ ⁅F, F⁆, Commute w q := by
      intro w hw q hq
      let Cq : Subgroup G :=
        { carrier := {z : G | Commute z q}
          one_mem' := Commute.one_left q
          mul_mem' := fun h1 h2 ↦ h1.mul_left h2
          inv_mem' := fun h1 ↦ h1.inv_left }
      have hle_Cq : ⁅⁅F, F⁆, ⁅F, F⁆⁆ ≤ Cq := by
        rw [Subgroup.commutator_le]
        intro x hx v hv
        have h1 := congrArg Subtype.val (hclass2 ⟨x, hx⟩ ⟨v, hv⟩ ⟨q, hq⟩)
        change ⁅x, v⁆ * q * ⁅x, v⁆⁻¹ * q⁻¹ = 1 at h1
        change Commute ⁅x, v⁆ q
        rw [commute_iff_eq]
        calc ⁅x, v⁆ * q = (⁅x, v⁆ * q * ⁅x, v⁆⁻¹ * q⁻¹) * (q * ⁅x, v⁆) := by group
          _ = q * ⁅x, v⁆ := by rw [h1, one_mul]
      exact hle_Cq hw
    rw [Subgroup.mem_bot]
    change c₁ * c₂ * c₁⁻¹ * c₂⁻¹ = 1
    rw [(hcent_F' c₁ hc₁ c₂ hc₂_sub).eq]; group
  -- Every `t ∈ D` commuting with `d` belongs to `F`, and `y` normalizes `F`:
  have ht_in_F : ∀ t ∈ D, Commute t d → t ∈ F := by
    intro t htD htd
    refine ⟨htD, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro w hw
    refine Subgroup.closure_induction
      (fun u hu ↦ by
        rcases hu with ⟨j, rfl⟩
        have hfix_j : (σ ^ j.1) t = t := by
          induction j.1 with
          | zero => simp
          | succ m ih => rw [pow_succ']; change σ ((σ ^ m) t) = t; rw [ih, hfixD t htD]
        have hcomm_j : Commute ((σ ^ j.1) t) ((σ ^ j.1) d) := htd.map (σ ^ j.1).toMonoidHom
        rw [hfix_j, hσ_iter_d j.1] at hcomm_j
        exact hcomm_j.symm.eq)
      (by simp)
      (fun u₁ u₂ _ _ ih1 ih2 ↦ by
        calc (u₁ * u₂) * t = u₁ * (u₂ * t) := by group
          _ = (u₁ * t) * u₂ := by rw [ih2]; group
          _ = t * (u₁ * u₂) := by rw [ih1]; group)
      (fun u _ ih ↦ by
        calc u⁻¹ * t = u⁻¹ * (t * u) * u⁻¹ := by group
          _ = u⁻¹ * (u * t) * u⁻¹ := by rw [ih]
          _ = t * u⁻¹ := by group) hw
  have hy_norm_F : ∀ x ∈ F, y * x * y⁻¹ ∈ F := by
    rintro x ⟨hxD, hxL⟩
    refine ⟨D.mul_mem (D.mul_mem hy hxD) (D.inv_mem hy),
      Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_⟩
    have hw' : y⁻¹ * w * y ∈ L := hy_inv_norm_L w hw
    have h1 := (Subgroup.mem_centralizer_iff.mp hxL) _ hw'
    calc w * (y * x * y⁻¹) = y * ((y⁻¹ * w * y) * x) * y⁻¹ := by group
      _ = y * (x * (y⁻¹ * w * y)) * y⁻¹ := by rw [h1]
      _ = (y * x * y⁻¹) * w := by group
  -- Finish: if `1 ≠ t ∈ D` commutes with `d`, its `5` `y`-translates generate a finite
  -- subgroup `Ft ≤ F`, yielding a nontrivial `y`-fixed point in `F`, contradicting `hrigid`!
  intro t htD htd
  by_contra ht_ne
  let St : Set G := {w : G | ∃ k : Fin 5, w = y ^ k.1 * t * (y ^ k.1)⁻¹}
  let Ft : Subgroup G := Subgroup.closure St
  have hFt_le_F : Ft ≤ F := by
    rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    have hk_norm : ∀ m : ℕ, y ^ m * t * (y ^ m)⁻¹ ∈ F := by
      intro m
      induction m with
      | zero => simpa using ht_in_F t htD htd
      | succ m ih =>
        rw [pow_succ', show (y * y ^ m) * t * (y * y ^ m)⁻¹ =
          y * (y ^ m * t * (y ^ m)⁻¹) * y⁻¹ from by group]
        exact hy_norm_F _ ih
    exact hk_norm k.1
  have hFt_fg : Group.FG ↥Ft := by
    rw [Group.fg_iff]
    let St_sub : Set ↥Ft := {x : ↥Ft | x.1 ∈ St}
    have hSt_fin : St_sub.Finite := by
      let f_st : Fin 5 → ↥Ft := fun k ↦
        ⟨y ^ k.1 * t * (y ^ k.1)⁻¹, Subgroup.subset_closure ⟨k, rfl⟩⟩
      have hSt_eq : St_sub = Set.range f_st := by
        ext ⟨w, hw⟩
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
        · rintro ⟨k, hk⟩; exact ⟨k, (congrArg Subtype.val hk).symm⟩
      rw [hSt_eq]
      exact Set.finite_range f_st
    refine ⟨St_sub, ?_, hSt_fin⟩
    rw [eq_top_iff]
    intro w _
    rcases w with ⟨w, hw⟩
    refine Subgroup.closure_induction
      (fun u hu ↦ Subgroup.subset_closure hu)
      (Subgroup.one_mem _)
      (fun u₁ u₂ hu₁ hu₂ ih1 ih2 ↦
        (show (⟨u₁ * u₂, Ft.mul_mem hu₁ hu₂⟩ : ↥Ft) = ⟨u₁, hu₁⟩ * ⟨u₂, hu₂⟩ from rfl) ▸
          Subgroup.mul_mem _ ih1 ih2)
      (fun u hu ih ↦
        (show (⟨u⁻¹, Ft.inv_mem hu⟩ : ↥Ft) = (⟨u, hu⟩ : ↥Ft)⁻¹ from rfl) ▸
          Subgroup.inv_mem _ ih)
      hw
  have hFt_fin : Finite ↥Ft :=
    exponent_five_derivedSeriesStep_bot_locallyFinite h5 3 F hder3_F Ft hFt_le_F hFt_fg
  have hy_norm_Ft : ∀ x ∈ Ft, y * x * y⁻¹ ∈ Ft := by
    intro x hx
    refine Subgroup.closure_induction
      (fun u hu ↦ by
        rcases hu with ⟨k, rfl⟩
        refine Subgroup.subset_closure ⟨⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        have hmod := pow_mod_five_eq y (h5 y) (k.1 + 1)
        calc y * (y ^ k.1 * t * (y ^ k.1)⁻¹) * y⁻¹
            = y ^ (k.1 + 1) * t * (y ^ (k.1 + 1))⁻¹ := by rw [pow_succ']; group
          _ = y ^ ((k.1 + 1) % 5) * t * (y ^ ((k.1 + 1) % 5))⁻¹ := by rw [← hmod])
      (by simp)
      (fun u₁ u₂ _ _ ih1 ih2 ↦ by
        rw [show y * (u₁ * u₂) * y⁻¹ = (y * u₁ * y⁻¹) * (y * u₂ * y⁻¹) from by group]
        exact Ft.mul_mem ih1 ih2)
      (fun u _ ih ↦ by
        rw [show y * u⁻¹ * y⁻¹ = (y * u * y⁻¹)⁻¹ from by group]
        exact Ft.inv_mem ih) hx
  have ht_in_Ft : t ∈ Ft := Subgroup.subset_closure ⟨0, by simp⟩
  obtain ⟨u, huFt, hu_ne, huy⟩ :=
    exists_fixed_of_finite_norm_exp_five h5 Ft hFt_fin y hy_norm_Ft ⟨t, ht_in_Ft, ht_ne⟩
  have hud : Commute u d :=
    ((Subgroup.mem_centralizer_iff.mp (hFt_le_F huFt).2) d hd_in_L).symm
  exact hu_ne (hrigid u huy hud)

end CellCosetsFormalization

/-! ## Section 4: `ShiftGrowth.md` §§2–3 — Shifted Normalizers & Universal Split Exclusion -/

/-- Shifted subgroup `H_i = H^{z^i} = (z^{-1})^i H (z^{-1})^{-i}` (`ShiftGrowth.md` §2). -/
def shiftSubgroup {G : Type*} [Group G] (H : Subgroup G) (z : G) (i : Fin 5) : Subgroup G :=
  H.map (MulAut.conj ((z⁻¹) ^ i.1)).toMonoidHom

/-- Normalizer `N_i = N_G(H_i)` of the `i`-th shifted subgroup (`ShiftGrowth.md` §2). -/
def shiftNorm {G : Type*} [Group G] (H : Subgroup G) (z : G) (i : Fin 5) : Subgroup G :=
  Subgroup.normalizer (shiftSubgroup H z i : Set G)

/-- Explicit `14`-letter `OneShift` word `u(x, y) = [x v⁻¹, v⁻¹ x]⁺` where `v = y x y⁻¹`
(`OneShift.lean`, `ShiftGrowth.md` §3). -/
def oneShiftWord {G : Type*} [Group G] (x y : G) : G :=
  let v := y * x * y⁻¹
  commPlus (x * v⁻¹) (v⁻¹ * x)

section ShiftGrowthFormalization

private lemma nat_card_lt_of_surjective_not_injective' {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (hsurj : Function.Surjective f) (hninj : ¬ Function.Injective f) :
    Nat.card B < Nat.card A := by
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : Fintype.card B ≤ Fintype.card A := Fintype.card_le_of_surjective f hsurj
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, heq.symm⟩
  exact hninj hbij.1

private lemma class_two_sup_of_commute {G : Type*} [Group G] (A B : Subgroup G)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ A, ⁅⁅x, y⁆, w⁆ = 1)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ w ∈ B, ⁅⁅x, y⁆, w⁆ = 1) :
    ∀ x ∈ A ⊔ B, ∀ y ∈ A ⊔ B, ∀ w ∈ A ⊔ B, ⁅⁅x, y⁆, w⁆ = 1 := by
  let ProdSet : Set G := {g : G | ∃ a ∈ A, ∃ b ∈ B, g = a * b}
  have hProd_sub : A ⊔ B ≤
      { carrier := ProdSet
        one_mem' := ⟨1, A.one_mem, 1, B.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
          calc (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
            _ = a₁ * (a₂ * b₁) * b₂ := by rw [(hcomm a₂ ha₂ b₁ hb₁).symm.eq]
            _ = (a₁ * a₂) * (b₁ * b₂) := by group
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
          calc (a * b)⁻¹ = b⁻¹ * a⁻¹ := by group
            _ = a⁻¹ * b⁻¹ := (hcomm a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb)).symm.eq } := by
    rw [sup_le_iff]
    refine ⟨fun a ha ↦ ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩,
      fun b hb ↦ ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩⟩
  have hcomm_prod : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
      ⁅a₁ * b₁, a₂ * b₂⁆ = ⁅a₁, a₂⁆ * ⁅b₁, b₂⁆ := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
    have c12 : b₁ * a₂ = a₂ * b₁ := (hcomm a₂ ha₂ b₁ hb₁).symm.eq
    have c11i : b₁ * a₁⁻¹ = a₁⁻¹ * b₁ := (hcomm a₁⁻¹ (A.inv_mem ha₁) b₁ hb₁).symm.eq
    have c21i : b₂ * a₁⁻¹ = a₁⁻¹ * b₂ := (hcomm a₁⁻¹ (A.inv_mem ha₁) b₂ hb₂).symm.eq
    have c2i2 : b₁⁻¹ * a₂⁻¹ = a₂⁻¹ * b₁⁻¹ :=
      (hcomm a₂⁻¹ (A.inv_mem ha₂) b₁⁻¹ (B.inv_mem hb₁)).symm.eq
    change (a₁ * b₁) * (a₂ * b₂) * (a₁ * b₁)⁻¹ * (a₂ * b₂)⁻¹ =
      (a₁ * a₂ * a₁⁻¹ * a₂⁻¹) * (b₁ * b₂ * b₁⁻¹ * b₂⁻¹)
    calc (a₁ * b₁) * (a₂ * b₂) * (a₁ * b₁)⁻¹ * (a₂ * b₂)⁻¹
        = a₁ * (b₁ * a₂) * (b₂ * b₁⁻¹) * a₁⁻¹ * b₂⁻¹ * a₂⁻¹ := by group
      _ = a₁ * a₂ * (b₁ * b₂ * b₁⁻¹ * a₁⁻¹) * b₂⁻¹ * a₂⁻¹ := by rw [c12]; group
      _ = a₁ * a₂ * (b₁ * b₂ * (b₁⁻¹ * a₁⁻¹)) * b₂⁻¹ * a₂⁻¹ := by group
      _ = a₁ * a₂ * (b₁ * (b₂ * a₁⁻¹) * b₁⁻¹) * b₂⁻¹ * a₂⁻¹ := by
          have c1i1i : b₁⁻¹ * a₁⁻¹ = a₁⁻¹ * b₁⁻¹ :=
            (hcomm a₁⁻¹ (A.inv_mem ha₁) b₁⁻¹ (B.inv_mem hb₁)).symm.eq
          rw [c1i1i]; group
      _ = a₁ * a₂ * (b₁ * a₁⁻¹) * b₂ * b₁⁻¹ * b₂⁻¹ * a₂⁻¹ := by rw [c21i]; group
      _ = a₁ * a₂ * a₁⁻¹ * (b₁ * b₂ * b₁⁻¹ * b₂⁻¹ * a₂⁻¹) := by rw [c11i]; group
      _ = (a₁ * a₂ * a₁⁻¹ * a₂⁻¹) * (b₁ * b₂ * b₁⁻¹ * b₂⁻¹) := by
          have hB_mem : b₁ * b₂ * b₁⁻¹ * b₂⁻¹ ∈ B :=
            B.mul_mem (B.mul_mem (B.mul_mem hb₁ hb₂) (B.inv_mem hb₁)) (B.inv_mem hb₂)
          rw [(hcomm a₂⁻¹ (A.inv_mem ha₂) _ hB_mem).symm.eq]; group
      _ = _ := by
          have _ := c2i2
          rfl
  intro x hx y hy w hw
  rcases hProd_sub hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases hProd_sub hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rcases hProd_sub hw with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
  have hca : ⁅a₁, a₂⁆ ∈ A :=
    A.mul_mem (A.mul_mem (A.mul_mem ha₁ ha₂) (A.inv_mem ha₁)) (A.inv_mem ha₂)
  have hcb : ⁅b₁, b₂⁆ ∈ B :=
    B.mul_mem (B.mul_mem (B.mul_mem hb₁ hb₂) (B.inv_mem hb₁)) (B.inv_mem hb₂)
  rw [hcomm_prod a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂, hcomm_prod _ hca _ hcb a₃ ha₃ b₃ hb₃,
    hA a₁ ha₁ a₂ ha₂ a₃ ha₃, hB b₁ hb₁ b₂ hb₂ b₃ hb₃, one_mul]

private lemma shiftSubgroup_conj {G : Type*} [Group G] (h5 : IsExponentFive G)
    (H : Subgroup G) (z : G) (i k : Fin 5) :
    (shiftSubgroup H z i).map (MulAut.conj ((z⁻¹) ^ k.1)).toMonoidHom =
      shiftSubgroup H z (i + k) := by
  have hg5 : (z⁻¹) ^ 5 = 1 := by rw [inv_pow, h5 z, inv_one]
  dsimp [shiftSubgroup]
  rw [Subgroup.map_map]
  ext x; constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    change (z⁻¹) ^ (i + k).1 * h * ((z⁻¹) ^ (i + k).1)⁻¹ =
      (z⁻¹) ^ k.1 * ((z⁻¹) ^ i.1 * h * ((z⁻¹) ^ i.1)⁻¹) * ((z⁻¹) ^ k.1)⁻¹
    have hpow : (z⁻¹) ^ (k.1 + i.1) = (z⁻¹) ^ (i + k).1 := by
      rw [Nat.add_comm k.1 i.1]
      exact pow_mod_five_eq z⁻¹ hg5 (i.1 + k.1)
    calc (z⁻¹) ^ (i + k).1 * h * ((z⁻¹) ^ (i + k).1)⁻¹
        = ((z⁻¹) ^ k.1 * (z⁻¹) ^ i.1) * h * ((z⁻¹) ^ k.1 * (z⁻¹) ^ i.1)⁻¹ := by
            rw [← pow_add, hpow]
      _ = (z⁻¹) ^ k.1 * ((z⁻¹) ^ i.1 * h * ((z⁻¹) ^ i.1)⁻¹) * ((z⁻¹) ^ k.1)⁻¹ := by group
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    change (z⁻¹) ^ k.1 * ((z⁻¹) ^ i.1 * h * ((z⁻¹) ^ i.1)⁻¹) * ((z⁻¹) ^ k.1)⁻¹ =
      (z⁻¹) ^ (i + k).1 * h * ((z⁻¹) ^ (i + k).1)⁻¹
    have hpow : (z⁻¹) ^ (k.1 + i.1) = (z⁻¹) ^ (i + k).1 := by
      rw [Nat.add_comm k.1 i.1]
      exact pow_mod_five_eq z⁻¹ hg5 (i.1 + k.1)
    calc (z⁻¹) ^ k.1 * ((z⁻¹) ^ i.1 * h * ((z⁻¹) ^ i.1)⁻¹) * ((z⁻¹) ^ k.1)⁻¹
        = ((z⁻¹) ^ k.1 * (z⁻¹) ^ i.1) * h * ((z⁻¹) ^ k.1 * (z⁻¹) ^ i.1)⁻¹ := by group
      _ = (z⁻¹) ^ (i + k).1 * h * ((z⁻¹) ^ (i + k).1)⁻¹ := by rw [← pow_add, hpow]

private lemma shiftNorm_conj {G : Type*} [Group G] (h5 : IsExponentFive G)
    (H : Subgroup G) (z : G) (i k : Fin 5) :
    (shiftNorm H z i).map (MulAut.conj ((z⁻¹) ^ k.1)).toMonoidHom =
      shiftNorm H z (i + k) := by
  let α : G ≃* G := MulAut.conj ((z⁻¹) ^ k.1)
  have hsub : (shiftSubgroup H z i).map α.toMonoidHom = shiftSubgroup H z (i + k) :=
    shiftSubgroup_conj h5 H z i k
  dsimp [shiftNorm]
  rw [← hsub]
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    change u ∈ Subgroup.normalizer (shiftSubgroup H z i : Set G) at hu
    change α u ∈ Subgroup.normalizer ((shiftSubgroup H z i).map α.toMonoidHom : Set G)
    rw [Subgroup.mem_normalizer_iff] at hu ⊢
    intro w
    obtain ⟨v, rfl⟩ := α.surjective w
    rw [← map_inv, ← map_mul, ← map_mul]
    exact ⟨fun ⟨s, hs, hsv⟩ ↦ ⟨u * s * u⁻¹, (hu s).mp hs, by
        simp only [MulEquiv.coe_toMonoidHom] at hsv ⊢
        rw [map_mul, map_mul, map_inv, hsv, ← map_inv, ← map_mul, ← map_mul]⟩,
      fun ⟨s, hs, hsv⟩ ↦
        have heq : s = u * v * u⁻¹ := α.injective hsv
        ⟨v, (hu v).mpr (heq ▸ hs), rfl⟩⟩
  · intro hx
    refine ⟨α.symm x, ?_, α.apply_symm_apply x⟩
    change x ∈ Subgroup.normalizer ((shiftSubgroup H z i).map α.toMonoidHom : Set G) at hx
    change α.symm x ∈ Subgroup.normalizer (shiftSubgroup H z i : Set G)
    rw [Subgroup.mem_normalizer_iff] at hx ⊢
    intro v
    have h1 := hx (α v)
    exact ⟨fun hv ↦ by
        obtain ⟨s, hs, hsv⟩ := h1.mp ⟨v, hv, rfl⟩
        have heq : α.symm x * v * (α.symm x)⁻¹ = s := by
          apply α.injective
          simp only [MulEquiv.coe_toMonoidHom] at hsv
          rw [map_mul, map_mul, map_inv, α.apply_symm_apply, hsv]
        rwa [heq],
      fun hv ↦ by
        have hm : x * α v * x⁻¹ ∈ (shiftSubgroup H z i).map α.toMonoidHom :=
          ⟨α.symm x * v * (α.symm x)⁻¹, hv, by
            simp only [MulEquiv.coe_toMonoidHom]
            rw [map_mul, map_mul, map_inv, α.apply_symm_apply]⟩
        obtain ⟨s, hs, hsv⟩ := h1.mpr hm
        rwa [← α.injective hsv]⟩

/-- **Derived-Length-`9` Bound for Two Shifted Normalizers (`ShiftGrowth.md` §2):** In any group
`G` of exponent dividing `5`, if any three distinct `z`-shifts `shiftSubgroup H z i` (`i : Fin 5`)
intersect trivially, then for every pair of distinct nonzero shifts `s ≠ t` (`s ≠ 0`, `t ≠ 0`),
`U = H ⊓ shiftNorm H z s ⊓ shiftNorm H z t` satisfies `derivedSeriesStep 9 U = ⊥`. -/
theorem shifted_normalizers_inter_derived_nine {G : Type*} [Group G]
    (h5 : IsExponentFive G) (H : Subgroup G) (z : G)
    (htriple : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      shiftSubgroup H z i ⊓ shiftSubgroup H z j ⊓ shiftSubgroup H z k = ⊥)
    (s t : Fin 5) (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hst : s ≠ t) :
    derivedSeriesStep 9 (H ⊓ shiftNorm H z s ⊓ shiftNorm H z t) = ⊥ := by
  classical
  let U : Subgroup G := H ⊓ shiftNorm H z s ⊓ shiftNorm H z t
  have hH0 : shiftSubgroup H z 0 = H := by
    dsimp [shiftSubgroup]
    ext x; simp
  have hU_le_N0 : U ≤ shiftNorm H z 0 := by
    intro u hu
    have huH : u ∈ shiftSubgroup H z 0 := by rw [hH0]; exact hu.1.1
    dsimp [shiftNorm]
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ (shiftSubgroup H z 0).mul_mem
        ((shiftSubgroup H z 0).mul_mem huH hx) ((shiftSubgroup H z 0).inv_mem huH),
      fun hx ↦ ?_⟩
    have h1 := (shiftSubgroup H z 0).mul_mem
      ((shiftSubgroup H z 0).mul_mem ((shiftSubgroup H z 0).inv_mem huH) hx) huH
    convert h1 using 1; group
  -- Step 1 (`ThreeShifts`): `derivedSeriesStep 5 U ≤ shiftNorm H z j` for ALL `j : Fin 5`!
  let I : Finset (Fin 5) := {0, -s, -t}
  have hI_card : 3 ≤ I.card := by
    have h0s : (0 : Fin 5) ≠ -s := fun h ↦ hs0 (neg_eq_zero.mp h.symm)
    have h0t : (0 : Fin 5) ≠ -t := fun h ↦ ht0 (neg_eq_zero.mp h.symm)
    have hst' : -s ≠ -t := fun h ↦ hst (neg_inj.mp h)
    dsimp [I]
    rw [Finset.card_insert_of_notMem (by simp [h0s, h0t]),
      Finset.card_insert_of_notMem (by simp [hst']), Finset.card_singleton]
  have hI_le_N0 : ⨆ i ∈ I, U.map (MulAut.conj ((z⁻¹) ^ i.1)).toMonoidHom ≤ shiftNorm H z 0 := by
    rw [iSup_le_iff]
    intro i; rw [iSup_le_iff]; intro hi
    dsimp [I] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · rintro _ ⟨u, hu, rfl⟩
      change (z⁻¹) ^ (0 : ℕ) * u * ((z⁻¹) ^ (0 : ℕ))⁻¹ ∈ shiftNorm H z 0
      simp only [pow_zero, inv_one, one_mul, mul_one]
      exact hU_le_N0 hu
    · rcases Finset.mem_insert.mp hi1 with rfl | hi2
      · calc U.map (MulAut.conj ((z⁻¹) ^ (-s).1)).toMonoidHom
            ≤ (shiftNorm H z s).map (MulAut.conj ((z⁻¹) ^ (-s).1)).toMonoidHom :=
              Subgroup.map_mono inf_le_right |>.trans' (Subgroup.map_mono inf_le_left)
          _ = shiftNorm H z (s + -s) := shiftNorm_conj h5 H z s (-s)
          _ = shiftNorm H z 0 := by rw [add_neg_cancel]
      · obtain rfl := Finset.mem_singleton.mp hi2
        calc U.map (MulAut.conj ((z⁻¹) ^ (-t).1)).toMonoidHom
            ≤ (shiftNorm H z t).map (MulAut.conj ((z⁻¹) ^ (-t).1)).toMonoidHom :=
              Subgroup.map_mono inf_le_right
          _ = shiftNorm H z (t + -t) := shiftNorm_conj h5 H z t (-t)
          _ = shiftNorm H z 0 := by rw [add_neg_cancel]
  let R : Subgroup G := ⨅ j : Fin 5, shiftNorm H z j
  have hU5_le_R : derivedSeriesStep 5 U ≤ R := by
    rw [le_iInf_iff]
    intro j
    have hsh := exponent_five_three_shifts_derived_five_le h5 U z⁻¹ I hI_card (-j)
    have h1 : (derivedSeriesStep 5 U).map (MulAut.conj ((z⁻¹) ^ (-j).1)).toMonoidHom ≤
        shiftNorm H z 0 := hsh.trans hI_le_N0
    have h2 := Subgroup.map_mono (f := (MulAut.conj ((z⁻¹) ^ j.1)).toMonoidHom) h1
    rw [shiftNorm_conj h5 H z 0 j, zero_add] at h2
    intro x hx
    have hmap : (z⁻¹) ^ j.1 * ((z⁻¹) ^ (-j).1 * x * ((z⁻¹) ^ (-j).1)⁻¹) * ((z⁻¹) ^ j.1)⁻¹ ∈
        shiftNorm H z j := h2 ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hg5 : (z⁻¹) ^ 5 = 1 := by rw [inv_pow, h5 z, inv_one]
    have hcancel : (z⁻¹) ^ j.1 * (z⁻¹) ^ (-j).1 = 1 := by
      rw [← pow_add, pow_mod_five_eq z⁻¹ hg5 (j.1 + (-j).1)]
      have hmod : (j.1 + (-j).1) % 5 = 0 := by
        change (j + -j).1 = 0; rw [add_neg_cancel]; rfl
      rw [hmod, pow_zero]
    have heq : (z⁻¹) ^ j.1 * ((z⁻¹) ^ (-j).1 * x * ((z⁻¹) ^ (-j).1)⁻¹) * ((z⁻¹) ^ j.1)⁻¹ = x := by
      calc (z⁻¹) ^ j.1 * ((z⁻¹) ^ (-j).1 * x * ((z⁻¹) ^ (-j).1)⁻¹) * ((z⁻¹) ^ j.1)⁻¹
          = ((z⁻¹) ^ j.1 * (z⁻¹) ^ (-j).1) * x * ((z⁻¹) ^ j.1 * (z⁻¹) ^ (-j).1)⁻¹ := by group
        _ = x := by rw [hcancel]; group
    rwa [heq] at hmap
  have hU_sub : ∀ d : ℕ, derivedSeriesStep d U ≤ U := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      dsimp [derivedSeriesStep]
      rw [Subgroup.commutator_le]
      intro x hx y hy
      exact U.mul_mem (U.mul_mem (U.mul_mem (ih hx) (ih hy)) (U.inv_mem (ih hx)))
        (U.inv_mem (ih hy))
  -- Step 2: Build `L i = shiftSubgroup H z i ⊓ R` and `J i = L i ⊓ L (i + 1)`:
  let L : Fin 5 → Subgroup G := fun i ↦ shiftSubgroup H z i ⊓ R
  have hU5_le_L0 : derivedSeriesStep 5 U ≤ L 0 := by
    refine le_inf ?_ hU5_le_R
    rw [hH0]
    exact (hU_sub 5).trans (inf_le_left.trans inf_le_left)
  have hL_norm_R : ∀ (i : Fin 5), ∀ r ∈ R, ∀ x ∈ L i, r * x * r⁻¹ ∈ L i := by
    intro i r hr x ⟨hxH, hxR⟩
    have hrN : r ∈ shiftNorm H z i := iInf_le (fun j ↦ shiftNorm H z j) i hr
    dsimp [shiftNorm] at hrN
    exact ⟨(Subgroup.mem_normalizer_iff.mp hrN x).mp hxH,
      R.mul_mem (R.mul_mem hr hxR) (R.inv_mem hr)⟩
  have hR_conj : ∀ (k : Fin 5), R.map (MulAut.conj ((z⁻¹) ^ k.1)).toMonoidHom = R := by
    intro k
    apply le_antisymm
    · rw [le_iInf_iff]
      intro j
      calc R.map (MulAut.conj ((z⁻¹) ^ k.1)).toMonoidHom
          ≤ (shiftNorm H z (j - k)).map (MulAut.conj ((z⁻¹) ^ k.1)).toMonoidHom :=
            Subgroup.map_mono (iInf_le (fun m ↦ shiftNorm H z m) (j - k))
        _ = shiftNorm H z (j - k + k) := shiftNorm_conj h5 H z (j - k) k
        _ = shiftNorm H z j := by rw [sub_add_cancel]
    · intro x hx
      have hx' : (z⁻¹) ^ (-k).1 * x * ((z⁻¹) ^ (-k).1)⁻¹ ∈ R := by
        rw [Subgroup.mem_iInf]
        intro j
        have hm : x ∈ shiftNorm H z (j - (-k)) := iInf_le (fun m ↦ shiftNorm H z m) (j - (-k)) hx
        have hmap : (z⁻¹) ^ (-k).1 * x * ((z⁻¹) ^ (-k).1)⁻¹ ∈
            (shiftNorm H z (j - (-k))).map (MulAut.conj ((z⁻¹) ^ (-k).1)).toMonoidHom :=
          ⟨x, hm, rfl⟩
        rwa [shiftNorm_conj h5 H z (j - (-k)) (-k), sub_add_cancel] at hmap
      refine ⟨(z⁻¹) ^ (-k).1 * x * ((z⁻¹) ^ (-k).1)⁻¹, hx', ?_⟩
      change (z⁻¹) ^ k.1 * ((z⁻¹) ^ (-k).1 * x * ((z⁻¹) ^ (-k).1)⁻¹) * ((z⁻¹) ^ k.1)⁻¹ = x
      have hg5 : (z⁻¹) ^ 5 = 1 := by rw [inv_pow, h5 z, inv_one]
      have hcancel : (z⁻¹) ^ k.1 * (z⁻¹) ^ (-k).1 = 1 := by
        rw [← pow_add, pow_mod_five_eq z⁻¹ hg5 (k.1 + (-k).1)]
        have hmod : (k.1 + (-k).1) % 5 = 0 := by
          change (k + -k).1 = 0; rw [add_neg_cancel]; rfl
        rw [hmod, pow_zero]
      calc (z⁻¹) ^ k.1 * ((z⁻¹) ^ (-k).1 * x * ((z⁻¹) ^ (-k).1)⁻¹) * ((z⁻¹) ^ k.1)⁻¹
          = ((z⁻¹) ^ k.1 * (z⁻¹) ^ (-k).1) * x * ((z⁻¹) ^ k.1 * (z⁻¹) ^ (-k).1)⁻¹ := by group
        _ = x := by rw [hcancel]; group
  have hL_conj : ∀ (i k : Fin 5) {x : G}, x ∈ L i →
      (z⁻¹) ^ k.1 * x * ((z⁻¹) ^ k.1)⁻¹ ∈ L (i + k) := by
    intro i k x ⟨hxH, hxR⟩
    refine ⟨?_, ?_⟩
    · rw [← shiftSubgroup_conj h5 H z i k]; exact ⟨x, hxH, rfl⟩
    · rw [← hR_conj k]; exact ⟨x, hxR, rfl⟩
  let J : Fin 5 → Subgroup G := fun i ↦ L i ⊓ L (i + 1)
  have hJ_norm_R : ∀ (i : Fin 5), ∀ r ∈ R, ∀ x ∈ J i, r * x * r⁻¹ ∈ J i :=
    fun i r hr x ⟨hx1, hx2⟩ ↦ ⟨hL_norm_R i r hr x hx1, hL_norm_R (i + 1) r hr x hx2⟩
  have hJ_disj : ∀ i k : Fin 5, i ≠ k → J i ⊓ J k = ⊥ := by
    intro i k hik
    have hex3 : ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        J i ⊓ J k ≤ shiftSubgroup H z a ⊓ shiftSubgroup H z b ⊓ shiftSubgroup H z c := by
      by_cases h1 : k = i + 1
      · subst h1
        refine ⟨i, i + 1, i + 1 + 1, ?_, ?_, ?_, ?_⟩
        · fin_cases i <;> decide
        · fin_cases i <;> decide
        · fin_cases i <;> decide
        · intro x ⟨⟨hx_i, hx_i1⟩, ⟨_, hx_i2⟩⟩
          exact ⟨⟨hx_i.1, hx_i1.1⟩, hx_i2.1⟩
      · refine ⟨i, i + 1, k, ?_, hik, fun h ↦ h1 h.symm, ?_⟩
        · fin_cases i <;> decide
        · intro x ⟨⟨hx_i, hx_i1⟩, ⟨hx_k, _⟩⟩
          exact ⟨⟨hx_i.1, hx_i1.1⟩, hx_k.1⟩
    obtain ⟨a, b, c, hab, hac, hbc, hle⟩ := hex3
    rw [eq_bot_iff]
    exact hle.trans (by rw [htriple a b c hab hac hbc])
  have hJ_comm : ∀ (i k : Fin 5), i ≠ k → ∀ a ∈ J i, ∀ b ∈ J k, Commute a b := by
    intro i k hik a ha b hb
    have haR : a ∈ R := ha.1.2
    have hbR : b ∈ R := hb.1.2
    have hcm_i : ⁅a, b⁆ ∈ J i :=
      (J i).mul_mem ha (hJ_norm_R i b hbR _ ((J i).inv_mem ha))
        |> fun h ↦ by simpa [commutatorElement_def, mul_assoc] using h
    have hcm_k : ⁅a, b⁆ ∈ J k := by
      have h1 : a * b * a⁻¹ ∈ J k := hJ_norm_R k a haR b hb
      simpa [commutatorElement_def, mul_assoc] using (J k).mul_mem h1 ((J k).inv_mem hb)
    have hbot : ⁅a, b⁆ ∈ (⊥ : Subgroup G) :=
      hJ_disj i k hik ▸ (⟨hcm_i, hcm_k⟩ : ⁅a, b⁆ ∈ J i ⊓ J k)
    rw [Subgroup.mem_bot] at hbot
    change a * b * a⁻¹ * b⁻¹ = 1 at hbot
    rw [commute_iff_eq]
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [hbot, one_mul]
  have hJ_class2 : ∀ (i : Fin 5), ∀ x ∈ J i, ∀ y ∈ J i, ∀ w ∈ J i, ⁅⁅x, y⁆, w⁆ = 1 := by
    intro i
    have hadj : ∀ a ∈ J i, ∀ b ∈ J i, Commute a (z⁻¹ * b * z) := by
      intro a ha b hb
      have hb' : z⁻¹ * b * z ∈ J (i + 1) := by
        have h1 : (z⁻¹) ^ (1 : Fin 5).1 * b * ((z⁻¹) ^ (1 : Fin 5).1)⁻¹ ∈
            L (i + 1) ⊓ L (i + 1 + 1) :=
          ⟨hL_conj i 1 hb.1, hL_conj (i + 1) 1 hb.2⟩
        change (z⁻¹) ^ 1 * b * ((z⁻¹) ^ 1)⁻¹ ∈ J (i + 1) at h1
        rwa [pow_one, inv_inv] at h1
      have hne : i ≠ i + 1 := by fin_cases i <;> decide
      exact hJ_comm i (i + 1) hne a ha _ hb'
    have h2E := commuting_translate_two_engel h5 (J i) z hadj
    have h5Ji : IsExponentFive ↥(J i) := fun x ↦ Subtype.ext (h5 x.1)
    have h2E_sub : ∀ u v : ↥(J i), Commute u ⁅u, v⁆ :=
      fun u v ↦ by rw [commute_iff_eq]; exact Subtype.ext (h2E u.1 u.2 v.1 v.2).eq
    intro x hx y hy w hw
    exact congrArg Subtype.val
      (two_engel_class_two_of_exp_five h5Ji h2E_sub ⟨x, hx⟩ ⟨y, hy⟩ ⟨w, hw⟩)
  -- Step 3: Form `J_all = J 0 ⊔ J 1 ⊔ J 2 ⊔ J 3 ⊔ J 4`, prove `derivedSeriesStep 2 J_all = ⊥`!
  let J01 := J 0 ⊔ J 1
  let J02 := J01 ⊔ J 2
  let J03 := J02 ⊔ J 3
  let J_all := J03 ⊔ J 4
  have hcomm_sup : ∀ {A B C : Subgroup G},
      (∀ a ∈ A, ∀ c ∈ C, Commute a c) → (∀ b ∈ B, ∀ c ∈ C, Commute b c) →
      ∀ x ∈ A ⊔ B, ∀ c ∈ C, Commute x c := by
    intro A B C hAC hBC x hx c hc
    have hsub : A ⊔ B ≤
        { carrier := {g : G | Commute g c}
          one_mem' := Commute.one_left c
          mul_mem' := fun h1 h2 ↦ h1.mul_left h2
          inv_mem' := fun h1 ↦ h1.inv_left } :=
      sup_le (fun a ha ↦ hAC a ha c hc) (fun b hb ↦ hBC b hb c hc)
    exact hsub hx
  have hJ01_c2 := class_two_sup_of_commute (J 0) (J 1) (hJ_comm 0 1 (by decide))
    (hJ_class2 0) (hJ_class2 1)
  have hJ02_c2 := class_two_sup_of_commute J01 (J 2)
    (hcomm_sup (hJ_comm 0 2 (by decide)) (hJ_comm 1 2 (by decide))) hJ01_c2 (hJ_class2 2)
  have hJ03_c2 := class_two_sup_of_commute J02 (J 3)
    (hcomm_sup (hcomm_sup (hJ_comm 0 3 (by decide)) (hJ_comm 1 3 (by decide)))
      (hJ_comm 2 3 (by decide))) hJ02_c2 (hJ_class2 3)
  have hJall_c2 := class_two_sup_of_commute J03 (J 4)
    (hcomm_sup (hcomm_sup (hcomm_sup (hJ_comm 0 4 (by decide)) (hJ_comm 1 4 (by decide)))
      (hJ_comm 2 4 (by decide))) (hJ_comm 3 4 (by decide))) hJ03_c2 (hJ_class2 4)
  have hJall_der2 : derivedSeriesStep 2 J_all = ⊥ := by
    dsimp [derivedSeriesStep]
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro c₁ hc₁ c₂ hc₂
    have hc₂_J : c₂ ∈ J_all := by
      have hle : ⁅J_all, J_all⁆ ≤ J_all := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        exact J_all.mul_mem (J_all.mul_mem (J_all.mul_mem hx hy) (J_all.inv_mem hx))
          (J_all.inv_mem hy)
      exact hle hc₂
    have hcent : ∀ w ∈ ⁅J_all, J_all⁆, ∀ q ∈ J_all, Commute w q := by
      intro w hw q hq
      let Cq : Subgroup G :=
        { carrier := {s : G | Commute s q}
          one_mem' := Commute.one_left q
          mul_mem' := fun h1 h2 ↦ h1.mul_left h2
          inv_mem' := fun h1 ↦ h1.inv_left }
      have hle_Cq : ⁅J_all, J_all⁆ ≤ Cq := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        have h1 := hJall_c2 x hx y hy q hq
        change ⁅x, y⁆ * q * ⁅x, y⁆⁻¹ * q⁻¹ = 1 at h1
        change Commute ⁅x, y⁆ q
        rw [commute_iff_eq]
        calc ⁅x, y⁆ * q = (⁅x, y⁆ * q * ⁅x, y⁆⁻¹ * q⁻¹) * (q * ⁅x, y⁆) := by group
          _ = q * ⁅x, y⁆ := by rw [h1, one_mul]
      exact hle_Cq hw
    rw [Subgroup.mem_bot]
    change c₁ * c₂ * c₁⁻¹ * c₂⁻¹ = 1
    rw [(hcent c₁ hc₁ c₂ hc₂_J).eq]; group
  -- Step 4: Modulo `J_all` inside `Rz = Subgroup.closure (R ∪ {z⁻¹})`, `L 0` commutes with its
  -- `z⁻¹`-translate `L 1` (`⁅L 0, L 1⁆ ≤ J 0 ≤ J_all`), giving `derivedSeriesStep 2 (L 0) ≤ J_all`!
  have hJ_in_Jall : ∀ i : Fin 5, J i ≤ J_all := by
    intro i; fin_cases i
    · exact le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
    · exact le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
  have hJall_le_R : J_all ≤ R :=
    sup_le (sup_le (sup_le (sup_le (inf_le_left.trans inf_le_right)
      (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right)
  have hJall_norm_R : ∀ r ∈ R, ∀ x ∈ J_all, r * x * r⁻¹ ∈ J_all := by
    intro r hr
    have hsub : J_all ≤
        { carrier := {x : G | r * x * r⁻¹ ∈ J_all}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            change r * (a * b) * r⁻¹ ∈ J_all
            rw [show r * (a * b) * r⁻¹ = (r * a * r⁻¹) * (r * b * r⁻¹) from by group]
            exact J_all.mul_mem ha hb
          inv_mem' := fun {a} ha ↦ by
            change r * a⁻¹ * r⁻¹ ∈ J_all
            rw [show r * a⁻¹ * r⁻¹ = (r * a * r⁻¹)⁻¹ from by group]
            exact J_all.inv_mem ha } :=
      sup_le (sup_le (sup_le (sup_le
        (fun x hx ↦ hJ_in_Jall 0 (hJ_norm_R 0 r hr x hx))
        (fun x hx ↦ hJ_in_Jall 1 (hJ_norm_R 1 r hr x hx)))
        (fun x hx ↦ hJ_in_Jall 2 (hJ_norm_R 2 r hr x hx)))
        (fun x hx ↦ hJ_in_Jall 3 (hJ_norm_R 3 r hr x hx)))
        (fun x hx ↦ hJ_in_Jall 4 (hJ_norm_R 4 r hr x hx))
    exact fun x hx ↦ hsub hx
  have hJall_conj_g : ∀ (k : Fin 5), ∀ x ∈ J_all, (z⁻¹) ^ k.1 * x * ((z⁻¹) ^ k.1)⁻¹ ∈ J_all := by
    intro k
    have hJ_sh : ∀ i : Fin 5, ∀ x ∈ J i, (z⁻¹) ^ k.1 * x * ((z⁻¹) ^ k.1)⁻¹ ∈ J_all := by
      intro i x ⟨hx1, hx2⟩
      refine hJ_in_Jall (i + k) ⟨hL_conj i k hx1, ?_⟩
      have hidx : i + 1 + k = i + k + 1 := by abel
      rw [← hidx]
      exact hL_conj (i + 1) k hx2
    have hsub : J_all ≤
        { carrier := {x : G | (z⁻¹) ^ k.1 * x * ((z⁻¹) ^ k.1)⁻¹ ∈ J_all}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            change (z⁻¹) ^ k.1 * (a * b) * ((z⁻¹) ^ k.1)⁻¹ ∈ J_all
            rw [show (z⁻¹) ^ k.1 * (a * b) * ((z⁻¹) ^ k.1)⁻¹ =
              ((z⁻¹) ^ k.1 * a * ((z⁻¹) ^ k.1)⁻¹) * ((z⁻¹) ^ k.1 * b * ((z⁻¹) ^ k.1)⁻¹) from
              by group]
            exact J_all.mul_mem ha hb
          inv_mem' := fun {a} ha ↦ by
            change (z⁻¹) ^ k.1 * a⁻¹ * ((z⁻¹) ^ k.1)⁻¹ ∈ J_all
            rw [show (z⁻¹) ^ k.1 * a⁻¹ * ((z⁻¹) ^ k.1)⁻¹ =
              ((z⁻¹) ^ k.1 * a * ((z⁻¹) ^ k.1)⁻¹)⁻¹ from by group]
            exact J_all.inv_mem ha } :=
      sup_le (sup_le (sup_le (sup_le (hJ_sh 0) (hJ_sh 1)) (hJ_sh 2)) (hJ_sh 3)) (hJ_sh 4)
    exact fun x hx ↦ hsub hx
  let Rz : Subgroup G := Subgroup.closure ((R : Set G) ∪ {z⁻¹})
  have hRz_norm_Jall : ∀ g ∈ Rz, ∀ x ∈ J_all, g * x * g⁻¹ ∈ J_all := by
    intro g hg
    have hP : g ∈ ({q : G | (∀ x ∈ J_all, q * x * q⁻¹ ∈ J_all) ∧
        (∀ x ∈ J_all, q⁻¹ * x * q ∈ J_all)} : Set G) := by
      refine Subgroup.closure_induction
        (fun u hu ↦ by
          rcases hu with huR | huz
          · exact ⟨hJall_norm_R u huR, hJall_norm_R u⁻¹ (R.inv_mem huR) |> fun h x hx ↦ by
              simpa using h x hx⟩
          · obtain rfl := Set.mem_singleton_iff.mp huz
            refine ⟨fun x hx ↦ by simpa using hJall_conj_g 1 x hx, fun x hx ↦ ?_⟩
            have h4 : (z⁻¹)⁻¹ = (z⁻¹) ^ (4 : Fin 5).1 := by
              have hg5 : (z⁻¹) ^ 5 = 1 := by rw [inv_pow, h5 z, inv_one]
              apply mul_left_cancel (a := z⁻¹)
              rw [mul_inv_cancel, show z⁻¹ * (z⁻¹) ^ (4 : Fin 5).1 = (z⁻¹) ^ 5 from by
                change z⁻¹ * (z⁻¹) ^ 4 = (z⁻¹) ^ 5; group, hg5]
            have h1 := hJall_conj_g 4 x hx
            rw [← h4, inv_inv (z⁻¹)] at h1
            exact h1)
        ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
        (fun g₁ g₂ _ _ ih1 ih2 ↦
          ⟨fun x hx ↦ by
            rw [show (g₁ * g₂) * x * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x * g₂⁻¹) * g₁⁻¹ from by group]
            exact ih1.1 _ (ih2.1 x hx),
           fun x hx ↦ by
            rw [show (g₁ * g₂)⁻¹ * x * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * x * g₁) * g₂ from by group]
            exact ih2.2 _ (ih1.2 x hx)⟩)
        (fun g₁ _ ih ↦ ⟨fun x hx ↦ by simpa using ih.2 x hx, fun x hx ↦ by simpa using ih.1 x hx⟩)
        hg
    exact hP.1
  have hL0_der2_le_Jall : derivedSeriesStep 2 (L 0) ≤ J_all := by
    let JRz : Subgroup ↥Rz := J_all.subgroupOf Rz
    have hJRz_norm : JRz.Normal := ⟨fun x hx g ↦ hRz_norm_Jall g.1 g.2 x.1 hx⟩
    have _ : JRz.Normal := hJRz_norm
    let QJ := ↥Rz ⧸ JRz
    let πJ : ↥Rz →* QJ := QuotientGroup.mk' JRz
    have h5QJ : IsExponentFive QJ := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective JRz q
      rw [← map_pow, show g ^ 5 = 1 from Subtype.ext (h5 g.1), map_one]
    have hL0_le_Rz : L 0 ≤ Rz :=
      inf_le_right.trans (fun r hr ↦ Subgroup.subset_closure (Or.inl hr))
    let L0_Rz : Subgroup ↥Rz := (L 0).subgroupOf Rz
    let L0_Q : Subgroup QJ := L0_Rz.map πJ
    let g_Rz : ↥Rz := ⟨z⁻¹, Subgroup.subset_closure (Or.inr rfl)⟩
    have hadj_Q : ∀ a ∈ L0_Q, ∀ b ∈ L0_Q,
        Commute a ((πJ g_Rz⁻¹)⁻¹ * b * πJ g_Rz⁻¹) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have hb1 : z⁻¹ * b.1 * (z⁻¹)⁻¹ ∈ L 1 := by
        simpa using hL_conj 0 1 hb
      have haR : a.1 ∈ R := ha.2
      have hb1R : z⁻¹ * b.1 * (z⁻¹)⁻¹ ∈ R := hb1.2
      have hcm_L0 : ⁅a.1, z⁻¹ * b.1 * (z⁻¹)⁻¹⁆ ∈ L 0 := by
        have h1 := hL_norm_R 0 (z⁻¹ * b.1 * (z⁻¹)⁻¹) hb1R _ ((L 0).inv_mem ha)
        simpa [commutatorElement_def, mul_assoc] using (L 0).mul_mem ha h1
      have hcm_L1 : ⁅a.1, z⁻¹ * b.1 * (z⁻¹)⁻¹⁆ ∈ L 1 := by
        have h1 := hL_norm_R 1 a.1 haR _ hb1
        simpa [commutatorElement_def, mul_assoc] using (L 1).mul_mem h1 ((L 1).inv_mem hb1)
      have hcm_J : ⁅a.1, z⁻¹ * b.1 * (z⁻¹)⁻¹⁆ ∈ J_all :=
        hJ_in_Jall 0 ⟨hcm_L0, hcm_L1⟩
      have hcm_Rz : ⁅a, g_Rz * b * g_Rz⁻¹⁆ ∈ JRz := hcm_J
      have h1 : πJ ⁅a, g_Rz * b * g_Rz⁻¹⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcm_Rz
      change πJ (a * (g_Rz * b * g_Rz⁻¹) * a⁻¹ * (g_Rz * b * g_Rz⁻¹)⁻¹) = 1 at h1
      simp only [map_mul, map_inv] at h1
      rw [commute_iff_eq]
      simp only [map_inv, inv_inv]
      calc πJ a * (πJ g_Rz * πJ b * (πJ g_Rz)⁻¹)
          = (πJ a * (πJ g_Rz * πJ b * (πJ g_Rz)⁻¹) * (πJ a)⁻¹ *
              (πJ g_Rz * (πJ b)⁻¹ * (πJ g_Rz)⁻¹)) *
              ((πJ g_Rz * πJ b * (πJ g_Rz)⁻¹) * πJ a) := by group
        _ = (πJ g_Rz * πJ b * (πJ g_Rz)⁻¹) * πJ a := by
            have hinv_b : (πJ g_Rz * πJ b * (πJ g_Rz)⁻¹)⁻¹ =
                πJ g_Rz * (πJ b)⁻¹ * (πJ g_Rz)⁻¹ := by group
            rw [← hinv_b, h1, one_mul]
    have h2E_Q := commuting_translate_two_engel h5QJ L0_Q (πJ g_Rz⁻¹) hadj_Q
    have h5L0Q : IsExponentFive ↥L0_Q := fun x ↦ Subtype.ext (h5QJ x.1)
    have h2E_sub : ∀ u v : ↥L0_Q, Commute u ⁅u, v⁆ :=
      fun u v ↦ by rw [commute_iff_eq]; exact Subtype.ext (h2E_Q u.1 u.2 v.1 v.2).eq
    have hc2_Q := two_engel_class_two_of_exp_five h5L0Q h2E_sub
    have hder2_Q : derivedSeriesStep 2 L0_Q = ⊥ := by
      dsimp [derivedSeriesStep]
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro c₁ hc₁ c₂ hc₂
      have hc₂_L : c₂ ∈ L0_Q := by
        have hle : ⁅L0_Q, L0_Q⁆ ≤ L0_Q := by
          rw [Subgroup.commutator_le]
          intro x hx y hy
          exact L0_Q.mul_mem (L0_Q.mul_mem (L0_Q.mul_mem hx hy) (L0_Q.inv_mem hx))
            (L0_Q.inv_mem hy)
        exact hle hc₂
      have hcent : ∀ w ∈ ⁅L0_Q, L0_Q⁆, ∀ q ∈ L0_Q, Commute w q := by
        intro w hw q hq
        let Cq : Subgroup QJ :=
          { carrier := {s : QJ | Commute s q}
            one_mem' := Commute.one_left q
            mul_mem' := fun h1 h2 ↦ h1.mul_left h2
            inv_mem' := fun h1 ↦ h1.inv_left }
        have hle_Cq : ⁅L0_Q, L0_Q⁆ ≤ Cq := by
          rw [Subgroup.commutator_le]
          intro x hx y hy
          have h1 := congrArg Subtype.val (hc2_Q ⟨x, hx⟩ ⟨y, hy⟩ ⟨q, hq⟩)
          change ⁅x, y⁆ * q * ⁅x, y⁆⁻¹ * q⁻¹ = 1 at h1
          change Commute ⁅x, y⁆ q
          rw [commute_iff_eq]
          calc ⁅x, y⁆ * q = (⁅x, y⁆ * q * ⁅x, y⁆⁻¹ * q⁻¹) * (q * ⁅x, y⁆) := by group
            _ = q * ⁅x, y⁆ := by rw [h1, one_mul]
        exact hle_Cq hw
      rw [Subgroup.mem_bot]
      change c₁ * c₂ * c₁⁻¹ * c₂⁻¹ = 1
      rw [(hcent c₁ hc₁ c₂ hc₂_L).eq]; group
    -- Pull back `derivedSeriesStep 2 (L 0)` along `Rz.subtype` and `πJ`:
    have hmap_Rz : L0_Rz.map Rz.subtype = L 0 := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx; exact ⟨⟨x, hL0_le_Rz hx⟩, hx, rfl⟩
    rw [← hmap_Rz, ← map_derivedSeriesStep Rz.subtype 2 L0_Rz]
    rintro _ ⟨w, hw, rfl⟩
    have hwQ : πJ w ∈ derivedSeriesStep 2 L0_Q := by
      rw [← map_derivedSeriesStep πJ 2 L0_Rz]
      exact ⟨w, hw, rfl⟩
    rw [hder2_Q, Subgroup.mem_bot] at hwQ
    have hw_in : w ∈ JRz := (QuotientGroup.eq_one_iff w).mp hwQ
    exact hw_in
  -- Combine `5 + 2 + 2 = 9`:
  rw [show (9 : ℕ) = 2 + (2 + 5) from rfl, derivedSeriesStep_add 2 (2 + 5) U,
    derivedSeriesStep_add 2 5 U]
  have h7 : derivedSeriesStep 2 (derivedSeriesStep 5 U) ≤ J_all :=
    (derivedSeriesStep_mono 2 hU5_le_L0).trans hL0_der2_le_Jall
  rw [eq_bot_iff]
  exact (derivedSeriesStep_mono 2 h7).trans (by rw [hJall_der2])

/-- **Local Finiteness of `W_{s, t} = D ⊓ N_s ⊓ N_t` (`ShiftGrowth.md` §2):** When `H` has finite
index in `D` (`Finite (↥D ⧸ H.subgroupOf D)`) and any three distinct `z`-shifts of `H` intersect
trivially, every finitely generated subgroup `K ≤ D ⊓ shiftNorm H z s ⊓ shiftNorm H z t` (`s ≠ 0`,
`t ≠ 0`, `s ≠ t`) is finite. -/
theorem shifted_normalizers_inter_locallyFinite {G : Type*} [Group G]
    (h5 : IsExponentFive G) (D H : Subgroup G) (z : G)
    (hDH_fin : Finite (↥D ⧸ H.subgroupOf D))
    (htriple : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      shiftSubgroup H z i ⊓ shiftSubgroup H z j ⊓ shiftSubgroup H z k = ⊥)
    (s t : Fin 5) (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hst : s ≠ t)
    (K : Subgroup G) (hK : K ≤ D ⊓ shiftNorm H z s ⊓ shiftNorm H z t)
    (hFG : Group.FG ↥K) :
    Finite ↥K := by
  let U : Subgroup G := H ⊓ shiftNorm H z s ⊓ shiftNorm H z t
  have hU9 : derivedSeriesStep 9 U = ⊥ :=
    shifted_normalizers_inter_derived_nine h5 H z htriple s t hs0 ht0 hst
  have hKD : K ≤ D := hK.trans (inf_le_left.trans inf_le_left)
  let HK : Subgroup ↥K := H.subgroupOf K
  -- Inject `↥K ⧸ HK` into `↥D ⧸ H.subgroupOf D`:
  let inclKD : ↥K →* ↥D := Subgroup.inclusion hKD
  let qMap : (↥K ⧸ HK) → (↥D ⧸ H.subgroupOf D) := fun q ↦
    Quotient.liftOn' q
      (fun x ↦ QuotientGroup.mk (inclKD x))
      (fun x₁ x₂ hrel ↦ by
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply] at hrel ⊢
        exact hrel)
  have hqMap_inj : Function.Injective qMap := by
    intro q₁ q₂
    refine Quotient.inductionOn' q₁ fun x₁ ↦ Quotient.inductionOn' q₂ fun x₂ hq ↦ ?_
    have hrelD : (inclKD x₁)⁻¹ * inclKD x₂ ∈ H.subgroupOf D :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact' hq)
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    exact hrelD
  have hQK_fin : Finite (↥K ⧸ HK) := @Finite.of_injective _ _ hDH_fin qMap hqMap_inj
  have hHK_fi : HK.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient ↥K _ HK hQK_fin
  have hHK_fg : Group.FG ↥HK := @Subgroup.fg_of_index_ne_zero ↥K _ HK hFG hHK_fi
  -- `HK` is isomorphic to `K ⊓ H ≤ U`:
  let KH : Subgroup G := K ⊓ H
  have hKH_le_U : KH ≤ U := by
    intro x ⟨hxK, hxH⟩
    exact ⟨⟨hxH, (hK hxK).1.2⟩, (hK hxK).2⟩
  let iso : ↥HK ≃* ↥KH :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hKH_fg : Group.FG ↥KH := by
    rw [Group.fg_iff] at hHK_fg ⊢
    obtain ⟨S, hS_gen, hS_fin⟩ := hHK_fg
    refine ⟨iso.toMonoidHom '' S, ?_, hS_fin.image iso.toMonoidHom⟩
    rw [← MonoidHom.map_closure iso.toMonoidHom, hS_gen, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr iso.surjective
  have hKH_fin : Finite ↥KH :=
    exponent_five_derivedSeriesStep_bot_locallyFinite h5 9 U hU9 KH hKH_le_U hKH_fg
  have hHK_fin : Finite ↥HK := @Finite.of_injective _ _ hKH_fin iso iso.injective
  have hsurj_K : Function.Surjective (QuotientGroup.mk : ↥K → ↥K ⧸ HK) :=
    Quotient.mk''_surjective
  choose sec hsec using hsurj_K
  have _ : Finite (↥K ⧸ HK) := hQK_fin
  have _ : Finite ↥HK := hHK_fin
  have hprod_fin : Finite ((↥K ⧸ HK) × ↥HK) := inferInstance
  refine @Finite.of_surjective ((↥K ⧸ HK) × ↥HK) ↥K hprod_fin (fun p ↦ sec p.1 * p.2.1) ?_
  intro x
  have hmem : (sec (QuotientGroup.mk x))⁻¹ * x ∈ HK := by
    exact QuotientGroup.leftRel_apply.mp
      (Quotient.exact' (hsec (QuotientGroup.mk x)))
  refine ⟨(QuotientGroup.mk x, ⟨(sec (QuotientGroup.mk x))⁻¹ * x, hmem⟩), ?_⟩
  dsimp; group

/-- **`OneShift` Word Triviality Forces Pair Finiteness (`OneShift.lean`, `ShiftGrowth.md` §3):**
In any group `G` of exponent dividing `5`, `oneShiftWord x y = 1` forces
`Finite ↥(Subgroup.closure ({x, y} : Set G))` (Kostrikin-free, via
`exponent_five_commute_adjacent_finite` and `exponent_five_adjacent_finite_iff`). -/
theorem one_shift_word_trivial_finite {G : Type*} [Group G] (h5 : IsExponentFive G)
    {x y : G} (he : oneShiftWord x y = 1) :
    Finite ↥(Subgroup.closure ({x, y} : Set G)) := by
  let v := y * x * y⁻¹
  let p := x * v⁻¹
  let q := v⁻¹ * x
  change p * q * p⁻¹ * q⁻¹ = 1 at he
  have hcomm : Commute p (v⁻¹ * p * v) := by
    have hqp : v⁻¹ * p * v = q := by dsimp [p, q]; group
    rw [hqp, commute_iff_eq]
    calc p * q = (p * q * p⁻¹ * q⁻¹) * (q * p) := by group
      _ = q * p := by rw [he, one_mul]
  have hfin_pv : Finite ↥(Subgroup.closure ({p, v} : Set G)) :=
    exponent_five_commute_adjacent_finite h5 hcomm
  let M := Subgroup.closure ({p, v} : Set G)
  have hp : p ∈ M := Subgroup.subset_closure (by simp)
  have hv : v ∈ M := Subgroup.subset_closure (by simp)
  have hx : x ∈ M := by
    have h1 : p * v = x := by dsimp [p]; group
    rw [← h1]; exact M.mul_mem hp hv
  have hle1 : Subgroup.closure ({x, (y⁻¹)⁻¹ * x * y⁻¹} : Set G) ≤ M := by
    rw [Subgroup.closure_le, Set.pair_subset_iff]
    refine ⟨hx, ?_⟩
    simpa [v] using hv
  have hfin_xv : Finite ↥(Subgroup.closure ({x, (y⁻¹)⁻¹ * x * y⁻¹} : Set G)) :=
    @Finite.of_injective _ _ hfin_pv (Subgroup.inclusion hle1) (Subgroup.inclusion_injective hle1)
  have hfin_xyi : Finite ↥(Subgroup.closure ({x, y⁻¹} : Set G)) :=
    (exponent_five_adjacent_finite_iff h5 x y⁻¹).mp hfin_xv
  let N := Subgroup.closure ({x, y⁻¹} : Set G)
  have hle2 : Subgroup.closure ({x, y} : Set G) ≤ N := by
    rw [Subgroup.closure_le, Set.pair_subset_iff]
    refine ⟨Subgroup.subset_closure (by simp), ?_⟩
    have hyi : y⁻¹ ∈ N := Subgroup.subset_closure (by simp)
    simpa using N.inv_mem hyi
  exact @Finite.of_injective _ _ hfin_xyi (Subgroup.inclusion hle2)
    (Subgroup.inclusion_injective hle2)

/-- **Universal Exclusion of Fixed-Point-Free Order-`5` Split Actions (`ShiftGrowth.md` §3):**
Suppose that in `Burnside25`, for some nonzero `i, j : Fin 5` (`i ≠ 0`, `j ≠ 0`), the subgroup
generated by `oneShiftWord (b25B ^ i.1) ((b25A * b25B * b25A⁻¹) ^ j.1)` and `b25A * b25B * b25A⁻¹`
is finite. Then in **every** group `G` of exponent dividing `5`, any subgroup `M ≤ G` normalized
by `t : G` with `C_M(t) = 1` (`∀ m ∈ M, Commute m t → m = 1`) is trivial (`M = ⊥`). -/
theorem fpf_order_five_split_excluded_of_u_pair_finite
    (i j : Fin 5) (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (hu_fin : Finite ↥(Subgroup.closure
      ({oneShiftWord (b25B ^ i.1) ((b25A * b25B * b25A⁻¹) ^ j.1),
        b25A * b25B * b25A⁻¹} : Set Burnside25)))
    {G : Type*} [Group G] (h5 : IsExponentFive G)
    (M : Subgroup G) (t : G)
    (hnorm : ∀ m ∈ M, t * m * t⁻¹ ∈ M)
    (hfpf : ∀ m ∈ M, Commute m t → m = 1) :
    M = ⊥ := by
  have hnorm_inv : ∀ m ∈ M, t⁻¹ * m * t ∈ M := by
    intro m hm
    have h1 := hnorm m hm
    have h2 := hnorm _ h1
    have h3 := hnorm _ h2
    have h4' := hnorm _ h3
    have heq : t * (t * (t * (t * m * t⁻¹) * t⁻¹) * t⁻¹) * t⁻¹ = t⁻¹ * m * t := by
      calc t * (t * (t * (t * m * t⁻¹) * t⁻¹) * t⁻¹) * t⁻¹
          = t ^ 5 * (t⁻¹ * m * t) * (t ^ 5)⁻¹ := by
              simp only [pow_succ, pow_zero, one_mul]; group
        _ = t⁻¹ * m * t := by rw [h5 t]; group
    rwa [heq] at h4'
  rw [eq_bot_iff]
  intro m hm
  rw [Subgroup.mem_bot]
  -- Specialize `b25A ↦ m` and `b25B ↦ m⁻¹ * t * m` via `burnside25Lift`:
  let x := m⁻¹ * t * m
  let φ : Burnside25 →* G := burnside25Lift h5 m x
  have hφa : φ b25A = m := burnside25Lift_a h5 m x
  have hφb : φ b25B = x := burnside25Lift_b h5 m x
  have hφy : φ (b25A * b25B * b25A⁻¹) = t := by
    rw [map_mul, map_mul, map_inv, hφa, hφb]; dsimp [x]; group
  let rB := oneShiftWord (b25B ^ i.1) ((b25A * b25B * b25A⁻¹) ^ j.1)
  let r := oneShiftWord (x ^ i.1) (t ^ j.1)
  have hφr : φ rB = r := by
    dsimp [rB, r, oneShiftWord, commPlus]
    simp only [map_mul, map_inv, map_pow, hφb, hφy]
  let KB := Subgroup.closure ({rB, b25A * b25B * b25A⁻¹} : Set Burnside25)
  let K := Subgroup.closure ({r, t} : Set G)
  have hmap_KB : KB.map φ = K := by
    dsimp [KB, K]
    rw [MonoidHom.map_closure, Set.image_pair, hφr, hφy]
  have hK_fin : Finite ↥K := by
    rw [← hmap_KB]
    refine @Finite.of_surjective ↥KB _ hu_fin (fun w ↦ ⟨φ w.1, w.1, w.2, rfl⟩) ?_
    rintro ⟨_, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  -- Check `r ∈ M` (since `x = m⁻¹ * t * m ≡ t (mod M)` and `M` is normalized by `t`):
  have hr_in_M : r ∈ M := by
    -- Build `Mt = Subgroup.closure (M ∪ {t})`, where `M.subgroupOf Mt` has abelian quotient!
    let Mt : Subgroup G := Subgroup.closure ((M : Set G) ∪ {t})
    have hMt_norm_M : ∀ g ∈ Mt, ∀ u ∈ M, g * u * g⁻¹ ∈ M := by
      intro g hg
      have hP : g ∈ ({q : G | (∀ u ∈ M, q * u * q⁻¹ ∈ M) ∧ (∀ u ∈ M, q⁻¹ * u * q ∈ M)} : Set G) :=
        Subgroup.closure_induction
          (fun s hs ↦ by
            rcases hs with hsM | hst
            · exact ⟨fun u hu ↦ M.mul_mem (M.mul_mem hsM hu) (M.inv_mem hsM),
                fun u hu ↦ M.mul_mem (M.mul_mem (M.inv_mem hsM) hu) hsM⟩
            · obtain rfl := Set.mem_singleton_iff.mp hst
              exact ⟨hnorm, hnorm_inv⟩)
          ⟨fun u hu ↦ by simpa using hu, fun u hu ↦ by simpa using hu⟩
          (fun g₁ g₂ _ _ ih1 ih2 ↦
            ⟨fun u hu ↦ by
              rw [show (g₁ * g₂) * u * (g₁ * g₂)⁻¹ = g₁ * (g₂ * u * g₂⁻¹) * g₁⁻¹ from by group]
              exact ih1.1 _ (ih2.1 u hu),
             fun u hu ↦ by
              rw [show (g₁ * g₂)⁻¹ * u * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * u * g₁) * g₂ from by group]
              exact ih2.2 _ (ih1.2 u hu)⟩)
          (fun g₁ _ ih ↦ ⟨fun u hu ↦ by simpa using ih.2 u hu, fun u hu ↦ by simpa using ih.1 u hu⟩)
          hg
      exact hP.1
    let MMt : Subgroup ↥Mt := M.subgroupOf Mt
    have hMMt_norm : MMt.Normal := ⟨fun u hu g ↦ hMt_norm_M g.1 g.2 u.1 hu⟩
    have _ : MMt.Normal := hMMt_norm
    let πM : ↥Mt →* (↥Mt ⧸ MMt) := QuotientGroup.mk' MMt
    let mMt : ↥Mt := ⟨m, Subgroup.subset_closure (Or.inl hm)⟩
    let tMt : ↥Mt := ⟨t, Subgroup.subset_closure (Or.inr rfl)⟩
    have hm_zero : πM mMt = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    let xMt : ↥Mt := mMt⁻¹ * tMt * mMt
    have hx_eq_t : πM xMt = πM tMt := by
      dsimp [xMt]; rw [map_mul, map_mul, map_inv, hm_zero]; simp
    let rMt : ↥Mt := oneShiftWord (xMt ^ i.1) (tMt ^ j.1)
    have hrMt_one : πM rMt = 1 := by
      dsimp [rMt, oneShiftWord, commPlus]
      simp only [map_mul, map_inv, map_pow, hx_eq_t]
      have hc1 : Commute ((πM tMt) ^ i.1) ((πM tMt) ^ j.1) :=
        ((Commute.refl (πM tMt)).pow_left i.1).pow_right j.1
      have hv_t : (πM tMt) ^ j.1 * (πM tMt) ^ i.1 * ((πM tMt) ^ j.1)⁻¹ = (πM tMt) ^ i.1 := by
        rw [hc1.symm.eq]; group
      rw [hv_t]; group
    have hrMt_val : rMt.1 = r := by
      have hpow_val : ∀ (g : ↥Mt) (k : ℕ), (g ^ k).1 = g.1 ^ k := by
        intro g k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, pow_succ]
          change (g ^ k).1 * g.1 = g.1 ^ k * g.1
          rw [ih]
      dsimp [rMt, r, oneShiftWord, commPlus]
      change (((xMt ^ i.1).1 * ((tMt ^ j.1).1 * (xMt ^ i.1).1 * (tMt ^ j.1).1⁻¹)⁻¹) *
        (((tMt ^ j.1).1 * (xMt ^ i.1).1 * (tMt ^ j.1).1⁻¹)⁻¹ * (xMt ^ i.1).1) *
        ((xMt ^ i.1).1 * ((tMt ^ j.1).1 * (xMt ^ i.1).1 * (tMt ^ j.1).1⁻¹)⁻¹)⁻¹ *
        (((tMt ^ j.1).1 * (xMt ^ i.1).1 * (tMt ^ j.1).1⁻¹)⁻¹ * (xMt ^ i.1).1)⁻¹) = _
      rw [hpow_val xMt i.1, hpow_val tMt j.1]
      dsimp [xMt, mMt, tMt, x]
    rw [← hrMt_val]
    have hr_in : rMt ∈ MMt := (QuotientGroup.eq_one_iff rMt).mp hrMt_one
    exact hr_in
  -- Since `K ⊓ M` is finite and normalized by `t ∈ K` with `C_M(t) = 1`, `K ⊓ M = ⊥`, so `r = 1`!
  let KM : Subgroup G := K ⊓ M
  have hKM_fin : Finite ↥KM :=
    @Finite.of_injective _ _ hK_fin (Subgroup.inclusion inf_le_left)
      (Subgroup.inclusion_injective inf_le_left)
  have ht_norm_KM : ∀ w ∈ KM, t * w * t⁻¹ ∈ KM := by
    rintro w ⟨hwK, hwM⟩
    have htK : t ∈ K := Subgroup.subset_closure (by simp)
    exact ⟨K.mul_mem (K.mul_mem htK hwK) (K.inv_mem htK), hnorm w hwM⟩
  have hr_one : r = 1 := by
    by_contra hr_ne
    have hrKM : r ∈ KM := ⟨Subgroup.subset_closure (by simp), hr_in_M⟩
    obtain ⟨u, huKM, hu_ne, hut⟩ :=
      exists_fixed_of_finite_norm_exp_five h5 KM hKM_fin t ht_norm_KM ⟨r, hrKM, hr_ne⟩
    exact hu_ne (hfpf u huKM.2 hut)
  -- `oneShiftWord (x ^ i.1) (t ^ j.1) = 1` forces `⟨x^i, t^j⟩ = ⟨x, t⟩` finite, then `⟨t, m⟩`
  -- finite by adjacency, so `⟨t, m⟩ ⊓ M` is finite `t`-invariant, forcing `m = 1`!
  have hfin_pow : Finite ↥(Subgroup.closure ({x ^ i.1, t ^ j.1} : Set G)) :=
    one_shift_word_trivial_finite h5 hr_one
  have hpow_gen : ∀ (g : G) (k : Fin 5), k ≠ 0 →
      g ∈ Subgroup.closure ({g ^ k.1} : Set G) := by
    intro g k hk0
    have hinv_k : ∃ s q : ℕ, k.1 * s = 5 * q + 1 := by
      revert hk0; fin_cases k <;> intro hk0
      · exact (hk0 rfl).elim
      · exact ⟨1, 0, by decide⟩
      · exact ⟨3, 1, by decide⟩
      · exact ⟨2, 1, by decide⟩
      · exact ⟨4, 3, by decide⟩
    obtain ⟨s, q, hsq⟩ := hinv_k
    have hg_eq : (g ^ k.1) ^ s = g := by
      rw [← pow_mul, hsq, pow_add, pow_mul, h5 g, one_pow, one_mul, pow_one]
    have hmem : (g ^ k.1) ^ s ∈ Subgroup.closure ({g ^ k.1} : Set G) :=
      (Subgroup.closure ({g ^ k.1} : Set G)).pow_mem
        (Subgroup.subset_closure (Set.mem_singleton (g ^ k.1))) s
    rwa [hg_eq] at hmem
  have hle_xt :
      Subgroup.closure ({x, t} : Set G) ≤ Subgroup.closure ({x ^ i.1, t ^ j.1} : Set G) := by
    rw [Subgroup.closure_le, Set.pair_subset_iff]
    exact ⟨Subgroup.closure_mono (by simp) (hpow_gen x i hi0),
      Subgroup.closure_mono (by simp) (hpow_gen t j hj0)⟩
  have hfin_xt : Finite ↥(Subgroup.closure ({x, t} : Set G)) :=
    @Finite.of_injective _ _ hfin_pow (Subgroup.inclusion hle_xt)
      (Subgroup.inclusion_injective hle_xt)
  have hfin_tx : Finite ↥(Subgroup.closure ({t, m⁻¹ * t * m} : Set G)) := by
    simpa [x, Set.pair_comm] using hfin_xt
  have hfin_tm : Finite ↥(Subgroup.closure ({t, m} : Set G)) :=
    (exponent_five_adjacent_finite_iff h5 t m).mp hfin_tx
  let TM : Subgroup G := Subgroup.closure ({t, m} : Set G) ⊓ M
  have hTM_fin : Finite ↥TM :=
    @Finite.of_injective _ _ hfin_tm (Subgroup.inclusion inf_le_left)
      (Subgroup.inclusion_injective inf_le_left)
  have ht_norm_TM : ∀ w ∈ TM, t * w * t⁻¹ ∈ TM := by
    rintro w ⟨hwT, hwM⟩
    have htT : t ∈ Subgroup.closure ({t, m} : Set G) := Subgroup.subset_closure (by simp)
    exact ⟨(Subgroup.closure ({t, m} : Set G)).mul_mem
      ((Subgroup.closure ({t, m} : Set G)).mul_mem htT hwT)
      ((Subgroup.closure ({t, m} : Set G)).inv_mem htT), hnorm w hwM⟩
  by_contra hm_ne
  have hmTM : m ∈ TM := ⟨Subgroup.subset_closure (by simp), hm⟩
  obtain ⟨u, huTM, hu_ne, hut⟩ :=
    exists_fixed_of_finite_norm_exp_five h5 TM hTM_fin t ht_norm_TM ⟨m, hmTM, hm_ne⟩
  exact hu_ne (hfpf u huTM.2 hut)

/-- **Centralizer Collapse `C_Q(H) = ⊥` Under No-FPF-Split (`ShiftGrowth.md` §3):** In any group
`Q` of exponent dividing `5` with no nontrivial fixed-point-free order-`5` normalized subgroup, if
`H ≤ D` is normalized by `D` with `Finite (↥D ⧸ H.subgroupOf D)` and
`Subgroup.centralizer (D : Set Q) = ⊥`, then `Subgroup.centralizer (H : Set Q) = ⊥`. -/
theorem centralizer_residual_bot_of_no_fpf_split {Q : Type*} [Group Q]
    (h5 : IsExponentFive Q)
    (no_fpf : ∀ (M : Subgroup Q) (t : Q),
      (∀ m ∈ M, t * m * t⁻¹ ∈ M) → (∀ m ∈ M, Commute m t → m = 1) → M = ⊥)
    (D H : Subgroup Q)
    (hH_normD : ∀ d ∈ D, ∀ h ∈ H, d * h * d⁻¹ ∈ H)
    (hDH_fin : Finite (↥D ⧸ H.subgroupOf D))
    (hCD_bot : Subgroup.centralizer (D : Set Q) = ⊥) :
    Subgroup.centralizer (H : Set Q) = ⊥ := by
  have h5D : IsExponentFive ↥D := fun d ↦ Subtype.ext (h5 d.1)
  have hHD_norm : (H.subgroupOf D).Normal := ⟨fun h hh d ↦ hH_normD d.1 d.2 h.1 hh⟩
  -- Strong induction on `Nat.card (↥D ⧸ K)` for normal `K ≤ ↥D` containing `H.subgroupOf D`:
  have hstep : ∀ (n : ℕ) (K : Subgroup ↥D),
      K.Normal → H.subgroupOf D ≤ K →
      Finite (↥D ⧸ K) →
      Nat.card (↥D ⧸ K) ≤ n →
      ∀ (M : Subgroup Q), M ≠ ⊥ →
        (∀ d ∈ D, ∀ m ∈ M, d * m * d⁻¹ ∈ M) →
        (∀ k ∈ K, ∀ m ∈ M, Commute k.1 m) →
        False := by
    intro n
    induction n with
    | zero =>
      intro K hK_norm _ hPK_fin hle _ _ _ _
      have _ : K.Normal := hK_norm
      have _ : Finite (↥D ⧸ K) := hPK_fin
      have hpos : 0 < Nat.card (↥D ⧸ K) := Nat.card_pos
      omega
    | succ n ih =>
      intro K hK_norm hHK hPK_fin hle M hM_ne hD_norm_M hK_cent_M
      have _ : K.Normal := hK_norm
      by_cases hK_top : K = ⊤
      · -- All of `D` centralizes `M ≠ ⊥`, contradicting `C_Q(D) = ⊥`!
        have hex : ∃ m ∈ M, m ≠ 1 := by
          by_contra hall
          push Not at hall
          apply hM_ne
          rw [eq_bot_iff]
          intro m hm; exact Subgroup.mem_bot.mpr (hall m hm)
        obtain ⟨m₀, hm₀, hm₀_ne⟩ := hex
        have hm_CD : m₀ ∈ Subgroup.centralizer (D : Set Q) := by
          rw [Subgroup.mem_centralizer_iff]
          intro d hd
          have hdK : (⟨d, hd⟩ : ↥D) ∈ K := by rw [hK_top]; trivial
          exact (hK_cent_M ⟨d, hd⟩ hdK m₀ hm₀).eq
        rw [hCD_bot, Subgroup.mem_bot] at hm_CD
        exact hm₀_ne hm_CD
      · -- `P = ↥D ⧸ K` is a nontrivial finite `5`-group, so `Z(P)` has a nonidentity element `z`!
        let P := ↥D ⧸ K
        let πK : ↥D →* P := QuotientGroup.mk' K
        have hπK_surj : Function.Surjective πK := QuotientGroup.mk'_surjective K
        have h5P : IsExponentFive P := by
          intro q; obtain ⟨d, rfl⟩ := hπK_surj q; rw [← map_pow, h5D d, map_one]
        have hex_notK : ∃ d₀ : ↥D, d₀ ∉ K := by
          by_contra hall
          push Not at hall
          exact hK_top (eq_top_iff.mpr fun d _ ↦ hall d)
        obtain ⟨d₀, hd₀_notK⟩ := hex_notK
        have hP_nt : Nontrivial P :=
          ⟨⟨1, πK d₀, fun h ↦ hd₀_notK ((QuotientGroup.eq_one_iff _).mp h.symm)⟩⟩
        have pP : IsPGroup 5 P := fun q ↦ ⟨1, by rw [pow_one]; exact h5P q⟩
        have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        have hdvdP : 5 ∣ Nat.card P := by
          have _ : Finite P := hPK_fin
          obtain ⟨m, hm, heq⟩ := pP.nontrivial_iff_card.mp hP_nt
          rw [heq]; exact dvd_pow_self 5 hm.ne'
        let conjAct : MulAction P P := MulAction.compHom P (MulAut.conj : P →* MulAut P)
        have hfix1 : (1 : P) ∈ @MulAction.fixedPoints P P _ conjAct :=
          fun q ↦ map_one (MulAut.conj q)
        obtain ⟨z, hz_fix, hz_ne_symm⟩ :=
          @IsPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point
            5 P _ pP ⟨Nat.prime_five⟩ P conjAct hPK_fin hdvdP (1 : P) hfix1
        have hz_ne : z ≠ 1 := hz_ne_symm.symm
        have hz_cent : ∀ q : P, q * z * q⁻¹ = z := fun q ↦ hz_fix q
        obtain ⟨dz, rfl⟩ := hπK_surj z
        have hdz_notK : dz ∉ K := fun h ↦ hz_ne ((QuotientGroup.eq_one_iff _).mpr h)
        -- `Mz = M ⊓ centralizer {dz.1}` is nontrivial by `no_fpf`:
        let Mz : Subgroup Q := M ⊓ Subgroup.centralizer ({dz.1} : Set Q)
        have hMz_ne : Mz ≠ ⊥ := by
          intro hbot
          have hfpf_dz : ∀ m ∈ M, Commute m dz.1 → m = 1 := by
            intro m hm hcm
            have hm_in : m ∈ Mz :=
              ⟨hm, Subgroup.mem_centralizer_iff.mpr fun w hw ↦ by
                obtain rfl := Set.mem_singleton_iff.mp hw; exact hcm.symm.eq⟩
            rw [hbot, Subgroup.mem_bot] at hm_in
            exact hm_in
          exact hM_ne (no_fpf M dz.1 (hD_norm_M dz.1 dz.2) hfpf_dz)
        -- Since `πK dz` is central in `P = ↥D ⧸ K`, `D` normalizes `Mz`!
        have hdz_mod_K : ∀ d : ↥D, ∃ k ∈ K, d⁻¹ * dz * d = dz * k := by
          intro d
          have h1 : πK (dz⁻¹ * (d⁻¹ * dz * d)) = 1 := by
            simp only [map_mul, map_inv]
            have hc := hz_cent (πK d)⁻¹
            rw [inv_inv] at hc
            rw [hc, inv_mul_cancel]
          refine ⟨dz⁻¹ * (d⁻¹ * dz * d), (QuotientGroup.eq_one_iff _).mp h1, ?_⟩
          group
        have hD_norm_Mz : ∀ d ∈ D, ∀ m ∈ Mz, d * m * d⁻¹ ∈ Mz := by
          rintro d hd m ⟨hmM, hm_dz⟩
          refine ⟨hD_norm_M d hd m hmM, Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_⟩
          have hw_eq : w = dz.1 := Set.mem_singleton_iff.mp hw
          subst w
          obtain ⟨k, hkK, hdk⟩ := hdz_mod_K ⟨d, hd⟩
          have hdk_val : d⁻¹ * dz.1 * d = dz.1 * k.1 := congrArg Subtype.val hdk
          have hcm_dz : dz.1 * m = m * dz.1 := (Subgroup.mem_centralizer_iff.mp hm_dz) dz.1 rfl
          have hcm_k : k.1 * m = m * k.1 := (hK_cent_M k hkK m hmM).eq
          calc dz.1 * (d * m * d⁻¹) = d * ((d⁻¹ * dz.1 * d) * m) * d⁻¹ := by group
            _ = d * ((dz.1 * k.1) * m) * d⁻¹ := by rw [hdk_val]
            _ = d * (dz.1 * (m * k.1)) * d⁻¹ := by rw [mul_assoc dz.1 k.1 m, hcm_k]
            _ = d * ((m * dz.1) * k.1) * d⁻¹ := by rw [← mul_assoc dz.1 m k.1, hcm_dz]
            _ = d * (m * (d⁻¹ * dz.1 * d)) * d⁻¹ := by rw [mul_assoc m dz.1 k.1, ← hdk_val]
            _ = (d * m * d⁻¹) * dz.1 := by group
        -- Enlarge `K` to `Kz = Subgroup.closure (K ∪ {dz})`:
        let Kz : Subgroup ↥D := Subgroup.closure ((K : Set ↥D) ∪ {dz})
        have hK_le_Kz : K ≤ Kz := fun k hk ↦ Subgroup.subset_closure (Or.inl hk)
        have hKz_norm : Kz.Normal := by
          refine ⟨fun x hx d ↦ ?_⟩
          refine Subgroup.closure_induction
            (fun u hu ↦ by
              rcases hu with huK | hudz
              · exact Subgroup.subset_closure (Or.inl (hK_norm.conj_mem u huK d))
              · have hu_eq : u = dz := Set.mem_singleton_iff.mp hudz
                subst u
                obtain ⟨k, hkK, hdk⟩ := hdz_mod_K d⁻¹
                have hdk' : d * dz * d⁻¹ = dz * k := by simpa only [inv_inv] using hdk
                rw [hdk']
                exact Kz.mul_mem (Subgroup.subset_closure (Or.inr rfl))
                  (Subgroup.subset_closure (Or.inl hkK)))
            (by simp)
            (fun u₁ u₂ _ _ ih1 ih2 ↦ by
              rw [show d * (u₁ * u₂) * d⁻¹ = (d * u₁ * d⁻¹) * (d * u₂ * d⁻¹) from by group]
              exact Kz.mul_mem ih1 ih2)
            (fun u _ ih ↦ by
              rw [show d * u⁻¹ * d⁻¹ = (d * u * d⁻¹)⁻¹ from by group]
              exact Kz.inv_mem ih) hx
        have _ : Kz.Normal := hKz_norm
        have hKz_cent_Mz : ∀ k ∈ Kz, ∀ m ∈ Mz, Commute k.1 m := by
          intro k hk m hm
          refine Subgroup.closure_induction
            (fun u hu ↦ by
              rcases hu with huK | hudz
              · exact hK_cent_M u huK m hm.1
              · have hu_eq : u = dz := Set.mem_singleton_iff.mp hudz
                subst u
                rw [commute_iff_eq]
                exact (Subgroup.mem_centralizer_iff.mp hm.2) dz.1 rfl)
            (Commute.one_left m)
            (fun _ _ _ _ ih1 ih2 ↦ ih1.mul_left ih2)
            (fun _ _ ih ↦ ih.inv_left) hk
        -- Quotient `↥D ⧸ Kz` has strictly smaller cardinality than `↥D ⧸ K`:
        let fQ : (↥D ⧸ K) →* (↥D ⧸ Kz) := QuotientGroup.map K Kz (MonoidHom.id ↥D)
          (by rw [Subgroup.comap_id]; exact hK_le_Kz)
        have hfQ_surj : Function.Surjective fQ := by
          intro q
          obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective Kz q
          exact ⟨πK d, rfl⟩
        have hPKz_fin : Finite (↥D ⧸ Kz) := @Finite.of_surjective _ _ hPK_fin fQ hfQ_surj
        have hfQ_ninj : ¬ Function.Injective fQ := by
          intro hinj
          have hdz_Kz : dz ∈ Kz := Subgroup.subset_closure (Or.inr rfl)
          have h1 : fQ (πK dz) = fQ (πK 1) := by
            rw [map_one πK, map_one fQ]
            change QuotientGroup.mk' Kz dz = 1
            exact (QuotientGroup.eq_one_iff dz).mpr hdz_Kz
          exact hz_ne (hinj h1)
        have hcard_lt : Nat.card (↥D ⧸ Kz) < Nat.card (↥D ⧸ K) :=
          @nat_card_lt_of_surjective_not_injective' _ _ hPK_fin hPKz_fin fQ hfQ_surj hfQ_ninj
        exact ih Kz hKz_norm (hHK.trans hK_le_Kz) hPKz_fin (by omega)
          Mz hMz_ne hD_norm_Mz hKz_cent_Mz
  by_contra hCH_ne
  have hD_norm_CH : ∀ d ∈ D, ∀ m ∈ Subgroup.centralizer (H : Set Q),
      d * m * d⁻¹ ∈ Subgroup.centralizer (H : Set Q) := by
    intro d hd m hm
    rw [Subgroup.mem_centralizer_iff] at hm ⊢
    intro h hh
    have hd_inv : d⁻¹ ∈ D := D.inv_mem hd
    have hnorm_inv : d⁻¹ * h * d ∈ H := by
      simpa only [inv_inv] using hH_normD d⁻¹ hd_inv h hh
    have h1 := hm (d⁻¹ * h * d) hnorm_inv
    calc h * (d * m * d⁻¹) = d * ((d⁻¹ * h * d) * m) * d⁻¹ := by group
      _ = d * (m * (d⁻¹ * h * d)) * d⁻¹ := by rw [h1]
      _ = (d * m * d⁻¹) * h := by group
  have hHD_cent_CH : ∀ k ∈ H.subgroupOf D, ∀ m ∈ Subgroup.centralizer (H : Set Q),
      Commute k.1 m := by
    intro k hk m hm
    rw [commute_iff_eq]
    exact (Subgroup.mem_centralizer_iff.mp hm) k.1 hk
  exact hstep (Nat.card (↥D ⧸ H.subgroupOf D)) (H.subgroupOf D) hHD_norm le_rfl
    hDH_fin le_rfl (Subgroup.centralizer (H : Set Q)) hCH_ne hD_norm_CH hHD_cent_CH

end ShiftGrowthFormalization

end BurnsideFrontier
/-! ## Axiom Audit -/

#print axioms BurnsideFrontier.exponent_five_derivedSeriesStep_bot_locallyFinite
#print axioms BurnsideFrontier.unconditional_free_cell_of_shear
#print axioms BurnsideFrontier.shifted_normalizers_inter_derived_nine
#print axioms BurnsideFrontier.shifted_normalizers_inter_locallyFinite
#print axioms BurnsideFrontier.one_shift_word_trivial_finite
#print axioms BurnsideFrontier.fpf_order_five_split_excluded_of_u_pair_finite
#print axioms BurnsideFrontier.centralizer_residual_bot_of_no_fpf_split
