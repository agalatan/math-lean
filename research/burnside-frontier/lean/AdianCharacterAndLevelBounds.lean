-- gemini-6135, #617
import AdianAutomorphismsAndMorseWitness

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#617, Refs #48, #543, #593,
#595, #597, #599, #600, #604, #609, #615), importing `AdianAutomorphismsAndMorseWitness`
(`0` `sorry`, `0` `native_decide`, `0` warnings, standard axioms only):

1. **FC-Quotient Finiteness, `S101` §1 Crossing Lemma, and `S120` (`ADIANEIGHTEEN.md` §§2–3)
   18-Block & Five-Shear Grid Bounds (`exponent_five_fg_finite_of_fc_quotient_finite`,
   `edgePartners_crossing_fc`, `adianEighteen_two_partners_finite`,
   `adianEighteen_both_coincidences_finite`, `adianEighteen_shearGrid_row_le_one`,
   `adianEighteen_shearGrid_col1_le_one`, `adianEighteen_shearGrid_col0_and_col2_le_one`):**
   - Defines `fcCenter G` (`{g : G | (centralizer {g}).FiniteIndex}`) as a normal subgroup of any
     group `G` and proves unconditionally (`0` HWW, `0` Kostrikin) via Schreier's lemma + Dicman's
     lemma (`fc_element_normalClosure_finite`) that any finitely generated group `G` of exponent
     dividing `5` with `Finite (G ⧸ fcCenter G)` is `Finite`.
   - Proves `S101` (`EDGEPARTNERS.md` §1) `edgePartners_crossing_fc` directly from
     `PartnerSystem G` and `hfi`, with zero extra axioms.
   - Formalizes all `S120` (`ADIANEIGHTEEN.md` §§2–3) reductions: two distinct `D_i, D_j ∈ F(m)`
     force `Finite G`, both `18`-block coincidences `H(u, v) ∧ H(v, u)` force `Finite G`, and on
     the `5 × 5` shear grid `W_{k, i}`, every row `k` and each of the first three columns `0, 1, 2`
     admit at most one partner mark in an infinite `2`-generated exponent-`5` group (with column `1`
     requiring neither `hfi` nor centralization axioms).

2. **`S121` (`ADIANLEVELS.md` §§2–3) Sharp `5^5` / `5^3` Level Bounds & Recursion, `S122`
   (`ADIANDESCENT.md` §1) Six-Test Common-Triple Descent, and `S125` (`ADIANROTATION.md` §§1–2)
   Fixed-Mark & Four-Level Descent Lemmas (`adianLevels_quotient_S_card_le_3125`,
   `adianLevels_quotient_J_card_le_125_and_class_two`, `adianLevels_sharpness_3125`,
   `adianLevels_sharpness_125`, `adianLevels_allPairsFinite_iff`, `adianDescent_six_tests_iff`,
   `adianRotation_short_long_and_two_marks_finite_iff`, `adianRotation_four_d_descent_lemma`):**
   - Proves unconditionally (`0` HWW, `0` cosets) for any six values `(p₀, p₁, p₂, q₀, q₁, q₂)` in
     an exponent-`5` group that killing `S = {A₁, A₂, B₀, B₂}` normally inside `H` leaves order
     `≤ 3125` (`5^5`), killing `J = ⟨P_i Q_j⟩` normally inside `H` leaves order `≤ 125` (`5^3`)
     and nilpotency class `≤ 2`, and constructs explicit exponent-`5` semidirect models of orders
     `3125` and `125` (exact class `2`) attaining both bounds.
   - Proves `S121` §3's recursion `AllPairsFinite H ↔ AllPairsFinite J ∧ 8 tests` under
     `PartnerSystem G` and `hfi`, and `S122` §1's six-test descent for any common triple `(x, y, z)`
     via Zorn's lemma, quotient preservation of `finiteResidual`, and a 3-line deduction of
     `F(u) ≤ T(u, w)` and `[R(⟨u^Q⟩), R(⟨w^Q⟩)] = 1`.
   - Proves `S125` §1's unconditional `8`/`10`-letter `(A, C)` and `(A_i, A_j)` criteria (`0`
     `PartnerSystem`) and `S125` §2's unconditional four-level `d_0..d_3 = 1` descent lemma
     (`Finite ↥H₁ → Finite ↥H₀ ∧ H₁ = ⊥`).

3. **100% HWW-Free Pure-Mathlib `S123`–`S124` Central-Charge Identity, Unconditional `G_4 / ⟨⟨H^5⟩⟩`
   Survival of the Fifth Character `χ`, and Universal Finite-Index Perfect-Residual Obstruction
   (`s124_wreath_fifth_power_diagonal_central`,
   `s124_charge_eq_s123_chi_on_level2_inter_fifthClosure`,
   `s123_chi_survives_g4_and_separates_len5_and_s128`,
   `finiteResidual_le_commutator_of_finiteIndex`,
   `burnside25_s123_chi_no_finiteIndex_extension`):**
   - Constructs the class-`3` exponent-`5` group `N23` over `ZMod 5` and the labelled shift group
     `WreathN23 = (Fin 5 → N23) ⋊ Fin 5` directly in pure Mathlib (`0` HWW table), proves the
     3-equation cyclic invariant `InvWreath` forcing `w ^ 5` to be diagonal central in `WreathN23`
     for every `w ∈ ⟨X, Y⟩`, and constructs the `5^16`-element subgroup `SubEWreath ≤ WreathN23`
     (projecting to `5^7` in `Q_16`) with explicit degree-`3` polynomial homomorphism
     `thetaWreathHom : ↥SubEWreath →* Multiplicative (ZMod 5)`.
   - Proves `λ|_{H ∩ K} = χ|_{H ∩ K}` with **zero HWW input**, proves unconditionally that `χ`
     descends to a surjective character on the image of `H` inside `G_4 / ⟨⟨H^5⟩⟩` (killing all
     `341` words of length `≤ 4` to the fifth power and all `h ^ 5` for `h ∈ H`), and certifies
     nonzero charges `(1, 1, 1, 4)` on `(x² y x y⁻¹)⁵` (length `5`), `S124`'s `Z = (x y² x² y)⁵`,
     and `S128`'s `U⁵ = (x y⁻¹ x² y⁻²)⁵`, `V⁵ = (x y⁻² x² y⁻¹)⁵`.
   - Proves unconditionally that `finiteResidual G ≤ ⁅M, M⁆` for every finite-index subgroup `M` of
     a finitely generated exponent-`5` group `G` with `[(finiteResidual G).FiniteIndex]`, and
     deduces (under explicit hypotheses `hfiB` and `hwChi_R`) that `S123`'s `χ` cannot extend to
     **any** finite-index overgroup `M ≥ H_B` in `Burnside25`, so descent of `χ` to `H_B` forces
     `¬ H_B.FiniteIndex` and `Burnside25Infinite`.
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Section 1: FC-Quotient Finiteness, `S101` §1 Crossing, and `S120` 18-Block & Shear Grid -/

private lemma conj_centralizer_le {G : Type*} [Group G] (g x : G) :
    (Subgroup.centralizer ({x} : Set G)).map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer ({g * x * g⁻¹} : Set G) := by
  rintro _ ⟨c, hc, rfl⟩
  refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
  obtain rfl := Set.mem_singleton_iff.mp hy
  have hcx : x * c = c * x := Subgroup.mem_centralizer_iff.mp hc x (Set.mem_singleton x)
  change (g * x * g⁻¹) * (g * c * g⁻¹) = (g * c * g⁻¹) * (g * x * g⁻¹)
  calc (g * x * g⁻¹) * (g * c * g⁻¹) = g * (x * c) * g⁻¹ := by group
    _ = g * (c * x) * g⁻¹ := by rw [hcx]
    _ = (g * c * g⁻¹) * (g * x * g⁻¹) := by group

private lemma map_conj_finiteIndex {G : Type*} [Group G] (C : Subgroup G) [hC : C.FiniteIndex]
    (g : G) : (C.map (MulAut.conj g).toMonoidHom).FiniteIndex := by
  let S := C.map (MulAut.conj g).toMonoidHom
  have hQ : Finite (G ⧸ C) := Subgroup.finiteIndex_iff_finite_quotient.mp hC
  let f : G ⧸ C → G ⧸ S :=
    Quotient.lift (fun u : G ↦ QuotientGroup.mk (g * u * g⁻¹)) (fun u1 u2 h12 ↦ by
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ?_
      have hm : u1⁻¹ * u2 ∈ C := QuotientGroup.leftRel_apply.mp h12
      change (g * u1 * g⁻¹)⁻¹ * (g * u2 * g⁻¹) ∈ S
      refine ⟨u1⁻¹ * u2, hm, ?_⟩
      change g * (u1⁻¹ * u2) * g⁻¹ = (g * u1 * g⁻¹)⁻¹ * (g * u2 * g⁻¹)
      group)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨QuotientGroup.mk (g⁻¹ * w * g), ?_⟩
    change QuotientGroup.mk (g * (g⁻¹ * w * g) * g⁻¹) = QuotientGroup.mk w
    have heq : g * (g⁻¹ * w * g) * g⁻¹ = w := by group
    rw [heq]
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective f hsurj)

/-- The FC-center `FC(G) = {g ∈ G | [G : C_G(g)] < ∞}` of a group `G`. -/
def fcCenter (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | (Subgroup.centralizer ({g} : Set G)).FiniteIndex}
  one_mem' := by
    have htop : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
      ext x
      simp [Subgroup.mem_centralizer_iff]
    change (Subgroup.centralizer ({(1 : G)} : Set G)).FiniteIndex
    rw [htop]
    infer_instance
  mul_mem' := by
    intro a b ha hb
    have : (Subgroup.centralizer ({a} : Set G)).FiniteIndex := ha
    have : (Subgroup.centralizer ({b} : Set G)).FiniteIndex := hb
    have hle : Subgroup.centralizer ({a} : Set G) ⊓ Subgroup.centralizer ({b} : Set G) ≤
        Subgroup.centralizer ({a * b} : Set G) := by
      intro x ⟨hxa, hxb⟩
      refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
      obtain rfl := Set.mem_singleton_iff.mp hy
      have ca : a * x = x * a := Subgroup.mem_centralizer_iff.mp hxa a (Set.mem_singleton a)
      have cb : b * x = x * b := Subgroup.mem_centralizer_iff.mp hxb b (Set.mem_singleton b)
      calc (a * b) * x = a * (b * x) := by group
        _ = a * (x * b) := by rw [cb]
        _ = (a * x) * b := by group
        _ = (x * a) * b := by rw [ca]
        _ = x * (a * b) := by group
    exact Subgroup.finiteIndex_of_le hle
  inv_mem' := by
    intro a ha
    have : (Subgroup.centralizer ({a} : Set G)).FiniteIndex := ha
    have hle : Subgroup.centralizer ({a} : Set G) ≤ Subgroup.centralizer ({a⁻¹} : Set G) := by
      intro x hx
      refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
      obtain rfl := Set.mem_singleton_iff.mp hy
      have ca : a * x = x * a := Subgroup.mem_centralizer_iff.mp hx a (Set.mem_singleton a)
      calc a⁻¹ * x = a⁻¹ * (x * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * x) * a⁻¹ := by rw [ca]
        _ = x * a⁻¹ := by group
    exact Subgroup.finiteIndex_of_le hle

instance fcCenter_normal (G : Type*) [Group G] : (fcCenter G).Normal where
  conj_mem x hx g := by
    have : (Subgroup.centralizer ({x} : Set G)).FiniteIndex := hx
    have : ((Subgroup.centralizer ({x} : Set G)).map
      (MulAut.conj g).toMonoidHom).FiniteIndex := map_conj_finiteIndex _ g
    exact Subgroup.finiteIndex_of_le (conj_centralizer_le g x)

private lemma finite_of_normal_quotient_finite_loc {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Finite ↥N) (hQ : Finite (G ⧸ N)) : Finite G := by
  let _ : Fintype ↥N := Fintype.ofFinite ↥N
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  classical
  let sec : G ⧸ N → G := fun q ↦ Quotient.out q
  refine Finite.of_surjective (fun p : (G ⧸ N) × ↥N ↦ sec p.1 * p.2.1) ?_
  intro g
  let q : G ⧸ N := QuotientGroup.mk g
  have hq : QuotientGroup.mk (sec q) = q := Quotient.out_eq q
  have hmem : (sec q)⁻¹ * g ∈ N := QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
  exact ⟨(q, ⟨(sec q)⁻¹ * g, hmem⟩), by simp⟩

private lemma finite_sup_normal {G : Type*} [Group G] (N₁ N₂ : Subgroup G)
    [hN₁ : N₁.Normal] (hf₁ : Finite ↥N₁) (hf₂ : Finite ↥N₂) :
    Finite ↥(N₁ ⊔ N₂) := by
  let ProdSub : Subgroup G :=
    { carrier := {g : G | ∃ a ∈ N₁, ∃ b ∈ N₂, g = a * b}
      one_mem' := ⟨1, one_mem N₁, 1, one_mem N₂, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * (b₁ * a₂ * b₁⁻¹), mul_mem ha₁ (hN₁.conj_mem a₂ ha₂ b₁),
          b₁ * b₂, mul_mem hb₁ hb₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨b⁻¹ * a⁻¹ * b, by simpa using hN₁.conj_mem a⁻¹ (inv_mem ha) b⁻¹,
          b⁻¹, inv_mem hb, ?_⟩
        group }
  have hsup_le : N₁ ⊔ N₂ ≤ ProdSub := by
    refine sup_le ?_ ?_
    · intro a ha; exact ⟨a, ha, 1, one_mem N₂, (mul_one a).symm⟩
    · intro b hb; exact ⟨1, one_mem N₁, b, hb, (one_mul b).symm⟩
  let _ : Finite ↥N₁ := hf₁
  let _ : Finite ↥N₂ := hf₂
  have hProd_fin : Finite ↥ProdSub := by
    refine Finite.of_surjective
      (fun p : ↥N₁ × ↥N₂ ↦ (⟨p.1.1 * p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩ : ↥ProdSub)) ?_
    rintro ⟨g, a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact Finite.of_injective (Subgroup.inclusion hsup_le) (Subgroup.inclusion_injective hsup_le)

/-- **Unconditional FC-Quotient Finiteness Theorem (`0` Kostrikin, `0` HWW):** Any finitely
generated group `G` of exponent dividing `5` whose quotient `G ⧸ fcCenter G` is finite is itself
`Finite` (by Schreier's lemma on `fcCenter G` and Dicman's lemma `fc_element_normalClosure_finite`). -/
theorem exponent_five_fg_finite_of_fc_quotient_finite {G : Type*} [Group G] [hFG : Group.FG G]
    (h5 : IsExponentFive G) (hQ : Finite (G ⧸ fcCenter G)) :
    Finite G := by
  have hFI : (fcCenter G).FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hQ
  have hFC_fg : Group.FG ↥(fcCenter G) := @Subgroup.fg_of_index_ne_zero G _ (fcCenter G) hFG hFI
  classical
  obtain ⟨S_set, hS_top, hS_fin⟩ := Group.fg_iff.mp hFC_fg
  let S : Finset ↥(fcCenter G) := hS_fin.toFinset
  -- Build a normal finite subgroup `N_S` containing the images of all `s ∈ S`, hence `fcCenter G`.
  have hex : ∀ T : Finset ↥(fcCenter G),
      ∃ N : Subgroup G, N.Normal ∧ Finite ↥N ∧ ∀ s ∈ T, (s : G) ∈ N := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · refine ⟨⊥, inferInstance, ?_, fun _ h ↦ by simp at h⟩
      exact Finite.of_surjective (fun _ : Unit ↦ (1 : ↥(⊥ : Subgroup G))) (by
        rintro ⟨x, hx⟩
        rw [Subgroup.mem_bot] at hx
        subst hx
        exact ⟨(), rfl⟩)
    · intro s T _ ih
      rcases ih with ⟨N₀, hN₀_norm, hN₀_fin, hT_in⟩
      have : N₀.Normal := hN₀_norm
      let Ns := Subgroup.normalClosure ({(s : G)} : Set G)
      have hNs_fin : Finite ↥Ns := fc_element_normalClosure_finite h5 s.1 s.2
      refine ⟨Ns ⊔ N₀, inferInstance, finite_sup_normal Ns N₀ hNs_fin hN₀_fin, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | htT
      · exact Subgroup.mem_sup_left (Subgroup.subset_normalClosure (Set.mem_singleton _))
      · exact Subgroup.mem_sup_right (hT_in t htT)
  rcases hex S with ⟨N, hN_norm, hN_fin, hS_in⟩
  have : N.Normal := hN_norm
  have hFC_le_N : fcCenter G ≤ N := by
    intro g hg
    have hmem : (⟨g, hg⟩ : ↥(fcCenter G)) ∈ Subgroup.closure (S : Set ↥(fcCenter G)) := by
      rw [Set.Finite.coe_toFinset, hS_top]; trivial
    have hsub : Subgroup.closure (S : Set ↥(fcCenter G)) ≤ N.comap (fcCenter G).subtype := by
      rw [Subgroup.closure_le]
      intro s hs
      exact hS_in s hs
    exact hsub hmem
  let factorHom : G ⧸ fcCenter G →* G ⧸ N :=
    QuotientGroup.lift (fcCenter G) (QuotientGroup.mk' N) (fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr (hFC_le_N hx))
  have hsurj : Function.Surjective factorHom := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hQN_fin : Finite (G ⧸ N) := @Finite.of_surjective _ _ hQ factorHom hsurj
  exact finite_of_normal_quotient_finite_loc N hN_fin hQN_fin

private lemma exp5_sq_cube_loc {G : Type*} [Group G] (h5 : IsExponentFive G) (g : G) :
    (g ^ 2) ^ 3 = g ∧ (g ^ 3) ^ 2 = g := by
  have h6 : g ^ 6 = g := by
    calc g ^ 6 = g ^ 5 * g := by group
      _ = g := by rw [h5 g, one_mul]
  exact ⟨by calc (g ^ 2) ^ 3 = g ^ 6 := by group
           _ = g := h6,
         by calc (g ^ 3) ^ 2 = g ^ 6 := by group
           _ = g := h6⟩

private lemma exp5_pow_gen_eq {G : Type*} [Group G] (h5 : IsExponentFive G) (c : G)
    (ℓ : Fin 5) (hℓ : ℓ ≠ 0) :
    ∃ m : ℕ, (c ^ ℓ.1) ^ m = c := by
  have hpos : 1 ≤ ℓ.1 := Nat.one_le_iff_ne_zero.mpr fun h ↦ hℓ (Fin.ext h)
  have hle : ℓ.1 ≤ 4 := Nat.le_sub_one_of_lt ℓ.2
  generalize ℓ.1 = r at hpos hle
  interval_cases r
  · exact ⟨1, by simp⟩
  · exact ⟨3, (exp5_sq_cube_loc h5 c).1⟩
  · exact ⟨2, (exp5_sq_cube_loc h5 c).2⟩
  · exact ⟨4, by
      calc (c ^ 4) ^ 4 = (c ^ 5) ^ 3 * c := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = c := by rw [h5 c, one_pow, one_mul]⟩

private lemma closure_pair_pow_fin5 {G : Type*} [Group G] (h5 : IsExponentFive G) (x c : G)
    (ℓ : Fin 5) (hℓ : ℓ ≠ 0) :
    Subgroup.closure ({x, c ^ ℓ.1} : Set G) = Subgroup.closure ({x, c} : Set G) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzx | hz
    · rw [hzx]; exact Subgroup.subset_closure (Set.mem_insert x {c})
    · rw [Set.mem_singleton_iff.mp hz]
      exact pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton c))) ℓ.1
  · rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzx | hz
    · rw [hzx]; exact Subgroup.subset_closure (Set.mem_insert x _)
    · rw [Set.mem_singleton_iff.mp hz]
      rcases exp5_pow_gen_eq h5 c ℓ hℓ with ⟨m, hm⟩
      have hm_mem := pow_mem
        (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton (c ^ ℓ.1)))) m
      rwa [hm] at hm_mem

private lemma normalClosure_le_of_conj_mem {G : Type*} [Group G] {s : Set G} {K : Subgroup G}
    (h : ∀ y ∈ s, ∀ g : G, g * y * g⁻¹ ∈ K) : Subgroup.normalClosure s ≤ K := by
  let N : Subgroup G :=
    { carrier := {x : G | ∀ g : G, g * x * g⁻¹ ∈ K}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {a b} ha hb g ↦ by
        have heq : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
        rw [heq]; exact K.mul_mem (ha g) (hb g)
      inv_mem' := fun {a} ha g ↦ by
        have heq : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
        rw [heq]; exact K.inv_mem (ha g) }
  have _ : N.Normal := ⟨fun x hx u g ↦ by
    have heq : g * (u * x * u⁻¹) * g⁻¹ = (g * u) * x * (g * u)⁻¹ := by group
    rw [heq]; exact hx (g * u)⟩
  have hle : Subgroup.normalClosure s ≤ N := Subgroup.normalClosure_le_normal fun y hy g ↦ h y hy g
  exact fun x hx ↦ by simpa using hle hx 1

private lemma map_finiteResidual_le_loc {A B : Type*} [Group A] [Group B] (f : A →* B) :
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
    have hfx : f x ∈ N := (QuotientGroup.eq_one_iff _).mp hq
    exact (QuotientGroup.eq_one_iff _).mpr hfx
  have hA_fin : Finite (A ⧸ N.comap f) := Finite.of_injective liftHom hinj
  have hfiA : (N.comap f).FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hA_fin
  exact Subgroup.mem_sInf.mp ha (N.comap f) ⟨inferInstance, hfiA⟩

private lemma subtype_closure_pair_eq_top_loc {G : Type*} [Group G] (x y : G) :
    let M := Subgroup.closure ({x, y} : Set G)
    Subgroup.closure ({(⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩ : ↥M),
      ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩} :
      Set ↥M) = ⊤ := by
  intro M
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ _
  let S := Subgroup.closure ({(⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩ : ↥M),
    ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩} : Set ↥M)
  have hmap : z ∈ S.map M.subtype := by
    rw [MonoidHom.map_closure, Set.image_pair]
    exact hz
  rcases hmap with ⟨w, hw, hwz⟩
  have heq : w = ⟨z, hz⟩ := Subtype.ext hwz
  rwa [← heq]

private lemma fg_closure_pair_loc {G : Type*} [Group G] (x y : G) :
    Group.FG ↥(Subgroup.closure ({x, y} : Set G)) := by
  let M := Subgroup.closure ({x, y} : Set G)
  let xM : ↥M := ⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩
  let yM : ↥M := ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  have hfin : ({xM, yM} : Set ↥M).Finite := (Set.finite_singleton yM).insert xM
  exact Group.fg_iff.mpr ⟨{xM, yM}, subtype_closure_pair_eq_top_loc x y, hfin⟩

private def commBracketIterLoc {G : Type*} [Group G] (c : G) : ℕ → G → G
  | 0, w => w
  | i + 1, w =>
    let u := commBracketIterLoc c i w
    u⁻¹ * (c⁻¹ * u * c)

private lemma commBracketIterLoc_finite_descent {G : Type*} [Group G] (h5 : IsExponentFive G)
    (c : G) :
    ∀ (i : ℕ) (w : G),
      Finite ↥(Subgroup.closure ({commBracketIterLoc c i w, c} : Set G)) →
        Finite ↥(Subgroup.closure ({w, c} : Set G)) := by
  intro i
  induction i with
  | zero => exact fun _ h ↦ h
  | succ i ih =>
    intro w h
    set u := commBracketIterLoc c i w
    have hstep : commBracketIterLoc c (i + 1) w = u⁻¹ * (c⁻¹ * u * c) := rfl
    rw [hstep] at h
    have hcl : Subgroup.closure ({u⁻¹ * (c⁻¹ * u * c), c} : Set G) =
        Subgroup.closure ({c, u⁻¹ * c * u} : Set G) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hxu | hx
        · rw [hxu]
          have hcm : c ∈ Subgroup.closure ({c, u⁻¹ * c * u} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert c _)
          have hucm : u⁻¹ * c * u ∈ Subgroup.closure ({c, u⁻¹ * c * u} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem c (Set.mem_singleton _))
          have hmem : (u⁻¹ * c * u)⁻¹ * c ∈ Subgroup.closure ({c, u⁻¹ * c * u} : Set G) :=
            mul_mem (inv_mem hucm) hcm
          have heq : (u⁻¹ * c * u)⁻¹ * c = u⁻¹ * (c⁻¹ * u * c) := by group
          rwa [heq] at hmem
        · rw [Set.mem_singleton_iff.mp hx]
          exact Subgroup.subset_closure (Set.mem_insert c _)
      · rw [Subgroup.closure_le]
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hxc | hx
        · rw [hxc]
          exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton c))
        · rw [Set.mem_singleton_iff.mp hx]
          have hbrm : u⁻¹ * (c⁻¹ * u * c) ∈
              Subgroup.closure ({u⁻¹ * (c⁻¹ * u * c), c} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert _ _)
          have hcm : c ∈ Subgroup.closure ({u⁻¹ * (c⁻¹ * u * c), c} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton c))
          have hmem : c * (u⁻¹ * (c⁻¹ * u * c))⁻¹ ∈
              Subgroup.closure ({u⁻¹ * (c⁻¹ * u * c), c} : Set G) :=
            mul_mem hcm (inv_mem hbrm)
          have heq : c * (u⁻¹ * (c⁻¹ * u * c))⁻¹ = u⁻¹ * c * u := by group
          rwa [heq] at hmem
    rw [hcl, exponent_five_adjacent_finite_iff h5 c u, Set.pair_comm c u] at h
    exact ih w h

private lemma commBracketIterLoc_mem_lcs {Q : Type*} [Group Q] (c w : Q) :
    ∀ i : ℕ, commBracketIterLoc c i w ∈ (⊤ : Subgroup Q).lowerCentralSeries i
  | 0 => by simp [commBracketIterLoc, Subgroup.lowerCentralSeries_zero]
  | i + 1 => by
    set u := commBracketIterLoc c i w
    have hstep : commBracketIterLoc c (i + 1) w = u⁻¹ * (c⁻¹ * u * c) := rfl
    rw [hstep]
    have hcomm : ⁅u⁻¹, c⁻¹⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries (i + 1) := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator
        (inv_mem (commBracketIterLoc_mem_lcs c w i)) (Subgroup.mem_top c⁻¹)
    have heq : ⁅u⁻¹, c⁻¹⁆ = u⁻¹ * (c⁻¹ * u * c) := by
      change u⁻¹ * c⁻¹ * (u⁻¹)⁻¹ * (c⁻¹)⁻¹ = _; group
    rwa [← heq]

/-- **`EDGEPARTNERS.md` §1 (`S101`) Crossing Lemma (`h ∈ FC(G)`):** In any `2`-generated group
`G = ⟨a, t⟩` of exponent dividing `5` equipped with a `PartnerSystem G` and finite-index pair
residuals `hfi`, put `c = t⁻¹ a t`, `e = t⁻¹ c t`, `H₀ = ⟨a, c⟩`, `H₁ = ⟨c, e⟩`. If `h ∈ H₀`,
`⟨x, c⟩ = H₁`, `ℓ ≠ 0 : Fin 5`, and both `x ∈ F(h)` and `(c^ℓ)⁻¹ x c^ℓ ∈ F(h)`, then
`h ∈ fcCenter G`. -/
theorem edgePartners_crossing_fc {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G) (a t : G) (hgen : Subgroup.closure ({a, t} : Set G) = ⊤)
    (hfi : ∀ u v : G, (finiteResidual ↥(Subgroup.closure ({u, v} : Set G))).FiniteIndex)
    (h : G) (hh : h ∈ Subgroup.closure ({a, t⁻¹ * a * t} : Set G))
    (x : G)
    (hxc : Subgroup.closure ({x, t⁻¹ * a * t} : Set G) =
      Subgroup.closure ({t⁻¹ * a * t, t⁻¹ * (t⁻¹ * a * t) * t} : Set G))
    (ℓ : Fin 5) (hℓ : ℓ ≠ 0)
    (hx_Fh : x ∈ ps.F h)
    (hxℓ_Fh : ((t⁻¹ * a * t) ^ ℓ.1)⁻¹ * x * (t⁻¹ * a * t) ^ ℓ.1 ∈ ps.F h) :
    h ∈ fcCenter G := by
  set c := t⁻¹ * a * t
  set e := t⁻¹ * c * t
  set H₀ := Subgroup.closure ({a, c} : Set G)
  set H₁ := Subgroup.closure ({c, e} : Set G)
  have hcl_xℓ : Subgroup.closure ({x, c ^ ℓ.1} : Set G) = H₁ :=
    (closure_pair_pow_fin5 h5 x c ℓ hℓ).trans hxc
  -- Step 1: `ps.adj_cent` on `x, c^ℓ` puts `h` in `D = centralizer K_{H₁}`!
  let KH₁ : Subgroup G := (finiteResidual ↥H₁).map H₁.subtype
  let D : Subgroup G := Subgroup.centralizer (KH₁ : Set G)
  have hh_D : h ∈ D := by
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    let iso : ↥(Subgroup.closure ({x, c ^ ℓ.1} : Set G)) ≃* ↥H₁ :=
      MulEquiv.subgroupCongr hcl_xℓ
    have hk' : iso.symm k ∈ finiteResidual ↥(Subgroup.closure ({x, c ^ ℓ.1} : Set G)) := by
      simpa using map_finiteResidual_le_loc iso.symm.toMonoidHom ⟨k, hk, rfl⟩
    exact (ps.adj_cent h x (c ^ ℓ.1) hx_Fh hxℓ_Fh (iso.symm k) hk').symm.eq
  -- Step 2: `H₁ = H₀^t`, so `[D ⊓ U, (D ⊓ U)^t] = 1` where `U = K_{H₀}`!
  let U : Subgroup G := (finiteResidual ↥H₀).map H₀.subtype
  have hH₀_conj : H₀.map (MulAut.conj t⁻¹).toMonoidHom = H₁ := by
    rw [MonoidHom.map_closure, Set.image_pair]
    change Subgroup.closure ({t⁻¹ * a * t⁻¹⁻¹, t⁻¹ * c * t⁻¹⁻¹} : Set G) = H₁
    rw [inv_inv]
  let iso01 : ↥H₀ ≃* ↥H₁ :=
    (Subgroup.equivMapOfInjective H₀ _ (MulAut.conj t⁻¹).injective).trans
      (MulEquiv.subgroupCongr hH₀_conj)
  have hU_conj_le : ∀ u ∈ U, t⁻¹ * u * t ∈ KH₁ := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨iso01 k, map_finiteResidual_le_loc iso01.toMonoidHom ⟨k, hk, rfl⟩, ?_⟩
    change t⁻¹ * k.1 * t⁻¹⁻¹ = t⁻¹ * k.1 * t
    rw [inv_inv]
  have hc_in_H₀ : c ∈ H₀ := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton c))
  have hc_in_H₁ : c ∈ H₁ := Subgroup.subset_closure (Set.mem_insert c {e})
  have hc_norm_D : ∀ g ∈ D, c⁻¹ * g * c ∈ D := by
    intro g hg
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    have hk_fwd : ⟨c, hc_in_H₁⟩ * k * ⟨c, hc_in_H₁⟩⁻¹ ∈ finiteResidual ↥H₁ :=
      (finiteResidual_normal ↥H₁).conj_mem k hk ⟨c, hc_in_H₁⟩
    have hcm : (c * k.1 * c⁻¹) * g = g * (c * k.1 * c⁻¹) :=
      Subgroup.mem_centralizer_iff.mp hg _ ⟨_, hk_fwd, rfl⟩
    calc k.1 * (c⁻¹ * g * c) = c⁻¹ * ((c * k.1 * c⁻¹) * g) * c := by group
      _ = c⁻¹ * (g * (c * k.1 * c⁻¹)) * c := by rw [hcm]
      _ = (c⁻¹ * g * c) * k.1 := by group
  have hc_norm_U : ∀ u ∈ U, c⁻¹ * u * c ∈ U := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨c, hc_in_H₀⟩⁻¹ * k * ⟨c, hc_in_H₀⟩,
      by simpa using (finiteResidual_normal ↥H₀).conj_mem k hk ⟨c, hc_in_H₀⟩⁻¹, rfl⟩
  have hDU_comm : ∀ u₁ ∈ D ⊓ U, ∀ u₂ ∈ D ⊓ U, Commute u₁ (t⁻¹ * u₂ * t) := by
    rintro u₁ ⟨hu₁D, _⟩ u₂ ⟨_, hu₂U⟩
    exact (Subgroup.mem_centralizer_iff.mp hu₁D _ (hU_conj_le u₂ hu₂U)).symm
  have h5DU : IsExponentFive ↥(D ⊓ U) := fun u ↦ Subtype.ext (h5 u.1)
  have hDU_class2 : ∀ u₁ u₂ w : ↥(D ⊓ U), ⁅⁅u₁, u₂⁆, w⁆ = 1 :=
    two_engel_class_two_of_exp_five h5DU (fun u₁ u₂ ↦
      Subtype.ext (commuting_translate_two_engel h5 (D ⊓ U) t hDU_comm u₁.1 u₁.2 u₂.1 u₂.2))
  have hDU_solv : derivedSeriesStep 2 (D ⊓ U) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    change g ∈ ⁅⁅D ⊓ U, D ⊓ U⁆, ⁅D ⊓ U, D ⊓ U⁆⁆ at hg
    have hcent_der : ⁅D ⊓ U, D ⊓ U⁆ ≤ Subgroup.centralizer (D ⊓ U : Set G) := by
      rw [Subgroup.commutator_le]
      intro u₁ hu₁ u₂ hu₂
      refine Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_
      have h1 : ⁅u₁, u₂⁆ * w * ⁅u₁, u₂⁆⁻¹ * w⁻¹ = 1 :=
        congrArg Subtype.val (hDU_class2 ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ⟨w, hw⟩)
      symm
      calc ⁅u₁, u₂⁆ * w = (⁅u₁, u₂⁆ * w * ⁅u₁, u₂⁆⁻¹ * w⁻¹) * (w * ⁅u₁, u₂⁆) := by group
        _ = w * ⁅u₁, u₂⁆ := by rw [h1, one_mul]
    have hsub : ⁅⁅D ⊓ U, D ⊓ U⁆, D ⊓ U⁆ = ⊥ := by
      rw [← le_bot_iff, Subgroup.commutator_le]
      intro c₁ hc₁ c₂ hc₂
      have hcm : c₂ * c₁ = c₁ * c₂ := Subgroup.mem_centralizer_iff.mp (hcent_der hc₁) c₂ hc₂
      rw [Subgroup.mem_bot]
      change c₁ * c₂ * c₁⁻¹ * c₂⁻¹ = 1
      calc c₁ * c₂ * c₁⁻¹ * c₂⁻¹ = (c₁ * c₂) * c₁⁻¹ * c₂⁻¹ := by group
        _ = (c₂ * c₁) * c₁⁻¹ * c₂⁻¹ := by rw [hcm]
        _ = 1 := by group
    have hmono : ⁅⁅D ⊓ U, D ⊓ U⁆, ⁅D ⊓ U, D ⊓ U⁆⁆ ≤ ⁅⁅D ⊓ U, D ⊓ U⁆, D ⊓ U⁆ :=
      Subgroup.commutator_mono le_rfl (Subgroup.commutator_le.mpr fun u₁ hu₁ u₂ hu₂ ↦
        mul_mem (mul_mem (mul_mem hu₁ hu₂) (inv_mem hu₁)) (inv_mem hu₂))
    have h0 := hmono hg
    rwa [hsub, Subgroup.mem_bot] at h0
  -- Step 3: Engel descent in `H₀` makes `h, c` partners!
  have : (finiteResidual ↥H₀).FiniteIndex := hfi a c
  let Q₀ := ↥H₀ ⧸ finiteResidual ↥H₀
  have : Finite Q₀ := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5H₀ : IsExponentFive ↥H₀ := fun z ↦ Subtype.ext (h5 z.1)
  have hP5_Q₀ : IsPGroup 5 Q₀ := by
    intro q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨1, by rw [pow_one, ← QuotientGroup.mk_pow, h5H₀ z, QuotientGroup.mk_one]⟩
  obtain ⟨m, hm_bot⟩ :=
    (Subgroup.nilpotent_iff_lowerCentralSeries (G := Q₀)).mp hP5_Q₀.isNilpotent
  have hw_DH₀ : ∀ i : ℕ, commBracketIterLoc c i h ∈ D ⊓ H₀ := by
    intro i
    induction i with
    | zero => exact ⟨hh_D, hh⟩
    | succ i ih =>
      dsimp [commBracketIterLoc]
      rcases ih with ⟨ihD, ihH⟩
      exact ⟨D.mul_mem (D.inv_mem ihD) (hc_norm_D _ ihD),
        H₀.mul_mem (H₀.inv_mem ihH) (H₀.mul_mem (H₀.mul_mem (H₀.inv_mem hc_in_H₀) ihH) hc_in_H₀)⟩
  let π₀ : ↥H₀ →* Q₀ := QuotientGroup.mk' (finiteResidual ↥H₀)
  let c₀ : ↥H₀ := ⟨c, hc_in_H₀⟩
  let h₀ : ↥H₀ := ⟨h, hh⟩
  have hiter_Q₀ : ∀ i : ℕ,
      π₀ ⟨commBracketIterLoc c i h, (hw_DH₀ i).2⟩ = commBracketIterLoc (π₀ c₀) i (π₀ h₀) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      dsimp [commBracketIterLoc]
      set wi : ↥H₀ := ⟨commBracketIterLoc c i h, (hw_DH₀ i).2⟩
      have hsub : (⟨wi.1⁻¹ * (c⁻¹ * wi.1 * c), (hw_DH₀ (i + 1)).2⟩ : ↥H₀) =
          wi⁻¹ * (c₀⁻¹ * wi * c₀) := rfl
      rw [hsub, map_mul, map_inv, map_mul, map_mul, map_inv, ih]
  set wm := commBracketIterLoc c m h
  have hwm_U : wm ∈ U := by
    have hlcs := commBracketIterLoc_mem_lcs (π₀ c₀) (π₀ h₀) m
    rw [← hiter_Q₀ m, hm_bot, Subgroup.mem_bot] at hlcs
    exact ⟨⟨wm, (hw_DH₀ m).2⟩, (QuotientGroup.eq_one_iff _).mp hlcs, rfl⟩
  have hwm_DU : wm ∈ D ⊓ U := ⟨(hw_DH₀ m).1, hwm_U⟩
  have hwmc_DU : c⁻¹ * wm * c ∈ D ⊓ U := ⟨hc_norm_D wm (hw_DH₀ m).1, hc_norm_U wm hwm_U⟩
  let pairDU := Subgroup.closure ({wm, c⁻¹ * wm * c} : Set G)
  have hpair_le : pairDU ≤ D ⊓ U := by
    rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzw | hz
    · rw [hzw]; exact hwm_DU
    · rw [Set.mem_singleton_iff.mp hz]; exact hwmc_DU
  have hpair_fg : Group.FG ↥pairDU :=
    Group.fg_iff.mpr ⟨{⟨wm, Subgroup.subset_closure (Set.mem_insert _ _)⟩,
      ⟨c⁻¹ * wm * c, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩},
      subtype_closure_pair_eq_top_loc wm (c⁻¹ * wm * c),
      (Set.finite_singleton _).insert _⟩
  have hpair_fin : Finite ↥pairDU :=
    exponent_five_derivedSeriesStep_bot_locallyFinite h5 2 (D ⊓ U) hDU_solv pairDU hpair_le hpair_fg
  rw [exponent_five_adjacent_finite_iff h5 wm c] at hpair_fin
  have hhc_fin : Finite ↥(Subgroup.closure ({h, c} : Set G)) :=
    commBracketIterLoc_finite_descent h5 c m h hpair_fin
  -- Step 4: `c, x ∈ F(h) → H₁ ≤ F(h) → c, e ∈ F(h)`, and `⟨c, t⟩ = G` gives `[h, K_G] = 1`!
  have hc_Fh : c ∈ ps.F h := (ps.mem_F h c).mpr hhc_fin
  have hH₁_le_Fh : H₁ ≤ ps.F h := by
    rw [← hxc, Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzx | hz
    · rw [hzx]; exact hx_Fh
    · rw [Set.mem_singleton_iff.mp hz]; exact hc_Fh
  have he_Fh : e ∈ ps.F h :=
    hH₁_le_Fh (Subgroup.subset_closure (Set.mem_insert_of_mem c (Set.mem_singleton e)))
  have hct_top : Subgroup.closure ({c, t} : Set G) = ⊤ := by
    rw [← hgen]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hzc | hz
      · rw [hzc]
        exact mul_mem (mul_mem
          (inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton t))))
          (Subgroup.subset_closure (Set.mem_insert a {t})))
          (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton t)))
      · rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton t))
    · rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]
        have hcm : c ∈ Subgroup.closure ({c, t} : Set G) :=
          Subgroup.subset_closure (Set.mem_insert c {t})
        have htm : t ∈ Subgroup.closure ({c, t} : Set G) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem c (Set.mem_singleton t))
        have hmem : t * c * t⁻¹ ∈ Subgroup.closure ({c, t} : Set G) :=
          mul_mem (mul_mem htm hcm) (inv_mem htm)
        have heq : t * c * t⁻¹ = a := by dsimp [c]; group
        rwa [heq] at hmem
      · rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem c (Set.mem_singleton t))
  let isoCT : ↥(Subgroup.closure ({c, t} : Set G)) ≃* G :=
    (MulEquiv.subgroupCongr hct_top).trans Subgroup.topEquiv
  let KG : Subgroup G := (finiteResidual ↥(Subgroup.closure ({c, t} : Set G))).map
    (Subgroup.closure ({c, t} : Set G)).subtype
  have : (finiteResidual ↥(Subgroup.closure ({c, t} : Set G))).FiniteIndex := hfi c t
  have hKG_fi : KG.FiniteIndex := by
    have hQ : Finite (↥(Subgroup.closure ({c, t} : Set G)) ⧸
        finiteResidual ↥(Subgroup.closure ({c, t} : Set G))) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
    let fQ : (↥(Subgroup.closure ({c, t} : Set G)) ⧸
        finiteResidual ↥(Subgroup.closure ({c, t} : Set G))) → G ⧸ KG :=
      Quotient.lift (fun u ↦ QuotientGroup.mk u.1) (fun u1 u2 h12 ↦ by
        apply Quotient.sound
        refine QuotientGroup.leftRel_apply.mpr ?_
        exact ⟨u1⁻¹ * u2, QuotientGroup.leftRel_apply.mp h12, rfl⟩)
    have hsurj : Function.Surjective fQ := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk (isoCT.symm g), by
        change QuotientGroup.mk (isoCT.symm g).1 = QuotientGroup.mk g
        have hv : (isoCT.symm g).1 = g := congrArg id (isoCT.apply_symm_apply g)
        rw [hv]⟩
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
  have : KG.FiniteIndex := hKG_fi
  have hKG_le_Ch : KG ≤ Subgroup.centralizer ({h} : Set G) := by
    rintro _ ⟨k, hk, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
    rw [Set.mem_singleton_iff.mp hy]
    exact (ps.adj_cent h c t hc_Fh he_Fh k hk).eq
  exact Subgroup.finiteIndex_of_le hKG_le_Ch

/-- `S120` (`ADIANEIGHTEEN.md` §1) 18-block hit predicate `r p q p q p r = q p r p r p q`
(`p = u v`, `q = v u`, `r = u² v²`). -/
def adianEighteenHit {G : Type*} [Group G] (u v : G) : Prop :=
  let p := u * v
  let q := v * u
  let r := u ^ 2 * v ^ 2
  r * p * q * p * q * p * r = q * p * r * p * r * p * q

/-- `S120` (`ADIANEIGHTEEN.md` §1) base `D = v u² v`, translate `D_k = (v^k)⁻¹ D v^k`, and common
commutator `m = D₁² D₃ D²`. -/
def adianEighteenD {G : Type*} [Group G] (u v : G) (k : Fin 5) : G :=
  (v ^ k.1)⁻¹ * (v * u ^ 2 * v) * v ^ k.1

def adianEighteenM {G : Type*} [Group G] (u v : G) : G :=
  (adianEighteenD u v 1) ^ 2 * adianEighteenD u v 3 * (adianEighteenD u v 0) ^ 2

private lemma finite_comm_pair_exp_five {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x y : G) (hcomm : Commute x y) :
    Finite ↥(Subgroup.closure ({x, y} : Set G)) := by
  let L := Subgroup.closure ({x, y} : Set G)
  let xL : ↥L := ⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩
  let yL : ↥L := ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  have hgenL : Subgroup.closure ({xL, yL} : Set ↥L) = ⊤ := subtype_closure_pair_eq_top_loc x y
  have hcommL : Commute xL yL := Subtype.ext hcomm.eq
  have h5L : IsExponentFive ↥L := fun u ↦ Subtype.ext (h5 u.1)
  have habel : ∀ a b : ↥L, Commute a b := by
    have h1 : ∀ z : ↥L, Commute xL z := by
      intro z
      have hz : z ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
      refine Subgroup.closure_induction
        (fun w hw ↦ by
          rcases Set.mem_insert_iff.mp hw with hwx | hw
          · rw [hwx]
          · rw [Set.mem_singleton_iff.mp hw]; exact hcommL)
        (Commute.one_right xL) (fun _ _ _ _ ha hb ↦ ha.mul_right hb)
        (fun _ _ ha ↦ ha.inv_right) hz
    have h2 : ∀ z : ↥L, Commute yL z := by
      intro z
      have hz : z ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
      refine Subgroup.closure_induction
        (fun w hw ↦ by
          rcases Set.mem_insert_iff.mp hw with hwx | hw
          · rw [hwx]; exact hcommL.symm
          · rw [Set.mem_singleton_iff.mp hw])
        (Commute.one_right yL) (fun _ _ _ _ ha hb ↦ ha.mul_right hb)
        (fun _ _ ha ↦ ha.inv_right) hz
    intro a b
    have ha : a ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
    refine Subgroup.closure_induction
      (fun w hw ↦ by
        rcases Set.mem_insert_iff.mp hw with hwx | hw
        · rw [hwx]; exact h1 b
        · rw [Set.mem_singleton_iff.mp hw]; exact h2 b)
      (Commute.one_left b) (fun _ _ _ _ ha' hb' ↦ ha'.mul_left hb')
      (fun _ _ ha' ↦ ha'.inv_left) ha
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
                rw [pow_mod_five_eq xL (h5L xL), pow_mod_five_eq yL (h5L yL)]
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
          _ = yL ^ (4 * j.1) * xL ^ (4 * i.1) := by rw [hxi, hyj]
          _ = xL ^ (4 * i.1) * yL ^ (4 * j.1) := (habel _ _).eq
          _ = xL ^ ((4 * i.1) % 5) * yL ^ ((4 * j.1) % 5) := by
                rw [pow_mod_five_eq xL (h5L xL), pow_mod_five_eq yL (h5L yL)] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hgenL, Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzx | hz
    · rw [hzx]; exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simp⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by simp⟩
  refine Finite.of_surjective (fun p : Fin 5 × Fin 5 ↦ xL ^ p.1.1 * yL ^ p.2.1) ?_
  intro q
  have hq : q ∈ S := by rw [hS_top]; trivial
  rcases hq with ⟨i, j, hij⟩
  exact ⟨(i, j), hij.symm⟩

/-- **`ADIANEIGHTEEN.md` §2 (`S120`) Two-Partner Finiteness Theorem:** In any `2`-generated group
`G = ⟨u, v⟩` of exponent dividing `5` with `PartnerSystem G` and `hfi`, if two distinct translates
`D_i, D_j` (`i ≠ j : Fin 5`) belong to `F(m)`, then `Finite G`. -/
theorem adianEighteen_two_partners_finite {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G) (u v : G) (hgen : Subgroup.closure ({u, v} : Set G) = ⊤)
    (hfi : ∀ a b : G, (finiteResidual ↥(Subgroup.closure ({a, b} : Set G))).FiniteIndex)
    (i j : Fin 5) (hij : i ≠ j)
    (hi : adianEighteenD u v i ∈ ps.F (adianEighteenM u v))
    (hj : adianEighteenD u v j ∈ ps.F (adianEighteenM u v)) :
    Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨{u, v}, hgen, by simp⟩
  set D₀ := v * u ^ 2 * v
  set m := adianEighteenM u v
  set d : Fin 5 := j - i
  have hd : d ≠ 0 := sub_ne_zero.mpr hij.symm
  have hDj_eq : (v ^ d.1)⁻¹ * adianEighteenD u v i * v ^ d.1 = adianEighteenD u v j := by
    have hmod : (i.1 + d.1) % 5 = j.1 := congrArg Fin.val (add_sub_cancel i j)
    calc (v ^ d.1)⁻¹ * adianEighteenD u v i * v ^ d.1
        = (v ^ (i.1 + d.1))⁻¹ * D₀ * v ^ (i.1 + d.1) := by
            dsimp [adianEighteenD, D₀]; rw [pow_add]; group
      _ = (v ^ ((i.1 + d.1) % 5))⁻¹ * D₀ * v ^ ((i.1 + d.1) % 5) := by
            rw [← pow_mod_five_eq v (h5 v) (i.1 + d.1)]
      _ = adianEighteenD u v j := by dsimp [adianEighteenD, D₀]; rw [hmod]
  have hDiv_top : Subgroup.closure ({adianEighteenD u v i, v ^ d.1} : Set G) = ⊤ := by
    rw [closure_pair_pow_fin5 h5 _ v d hd, ← hgen]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      let Cuv := Subgroup.closure ({u, v} : Set G)
      have hum : u ∈ Cuv := Subgroup.subset_closure (Set.mem_insert u {v})
      have hvm : v ∈ Cuv := Subgroup.subset_closure (Set.mem_insert_of_mem u (Set.mem_singleton v))
      rcases Set.mem_insert_iff.mp hz with hzd | hz
      · rw [hzd]; dsimp [adianEighteenD]
        exact Cuv.mul_mem (Cuv.mul_mem (Cuv.inv_mem (Cuv.pow_mem hvm i.1))
          (Cuv.mul_mem (Cuv.mul_mem hvm (Cuv.pow_mem hum 2)) hvm)) (Cuv.pow_mem hvm i.1)
      · rw [Set.mem_singleton_iff.mp hz]; exact hvm
    · rw [Subgroup.closure_le]
      intro z hz
      let CDv := Subgroup.closure ({adianEighteenD u v i, v} : Set G)
      have hDim : adianEighteenD u v i ∈ CDv := Subgroup.subset_closure (Set.mem_insert _ _)
      have hvm : v ∈ CDv := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton v))
      rcases Set.mem_insert_iff.mp hz with hzu | hz
      · rw [hzu]
        have hD0m : D₀ ∈ CDv := by
          have heq : v ^ i.1 * adianEighteenD u v i * (v ^ i.1)⁻¹ = D₀ := by
            dsimp [adianEighteenD, D₀]; group
          rw [← heq]
          exact CDv.mul_mem (CDv.mul_mem (CDv.pow_mem hvm i.1) hDim) (CDv.inv_mem (CDv.pow_mem hvm i.1))
        have hu_rec : (v⁻¹ * D₀ * v⁻¹) ^ 3 = u := by
          have h1 : v⁻¹ * D₀ * v⁻¹ = u ^ 2 := by dsimp [D₀]; group
          rw [h1]
          exact (exp5_sq_cube_loc h5 u).1
        have hm_mem :=
          CDv.pow_mem (CDv.mul_mem (CDv.mul_mem (CDv.inv_mem hvm) hD0m) (CDv.inv_mem hvm)) 3
        rwa [hu_rec] at hm_mem
      · rw [Set.mem_singleton_iff.mp hz]; exact hvm
  -- `ps.adj_cent` puts `m ∈ fcCenter G`!
  have hm_FC : m ∈ fcCenter G := by
    let S := Subgroup.closure ({adianEighteenD u v i, v ^ d.1} : Set G)
    let isoS : ↥S ≃* G := (MulEquiv.subgroupCongr hDiv_top).trans Subgroup.topEquiv
    let KS : Subgroup G := (finiteResidual ↥S).map S.subtype
    have : (finiteResidual ↥S).FiniteIndex := hfi _ _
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
          have hv : (isoS.symm g).1 = g := congrArg id (isoS.apply_symm_apply g)
          rw [hv]⟩
      exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
    have : KS.FiniteIndex := hKS_fi
    have hle : KS ≤ Subgroup.centralizer ({m} : Set G) := by
      rintro _ ⟨k, hk, rfl⟩
      refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
      rw [Set.mem_singleton_iff.mp hy]
      have hj' : (v ^ d.1)⁻¹ * adianEighteenD u v i * v ^ d.1 ∈ ps.F m := by
        rw [hDj_eq]; exact hj
      exact (ps.adj_cent m _ (v ^ d.1) hi hj' k hk).eq
    exact Subgroup.finiteIndex_of_le hle
  -- `m = h⁻¹ * ((a⁻¹ * h * a)⁻¹ * h * (a⁻¹ * h * a))` with `a = D₀^2`, `h = a⁻¹ * v^3`!
  set a := D₀ ^ 2
  set h := a⁻¹ * v ^ 3
  have hm_bracket : m = h⁻¹ * ((a⁻¹ * h * a)⁻¹ * h * (a⁻¹ * h * a)) := by
    have hv6 : (v ^ 3)⁻¹ * (v ^ 3)⁻¹ = v⁻¹ := by
      calc (v ^ 3)⁻¹ * (v ^ 3)⁻¹ = (v ^ 5 * v)⁻¹ := by group
        _ = v⁻¹ := by rw [h5 v, one_mul]
    have hv6' : v ^ 3 * v ^ 3 = v := by
      calc v ^ 3 * v ^ 3 = v ^ 5 * v := by group
        _ = v := by rw [h5 v, one_mul]
    have hD5 : D₀ ^ 2 * D₀ ^ 2 = D₀⁻¹ := by
      apply mul_left_cancel (a := D₀)
      rw [mul_inv_cancel]
      calc D₀ * (D₀ ^ 2 * D₀ ^ 2) = D₀ ^ 5 := by group
        _ = 1 := h5 D₀
    have hm1 : m = (v⁻¹ * D₀ ^ 2 * v) * ((v ^ 3)⁻¹ * D₀ * v ^ 3) * D₀ ^ 2 := by
      dsimp [m, adianEighteenM, adianEighteenD]
      change ((v ^ 1)⁻¹ * D₀ * v ^ 1) ^ 2 * ((v ^ 3)⁻¹ * D₀ * v ^ 3) *
        ((v ^ 0)⁻¹ * D₀ * v ^ 0) ^ 2 = _
      simp only [pow_zero, pow_one, pow_two]
      group
    have hstep : ((v ^ 3)⁻¹ * (v ^ 3)⁻¹) * D₀ ^ 2 * (v ^ 3 * v ^ 3) *
          ((v ^ 3)⁻¹ * (D₀ ^ 2 * D₀ ^ 2)⁻¹ * v ^ 3) * D₀ ^ 2 =
        h⁻¹ * ((a⁻¹ * h * a)⁻¹ * h * (a⁻¹ * h * a)) := by
      change ((v ^ 3)⁻¹ * (v ^ 3)⁻¹) * a * (v ^ 3 * v ^ 3) *
          ((v ^ 3)⁻¹ * (a * a)⁻¹ * v ^ 3) * a =
        (a⁻¹ * v ^ 3)⁻¹ * ((a⁻¹ * (a⁻¹ * v ^ 3) * a)⁻¹ * (a⁻¹ * v ^ 3) * (a⁻¹ * (a⁻¹ * v ^ 3) * a))
      group
    calc m = (v⁻¹ * D₀ ^ 2 * v) * ((v ^ 3)⁻¹ * D₀ * v ^ 3) * D₀ ^ 2 := hm1
      _ = ((v ^ 3)⁻¹ * (v ^ 3)⁻¹) * D₀ ^ 2 * (v ^ 3 * v ^ 3) *
            ((v ^ 3)⁻¹ * (D₀ ^ 2 * D₀ ^ 2)⁻¹ * v ^ 3) * D₀ ^ 2 := by
            simp only [hv6, hv6', hD5, inv_inv, mul_assoc]
      _ = h⁻¹ * ((a⁻¹ * h * a)⁻¹ * h * (a⁻¹ * h * a)) := hstep
  have hha_top : Subgroup.closure ({h, a} : Set G) = ⊤ := by
    rw [← hgen]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      let Cuv := Subgroup.closure ({u, v} : Set G)
      have hum : u ∈ Cuv := Subgroup.subset_closure (Set.mem_insert u {v})
      have hvm : v ∈ Cuv := Subgroup.subset_closure (Set.mem_insert_of_mem u (Set.mem_singleton v))
      have hD0m : D₀ ∈ Cuv := Cuv.mul_mem (Cuv.mul_mem hvm (Cuv.pow_mem hum 2)) hvm
      rcases Set.mem_insert_iff.mp hz with hzh | hz
      · rw [hzh]; exact Cuv.mul_mem (Cuv.inv_mem (Cuv.pow_mem hD0m 2)) (Cuv.pow_mem hvm 3)
      · rw [Set.mem_singleton_iff.mp hz]; exact Cuv.pow_mem hD0m 2
    · rw [Subgroup.closure_le]
      intro z hz
      let Cha := Subgroup.closure ({h, a} : Set G)
      have hhm : h ∈ Cha := Subgroup.subset_closure (Set.mem_insert h {a})
      have ham : a ∈ Cha := Subgroup.subset_closure (Set.mem_insert_of_mem h (Set.mem_singleton a))
      have hvm : v ∈ Cha := by
        have hv_rec : (a * h) ^ 2 = v := by
          have h1 : a * h = v ^ 3 := by dsimp [h]; group
          rw [h1]; exact (exp5_sq_cube_loc h5 v).2
        rw [← hv_rec]; exact Cha.pow_mem (Cha.mul_mem ham hhm) 2
      have hD0m : D₀ ∈ Cha := by
        rw [← (exp5_sq_cube_loc h5 D₀).1]; exact Cha.pow_mem ham 3
      rcases Set.mem_insert_iff.mp hz with hzu | hz
      · rw [hzu]
        have hu_rec : (v⁻¹ * D₀ * v⁻¹) ^ 3 = u := by
          have h1 : v⁻¹ * D₀ * v⁻¹ = u ^ 2 := by dsimp [D₀]; group
          rw [h1]; exact (exp5_sq_cube_loc h5 u).1
        rw [← hu_rec]; exact Cha.pow_mem (Cha.mul_mem (Cha.mul_mem (Cha.inv_mem hvm) hD0m) (Cha.inv_mem hvm)) 3
      · rw [Set.mem_singleton_iff.mp hz]; exact hvm
  -- Modulo `fcCenter G`, `π h` commutes with `(π a)⁻¹ * π h * π a`, so `G ⧸ fcCenter G` is finite!
  let Q := G ⧸ fcCenter G
  let π : G →* Q := QuotientGroup.mk' (fcCenter G)
  have h5Q : IsExponentFive Q := by
    intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5 g, QuotientGroup.mk_one]
  have hm_bar : π m = 1 := (QuotientGroup.eq_one_iff _).mpr hm_FC
  have hh_comm : Commute (π h) ((π a)⁻¹ * π h * π a) := by
    set xQ := π h
    set yQ := (π a)⁻¹ * π h * π a
    have h1 : xQ⁻¹ * (yQ⁻¹ * xQ * yQ) = 1 := by
      simpa [hm_bracket, map_mul, map_inv, xQ, yQ] using hm_bar
    change xQ * yQ = yQ * xQ
    calc xQ * yQ = yQ * xQ * (xQ⁻¹ * (yQ⁻¹ * xQ * yQ)) := by group
      _ = yQ * xQ := by rw [h1, mul_one]
  have hadj_fin : Finite ↥(Subgroup.closure ({π h, (π a)⁻¹ * π h * π a} : Set Q)) :=
    finite_comm_pair_exp_five h5Q (π h) ((π a)⁻¹ * π h * π a) hh_comm
  rw [exponent_five_adjacent_finite_iff h5Q (π h) (π a)] at hadj_fin
  have hQ_top : Subgroup.closure ({π h, π a} : Set Q) = ⊤ := by
    rw [← Set.image_pair, ← MonoidHom.map_closure, hha_top, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (fcCenter G))
  rw [hQ_top] at hadj_fin
  have hQ_fin : Finite Q := @Finite.of_equiv _ _ hadj_fin Subgroup.topEquiv.toEquiv
  exact exponent_five_fg_finite_of_fc_quotient_finite h5 hQ_fin

/-- **`ADIANEIGHTEEN.md` §§1–2 (`S120`) Incompatibility of the Two 18-Block Coincidences Under
Infinitude:** In any `2`-generated group `G = ⟨u, v⟩` of exponent dividing `5` with
`PartnerSystem G` and `hfi`, `adianEighteenHit u v` and `adianEighteenHit v u` together force
`Finite G`. -/
theorem adianEighteen_both_coincidences_finite {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G) (u v : G) (hgen : Subgroup.closure ({u, v} : Set G) = ⊤)
    (hfi : ∀ a b : G, (finiteResidual ↥(Subgroup.closure ({a, b} : Set G))).FiniteIndex)
    (huv : adianEighteenHit u v) (hvu : adianEighteenHit v u) :
    Finite G := by
  set D₀ := adianEighteenD u v 0
  set D₁ := adianEighteenD u v 1
  set m := adianEighteenM u v
  have hfirst : (u ^ 2 * v ^ 2 * (u * v)) * (v * u ^ 2 * v) = m := by
    have hm_exp : m = u ^ 2 * v ^ 2 * u ^ 4 * v ^ 5 * u ^ 2 * v ^ 2 * u ^ 2 * v := by
      dsimp [m, adianEighteenM, adianEighteenD]
      simp only [pow_succ, pow_zero, one_mul]
      group
    rw [hm_exp, h5 v, mul_one]
    calc (u ^ 2 * v ^ 2 * (u * v)) * (v * u ^ 2 * v)
        = u ^ 2 * v ^ 2 * (1 * u) * v ^ 2 * u ^ 2 * v := by simp only [pow_two]; group
      _ = u ^ 2 * v ^ 2 * (u ^ 5 * u) * v ^ 2 * u ^ 2 * v := by rw [h5 u]
      _ = u ^ 2 * v ^ 2 * u ^ 4 * u ^ 2 * v ^ 2 * u ^ 2 * v := by group
  have hsecond : ((v * u)⁻¹ * v)⁻¹ * ((u * v ^ 2 * u) * (v ^ 2 * u ^ 2 * (v * u))) *
      ((v * u)⁻¹ * v) = m := by
    rw [← hfirst]
    simp only [pow_two]
    group
  have hcomm0 : Commute m (D₀⁻¹ * m * D₀) := by
    have hcross : Commute ((u ^ 2 * v ^ 2 * (u * v)) * (v * u ^ 2 * v))
        ((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v))) := by
      have h20 := congrArg (· * (u * v)) huv
      change ((u ^ 2 * v ^ 2 * (u * v)) * (v * u ^ 2 * v)) *
          ((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v))) = _
      calc ((u ^ 2 * v ^ 2 * (u * v)) * (v * u ^ 2 * v)) *
              ((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v)))
          = (u ^ 2 * v ^ 2 * (u * v) * (v * u) * (u * v) * (v * u) * (u * v) * (u ^ 2 * v ^ 2)) *
              (u * v) := by simp only [pow_two]; group
        _ = ((v * u) * (u * v) * (u ^ 2 * v ^ 2) * (u * v) * (u ^ 2 * v ^ 2) * (u * v) * (v * u)) *
              (u * v) := h20
        _ = ((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v))) *
              ((u ^ 2 * v ^ 2 * (u * v)) * (v * u ^ 2 * v)) := by simp only [pow_two]; group
    rw [hfirst] at hcross
    have hconj : D₀⁻¹ * ((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v))) * D₀ = m := by
      rw [← hfirst]; dsimp [D₀, adianEighteenD]; simp only [pow_zero, pow_two]; group
    change m * (D₀⁻¹ * m * D₀) = (D₀⁻¹ * m * D₀) * m
    calc m * (D₀⁻¹ * m * D₀)
        = (D₀⁻¹ * ((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v))) * D₀) * (D₀⁻¹ * m * D₀) := by
            rw [hconj]
      _ = D₀⁻¹ * (((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v))) * m) * D₀ := by group
      _ = D₀⁻¹ * (m * ((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v)))) * D₀ := by rw [hcross.symm.eq]
      _ = (D₀⁻¹ * m * D₀) * (D₀⁻¹ * ((v * u ^ 2 * v) * (u ^ 2 * v ^ 2 * (u * v))) * D₀) := by group
      _ = (D₀⁻¹ * m * D₀) * m := by rw [hconj]
  have hcomm1 : Commute m (D₁⁻¹ * m * D₁) := by
    have hcross : Commute ((v ^ 2 * u ^ 2 * (v * u)) * (u * v ^ 2 * u))
        ((u * v ^ 2 * u) * (v ^ 2 * u ^ 2 * (v * u))) := by
      have h20 := congrArg (· * (v * u)) hvu
      change ((v ^ 2 * u ^ 2 * (v * u)) * (u * v ^ 2 * u)) *
          ((u * v ^ 2 * u) * (v ^ 2 * u ^ 2 * (v * u))) = _
      calc ((v ^ 2 * u ^ 2 * (v * u)) * (u * v ^ 2 * u)) *
              ((u * v ^ 2 * u) * (v ^ 2 * u ^ 2 * (v * u)))
          = (v ^ 2 * u ^ 2 * (v * u) * (u * v) * (v * u) * (u * v) * (v * u) * (v ^ 2 * u ^ 2)) *
              (v * u) := by simp only [pow_two]; group
        _ = ((u * v) * (v * u) * (v ^ 2 * u ^ 2) * (v * u) * (v ^ 2 * u ^ 2) * (v * u) * (u * v)) *
              (v * u) := h20
        _ = ((u * v ^ 2 * u) * (v ^ 2 * u ^ 2 * (v * u))) *
              ((v ^ 2 * u ^ 2 * (v * u)) * (u * v ^ 2 * u)) := by simp only [pow_two]; group
    set g := (v * u)⁻¹ * v
    set B := (u * v ^ 2 * u) * (v ^ 2 * u ^ 2 * (v * u))
    set D' := u * v ^ 2 * u
    have hA' : (v ^ 2 * u ^ 2 * (v * u)) * (u * v ^ 2 * u) = D'⁻¹ * B * D' := by
      dsimp [B, D']; group
    rw [hA'] at hcross
    have hconj_g : Commute (g⁻¹ * (D'⁻¹ * B * D') * g) (g⁻¹ * B * g) := by
      change (g⁻¹ * (D'⁻¹ * B * D') * g) * (g⁻¹ * B * g) = _
      calc (g⁻¹ * (D'⁻¹ * B * D') * g) * (g⁻¹ * B * g)
          = g⁻¹ * ((D'⁻¹ * B * D') * B) * g := by group
        _ = g⁻¹ * (B * (D'⁻¹ * B * D')) * g := by rw [hcross.eq]
        _ = (g⁻¹ * B * g) * (g⁻¹ * (D'⁻¹ * B * D') * g) := by group
    have hgD' : g⁻¹ * D' * g = D₁ := by
      dsimp [g, D', D₁, adianEighteenD]; simp only [pow_succ, pow_zero, one_mul]; group
    have hg_all : g⁻¹ * (D'⁻¹ * B * D') * g = D₁⁻¹ * m * D₁ := by
      calc g⁻¹ * (D'⁻¹ * B * D') * g = (g⁻¹ * D' * g)⁻¹ * (g⁻¹ * B * g) * (g⁻¹ * D' * g) := by group
        _ = D₁⁻¹ * m * D₁ := by rw [hgD', hsecond]
    rw [hg_all, hsecond] at hconj_g
    exact hconj_g.symm
  have h0_Fm : D₀ ∈ ps.F m := by
    rw [ps.mem_F, ← exponent_five_adjacent_finite_iff h5 m D₀]
    exact finite_comm_pair_exp_five h5 m (D₀⁻¹ * m * D₀) hcomm0
  have h1_Fm : D₁ ∈ ps.F m := by
    rw [ps.mem_F, ← exponent_five_adjacent_finite_iff h5 m D₁]
    exact finite_comm_pair_exp_five h5 m (D₁⁻¹ * m * D₁) hcomm1
  exact adianEighteen_two_partners_finite h5 ps u v hgen hfi 0 1 (by decide) h0_Fm h1_Fm

/-- `S120` (`ADIANEIGHTEEN.md` §3) five-shear grid coordinates `s_k = a^k s`,
`x_{k, i} = (s_k^i)⁻¹ a s_k^i`, and `m_k = x_{k, 2} (s⁻¹ a s)⁻² a`. -/
def adianShearX {G : Type*} [Group G] (a s : G) (k i : Fin 5) : G :=
  ((a ^ k.1 * s) ^ i.1)⁻¹ * a * (a ^ k.1 * s) ^ i.1

def adianShearM {G : Type*} [Group G] (a s : G) (k : Fin 5) : G :=
  adianShearX a s k 2 * ((s⁻¹ * a * s) ^ 2)⁻¹ * a

private lemma adianShearX_two_eq {G : Type*} [Group G] (a s : G) (k : Fin 5) :
    adianShearX a s k 2 =
      ((s⁻¹ * a * s) ^ k.1)⁻¹ * ((s ^ 2)⁻¹ * a * s ^ 2) * (s⁻¹ * a * s) ^ k.1 := by
  have hlift : (s⁻¹ * a * s) ^ k.1 = s⁻¹ * a ^ k.1 * s := by
    induction k.1 with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, pow_succ]; group
  rw [hlift]
  dsimp [adianShearX]
  simp only [pow_two]
  group

/-- **`ADIANEIGHTEEN.md` §3 (`S120`) Shear-Grid Row Bound (`≤ 1` Mark per Row Under Infinitude):**
In any `2`-generated group `G = ⟨a, s⟩` of exponent dividing `5` with `PartnerSystem G` and `hfi`,
two distinct marks `x_{k, i}, x_{k, j} ∈ F(m_k)` (`i ≠ j : Fin 5`) in the same row `k` force
`Finite G`. -/
theorem adianEighteen_shearGrid_row_le_one {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G) (a s : G) (hgen : Subgroup.closure ({a, s} : Set G) = ⊤)
    (hfi : ∀ u v : G, (finiteResidual ↥(Subgroup.closure ({u, v} : Set G))).FiniteIndex)
    (k i j : Fin 5) (hij : i ≠ j)
    (hi : adianShearX a s k i ∈ ps.F (adianShearM a s k))
    (hj : adianShearX a s k j ∈ ps.F (adianShearM a s k)) :
    Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨{a, s}, hgen, by simp⟩
  set sk := a ^ k.1 * s
  set mk := adianShearM a s k
  set d : Fin 5 := j - i
  have hd : d ≠ 0 := sub_ne_zero.mpr hij.symm
  have hxj_eq : (sk ^ d.1)⁻¹ * adianShearX a s k i * sk ^ d.1 = adianShearX a s k j := by
    have hmod : (i.1 + d.1) % 5 = j.1 := congrArg Fin.val (add_sub_cancel i j)
    calc (sk ^ d.1)⁻¹ * adianShearX a s k i * sk ^ d.1
        = (sk ^ (i.1 + d.1))⁻¹ * a * sk ^ (i.1 + d.1) := by
            dsimp [adianShearX, sk]; rw [pow_add]; group
      _ = (sk ^ ((i.1 + d.1) % 5))⁻¹ * a * sk ^ ((i.1 + d.1) % 5) := by
            rw [← pow_mod_five_eq sk (h5 sk) (i.1 + d.1)]
      _ = adianShearX a s k j := by dsimp [adianShearX, sk]; rw [hmod]
  have hcl_top : Subgroup.closure ({adianShearX a s k i, sk ^ d.1} : Set G) = ⊤ := by
    rw [closure_pair_pow_fin5 h5 _ sk d hd, ← hgen]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      let Cas := Subgroup.closure ({a, s} : Set G)
      have ham : a ∈ Cas := Subgroup.subset_closure (Set.mem_insert a {s})
      have hsm : s ∈ Cas := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton s))
      have hskm : sk ∈ Cas := Cas.mul_mem (Cas.pow_mem ham k.1) hsm
      rcases Set.mem_insert_iff.mp hz with hzx | hz
      · rw [hzx]; exact Cas.mul_mem (Cas.mul_mem (Cas.inv_mem (Cas.pow_mem hskm i.1)) ham) (Cas.pow_mem hskm i.1)
      · rw [Set.mem_singleton_iff.mp hz]; exact hskm
    · rw [Subgroup.closure_le]
      intro z hz
      let Cxs := Subgroup.closure ({adianShearX a s k i, sk} : Set G)
      have hxim : adianShearX a s k i ∈ Cxs := Subgroup.subset_closure (Set.mem_insert _ _)
      have hskm : sk ∈ Cxs := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton sk))
      have ham : a ∈ Cxs := by
        have heq : sk ^ i.1 * adianShearX a s k i * (sk ^ i.1)⁻¹ = a := by
          dsimp [adianShearX, sk]; group
        rw [← heq]
        exact Cxs.mul_mem (Cxs.mul_mem (Cxs.pow_mem hskm i.1) hxim) (Cxs.inv_mem (Cxs.pow_mem hskm i.1))
      rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]; exact ham
      · rw [Set.mem_singleton_iff.mp hz]
        have heq : (a ^ k.1)⁻¹ * sk = s := by dsimp [sk]; group
        have hm_mem := Cxs.mul_mem (Cxs.inv_mem (Cxs.pow_mem ham k.1)) hskm
        rwa [heq] at hm_mem
  have hmk_FC : mk ∈ fcCenter G := by
    let S := Subgroup.closure ({adianShearX a s k i, sk ^ d.1} : Set G)
    let isoS : ↥S ≃* G := (MulEquiv.subgroupCongr hcl_top).trans Subgroup.topEquiv
    let KS : Subgroup G := (finiteResidual ↥S).map S.subtype
    have : (finiteResidual ↥S).FiniteIndex := hfi _ _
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
          have hv : (isoS.symm g).1 = g := congrArg id (isoS.apply_symm_apply g)
          rw [hv]⟩
      exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
    have : KS.FiniteIndex := hKS_fi
    have hle : KS ≤ Subgroup.centralizer ({mk} : Set G) := by
      rintro _ ⟨r, hr, rfl⟩
      refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
      rw [Set.mem_singleton_iff.mp hy]
      have hj' : (sk ^ d.1)⁻¹ * adianShearX a s k i * sk ^ d.1 ∈ ps.F mk := by
        rw [hxj_eq]; exact hj
      exact (ps.adj_cent mk _ (sk ^ d.1) hi hj' r hr).eq
    exact Subgroup.finiteIndex_of_le hle
  set hk := a⁻¹ * sk
  have hmk_bracket : mk = hk⁻¹ * ((a⁻¹ * hk * a)⁻¹ * hk * (a⁻¹ * hk * a)) := by
    have hb_eq : s⁻¹ * a * s = sk⁻¹ * a * sk := by
      dsimp [sk]
      have hc : (a ^ k.1)⁻¹ * a * a ^ k.1 = a := by
        rw [mul_assoc, (Commute.self_pow a k.1).eq, inv_mul_cancel_left]
      calc s⁻¹ * a * s = s⁻¹ * ((a ^ k.1)⁻¹ * a * a ^ k.1) * s := by rw [hc]
        _ = (a ^ k.1 * s)⁻¹ * a * (a ^ k.1 * s) := by group
    have hmk_def : mk = (sk ^ 2)⁻¹ * a * sk ^ 2 * ((s⁻¹ * a * s) ^ 2)⁻¹ * a := rfl
    have hsk_eq : sk = a * hk := by dsimp [hk]; group
    rw [hmk_def, hb_eq, hsk_eq]
    simp only [pow_two]
    group
  have hhka_top : Subgroup.closure ({hk, a} : Set G) = ⊤ := by
    rw [← hgen]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      let Cas := Subgroup.closure ({a, s} : Set G)
      have ham : a ∈ Cas := Subgroup.subset_closure (Set.mem_insert a {s})
      have hsm : s ∈ Cas := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton s))
      rcases Set.mem_insert_iff.mp hz with hzh | hz
      · rw [hzh]; exact Cas.mul_mem (Cas.inv_mem ham) (Cas.mul_mem (Cas.pow_mem ham k.1) hsm)
      · rw [Set.mem_singleton_iff.mp hz]; exact ham
    · rw [Subgroup.closure_le]
      intro z hz
      let Cha := Subgroup.closure ({hk, a} : Set G)
      have hhkm : hk ∈ Cha := Subgroup.subset_closure (Set.mem_insert hk {a})
      have ham : a ∈ Cha := Subgroup.subset_closure (Set.mem_insert_of_mem hk (Set.mem_singleton a))
      rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]; exact ham
      · rw [Set.mem_singleton_iff.mp hz]
        have heq : (a ^ k.1)⁻¹ * (a * hk) = s := by dsimp [hk, sk]; group
        rw [← heq]; exact Cha.mul_mem (Cha.inv_mem (Cha.pow_mem ham k.1)) (Cha.mul_mem ham hhkm)
  let Q := G ⧸ fcCenter G
  let π : G →* Q := QuotientGroup.mk' (fcCenter G)
  have h5Q : IsExponentFive Q := by
    intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5 g, QuotientGroup.mk_one]
  have hmk_bar : π mk = 1 := (QuotientGroup.eq_one_iff _).mpr hmk_FC
  have hhk_comm : Commute (π hk) ((π a)⁻¹ * π hk * π a) := by
    set xQ := π hk
    set yQ := (π a)⁻¹ * π hk * π a
    have h1 : xQ⁻¹ * (yQ⁻¹ * xQ * yQ) = 1 := by
      simpa [hmk_bracket, map_mul, map_inv, xQ, yQ] using hmk_bar
    change xQ * yQ = yQ * xQ
    calc xQ * yQ = yQ * xQ * (xQ⁻¹ * (yQ⁻¹ * xQ * yQ)) := by group
      _ = yQ * xQ := by rw [h1, mul_one]
  have hadj_fin : Finite ↥(Subgroup.closure ({π hk, (π a)⁻¹ * π hk * π a} : Set Q)) :=
    finite_comm_pair_exp_five h5Q (π hk) ((π a)⁻¹ * π hk * π a) hhk_comm
  rw [exponent_five_adjacent_finite_iff h5Q (π hk) (π a),
      ← Set.image_pair, ← MonoidHom.map_closure, hhka_top, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (fcCenter G))] at hadj_fin
  exact exponent_five_fg_finite_of_fc_quotient_finite h5
    (@Finite.of_equiv _ _ hadj_fin Subgroup.topEquiv.toEquiv)

/-- **`ADIANEIGHTEEN.md` §3 (`S120`) Shear-Grid Column `1` Bound (`0` `hfi`, `0` Centralization):**
In any `2`-generated group `G = ⟨a, s⟩` of exponent dividing `5` where `F(b)` (`b = s⁻¹ a s`) is a
subgroup of partners, two distinct column-`1` marks `x_{k, 1} ∈ F(m_k)` and `x_{l, 1} ∈ F(m_l)`
(`k ≠ l : Fin 5`) force `Finite G`. -/
theorem adianEighteen_shearGrid_col1_le_one {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a s : G) (hgen : Subgroup.closure ({a, s} : Set G) = ⊤)
    (Fb : Subgroup G)
    (hFb : ∀ g : G, g ∈ Fb ↔ Finite ↥(Subgroup.closure ({s⁻¹ * a * s, g} : Set G)))
    (k l : Fin 5) (hkl : k ≠ l)
    (hk : Finite ↥(Subgroup.closure ({adianShearM a s k, adianShearX a s k 1} : Set G)))
    (hl : Finite ↥(Subgroup.closure ({adianShearM a s l, adianShearX a s l 1} : Set G))) :
    Finite G := by
  set b := s⁻¹ * a * s
  set c := (s ^ 2)⁻¹ * a * s ^ 2
  have hx1 : ∀ r : Fin 5, adianShearX a s r 1 = b := by
    intro r
    dsimp [adianShearX, b]
    rw [pow_one]
    have hc : (a ^ r.1)⁻¹ * a * a ^ r.1 = a := by
      rw [mul_assoc, (Commute.self_pow a r.1).eq, inv_mul_cancel_left]
    calc (a ^ r.1 * s)⁻¹ * a * (a ^ r.1 * s) = s⁻¹ * ((a ^ r.1)⁻¹ * a * a ^ r.1) * s := by group
      _ = s⁻¹ * a * s := by rw [hc]
  rw [hx1 k, Set.pair_comm] at hk
  rw [hx1 l, Set.pair_comm] at hl
  have hdiff_Fb : adianShearM a s k * (adianShearM a s l)⁻¹ ∈ Fb :=
    mul_mem ((hFb _).mpr hk) (inv_mem ((hFb _).mpr hl))
  have hfin_diff : Finite ↥(Subgroup.closure ({b, adianShearM a s k * (adianShearM a s l)⁻¹} : Set G)) :=
    (hFb _).mp hdiff_Fb
  have hdiff_eq : adianShearM a s k * (adianShearM a s l)⁻¹ =
      ((b ^ k.1)⁻¹ * c * b ^ k.1) * ((b ^ l.1)⁻¹ * c * b ^ l.1)⁻¹ := by
    dsimp [adianShearM]
    rw [adianShearX_two_eq a s k, adianShearX_two_eq a s l]
    dsimp [b, c]
    group
  rw [hdiff_eq] at hfin_diff
  -- Conjugate by `(b^l)⁻¹` (`MulAut.conj (b^l)`):
  set d : Fin 5 := k - l
  have hd : d ≠ 0 := sub_ne_zero.mpr hkl
  let isoConj : ↥(Subgroup.closure ({b, ((b ^ k.1)⁻¹ * c * b ^ k.1) *
      ((b ^ l.1)⁻¹ * c * b ^ l.1)⁻¹} : Set G)) ≃*
    ↥((Subgroup.closure ({b, ((b ^ k.1)⁻¹ * c * b ^ k.1) *
      ((b ^ l.1)⁻¹ * c * b ^ l.1)⁻¹} : Set G)).map (MulAut.conj (b ^ l.1)).toMonoidHom) :=
    Subgroup.equivMapOfInjective _ _ (MulAut.conj (b ^ l.1)).injective
  have hfin_conj : Finite ↥((Subgroup.closure ({b, ((b ^ k.1)⁻¹ * c * b ^ k.1) *
      ((b ^ l.1)⁻¹ * c * b ^ l.1)⁻¹} : Set G)).map (MulAut.conj (b ^ l.1)).toMonoidHom) :=
    @Finite.of_equiv _ _ hfin_diff isoConj.toEquiv
  have hconj_b : b ^ l.1 * b * (b ^ l.1)⁻¹ = b := by
    rw [← (Commute.self_pow b l.1).eq, mul_inv_cancel_right]
  have hconj_diff : b ^ l.1 * (((b ^ k.1)⁻¹ * c * b ^ k.1) * ((b ^ l.1)⁻¹ * c * b ^ l.1)⁻¹) *
      (b ^ l.1)⁻¹ = (b ^ d.1)⁻¹ * ((c⁻¹)⁻¹ * b ^ d.1 * c⁻¹) := by
    have hmod : (l.1 + d.1) % 5 = k.1 := congrArg Fin.val (add_sub_cancel l k)
    have hpow : b ^ k.1 = b ^ l.1 * b ^ d.1 := by
      rw [← pow_add, pow_mod_five_eq b (h5 b) (l.1 + d.1), hmod]
    rw [hpow]
    group
  have hmap_eq : (Subgroup.closure ({b, ((b ^ k.1)⁻¹ * c * b ^ k.1) *
      ((b ^ l.1)⁻¹ * c * b ^ l.1)⁻¹} : Set G)).map (MulAut.conj (b ^ l.1)).toMonoidHom =
      Subgroup.closure ({b, (c⁻¹)⁻¹ * b * c⁻¹} : Set G) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    change Subgroup.closure ({b ^ l.1 * b * (b ^ l.1)⁻¹,
      b ^ l.1 * (((b ^ k.1)⁻¹ * c * b ^ k.1) * ((b ^ l.1)⁻¹ * c * b ^ l.1)⁻¹) *
        (b ^ l.1)⁻¹} : Set G) = _
    rw [hconj_b, hconj_diff]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      let Cbc := Subgroup.closure ({b, (c⁻¹)⁻¹ * b * c⁻¹} : Set G)
      have hbm : b ∈ Cbc := Subgroup.subset_closure (Set.mem_insert b _)
      have hcbm : (c⁻¹)⁻¹ * b * c⁻¹ ∈ Cbc :=
        Subgroup.subset_closure (Set.mem_insert_of_mem b (Set.mem_singleton _))
      rcases Set.mem_insert_iff.mp hz with hzb | hz
      · rw [hzb]; exact hbm
      · rw [Set.mem_singleton_iff.mp hz]
        have hpow_cb : ((c⁻¹)⁻¹ * b * c⁻¹) ^ d.1 = (c⁻¹)⁻¹ * b ^ d.1 * c⁻¹ := by
          have hp := map_pow (MulAut.conj c).toMonoidHom b d.1
          simpa [MulAut.conj_apply, mul_assoc] using hp.symm
        rw [← hpow_cb]
        exact Cbc.mul_mem (Cbc.inv_mem (Cbc.pow_mem hbm d.1)) (Cbc.pow_mem hcbm d.1)
    · rw [Subgroup.closure_le]
      intro z hz
      let Cbd := Subgroup.closure ({b, (b ^ d.1)⁻¹ * ((c⁻¹)⁻¹ * b ^ d.1 * c⁻¹)} : Set G)
      have hbm : b ∈ Cbd := Subgroup.subset_closure (Set.mem_insert b _)
      have hdm : (b ^ d.1)⁻¹ * ((c⁻¹)⁻¹ * b ^ d.1 * c⁻¹) ∈ Cbd :=
        Subgroup.subset_closure (Set.mem_insert_of_mem b (Set.mem_singleton _))
      rcases Set.mem_insert_iff.mp hz with hzb | hz
      · rw [hzb]; exact hbm
      · rw [Set.mem_singleton_iff.mp hz]
        have hcbd : (c⁻¹)⁻¹ * b ^ d.1 * c⁻¹ ∈ Cbd := by
          have heq : b ^ d.1 * ((b ^ d.1)⁻¹ * ((c⁻¹)⁻¹ * b ^ d.1 * c⁻¹)) =
              (c⁻¹)⁻¹ * b ^ d.1 * c⁻¹ := by group
          rw [← heq]; exact Cbd.mul_mem (Cbd.pow_mem hbm d.1) hdm
        rcases exp5_pow_gen_eq h5 b d hd with ⟨m, hm⟩
        have hpow_m : ((c⁻¹)⁻¹ * b ^ d.1 * c⁻¹) ^ m = (c⁻¹)⁻¹ * b * c⁻¹ := by
          have hp := map_pow (MulAut.conj c).toMonoidHom (b ^ d.1) m
          rw [hm] at hp
          simpa [MulAut.conj_apply, mul_assoc] using hp.symm
        rw [← hpow_m]; exact Cbd.pow_mem hcbd m
  rw [hmap_eq, exponent_five_adjacent_finite_iff h5 b c⁻¹] at hfin_conj
  have hbc_eq : Subgroup.closure ({b, c⁻¹} : Set G) = Subgroup.closure ({b, s⁻¹ * b * s} : Set G) := by
    have hc_eq : c = s⁻¹ * b * s := by dsimp [c, b]; rw [pow_two]; group
    rw [hc_eq]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hzb | hz
      · rw [hzb]; exact Subgroup.subset_closure (Set.mem_insert b _)
      · rw [Set.mem_singleton_iff.mp hz]
        exact inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem b (Set.mem_singleton _)))
    · rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hzb | hz
      · rw [hzb]; exact Subgroup.subset_closure (Set.mem_insert b _)
      · rw [Set.mem_singleton_iff.mp hz]
        have hm := inv_mem (Subgroup.subset_closure
          (Set.mem_insert_of_mem b (Set.mem_singleton ((s⁻¹ * b * s)⁻¹))))
        rwa [inv_inv] at hm
  rw [hbc_eq, exponent_five_adjacent_finite_iff h5 b s] at hfin_conj
  have hbs_top : Subgroup.closure ({b, s} : Set G) = ⊤ := by
    rw [← hgen]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      let Cas := Subgroup.closure ({a, s} : Set G)
      have ham : a ∈ Cas := Subgroup.subset_closure (Set.mem_insert a {s})
      have hsm : s ∈ Cas := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton s))
      rcases Set.mem_insert_iff.mp hz with hzb | hz
      · rw [hzb]; exact Cas.mul_mem (Cas.mul_mem (Cas.inv_mem hsm) ham) hsm
      · rw [Set.mem_singleton_iff.mp hz]; exact hsm
    · rw [Subgroup.closure_le]
      intro z hz
      let Cbs := Subgroup.closure ({b, s} : Set G)
      have hbm : b ∈ Cbs := Subgroup.subset_closure (Set.mem_insert b {s})
      have hsm : s ∈ Cbs := Subgroup.subset_closure (Set.mem_insert_of_mem b (Set.mem_singleton s))
      rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]
        have heq : s * b * s⁻¹ = a := by dsimp [b]; group
        rw [← heq]; exact Cbs.mul_mem (Cbs.mul_mem hsm hbm) (Cbs.inv_mem hsm)
      · rw [Set.mem_singleton_iff.mp hz]; exact hsm
  rw [hbs_top] at hfin_conj
  exact @Finite.of_equiv _ _ hfin_conj Subgroup.topEquiv.toEquiv

private lemma finite_of_generator_fc {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a s : G) (hgen : Subgroup.closure ({a, s} : Set G) = ⊤) (ha : a ∈ fcCenter G) :
    Finite G := by
  let Na := Subgroup.normalClosure ({a} : Set G)
  have hNa_fin : Finite ↥Na := fc_element_normalClosure_finite h5 a ha
  let Qa := G ⧸ Na
  let π : G →* Qa := QuotientGroup.mk' Na
  have h5Q : IsExponentFive Qa := by
    intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5 g, QuotientGroup.mk_one]
  have ha_bar : π a = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton a))
  have hQa_cyc : Subgroup.closure ({π s} : Set Qa) = ⊤ := by
    have htop : (Subgroup.closure ({a, s} : Set G)).map π = ⊤ := by
      rw [hgen, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Na)
    rw [MonoidHom.map_closure, Set.image_pair, ha_bar] at htop
    rw [eq_top_iff, ← htop, Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact one_mem _
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact Subgroup.subset_closure (Set.mem_singleton (π s))
  have hcyc_fin : Finite ↥(Subgroup.closure ({π s} : Set Qa)) := by
    have hf := finite_comm_pair_exp_five h5Q (π s) (π s) (Commute.refl _)
    rwa [Set.pair_eq_singleton] at hf
  rw [hQa_cyc] at hcyc_fin
  exact finite_of_normal_quotient_finite_loc Na hNa_fin
    (@Finite.of_equiv _ _ hcyc_fin Subgroup.topEquiv.toEquiv)

/-- **`ADIANEIGHTEEN.md` §3 (`S120`) Shear-Grid Columns `0` and `2` Bounds (`≤ 1` Mark per Column
Under Infinitude):** In any `2`-generated group `G = ⟨a, s⟩` of exponent dividing `5` with
`PartnerSystem G` and `hfi`, two distinct marks in column `0` (`x_{k, 0} ∈ F(m_k)` and
`x_{l, 0} ∈ F(m_l)`) or in column `2` (`x_{k, 2} ∈ F(m_k)` and `x_{l, 2} ∈ F(m_l)`) with
`k ≠ l : Fin 5` force `Finite G` (via `edgePartners_crossing_fc`). -/
theorem adianEighteen_shearGrid_col0_and_col2_le_one {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G) (a s : G) (hgen : Subgroup.closure ({a, s} : Set G) = ⊤)
    (hfi : ∀ u v : G, (finiteResidual ↥(Subgroup.closure ({u, v} : Set G))).FiniteIndex)
    (k l : Fin 5) (hkl : k ≠ l)
    (hcol : (adianShearX a s k 0 ∈ ps.F (adianShearM a s k) ∧
              adianShearX a s l 0 ∈ ps.F (adianShearM a s l)) ∨
            (adianShearX a s k 2 ∈ ps.F (adianShearM a s k) ∧
              adianShearX a s l 2 ∈ ps.F (adianShearM a s l))) :
    Finite G := by
  set b := s⁻¹ * a * s
  set c := (s ^ 2)⁻¹ * a * s ^ 2
  rcases hcol with ⟨hk0, hl0⟩ | ⟨hk2, hl2⟩
  · -- Column 0: `(c b⁻²)^{b^k}, (c b⁻²)^{b^l} ∈ F(a)` -> `a ∈ fcCenter G`!
    have hx0 : ∀ r : Fin 5, adianShearX a s r 0 = a := fun _ ↦ by dsimp [adianShearX]; simp
    have hmem_Fa : ∀ r : Fin 5, adianShearX a s r 0 ∈ ps.F (adianShearM a s r) →
        (b ^ r.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ r.1 ∈ ps.F a := by
      intro r hr
      have hfin := (ps.mem_F _ _).mp hr
      rw [hx0 r, Set.pair_comm] at hfin
      have hcl : Subgroup.closure ({a, adianShearM a s r} : Set G) =
          Subgroup.closure ({a, (b ^ r.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ r.1} : Set G) := by
        have hmr : adianShearM a s r = ((b ^ r.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ r.1) * a := by
          dsimp [adianShearM]
          rw [adianShearX_two_eq a s r]
          dsimp [b, c]
          group
        rw [hmr]
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hza | hz
          · rw [hza]; exact Subgroup.subset_closure (Set.mem_insert a _)
          · rw [Set.mem_singleton_iff.mp hz]
            exact mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton _)))
              (Subgroup.subset_closure (Set.mem_insert a _))
        · rw [Subgroup.closure_le]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hza | hz
          · rw [hza]; exact Subgroup.subset_closure (Set.mem_insert a _)
          · rw [Set.mem_singleton_iff.mp hz]
            have hm1 := Subgroup.subset_closure (Set.mem_insert_of_mem a
              (Set.mem_singleton (((b ^ r.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ r.1) * a)))
            have hm2 := Subgroup.subset_closure (Set.mem_insert a
              {((b ^ r.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ r.1) * a})
            have hmem := mul_mem hm1 (inv_mem hm2)
            have heq : (((b ^ r.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ r.1) * a) * a⁻¹ =
                (b ^ r.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ r.1 := by group
            rwa [heq] at hmem
      rw [hcl] at hfin
      exact (ps.mem_F a _).mpr hfin
    set u₀ := (b ^ k.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ k.1
    set d : Fin 5 := l - k
    have hd : d ≠ 0 := sub_ne_zero.mpr hkl.symm
    have hu₀_Fa : u₀ ∈ ps.F a := hmem_Fa k hk0
    have hud_Fa : (b ^ d.1)⁻¹ * u₀ * b ^ d.1 ∈ ps.F a := by
      have hmod : (k.1 + d.1) % 5 = l.1 := congrArg Fin.val (add_sub_cancel k l)
      have heq : (b ^ d.1)⁻¹ * u₀ * b ^ d.1 = (b ^ l.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ l.1 := by
        calc (b ^ d.1)⁻¹ * u₀ * b ^ d.1
            = (b ^ (k.1 + d.1))⁻¹ * (c * (b ^ 2)⁻¹) * b ^ (k.1 + d.1) := by
                dsimp [u₀]; rw [pow_add]; group
          _ = (b ^ ((k.1 + d.1) % 5))⁻¹ * (c * (b ^ 2)⁻¹) * b ^ ((k.1 + d.1) % 5) := by
                rw [← pow_mod_five_eq b (h5 b) (k.1 + d.1)]
          _ = (b ^ l.1)⁻¹ * (c * (b ^ 2)⁻¹) * b ^ l.1 := by rw [hmod]
      rw [heq]
      exact hmem_Fa l hl0
    have hu₀b_eq : Subgroup.closure ({u₀, b} : Set G) =
        Subgroup.closure ({b, s⁻¹ * b * s} : Set G) := by
      have hc_eq : s⁻¹ * b * s = c := by dsimp [c, b]; rw [pow_two]; group
      rw [hc_eq]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro z hz
        let Cbc := Subgroup.closure ({b, c} : Set G)
        have hbm : b ∈ Cbc := Subgroup.subset_closure (Set.mem_insert b {c})
        have hcm : c ∈ Cbc := Subgroup.subset_closure (Set.mem_insert_of_mem b (Set.mem_singleton c))
        rcases Set.mem_insert_iff.mp hz with hzu | hz
        · rw [hzu]
          exact Cbc.mul_mem (Cbc.mul_mem (Cbc.inv_mem (Cbc.pow_mem hbm k.1))
            (Cbc.mul_mem hcm (Cbc.inv_mem (Cbc.pow_mem hbm 2)))) (Cbc.pow_mem hbm k.1)
        · rw [Set.mem_singleton_iff.mp hz]; exact hbm
      · rw [Subgroup.closure_le]
        intro z hz
        let Cub := Subgroup.closure ({u₀, b} : Set G)
        have hu₀m : u₀ ∈ Cub := Subgroup.subset_closure (Set.mem_insert u₀ {b})
        have hbm : b ∈ Cub := Subgroup.subset_closure (Set.mem_insert_of_mem u₀ (Set.mem_singleton b))
        rcases Set.mem_insert_iff.mp hz with hzb | hz
        · rw [hzb]; exact hbm
        · rw [Set.mem_singleton_iff.mp hz]
          have heq : (b ^ k.1 * u₀ * (b ^ k.1)⁻¹) * b ^ 2 = c := by dsimp [u₀]; group
          rw [← heq]
          exact Cub.mul_mem (Cub.mul_mem (Cub.mul_mem (Cub.pow_mem hbm k.1) hu₀m)
            (Cub.inv_mem (Cub.pow_mem hbm k.1))) (Cub.pow_mem hbm 2)
    have ha_FC : a ∈ fcCenter G :=
      edgePartners_crossing_fc h5 ps a s hgen hfi a
        (Subgroup.subset_closure (Set.mem_insert a _)) u₀ hu₀b_eq d hd hu₀_Fa hud_Fa
    exact finite_of_generator_fc h5 a s hgen ha_FC
  · -- Column 2: `(b⁻² a)^{b^{-k}}, (b⁻² a)^{b^{-l}} ∈ F(c)` -> `c ∈ fcCenter G` -> `a ∈ fcCenter G`!
    have hmem_Fc : ∀ r : Fin 5, adianShearX a s r 2 ∈ ps.F (adianShearM a s r) →
        (b ^ (-r).1)⁻¹ * ((b ^ 2)⁻¹ * a) * b ^ (-r).1 ∈ ps.F c := by
      intro r hr
      have hfin := (ps.mem_F _ _).mp hr
      rw [Set.pair_comm] at hfin
      set xr := adianShearX a s r 2
      have hcl : Subgroup.closure ({xr, adianShearM a s r} : Set G) =
          Subgroup.closure ({xr, (b ^ 2)⁻¹ * a} : Set G) := by
        have hmr : adianShearM a s r = xr * ((b ^ 2)⁻¹ * a) := by
          dsimp [adianShearM, xr, b]; group
        rw [hmr]
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hzx | hz
          · rw [hzx]; exact Subgroup.subset_closure (Set.mem_insert xr _)
          · rw [Set.mem_singleton_iff.mp hz]
            exact mul_mem (Subgroup.subset_closure (Set.mem_insert xr _))
              (Subgroup.subset_closure (Set.mem_insert_of_mem xr (Set.mem_singleton _)))
        · rw [Subgroup.closure_le]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hzx | hz
          · rw [hzx]; exact Subgroup.subset_closure (Set.mem_insert xr _)
          · rw [Set.mem_singleton_iff.mp hz]
            have hm1 := Subgroup.subset_closure (Set.mem_insert xr {xr * ((b ^ 2)⁻¹ * a)})
            have hm2 := Subgroup.subset_closure
              (Set.mem_insert_of_mem xr (Set.mem_singleton (xr * ((b ^ 2)⁻¹ * a))))
            have hmem := mul_mem (inv_mem hm1) hm2
            have heq : xr⁻¹ * (xr * ((b ^ 2)⁻¹ * a)) = (b ^ 2)⁻¹ * a := by group
            rwa [heq] at hmem
      rw [hcl] at hfin
      let isoConj : ↥(Subgroup.closure ({xr, (b ^ 2)⁻¹ * a} : Set G)) ≃*
          ↥((Subgroup.closure ({xr, (b ^ 2)⁻¹ * a} : Set G)).map
            (MulAut.conj (b ^ r.1)).toMonoidHom) :=
        Subgroup.equivMapOfInjective _ _ (MulAut.conj (b ^ r.1)).injective
      have hfin_conj : Finite ↥((Subgroup.closure ({xr, (b ^ 2)⁻¹ * a} : Set G)).map
          (MulAut.conj (b ^ r.1)).toMonoidHom) :=
        @Finite.of_equiv _ _ hfin isoConj.toEquiv
      have hconj1 : b ^ r.1 * xr * (b ^ r.1)⁻¹ = c := by
        dsimp [xr]; rw [adianShearX_two_eq a s r]; dsimp [b, c]; group
      have hconj2 : b ^ r.1 * ((b ^ 2)⁻¹ * a) * (b ^ r.1)⁻¹ =
          (b ^ (-r).1)⁻¹ * ((b ^ 2)⁻¹ * a) * b ^ (-r).1 := by
        have hsum : (r.1 + (-r).1) % 5 = 0 := congrArg Fin.val (add_neg_cancel r)
        have hinv_b : b ^ r.1 = (b ^ (-r).1)⁻¹ := by
          apply mul_right_cancel (b := b ^ (-r).1)
          rw [inv_mul_cancel, ← pow_add, pow_mod_five_eq b (h5 b) (r.1 + (-r).1), hsum, pow_zero]
        rw [hinv_b]; group
      rw [MonoidHom.map_closure, Set.image_pair] at hfin_conj
      change Finite ↥(Subgroup.closure ({b ^ r.1 * xr * (b ^ r.1)⁻¹,
        b ^ r.1 * ((b ^ 2)⁻¹ * a) * (b ^ r.1)⁻¹} : Set G)) at hfin_conj
      rw [hconj1, hconj2] at hfin_conj
      exact (ps.mem_F c _).mpr hfin_conj
    set k' : Fin 5 := -k
    set l' : Fin 5 := -l
    have hkl' : k' ≠ l' := fun h ↦ hkl (neg_inj.mp h)
    set d : Fin 5 := l' - k'
    have hd : d ≠ 0 := sub_ne_zero.mpr hkl'.symm
    set v₀ := (b ^ k'.1)⁻¹ * ((b ^ 2)⁻¹ * a) * b ^ k'.1
    have hv₀_Fc : v₀ ∈ ps.F c := hmem_Fc k hk2
    have hvd_Fc : (b ^ d.1)⁻¹ * v₀ * b ^ d.1 ∈ ps.F c := by
      have hmod : (k'.1 + d.1) % 5 = l'.1 := congrArg Fin.val (add_sub_cancel k' l')
      have heq : (b ^ d.1)⁻¹ * v₀ * b ^ d.1 = (b ^ l'.1)⁻¹ * ((b ^ 2)⁻¹ * a) * b ^ l'.1 := by
        calc (b ^ d.1)⁻¹ * v₀ * b ^ d.1
            = (b ^ (k'.1 + d.1))⁻¹ * ((b ^ 2)⁻¹ * a) * b ^ (k'.1 + d.1) := by
                dsimp [v₀]; rw [pow_add]; group
          _ = (b ^ ((k'.1 + d.1) % 5))⁻¹ * ((b ^ 2)⁻¹ * a) * b ^ ((k'.1 + d.1) % 5) := by
                rw [← pow_mod_five_eq b (h5 b) (k'.1 + d.1)]
          _ = (b ^ l'.1)⁻¹ * ((b ^ 2)⁻¹ * a) * b ^ l'.1 := by rw [hmod]
      rw [heq]; exact hmem_Fc l hl2
    have hcs_inv_b : (s⁻¹)⁻¹ * c * s⁻¹ = b := by dsimp [c, b]; rw [pow_two]; group
    have hbs_inv_a : (s⁻¹)⁻¹ * b * s⁻¹ = a := by dsimp [b]; group
    have hcs_top : Subgroup.closure ({c, s⁻¹} : Set G) = ⊤ := by
      rw [← hgen]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro z hz
        let Cas := Subgroup.closure ({a, s} : Set G)
        have ham : a ∈ Cas := Subgroup.subset_closure (Set.mem_insert a {s})
        have hsm : s ∈ Cas := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton s))
        rcases Set.mem_insert_iff.mp hz with hzc | hz
        · rw [hzc]; exact Cas.mul_mem (Cas.mul_mem (Cas.inv_mem (Cas.pow_mem hsm 2)) ham) (Cas.pow_mem hsm 2)
        · rw [Set.mem_singleton_iff.mp hz]; exact Cas.inv_mem hsm
      · rw [Subgroup.closure_le]
        intro z hz
        let Ccs := Subgroup.closure ({c, s⁻¹} : Set G)
        have hcm : c ∈ Ccs := Subgroup.subset_closure (Set.mem_insert c {s⁻¹})
        have hsinvm : s⁻¹ ∈ Ccs := Subgroup.subset_closure (Set.mem_insert_of_mem c (Set.mem_singleton s⁻¹))
        have hsm : s ∈ Ccs := by
          have hm := Ccs.inv_mem hsinvm; rwa [inv_inv] at hm
        rcases Set.mem_insert_iff.mp hz with hza | hz
        · rw [hza]
          have heq : s ^ 2 * c * (s ^ 2)⁻¹ = a := by dsimp [c]; group
          rw [← heq]; exact Ccs.mul_mem (Ccs.mul_mem (Ccs.pow_mem hsm 2) hcm) (Ccs.inv_mem (Ccs.pow_mem hsm 2))
        · rw [Set.mem_singleton_iff.mp hz]; exact hsm
    have hv₀b_eq : Subgroup.closure ({v₀, (s⁻¹)⁻¹ * c * s⁻¹} : Set G) =
        Subgroup.closure ({(s⁻¹)⁻¹ * c * s⁻¹, (s⁻¹)⁻¹ * ((s⁻¹)⁻¹ * c * s⁻¹) * s⁻¹} : Set G) := by
      rw [hcs_inv_b, hbs_inv_a]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro z hz
        let Cba := Subgroup.closure ({b, a} : Set G)
        have hbm : b ∈ Cba := Subgroup.subset_closure (Set.mem_insert b {a})
        have ham : a ∈ Cba := Subgroup.subset_closure (Set.mem_insert_of_mem b (Set.mem_singleton a))
        rcases Set.mem_insert_iff.mp hz with hzv | hz
        · rw [hzv]
          exact Cba.mul_mem (Cba.mul_mem (Cba.inv_mem (Cba.pow_mem hbm k'.1))
            (Cba.mul_mem (Cba.inv_mem (Cba.pow_mem hbm 2)) ham)) (Cba.pow_mem hbm k'.1)
        · rw [Set.mem_singleton_iff.mp hz]; exact hbm
      · rw [Subgroup.closure_le]
        intro z hz
        let Cvb := Subgroup.closure ({v₀, b} : Set G)
        have hv₀m : v₀ ∈ Cvb := Subgroup.subset_closure (Set.mem_insert v₀ {b})
        have hbm : b ∈ Cvb := Subgroup.subset_closure (Set.mem_insert_of_mem v₀ (Set.mem_singleton b))
        rcases Set.mem_insert_iff.mp hz with hzb | hz
        · rw [hzb]; exact hbm
        · rw [Set.mem_singleton_iff.mp hz]
          have heq : b ^ 2 * (b ^ k'.1 * v₀ * (b ^ k'.1)⁻¹) = a := by dsimp [v₀]; group
          rw [← heq]
          exact Cvb.mul_mem (Cvb.pow_mem hbm 2)
            (Cvb.mul_mem (Cvb.mul_mem (Cvb.pow_mem hbm k'.1) hv₀m) (Cvb.inv_mem (Cvb.pow_mem hbm k'.1)))
    have hc_FC : c ∈ fcCenter G :=
      edgePartners_crossing_fc h5 ps c s⁻¹ hcs_top hfi c
        (Subgroup.subset_closure (Set.mem_insert c _)) v₀ hv₀b_eq d hd
        hv₀_Fc (by rwa [hcs_inv_b])
    have ha_eq_conj : (s ^ 2) * c * (s ^ 2)⁻¹ = a := by dsimp [c]; group
    have ha_FC : a ∈ fcCenter G := by
      rw [← ha_eq_conj]
      exact (fcCenter_normal G).conj_mem c hc_FC (s ^ 2)
    exact finite_of_generator_fc h5 a s hgen ha_FC

/-! ## Section 2: `S121` Level Bounds & Recursion, `S122` Six-Test Descent, and `S125` Rotation -/

/-- Six decorated Adian letters `(p₀, p₁, p₂; q₀, q₁, q₂)` at a single level in a group `G`. -/
structure AdianTuple (G : Type*) where
  p : Fin 3 → G
  q : Fin 3 → G

private lemma adianTuple_ext {G : Type*} {A B : AdianTuple G}
    (hp : ∀ i, A.p i = B.p i) (hq : ∀ j, A.q j = B.q j) : A = B := by
  cases A; cases B; simp only [AdianTuple.mk.injEq]; exact ⟨funext hp, funext hq⟩

/-- One step of Adian's I.3 substitution (`S121` / `S125`):
`P_i = p_i q_{i+1} p_{i+2}` and `Q_i = q_{i+2} p_{i+1} q_i` (`i : Fin 3`). -/
def adianNext {G : Type*} [Mul G] (t : AdianTuple G) : AdianTuple G where
  p i := t.p i * t.q (i + 1) * t.p (i + 2)
  q i := t.q (i + 2) * t.p (i + 1) * t.q i

/-- Iterated Adian substitution `σ^m(t)`. -/
def adianIter {G : Type*} [Mul G] : ℕ → AdianTuple G → AdianTuple G
  | 0, t => t
  | m + 1, t => adianNext (adianIter m t)

/-- Pair-product subgroup `H(t) = ⟨p_i q_j | i, j : Fin 3⟩ ≤ G` (`S121`). -/
def adianPairSubgroup {G : Type*} [Group G] (t : AdianTuple G) : Subgroup G :=
  Subgroup.closure {g : G | ∃ i j : Fin 3, g = t.p i * t.q j}

/-- Four-element generating test set `S(t) = {A₁, A₂, B₀, B₂}` inside `J = H(adianNext t)`, where
`w = P₀`, `A_i = P_i w⁻¹`, and `B_i = w Q_i` (`S121` §1). -/
def adianFourSet {G : Type*} [Group G] (t : AdianTuple G) : Set G :=
  let u := adianNext t
  let w := u.p 0
  {u.p 1 * w⁻¹, u.p 2 * w⁻¹, w * u.q 0, w * u.q 2}

/-- Pairwise partner predicate `𝒫(U)` (`S121` §3 / `S122`): every two elements of `U` generate a
finite subgroup. -/
def AllPairsFinite {G : Type*} [Group G] (U : Subgroup G) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Finite ↥(Subgroup.closure ({x, y} : Set G))

private lemma adian_pair_mem {G : Type*} [Group G] (t : AdianTuple G) (i j : Fin 3) :
    t.p i * t.q j ∈ adianPairSubgroup t :=
  Subgroup.subset_closure ⟨i, j, rfl⟩

private lemma adianNext_le_pairSubgroup {G : Type*} [Group G] (t : AdianTuple G) :
    adianPairSubgroup (adianNext t) ≤ adianPairSubgroup t := by
  unfold adianPairSubgroup
  rw [Subgroup.closure_le]
  rintro _ ⟨i, j, rfl⟩
  dsimp [adianNext]
  have heq : (t.p i * t.q (i + 1) * t.p (i + 2)) * (t.q (j + 2) * t.p (j + 1) * t.q j) =
      (t.p i * t.q (i + 1)) * (t.p (i + 2) * t.q (j + 2)) * (t.p (j + 1) * t.q j) := by group
  rw [heq]
  exact mul_mem (mul_mem (adian_pair_mem t i (i + 1)) (adian_pair_mem t (i + 2) (j + 2)))
    (adian_pair_mem t (j + 1) j)

private lemma adian_norm_coords_mem {G : Type*} [Group G] (t : AdianTuple G) :
    let w := (adianNext t).p 0
    (∀ i : Fin 3, t.p i * w⁻¹ ∈ adianPairSubgroup t) ∧
    (∀ j : Fin 3, w * t.q j ∈ adianPairSubgroup t) := by
  intro w
  have hwq0 : w * t.q 0 ∈ adianPairSubgroup t := by
    have heq : w * t.q 0 = (t.p 0 * t.q 1) * (t.p 2 * t.q 0) := by
      dsimp [w, adianNext]; group
    rw [heq]
    exact mul_mem (adian_pair_mem t 0 1) (adian_pair_mem t 2 0)
  have hpi : ∀ i : Fin 3, t.p i * w⁻¹ ∈ adianPairSubgroup t := by
    intro i
    have heq : t.p i * w⁻¹ = (t.p i * t.q 0) * (w * t.q 0)⁻¹ := by group
    rw [heq]
    exact mul_mem (adian_pair_mem t i 0) (inv_mem hwq0)
  refine ⟨hpi, fun j ↦ ?_⟩
  have heq : w * t.q j = (t.p 0 * w⁻¹)⁻¹ * (t.p 0 * t.q j) := by group
  rw [heq]
  exact mul_mem (inv_mem (hpi 0)) (adian_pair_mem t 0 j)

private lemma adianFourSet_subset_J {G : Type*} [Group G] (t : AdianTuple G) :
    adianFourSet t ⊆ (adianPairSubgroup (adianNext t) : Set G) := by
  intro g hg
  set u := adianNext t
  set w := u.p 0
  have hAi : ∀ i : Fin 3, u.p i * w⁻¹ ∈ adianPairSubgroup u := by
    intro i
    have heq : u.p i * w⁻¹ = (u.p i * u.q 0) * (u.p 0 * u.q 0)⁻¹ := by dsimp [w]; group
    rw [heq]
    exact mul_mem (adian_pair_mem u i 0) (inv_mem (adian_pair_mem u 0 0))
  rcases hg with rfl | rfl | rfl | hlast
  · exact hAi 1
  · exact hAi 2
  · exact adian_pair_mem u 0 0
  · obtain rfl := Set.mem_singleton_iff.mp hlast
    exact adian_pair_mem u 0 2

private def zfTrans {Q : Type*} [Group Q] (b z : Q) (i : Fin 5) : Q :=
  (b ^ i.1)⁻¹ * z * b ^ i.1

private lemma commuting_five_translates {Q : Type*} [Group Q] (h5 : IsExponentFive Q)
    (b z : Q) (hadj : Commute z (b⁻¹ * z * b)) :
    (∀ i j : Fin 5, Commute (zfTrans b z i) (zfTrans b z j)) ∧
      zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3 * zfTrans b z 4 = 1 := by
  have hnorm : ∀ y : Q,
      y * (b⁻¹ * y * b) * ((b ^ 2)⁻¹ * y * b ^ 2) * ((b ^ 3)⁻¹ * y * b ^ 3) *
        ((b ^ 4)⁻¹ * y * b ^ 4) = 1 := by
    intro y
    calc _ = (y * b⁻¹) ^ 5 * b ^ 5 := by
            simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [h5 (y * b⁻¹), h5 b, one_mul]
  have hstep : ∀ i : Fin 5, b⁻¹ * zfTrans b z i * b = zfTrans b z (i + 1) := by
    intro i
    dsimp [zfTrans]
    have hval : ((i + 1 : Fin 5) : ℕ) = (i.1 + 1) % 5 := rfl
    rw [hval, ← pow_mod_five_eq b (h5 b) (i.1 + 1), pow_succ]
    group
  have hconj_comm : ∀ {u v : Q}, Commute u v → Commute (b⁻¹ * u * b) (b⁻¹ * v * b) := by
    intro u v huv
    change (b⁻¹ * u * b) * (b⁻¹ * v * b) = (b⁻¹ * v * b) * (b⁻¹ * u * b)
    calc (b⁻¹ * u * b) * (b⁻¹ * v * b) = b⁻¹ * (u * v) * b := by group
      _ = b⁻¹ * (v * u) * b := by rw [huv.eq]
      _ = (b⁻¹ * v * b) * (b⁻¹ * u * b) := by group
  have h01 : Commute (zfTrans b z 0) (zfTrans b z 1) := by
    simpa [zfTrans] using hadj
  have h12 : Commute (zfTrans b z 1) (zfTrans b z 2) := by
    simpa [hstep 0, hstep 1] using hconj_comm h01
  have h23 : Commute (zfTrans b z 2) (zfTrans b z 3) := by
    simpa [hstep 1, hstep 2] using hconj_comm h12
  have h34 : Commute (zfTrans b z 3) (zfTrans b z 4) := by
    simpa [hstep 2, hstep 3] using hconj_comm h23
  have h40 : Commute (zfTrans b z 4) (zfTrans b z 0) := by
    simpa [hstep 3, hstep 4] using hconj_comm h34
  have hn1 : zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3 * zfTrans b z 4 = 1 := by
    simpa [zfTrans] using hnorm z
  have hn2 : (zfTrans b z 0) ^ 2 * (zfTrans b z 1) ^ 2 * (zfTrans b z 2) ^ 2 *
      (zfTrans b z 3) ^ 2 * (zfTrans b z 4) ^ 2 = 1 := by
    have hsq : ∀ i : Fin 5, (zfTrans b z i) ^ 2 = (b ^ i.1)⁻¹ * z ^ 2 * b ^ i.1 := by
      intro i; dsimp [zfTrans]; simp only [pow_two]; group
    rw [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4]
    simpa using hnorm (z ^ 2)
  -- `next_diagonal` from `FibonacciOrbit.lean`:
  have h13 : Commute (zfTrans b z 1) (zfTrans b z 3) := by
    set u := zfTrans b z 0 * zfTrans b z 1
    set v := zfTrans b z 2 * zfTrans b z 3
    have hp : u * v = (zfTrans b z 4)⁻¹ := by
      calc u * v = (u * v * zfTrans b z 4) * (zfTrans b z 4)⁻¹ := by group
        _ = (zfTrans b z 4)⁻¹ := by
              have hprod : u * v * zfTrans b z 4 = 1 := by
                simpa only [u, v, mul_assoc] using hn1
              rw [hprod, one_mul]
    have hq : u ^ 2 * v ^ 2 = (u * v) ^ 2 := by
      rw [hp, inv_pow]
      have hprod2 : (u ^ 2 * v ^ 2) * (zfTrans b z 4) ^ 2 = 1 := by
        rw [h01.mul_pow, h23.mul_pow]
        simpa only [mul_assoc] using hn2
      calc u ^ 2 * v ^ 2 = ((u ^ 2 * v ^ 2) * (zfTrans b z 4) ^ 2) * ((zfTrans b z 4) ^ 2)⁻¹ := by group
        _ = ((zfTrans b z 4) ^ 2)⁻¹ := by rw [hprod2, one_mul]
    have huv : Commute u v := by
      rw [pow_two, pow_two, pow_two] at hq
      exact mul_right_cancel (mul_left_cancel
        (show u * (u * v * v) = u * (v * u * v) by simpa only [mul_assoc] using hq))
    have hall : Commute (zfTrans b z 0) (u * v) := by
      rw [hp]; exact h40.symm.inv_right
    have cancel_pref : ∀ {p q r : Q}, Commute p q → Commute p (q * r) → Commute p r := by
      intro p q r pq pqr
      simpa only [inv_mul_cancel_left] using pq.inv_right.mul_right pqr
    have hav : Commute (zfTrans b z 0) v := cancel_pref ((Commute.refl _).mul_right h01) hall
    have hbv : Commute v (zfTrans b z 1) :=
      cancel_pref hav.symm (show Commute v (zfTrans b z 0 * zfTrans b z 1) from huv.symm)
    exact cancel_pref h12 (show Commute (zfTrans b z 1) (zfTrans b z 2 * zfTrans b z 3) from hbv.symm)
  have h24 : Commute (zfTrans b z 2) (zfTrans b z 4) := by
    simpa [hstep 1, hstep 3] using hconj_comm h13
  have h30 : Commute (zfTrans b z 3) (zfTrans b z 0) := by
    simpa [hstep 2, hstep 4] using hconj_comm h24
  have h41 : Commute (zfTrans b z 4) (zfTrans b z 1) := by
    simpa [hstep 3, hstep 0] using hconj_comm h30
  have h02 : Commute (zfTrans b z 0) (zfTrans b z 2) := by
    simpa [hstep 4, hstep 1] using hconj_comm h41
  refine ⟨fun i j ↦ ?_, hn1⟩
  fin_cases i <;> fin_cases j <;>
    first | exact Commute.refl _ | assumption | exact Commute.symm ‹_›

/-- **`ADIANLEVELS.md` §2 (`S121`) `5^5` Quotient Order Bound (`0` HWW, `0` Cosets):** For any six
values `t : AdianTuple G` in a group `G` of exponent dividing `5`, killing the `4`-element set
`adianFourSet t` (`S = {A₁, A₂, B₀, B₂}`) normally inside `H = adianPairSubgroup t` produces a
finite quotient `↥H ⧸ N_S` of order `Nat.card (↥H ⧸ N_S) ≤ 3125` (`= 5^5`). -/
theorem adianLevels_quotient_S_card_le_3125 {G : Type*} [Group G] (h5 : IsExponentFive G)
    (t : AdianTuple G) :
    let H := adianPairSubgroup t
    let NS : Subgroup ↥H := Subgroup.normalClosure ((adianFourSet t).preimage H.subtype)
    Finite (↥H ⧸ NS) ∧ Nat.card (↥H ⧸ NS) ≤ 3125 := by
  intro H NS
  let Q := ↥H ⧸ NS
  let π : ↥H →* Q := QuotientGroup.mk' NS
  have h5H : IsExponentFive ↥H := fun u ↦ Subtype.ext (h5 u.1)
  have h5Q : IsExponentFive Q := by
    intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5H u, QuotientGroup.mk_one]
  set u := adianNext t
  set w := u.p 0
  rcases adian_norm_coords_mem t with ⟨hp_mem, hq_mem⟩
  let pH : Fin 3 → ↥H := fun i ↦ ⟨t.p i * w⁻¹, hp_mem i⟩
  let qH : Fin 3 → ↥H := fun j ↦ ⟨w * t.q j, hq_mem j⟩
  set a := π (pH 0)
  set b := π (pH 1)
  set c := π (pH 2)
  set f := π (qH 0)
  set g := π (qH 1)
  set h := π (qH 2)
  have hS_mem_NS : ∀ x ∈ adianFourSet t, ∀ hx : x ∈ H, π ⟨x, hx⟩ = 1 := by
    intro x hxS hxH
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hxS)
  have hA0 : a * g * c = 1 := by
    have h1 : pH 0 * qH 1 * pH 2 = 1 := Subtype.ext (by
      change (t.p 0 * w⁻¹) * (w * t.q 1) * (t.p 2 * w⁻¹) = 1
      have hw : w = t.p 0 * t.q 1 * t.p 2 := rfl
      rw [hw]; group)
    simpa [a, g, c, map_mul] using congrArg π h1
  have hA1 : b * h * a = 1 := by
    have hx : u.p 1 * w⁻¹ ∈ adianFourSet t := Or.inl rfl
    have heq : pH 1 * qH 2 * pH 0 = ⟨u.p 1 * w⁻¹,
        adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx)⟩ :=
      Subtype.ext (by change (t.p 1 * w⁻¹) * (w * t.q 2) * (t.p 0 * w⁻¹) =
        (t.p 1 * t.q 2 * t.p 0) * w⁻¹; group)
    simpa [b, h, a, map_mul, ← heq] using
      hS_mem_NS _ hx (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx))
  have hA2 : c * f * b = 1 := by
    have hx : u.p 2 * w⁻¹ ∈ adianFourSet t := Or.inr (Or.inl rfl)
    have heq : pH 2 * qH 0 * pH 1 = ⟨u.p 2 * w⁻¹,
        adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx)⟩ :=
      Subtype.ext (by change (t.p 2 * w⁻¹) * (w * t.q 0) * (t.p 1 * w⁻¹) =
        (t.p 2 * t.q 0 * t.p 1) * w⁻¹; group)
    simpa [c, f, b, map_mul, ← heq] using
      hS_mem_NS _ hx (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx))
  have hB0 : h * b * f = 1 := by
    have hx : w * u.q 0 ∈ adianFourSet t := Or.inr (Or.inr (Or.inl rfl))
    have heq : qH 2 * pH 1 * qH 0 = ⟨w * u.q 0,
        adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx)⟩ :=
      Subtype.ext (by change (w * t.q 2) * (t.p 1 * w⁻¹) * (w * t.q 0) =
        w * (t.q 2 * t.p 1 * t.q 0); group)
    simpa [h, b, f, map_mul, ← heq] using
      hS_mem_NS _ hx (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx))
  have hB2 : g * a * h = 1 := by
    have hx : w * u.q 2 ∈ adianFourSet t := Or.inr (Or.inr (Or.inr (Set.mem_singleton _)))
    have heq : qH 1 * pH 0 * qH 2 = ⟨w * u.q 2,
        adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx)⟩ :=
      Subtype.ext (by change (w * t.q 1) * (t.p 0 * w⁻¹) * (w * t.q 2) =
        w * (t.q 1 * t.p 0 * t.q 2); group)
    simpa [g, a, h, map_mul, ← heq] using
      hS_mem_NS _ hx (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx))
  have hupper : ∀ x1 x2 x3 : Q, (x2⁻¹ * x1⁻¹) * x2 * (x3⁻¹ * x2⁻¹) = 1 → x1 * x2 ^ 2 * x3 = x2 := by
    intro x1 x2 x3 h1
    have he : x2 * (x3⁻¹ * x2⁻¹) * (x2⁻¹ * x1⁻¹) = x2 * (x1 * x2 ^ 2 * x3)⁻¹ := by
      simp only [pow_two]; group
    have h2 : x2 * (x1 * x2 ^ 2 * x3)⁻¹ = 1 := by
      rw [← he]; exact mul_eq_one_comm.mp (by simpa only [mul_assoc] using h1)
    exact (mul_inv_eq_one.mp h2).symm
  have hg_eq : g = a⁻¹ * c⁻¹ := by
    calc g = a⁻¹ * (a * g * c) * c⁻¹ := by group
      _ = a⁻¹ * c⁻¹ := by rw [hA0]; group
  have hh_eq : h = b⁻¹ * a⁻¹ := by
    calc h = b⁻¹ * (b * h * a) * a⁻¹ := by group
      _ = b⁻¹ * a⁻¹ := by rw [hA1]; group
  have hf_eq : f = c⁻¹ * b⁻¹ := by
    have h1 : c * f = b⁻¹ := eq_inv_of_mul_eq_one_left hA2
    calc f = c⁻¹ * (c * f) := by group
      _ = c⁻¹ * b⁻¹ := by rw [h1]
  set z := a * b
  have hc_eq : c = (b⁻¹ * z * b)⁻¹ := by
    have h1 := hupper a b c (by rwa [← hh_eq, ← hf_eq])
    calc c = (a * b ^ 2)⁻¹ * (a * b ^ 2 * c) := by group
      _ = (a * b ^ 2)⁻¹ * b := by rw [h1]
      _ = (b⁻¹ * z * b)⁻¹ := by dsimp [z]; simp only [pow_two]; group
  have hadj_z : Commute z (b⁻¹ * z * b) := by
    have h1 := hupper c a b (by rwa [← hg_eq, ← hh_eq])
    have ha_z : a = z * b⁻¹ := by dsimp [z]; group
    rw [hc_eq, ha_z] at h1
    have he : (z * b⁻¹) ^ 2 = z * b⁻¹ * z * b⁻¹ := by simp only [pow_two]; group
    rw [he] at h1
    have h1' : (b⁻¹ * z * b)⁻¹ * z * (b⁻¹ * z * b) = z := by
      calc (b⁻¹ * z * b)⁻¹ * z * (b⁻¹ * z * b)
          = ((b⁻¹ * z * b)⁻¹ * (z * b⁻¹ * z * b⁻¹) * b) * b := by group
        _ = (z * b⁻¹) * b := by rw [h1]
        _ = z := by group
    change z * (b⁻¹ * z * b) = (b⁻¹ * z * b) * z
    calc z * (b⁻¹ * z * b)
        = (b⁻¹ * z * b) * ((b⁻¹ * z * b)⁻¹ * z * (b⁻¹ * z * b)) := by group
      _ = (b⁻¹ * z * b) * z := by rw [h1']
  rcases commuting_five_translates h5Q b z hadj_z with ⟨hcomm_zf, hnorm_zf⟩
  have hz4_eq : zfTrans b z 4 =
      (zfTrans b z 0) ^ 4 * (zfTrans b z 1) ^ 4 * (zfTrans b z 2) ^ 4 * (zfTrans b z 3) ^ 4 := by
    have hinv_z : ∀ i : Fin 5, (zfTrans b z i)⁻¹ = (zfTrans b z i) ^ 4 := by
      intro i
      apply mul_left_cancel (a := zfTrans b z i)
      rw [mul_inv_cancel]
      calc (1 : Q) = (zfTrans b z i) ^ 5 := (h5Q _).symm
        _ = zfTrans b z i * (zfTrans b z i) ^ 4 := by group
    have h1 : zfTrans b z 4 =
        (zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3)⁻¹ := by
      calc zfTrans b z 4
          = (zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3)⁻¹ *
              (zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3 * zfTrans b z 4) := by
              group
        _ = (zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3)⁻¹ := by
              rw [hnorm_zf, mul_one]
    rw [h1]
    have hpow_prod : (zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3)⁻¹ =
        (zfTrans b z 0)⁻¹ * (zfTrans b z 1)⁻¹ * (zfTrans b z 2)⁻¹ * (zfTrans b z 3)⁻¹ := by
      apply mul_left_cancel (a := zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3)
      rw [mul_inv_cancel]
      have c01 := (hcomm_zf 0 1).inv_left
      have c02 := (hcomm_zf 0 2).inv_left
      have c03 := (hcomm_zf 0 3).inv_left
      have c12 := (hcomm_zf 1 2).inv_left
      have c13 := (hcomm_zf 1 3).inv_left
      have c23 := (hcomm_zf 2 3).inv_left
      calc (1 : Q)
          = zfTrans b z 0 * ((zfTrans b z 0)⁻¹ * zfTrans b z 1) * (zfTrans b z 1)⁻¹ *
              zfTrans b z 2 * (zfTrans b z 2)⁻¹ * zfTrans b z 3 * (zfTrans b z 3)⁻¹ := by group
        _ = zfTrans b z 0 * zfTrans b z 1 *
              ((zfTrans b z 0)⁻¹ * ((zfTrans b z 1)⁻¹ * zfTrans b z 2)) *
              (zfTrans b z 2)⁻¹ * zfTrans b z 3 * (zfTrans b z 3)⁻¹ := by rw [c01.eq]; group
        _ = zfTrans b z 0 * zfTrans b z 1 *
              ((zfTrans b z 0)⁻¹ * zfTrans b z 2 * (zfTrans b z 1)⁻¹) *
              (zfTrans b z 2)⁻¹ * zfTrans b z 3 * (zfTrans b z 3)⁻¹ := by rw [c12.eq]; group
        _ = zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 *
              ((zfTrans b z 0)⁻¹ * (zfTrans b z 1)⁻¹ * ((zfTrans b z 2)⁻¹ * zfTrans b z 3)) *
              (zfTrans b z 3)⁻¹ := by rw [c02.eq]; group
        _ = zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 *
              ((zfTrans b z 0)⁻¹ * ((zfTrans b z 1)⁻¹ * zfTrans b z 3) * (zfTrans b z 2)⁻¹) *
              (zfTrans b z 3)⁻¹ := by rw [c23.eq]; group
        _ = zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 *
              (((zfTrans b z 0)⁻¹ * zfTrans b z 3) * (zfTrans b z 1)⁻¹ * (zfTrans b z 2)⁻¹) *
              (zfTrans b z 3)⁻¹ := by rw [c13.eq]; group
        _ = (zfTrans b z 0 * zfTrans b z 1 * zfTrans b z 2 * zfTrans b z 3) *
              ((zfTrans b z 0)⁻¹ * (zfTrans b z 1)⁻¹ * (zfTrans b z 2)⁻¹ * (zfTrans b z 3)⁻¹) := by
              rw [c03.eq]; group
    rw [hpow_prod, hinv_z 0, hinv_z 1, hinv_z 2, hinv_z 3]
  let φ : (Fin 5 → Fin 5) → Q := fun e ↦
    (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 *
      (zfTrans b z 2) ^ (e 2).1 * (zfTrans b z 3) ^ (e 3).1 * b ^ (e 4).1
  have hmul_b : ∀ e : Fin 5 → Fin 5, φ e * b ∈ Set.range φ := by
    intro e
    refine ⟨Function.update e 4 (e 4 + 1), ?_⟩
    have h0 : Function.update e 4 (e 4 + 1) 0 = e 0 := rfl
    have h1 : Function.update e 4 (e 4 + 1) 1 = e 1 := rfl
    have h2 : Function.update e 4 (e 4 + 1) 2 = e 2 := rfl
    have h3 : Function.update e 4 (e 4 + 1) 3 = e 3 := rfl
    have h4 : Function.update e 4 (e 4 + 1) 4 = e 4 + 1 := rfl
    dsimp [φ]
    rw [h0, h1, h2, h3, h4]
    have hval : ((e 4 + 1 : Fin 5) : ℕ) = ((e 4).1 + 1) % 5 := rfl
    rw [hval, ← pow_mod_five_eq b (h5Q b) ((e 4).1 + 1), pow_succ, ← mul_assoc]
  have hmul_zf : ∀ (k : Fin 5) (e : Fin 5 → Fin 5),
      ((zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 *
        (zfTrans b z 2) ^ (e 2).1 * (zfTrans b z 3) ^ (e 3).1) * zfTrans b z k *
        b ^ (e 4).1 ∈ Set.range φ := by
    intro k e
    have hcomm_pow : ∀ i j : Fin 5, ∀ m n : ℕ,
        Commute ((zfTrans b z i) ^ m) ((zfTrans b z j) ^ n) :=
      fun i j m n ↦ ((hcomm_zf i j).pow_left m).pow_right n
    fin_cases k
    · refine ⟨Function.update e 0 (e 0 + 1), ?_⟩
      dsimp [φ]
      have h0 : Function.update e 0 (e 0 + 1) 0 = e 0 + 1 := rfl
      have h1 : Function.update e 0 (e 0 + 1) 1 = e 1 := rfl
      have h2 : Function.update e 0 (e 0 + 1) 2 = e 2 := rfl
      have h3 : Function.update e 0 (e 0 + 1) 3 = e 3 := rfl
      have h4 : Function.update e 0 (e 0 + 1) 4 = e 4 := rfl
      rw [h0, h1, h2, h3, h4]
      have hv : ((e 0 + 1 : Fin 5) : ℕ) = ((e 0).1 + 1) % 5 := rfl
      rw [hv, ← pow_mod_five_eq (zfTrans b z 0) (h5Q _) ((e 0).1 + 1), pow_succ]
      congr 1
      calc (zfTrans b z 0) ^ (e 0).1 * zfTrans b z 0 * (zfTrans b z 1) ^ (e 1).1 *
              (zfTrans b z 2) ^ (e 2).1 * (zfTrans b z 3) ^ (e 3).1
          = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 0 * (zfTrans b z 1) ^ (e 1).1) *
              (zfTrans b z 2) ^ (e 2).1 * (zfTrans b z 3) ^ (e 3).1 := by group
        _ = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 *
              (zfTrans b z 0 * (zfTrans b z 2) ^ (e 2).1) * (zfTrans b z 3) ^ (e 3).1 := by
              rw [((hcomm_zf 0 1).pow_right (e 1).1).eq]; group
        _ = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 * (zfTrans b z 2) ^ (e 2).1 *
              (zfTrans b z 0 * (zfTrans b z 3) ^ (e 3).1) := by
              rw [((hcomm_zf 0 2).pow_right (e 2).1).eq]; group
        _ = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 * (zfTrans b z 2) ^ (e 2).1 *
              (zfTrans b z 3) ^ (e 3).1 * zfTrans b z 0 := by
              rw [((hcomm_zf 0 3).pow_right (e 3).1).eq]; group
    · refine ⟨Function.update e 1 (e 1 + 1), ?_⟩
      dsimp [φ]
      have h0 : Function.update e 1 (e 1 + 1) 0 = e 0 := rfl
      have h1 : Function.update e 1 (e 1 + 1) 1 = e 1 + 1 := rfl
      have h2 : Function.update e 1 (e 1 + 1) 2 = e 2 := rfl
      have h3 : Function.update e 1 (e 1 + 1) 3 = e 3 := rfl
      have h4 : Function.update e 1 (e 1 + 1) 4 = e 4 := rfl
      rw [h0, h1, h2, h3, h4]
      have hv : ((e 1 + 1 : Fin 5) : ℕ) = ((e 1).1 + 1) % 5 := rfl
      rw [hv, ← pow_mod_five_eq (zfTrans b z 1) (h5Q _) ((e 1).1 + 1), pow_succ]
      congr 1
      calc (zfTrans b z 0) ^ (e 0).1 * ((zfTrans b z 1) ^ (e 1).1 * zfTrans b z 1) *
              (zfTrans b z 2) ^ (e 2).1 * (zfTrans b z 3) ^ (e 3).1
          = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 *
              (zfTrans b z 1 * (zfTrans b z 2) ^ (e 2).1) * (zfTrans b z 3) ^ (e 3).1 := by group
        _ = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 * (zfTrans b z 2) ^ (e 2).1 *
              (zfTrans b z 1 * (zfTrans b z 3) ^ (e 3).1) := by
              rw [((hcomm_zf 1 2).pow_right (e 2).1).eq]; group
        _ = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 * (zfTrans b z 2) ^ (e 2).1 *
              (zfTrans b z 3) ^ (e 3).1 * zfTrans b z 1 := by
              rw [((hcomm_zf 1 3).pow_right (e 3).1).eq]; group
    · refine ⟨Function.update e 2 (e 2 + 1), ?_⟩
      dsimp [φ]
      have h0 : Function.update e 2 (e 2 + 1) 0 = e 0 := rfl
      have h1 : Function.update e 2 (e 2 + 1) 1 = e 1 := rfl
      have h2 : Function.update e 2 (e 2 + 1) 2 = e 2 + 1 := rfl
      have h3 : Function.update e 2 (e 2 + 1) 3 = e 3 := rfl
      have h4 : Function.update e 2 (e 2 + 1) 4 = e 4 := rfl
      rw [h0, h1, h2, h3, h4]
      have hv : ((e 2 + 1 : Fin 5) : ℕ) = ((e 2).1 + 1) % 5 := rfl
      rw [hv, ← pow_mod_five_eq (zfTrans b z 2) (h5Q _) ((e 2).1 + 1), pow_succ]
      congr 1
      calc (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 *
              ((zfTrans b z 2) ^ (e 2).1 * zfTrans b z 2) * (zfTrans b z 3) ^ (e 3).1
          = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 * (zfTrans b z 2) ^ (e 2).1 *
              (zfTrans b z 2 * (zfTrans b z 3) ^ (e 3).1) := by group
        _ = (zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 * (zfTrans b z 2) ^ (e 2).1 *
              (zfTrans b z 3) ^ (e 3).1 * zfTrans b z 2 := by
              rw [((hcomm_zf 2 3).pow_right (e 3).1).eq]; group
    · refine ⟨Function.update e 3 (e 3 + 1), ?_⟩
      dsimp [φ]
      have h0 : Function.update e 3 (e 3 + 1) 0 = e 0 := rfl
      have h1 : Function.update e 3 (e 3 + 1) 1 = e 1 := rfl
      have h2 : Function.update e 3 (e 3 + 1) 2 = e 2 := rfl
      have h3 : Function.update e 3 (e 3 + 1) 3 = e 3 + 1 := rfl
      have h4 : Function.update e 3 (e 3 + 1) 4 = e 4 := rfl
      rw [h0, h1, h2, h3, h4]
      have hv : ((e 3 + 1 : Fin 5) : ℕ) = ((e 3).1 + 1) % 5 := rfl
      rw [hv, ← pow_mod_five_eq (zfTrans b z 3) (h5Q _) ((e 3).1 + 1), pow_succ]
      congr 1
      group
    · refine ⟨fun i ↦ if i = 4 then e 4 else e i + 4, ?_⟩
      dsimp [φ]
      have hv : ∀ i : Fin 5, ((e i + 4 : Fin 5) : ℕ) = ((e i).1 + 4) % 5 := fun _ ↦ rfl
      rw [hv 0, hv 1, hv 2, hv 3,
        ← pow_mod_five_eq (zfTrans b z 0) (h5Q _) _, ← pow_mod_five_eq (zfTrans b z 1) (h5Q _) _,
        ← pow_mod_five_eq (zfTrans b z 2) (h5Q _) _, ← pow_mod_five_eq (zfTrans b z 3) (h5Q _) _,
        pow_add, pow_add, pow_add, pow_add, hz4_eq]
      congr 1
      set A0 := (zfTrans b z 0) ^ (e 0).1; set B0 := (zfTrans b z 0) ^ 4
      set A1 := (zfTrans b z 1) ^ (e 1).1; set B1 := (zfTrans b z 1) ^ 4
      set A2 := (zfTrans b z 2) ^ (e 2).1; set B2 := (zfTrans b z 2) ^ 4
      set A3 := (zfTrans b z 3) ^ (e 3).1; set B3 := (zfTrans b z 3) ^ 4
      have c01 : B0 * A1 = A1 * B0 := (hcomm_pow 0 1 4 (e 1).1).eq
      have c01_2 : (B0 * B1) * A2 = A2 * (B0 * B1) :=
        ((hcomm_pow 0 2 4 (e 2).1).mul_left (hcomm_pow 1 2 4 (e 2).1)).eq
      have c012_3 : (B0 * B1 * B2) * A3 = A3 * (B0 * B1 * B2) :=
        (((hcomm_pow 0 3 4 (e 3).1).mul_left (hcomm_pow 1 3 4 (e 3).1)).mul_left
          (hcomm_pow 2 3 4 (e 3).1)).eq
      calc (A0 * B0) * (A1 * B1) * (A2 * B2) * (A3 * B3)
          = A0 * (B0 * A1) * B1 * A2 * B2 * A3 * B3 := by group
        _ = A0 * A1 * ((B0 * B1) * A2) * B2 * A3 * B3 := by rw [c01]; group
        _ = A0 * A1 * A2 * ((B0 * B1 * B2) * A3) * B3 := by rw [c01_2]; group
        _ = (A0 * A1 * A2 * A3) * (B0 * B1 * B2 * B3) := by rw [c012_3]; group
  have hmul_z : ∀ e : Fin 5 → Fin 5, φ e * z ∈ Set.range φ := by
    intro e
    have hconj : b ^ (e 4).1 * z * (b ^ (e 4).1)⁻¹ = zfTrans b z (-e 4) := by
      dsimp [zfTrans]
      have hsum : ((e 4).1 + (-e 4).1) % 5 = 0 := congrArg Fin.val (add_neg_cancel (e 4))
      have hb_inv : b ^ (e 4).1 = (b ^ (-e 4).1)⁻¹ := by
        apply mul_right_cancel (b := b ^ (-e 4).1)
        rw [inv_mul_cancel, ← pow_add, pow_mod_five_eq b (h5Q b) _, hsum, pow_zero]
      rw [hb_inv]; group
    have h1 : φ e * z =
        ((zfTrans b z 0) ^ (e 0).1 * (zfTrans b z 1) ^ (e 1).1 *
          (zfTrans b z 2) ^ (e 2).1 * (zfTrans b z 3) ^ (e 3).1) *
          zfTrans b z (-e 4) * b ^ (e 4).1 := by
      dsimp [φ]; rw [← hconj]; group
    rw [h1]
    exact hmul_zf (-e 4) e
  -- Right-stabilizer subgroup of `Set.range φ` contains `b` and `z`, hence all of `Q`!
  let StabR : Subgroup Q :=
    { carrier := {q : Q | (∀ e, φ e * q ∈ Set.range φ) ∧ (∀ e, φ e * q⁻¹ ∈ Set.range φ)}
      one_mem' := ⟨fun e ↦ by rw [mul_one]; exact ⟨e, rfl⟩,
                   fun e ↦ by rw [inv_one, mul_one]; exact ⟨e, rfl⟩⟩
      mul_mem' := by
        rintro q1 q2 ⟨h1, h1i⟩ ⟨h2, h2i⟩
        refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
        · rcases h1 e with ⟨e', he'⟩; rw [← mul_assoc, ← he']; exact h2 e'
        · rw [mul_inv_rev]; rcases h2i e with ⟨e', he'⟩; rw [← mul_assoc, ← he']; exact h1i e'
      inv_mem' := fun ⟨h1, h2⟩ ↦ ⟨h2, fun e ↦ by rw [inv_inv]; exact h1 e⟩ }
  have hpow4_in : ∀ (q : Q), (∀ e, φ e * q ∈ Set.range φ) → q ∈ StabR := by
    intro q hq
    refine ⟨hq, fun e ↦ ?_⟩
    have hq4 : q⁻¹ = q ^ 4 := by
      apply mul_left_cancel (a := q)
      rw [mul_inv_cancel]
      calc (1 : Q) = q ^ 5 := (h5Q q).symm
        _ = q * q ^ 4 := by group
    rw [hq4]
    rcases hq e with ⟨e1, he1⟩
    rcases hq e1 with ⟨e2, he2⟩
    rcases hq e2 with ⟨e3, he3⟩
    have h4 : φ e * q ^ 4 = φ e3 * q := by
      calc φ e * q ^ 4 = (((φ e * q) * q) * q) * q := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = φ e3 * q := by rw [← he1, ← he2, ← he3]
    rw [h4]; exact hq e3
  have hb_Stab : b ∈ StabR := hpow4_in b hmul_b
  have hz_Stab : z ∈ StabR := hpow4_in z hmul_z
  have ha_Stab : a ∈ StabR := by
    have heq : z * b⁻¹ = a := by dsimp [z]; group
    rw [← heq]; exact mul_mem hz_Stab (inv_mem hb_Stab)
  have hc_Stab : c ∈ StabR := by
    rw [hc_eq]; exact inv_mem (mul_mem (mul_mem (inv_mem hb_Stab) hz_Stab) hb_Stab)
  have hf_Stab : f ∈ StabR := by rw [hf_eq]; exact mul_mem (inv_mem hc_Stab) (inv_mem hb_Stab)
  have hg_Stab : g ∈ StabR := by rw [hg_eq]; exact mul_mem (inv_mem ha_Stab) (inv_mem hc_Stab)
  have hh_Stab : h ∈ StabR := by rw [hh_eq]; exact mul_mem (inv_mem hb_Stab) (inv_mem ha_Stab)
  have hQ_le_Stab : (⊤ : Subgroup Q) ≤ StabR := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hxH : x.1 ∈ adianPairSubgroup t := x.2
    have hsub : adianPairSubgroup t ≤ (StabR.comap π).map H.subtype := by
      unfold adianPairSubgroup
      rw [Subgroup.closure_le]
      rintro _ ⟨i, j, rfl⟩
      refine ⟨pH i * qH j, ?_, by change (t.p i * w⁻¹) * (w * t.q j) = _; group⟩
      change π (pH i * qH j) ∈ StabR
      rw [map_mul]
      have hpi : π (pH i) ∈ StabR := by fin_cases i <;> assumption
      have hqj : π (qH j) ∈ StabR := by fin_cases j <;> assumption
      exact mul_mem hpi hqj
    rcases hsub hxH with ⟨y, hy, hyx⟩
    have heq : y = x := Subtype.ext hyx
    rwa [← heq]
  have hsurj_φ : Function.Surjective φ := by
    intro q
    have hq : q ∈ StabR := hQ_le_Stab (Subgroup.mem_top q)
    rcases hq.1 (fun _ ↦ 0) with ⟨e, he⟩
    have hφ0 : φ (fun _ ↦ 0) = 1 := by dsimp [φ]; simp
    rw [hφ0, one_mul] at he
    exact ⟨e, he⟩
  have hfinQ : Finite Q := Finite.of_surjective φ hsurj_φ
  refine ⟨hfinQ, ?_⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  have hle : Fintype.card Q ≤ Fintype.card (Fin 5 → Fin 5) :=
    Fintype.card_le_of_surjective φ hsurj_φ
  have hcard : Fintype.card (Fin 5 → Fin 5) = 3125 := by simp
  change Nat.card Q ≤ 3125
  rw [Nat.card_eq_fintype_card]
  exact le_trans hle (le_of_eq hcard)

/-- **`ADIANLEVELS.md` §2 (`S121`) `5^3` & Nilpotency-Class-`≤ 2` Quotient Bound (`0` HWW):** For
any six values `t : AdianTuple G` in a group `G` of exponent dividing `5`, killing
`J = adianPairSubgroup (adianNext t)` normally inside `H = adianPairSubgroup t` produces a finite
quotient `↥H ⧸ N_J` of order `≤ 125` (`= 5^3`) and nilpotency class at most `2`
(`∀ x y r : ↥H ⧸ N_J, ⁅⁅x, y⁆, r⁆ = 1`). -/
theorem adianLevels_quotient_J_card_le_125_and_class_two {G : Type*} [Group G]
    (h5 : IsExponentFive G) (t : AdianTuple G) :
    let H := adianPairSubgroup t
    let J := adianPairSubgroup (adianNext t)
    let NJ : Subgroup ↥H := Subgroup.normalClosure ((J : Set G).preimage H.subtype)
    Finite (↥H ⧸ NJ) ∧
      Nat.card (↥H ⧸ NJ) ≤ 125 ∧
      (∀ x y r : ↥H ⧸ NJ, ⁅⁅x, y⁆, r⁆ = 1) := by
  intro H J NJ
  let Q := ↥H ⧸ NJ
  let π : ↥H →* Q := QuotientGroup.mk' NJ
  have h5H : IsExponentFive ↥H := fun u ↦ Subtype.ext (h5 u.1)
  have h5Q : IsExponentFive Q := by
    intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5H u, QuotientGroup.mk_one]
  set u := adianNext t
  set w := u.p 0
  rcases adian_norm_coords_mem t with ⟨hp_mem, hq_mem⟩
  let pH : Fin 3 → ↥H := fun i ↦ ⟨t.p i * w⁻¹, hp_mem i⟩
  let qH : Fin 3 → ↥H := fun j ↦ ⟨w * t.q j, hq_mem j⟩
  set a := π (pH 0)
  set b := π (pH 1)
  set c := π (pH 2)
  set f := π (qH 0)
  set g := π (qH 1)
  set h := π (qH 2)
  have hJ_vanish : ∀ x ∈ J, ∀ hx : x ∈ H, π ⟨x, hx⟩ = 1 := fun _ hxJ _ ↦
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hxJ)
  have hS_vanish : ∀ x ∈ adianFourSet t, ∀ hx : x ∈ H, π ⟨x, hx⟩ = 1 :=
    fun x hxS hxH ↦ hJ_vanish x (adianFourSet_subset_J t hxS) hxH
  have hA0 : a * g * c = 1 := by
    have h1 : pH 0 * qH 1 * pH 2 = 1 := Subtype.ext (by
      change (t.p 0 * w⁻¹) * (w * t.q 1) * (t.p 2 * w⁻¹) = 1
      have hw : w = t.p 0 * t.q 1 * t.p 2 := rfl; rw [hw]; group)
    simpa [a, g, c, map_mul] using congrArg π h1
  have hA1 : b * h * a = 1 := by
    have hx : u.p 1 * w⁻¹ ∈ adianFourSet t := Or.inl rfl
    have heq : pH 1 * qH 2 * pH 0 = ⟨u.p 1 * w⁻¹,
        adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx)⟩ :=
      Subtype.ext (by change (t.p 1 * w⁻¹) * (w * t.q 2) * (t.p 0 * w⁻¹) = _; dsimp [u, adianNext]; group)
    simpa [b, h, a, map_mul, ← heq] using
      hS_vanish _ hx (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx))
  have hA2 : c * f * b = 1 := by
    have hx : u.p 2 * w⁻¹ ∈ adianFourSet t := Or.inr (Or.inl rfl)
    have heq : pH 2 * qH 0 * pH 1 = ⟨u.p 2 * w⁻¹,
        adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx)⟩ :=
      Subtype.ext (by change (t.p 2 * w⁻¹) * (w * t.q 0) * (t.p 1 * w⁻¹) = _; dsimp [u, adianNext]; group)
    simpa [c, f, b, map_mul, ← heq] using
      hS_vanish _ hx (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx))
  have hB0 : h * b * f = 1 := by
    have hx : w * u.q 0 ∈ adianFourSet t := Or.inr (Or.inr (Or.inl rfl))
    have heq : qH 2 * pH 1 * qH 0 = ⟨w * u.q 0,
        adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx)⟩ :=
      Subtype.ext (by change (w * t.q 2) * (t.p 1 * w⁻¹) * (w * t.q 0) = _; dsimp [u, adianNext]; group)
    simpa [h, b, f, map_mul, ← heq] using
      hS_vanish _ hx (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx))
  have hB1 : f * c * g = 1 := by
    have hxJ : w * u.q 1 ∈ J := adian_pair_mem u 0 1
    have heq : qH 0 * pH 2 * qH 1 = ⟨w * u.q 1, adianNext_le_pairSubgroup t hxJ⟩ :=
      Subtype.ext (by change (w * t.q 0) * (t.p 2 * w⁻¹) * (w * t.q 1) = _; dsimp [u, adianNext]; group)
    simpa [f, c, g, map_mul, ← heq] using hJ_vanish _ hxJ (adianNext_le_pairSubgroup t hxJ)
  have hB2 : g * a * h = 1 := by
    have hx : w * u.q 2 ∈ adianFourSet t := Or.inr (Or.inr (Or.inr (Set.mem_singleton _)))
    have heq : qH 1 * pH 0 * qH 2 = ⟨w * u.q 2,
        adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx)⟩ :=
      Subtype.ext (by change (w * t.q 1) * (t.p 0 * w⁻¹) * (w * t.q 2) = _; dsimp [u, adianNext]; group)
    simpa [g, a, h, map_mul, ← heq] using
      hS_vanish _ hx (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hx))
  have hupper : ∀ x1 x2 x3 : Q, (x2⁻¹ * x1⁻¹) * x2 * (x3⁻¹ * x2⁻¹) = 1 → x1 * x2 ^ 2 * x3 = x2 := by
    intro x1 x2 x3 h1
    have he : x2 * (x3⁻¹ * x2⁻¹) * (x2⁻¹ * x1⁻¹) = x2 * (x1 * x2 ^ 2 * x3)⁻¹ := by
      simp only [pow_two]; group
    have h2 : x2 * (x1 * x2 ^ 2 * x3)⁻¹ = 1 := by
      rw [← he]; exact mul_eq_one_comm.mp (by simpa only [mul_assoc] using h1)
    exact (mul_inv_eq_one.mp h2).symm
  have hg_eq : g = a⁻¹ * c⁻¹ := by
    calc g = a⁻¹ * (a * g * c) * c⁻¹ := by group
      _ = a⁻¹ * c⁻¹ := by rw [hA0]; group
  have hh_eq : h = b⁻¹ * a⁻¹ := by
    calc h = b⁻¹ * (b * h * a) * a⁻¹ := by group
      _ = b⁻¹ * a⁻¹ := by rw [hA1]; group
  have hf_eq : f = c⁻¹ * b⁻¹ := by
    have h1 : c * f = b⁻¹ := eq_inv_of_mul_eq_one_left hA2
    calc f = c⁻¹ * (c * f) := by group
      _ = c⁻¹ * b⁻¹ := by rw [h1]
  set z := a * b
  have hc_eq : c = (b⁻¹ * z * b)⁻¹ := by
    have h1 := hupper a b c (by rwa [← hh_eq, ← hf_eq])
    calc c = (a * b ^ 2)⁻¹ * (a * b ^ 2 * c) := by group
      _ = (a * b ^ 2)⁻¹ * b := by rw [h1]
      _ = (b⁻¹ * z * b)⁻¹ := by dsimp [z]; simp only [pow_two]; group
  have hadj_z : Commute z (b⁻¹ * z * b) := by
    have h1 := hupper c a b (by rwa [← hg_eq, ← hh_eq])
    have ha_z : a = z * b⁻¹ := by dsimp [z]; group
    rw [hc_eq, ha_z] at h1
    have he : (z * b⁻¹) ^ 2 = z * b⁻¹ * z * b⁻¹ := by simp only [pow_two]; group
    rw [he] at h1
    have h1' : (b⁻¹ * z * b)⁻¹ * z * (b⁻¹ * z * b) = z := by
      calc (b⁻¹ * z * b)⁻¹ * z * (b⁻¹ * z * b)
          = ((b⁻¹ * z * b)⁻¹ * (z * b⁻¹ * z * b⁻¹) * b) * b := by group
        _ = (z * b⁻¹) * b := by rw [h1]
        _ = z := by group
    change z * (b⁻¹ * z * b) = (b⁻¹ * z * b) * z
    calc z * (b⁻¹ * z * b)
        = (b⁻¹ * z * b) * ((b⁻¹ * z * b)⁻¹ * z * (b⁻¹ * z * b)) := by group
      _ = (b⁻¹ * z * b) * z := by rw [h1']
  rcases commuting_five_translates h5Q b z hadj_z with ⟨hcomm_zf, _⟩
  -- `B₁ = 1` gives `b * z * b⁻¹ = z^2 * z₁⁻¹`, hence `d = z⁻¹ * z₁` commutes with `b` and `z`!
  have hprog : b * z * b⁻¹ = z ^ 2 * (zfTrans b z 1)⁻¹ := by
    have h1 := hupper b c a (by rwa [← hf_eq, ← hg_eq])
    have ha_z : a = z * b⁻¹ := by dsimp [z]; group
    rw [hc_eq, ha_z] at h1
    have he : b * ((b⁻¹ * z * b)⁻¹) ^ 2 * (z * b⁻¹) = (z ^ 2)⁻¹ * (b * z * b⁻¹) := by
      simp only [pow_two]; group
    rw [he] at h1
    calc b * z * b⁻¹ = z ^ 2 * ((z ^ 2)⁻¹ * (b * z * b⁻¹)) := by group
      _ = z ^ 2 * (b⁻¹ * z * b)⁻¹ := by rw [h1]
      _ = z ^ 2 * (zfTrans b z 1)⁻¹ := by
            dsimp [zfTrans]; group
  set d := z⁻¹ * zfTrans b z 1
  have hc0 : zfTrans b z 0 = z := by dsimp [zfTrans]; simp
  have hd_comm_z : Commute d z := by
    have h1z := hcomm_zf 1 0
    rw [hc0] at h1z
    exact (Commute.refl z).inv_left.mul_left h1z
  have hd_comm_b : Commute d b := by
    have hconj_prog : z * zfTrans b z 2 = (zfTrans b z 1) ^ 2 := by
      have h1 := congrArg (fun x ↦ b⁻¹ * x * b) hprog
      have hl : b⁻¹ * (b * z * b⁻¹) * b = z := by group
      have hr : b⁻¹ * (z ^ 2 * (zfTrans b z 1)⁻¹) * b =
          (zfTrans b z 1) ^ 2 * (zfTrans b z 2)⁻¹ := by
        have hgen : ∀ x y : Q,
            x⁻¹ * (y ^ 2 * ((x ^ (1 : ℕ))⁻¹ * y * x ^ (1 : ℕ))⁻¹) * x =
              ((x ^ (1 : ℕ))⁻¹ * y * x ^ (1 : ℕ)) ^ 2 * ((x ^ (2 : ℕ))⁻¹ * y * x ^ (2 : ℕ))⁻¹ := by
          intro x y
          simp only [pow_one, pow_two, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        exact hgen b z
      rw [hl, hr] at h1
      calc z * zfTrans b z 2 = ((zfTrans b z 1) ^ 2 * (zfTrans b z 2)⁻¹) * zfTrans b z 2 := by rw [← h1]
        _ = (zfTrans b z 1) ^ 2 := by group
    have hd_conj : b⁻¹ * d * b = (zfTrans b z 1)⁻¹ * zfTrans b z 2 := by
      dsimp [d, zfTrans]
      simp only [pow_one, pow_two]; group
    have hzeq : (zfTrans b z 1)⁻¹ * zfTrans b z 2 = d := by
      apply mul_left_cancel (a := z * zfTrans b z 1)
      have hc01 : zfTrans b z 1 * z = z * zfTrans b z 1 := by
        simpa [hc0] using (hcomm_zf 1 0).eq
      calc (z * zfTrans b z 1) * ((zfTrans b z 1)⁻¹ * zfTrans b z 2) = z * zfTrans b z 2 := by group
        _ = (zfTrans b z 1) ^ 2 := hconj_prog
        _ = (zfTrans b z 1 * z) * d := by dsimp [d]; simp only [pow_two]; group
        _ = (z * zfTrans b z 1) * d := by rw [hc01]
    change d * b = b * d
    calc d * b = b * (b⁻¹ * d * b) := by group
      _ = b * d := by rw [hd_conj, hzeq]
  have hzf_d : ∀ k : Fin 5, zfTrans b z k = z * d ^ k.1 := by
    have hb1 : b⁻¹ * d * b = d := by
      calc b⁻¹ * d * b = b⁻¹ * (d * b) := by group
        _ = b⁻¹ * (b * d) := by rw [hd_comm_b.eq]
        _ = d := by group
    have hdb_all : ∀ m : ℕ, b⁻¹ * d ^ m * b = d ^ m := by
      intro m
      induction m with
      | zero => group
      | succ m ihm =>
        calc b⁻¹ * d ^ (m + 1) * b = (b⁻¹ * d ^ m * b) * (b⁻¹ * d * b) := by rw [pow_succ]; group
          _ = d ^ m * d := by rw [ihm, hb1]
          _ = d ^ (m + 1) := (pow_succ d m).symm
    have hstep : ∀ n : ℕ, (b ^ n)⁻¹ * z * b ^ n = z * d ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hbn : (b ^ (n + 1))⁻¹ * z * b ^ (n + 1) = b⁻¹ * ((b ^ n)⁻¹ * z * b ^ n) * b := by
          rw [pow_succ]; group
        rw [hbn, ih]
        calc b⁻¹ * (z * d ^ n) * b = (b⁻¹ * z * b) * (b⁻¹ * d ^ n * b) := by group
          _ = (z * d) * d ^ n := by
                rw [hdb_all n]
                have hz1 : b⁻¹ * z * b = z * d := by dsimp [d, zfTrans]; simp
                rw [hz1]
          _ = z * d ^ (n + 1) := by rw [pow_succ']; group
    intro k; exact hstep k.1
  let ψ : Fin 5 × Fin 5 × Fin 5 → Q := fun p ↦ z ^ p.1.1 * d ^ p.2.1.1 * b ^ p.2.2.1
  have hmul_b : ∀ p : Fin 5 × Fin 5 × Fin 5, ψ p * b ∈ Set.range ψ := by
    intro ⟨i, j, k⟩
    refine ⟨(i, j, k + 1), ?_⟩
    dsimp [ψ]
    have hv : ((k + 1 : Fin 5) : ℕ) = (k.1 + 1) % 5 := rfl
    rw [hv, ← pow_mod_five_eq b (h5Q b) (k.1 + 1), pow_succ, ← mul_assoc]
  have hmul_z : ∀ p : Fin 5 × Fin 5 × Fin 5, ψ p * z ∈ Set.range ψ := by
    intro ⟨i, j, k⟩
    refine ⟨(i + 1, j + (-k), k), ?_⟩
    dsimp [ψ]
    have hvi : ((i + 1 : Fin 5) : ℕ) = (i.1 + 1) % 5 := rfl
    have hvj : ((j + (-k) : Fin 5) : ℕ) = (j.1 + (-k).1) % 5 := rfl
    rw [hvi, hvj, ← pow_mod_five_eq z (h5Q z) _, ← pow_mod_five_eq d (h5Q d) _, pow_succ, pow_add]
    have hconj : b ^ k.1 * z * (b ^ k.1)⁻¹ = z * d ^ (-k).1 := by
      have hsum : (k.1 + (-k).1) % 5 = 0 := congrArg Fin.val (add_neg_cancel k)
      have hb_inv : b ^ k.1 = (b ^ (-k).1)⁻¹ := by
        apply mul_right_cancel (b := b ^ (-k).1)
        rw [inv_mul_cancel, ← pow_add, pow_mod_five_eq b (h5Q b) _, hsum, pow_zero]
      rw [hb_inv]
      simpa [zfTrans] using hzf_d (-k)
    have hdz : Commute (d ^ j.1) z := hd_comm_z.pow_left j.1
    calc (z ^ i.1 * z) * (d ^ j.1 * d ^ (-k).1) * b ^ k.1
        = z ^ i.1 * (z * d ^ j.1) * d ^ (-k).1 * b ^ k.1 := by group
      _ = z ^ i.1 * d ^ j.1 * (z * d ^ (-k).1) * b ^ k.1 := by rw [hdz.symm.eq]; group
      _ = z ^ i.1 * d ^ j.1 * (b ^ k.1 * z * (b ^ k.1)⁻¹) * b ^ k.1 := by rw [hconj]
      _ = (z ^ i.1 * d ^ j.1 * b ^ k.1) * z := by group
  let StabR : Subgroup Q :=
    { carrier := {q : Q | (∀ p, ψ p * q ∈ Set.range ψ) ∧ (∀ p, ψ p * q⁻¹ ∈ Set.range ψ)}
      one_mem' := ⟨fun p ↦ by rw [mul_one]; exact ⟨p, rfl⟩,
                   fun p ↦ by rw [inv_one, mul_one]; exact ⟨p, rfl⟩⟩
      mul_mem' := by
        rintro q1 q2 ⟨h1, h1i⟩ ⟨h2, h2i⟩
        refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
        · rcases h1 p with ⟨p', hp'⟩; rw [← mul_assoc, ← hp']; exact h2 p'
        · rw [mul_inv_rev]; rcases h2i p with ⟨p', hp'⟩; rw [← mul_assoc, ← hp']; exact h1i p'
      inv_mem' := fun ⟨h1, h2⟩ ↦ ⟨h2, fun p ↦ by rw [inv_inv]; exact h1 p⟩ }
  have hpow4_in : ∀ (q : Q), (∀ p, ψ p * q ∈ Set.range ψ) → q ∈ StabR := by
    intro q hq
    refine ⟨hq, fun p ↦ ?_⟩
    have hq4 : q⁻¹ = q ^ 4 := by
      apply mul_left_cancel (a := q)
      rw [mul_inv_cancel]
      calc (1 : Q) = q ^ 5 := (h5Q q).symm
        _ = q * q ^ 4 := by group
    rw [hq4]
    rcases hq p with ⟨p1, hp1⟩
    rcases hq p1 with ⟨p2, hp2⟩
    rcases hq p2 with ⟨p3, hp3⟩
    have h4 : ψ p * q ^ 4 = ψ p3 * q := by
      calc ψ p * q ^ 4 = (((ψ p * q) * q) * q) * q := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = ψ p3 * q := by rw [← hp1, ← hp2, ← hp3]
    rw [h4]; exact hq p3
  have hb_Stab : b ∈ StabR := hpow4_in b hmul_b
  have hz_Stab : z ∈ StabR := hpow4_in z hmul_z
  have ha_Stab : a ∈ StabR := by
    have heq : z * b⁻¹ = a := by dsimp [z]; group
    rw [← heq]; exact mul_mem hz_Stab (inv_mem hb_Stab)
  have hc_Stab : c ∈ StabR := by
    rw [hc_eq]; exact inv_mem (mul_mem (mul_mem (inv_mem hb_Stab) hz_Stab) hb_Stab)
  have hf_Stab : f ∈ StabR := by rw [hf_eq]; exact mul_mem (inv_mem hc_Stab) (inv_mem hb_Stab)
  have hg_Stab : g ∈ StabR := by rw [hg_eq]; exact mul_mem (inv_mem ha_Stab) (inv_mem hc_Stab)
  have hh_Stab : h ∈ StabR := by rw [hh_eq]; exact mul_mem (inv_mem hb_Stab) (inv_mem ha_Stab)
  have hQ_gen_zb : Subgroup.closure ({z, b} : Set Q) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    let Czb := Subgroup.closure ({z, b} : Set Q)
    have hzm : z ∈ Czb := Subgroup.subset_closure (Set.mem_insert z {b})
    have hbm : b ∈ Czb := Subgroup.subset_closure (Set.mem_insert_of_mem z (Set.mem_singleton b))
    have ham : a ∈ Czb := by
      have heq : z * b⁻¹ = a := by dsimp [z]; group
      rw [← heq]; exact Czb.mul_mem hzm (Czb.inv_mem hbm)
    have hcm : c ∈ Czb := by
      rw [hc_eq]; exact Czb.inv_mem (Czb.mul_mem (Czb.mul_mem (Czb.inv_mem hbm) hzm) hbm)
    have hfm : f ∈ Czb := by rw [hf_eq]; exact Czb.mul_mem (Czb.inv_mem hcm) (Czb.inv_mem hbm)
    have hgm : g ∈ Czb := by rw [hg_eq]; exact Czb.mul_mem (Czb.inv_mem ham) (Czb.inv_mem hcm)
    have hhm : h ∈ Czb := by rw [hh_eq]; exact Czb.mul_mem (Czb.inv_mem hbm) (Czb.inv_mem ham)
    have hsub : adianPairSubgroup t ≤ (Czb.comap π).map H.subtype := by
      unfold adianPairSubgroup
      rw [Subgroup.closure_le]
      rintro _ ⟨i, j, rfl⟩
      refine ⟨pH i * qH j, ?_, by change (t.p i * w⁻¹) * (w * t.q j) = _; group⟩
      change π (pH i * qH j) ∈ Czb
      rw [map_mul]
      have hpi : π (pH i) ∈ Czb := by fin_cases i <;> assumption
      have hqj : π (qH j) ∈ Czb := by fin_cases j <;> assumption
      exact Czb.mul_mem hpi hqj
    rcases hsub x.2 with ⟨y, hy, hyx⟩
    have heq : y = x := Subtype.ext hyx
    rwa [← heq]
  have hQ_le_Stab : (⊤ : Subgroup Q) ≤ StabR := by
    rw [← hQ_gen_zb, Subgroup.closure_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with hyz | hy
    · rw [hyz]; exact hz_Stab
    · rw [Set.mem_singleton_iff.mp hy]; exact hb_Stab
  have hsurj_ψ : Function.Surjective ψ := by
    intro q
    rcases (hQ_le_Stab (Subgroup.mem_top q)).1 (0, 0, 0) with ⟨p, hp⟩
    have hψ0 : ψ (0, 0, 0) = 1 := by dsimp [ψ]; simp
    rw [hψ0, one_mul] at hp
    exact ⟨p, hp⟩
  have hfinQ : Finite Q := Finite.of_surjective ψ hsurj_ψ
  -- `d` is central in `Q`, and `Q / ⟨d⟩` is abelian (since `b⁻¹ z b = z d`), so `Q` has class ≤ 2!
  have hd_cent : ∀ r : Q, Commute d r := by
    intro r
    have hr : r ∈ Subgroup.closure ({z, b} : Set Q) := by rw [hQ_gen_zb]; trivial
    refine Subgroup.closure_induction
      (fun y hy ↦ by
        rcases Set.mem_insert_iff.mp hy with hyz | hy
        · rw [hyz]; exact hd_comm_z
        · rw [Set.mem_singleton_iff.mp hy]; exact hd_comm_b)
      (Commute.one_right d) (fun _ _ _ _ ha hb ↦ ha.mul_right hb)
      (fun _ _ ha ↦ ha.inv_right) hr
  have hclass2 : ∀ x y r : Q, ⁅⁅x, y⁆, r⁆ = 1 := by
    let Zd : Subgroup Q := Subgroup.center Q
    have hd_Zd : d ∈ Zd := Subgroup.mem_center_iff.mpr fun r ↦ (hd_cent r).symm.eq
    let πZ : Q →* Q ⧸ Zd := QuotientGroup.mk' Zd
    have hzb_comm_Z : Commute (πZ z) (πZ b) := by
      have hdZ : πZ d = 1 := (QuotientGroup.eq_one_iff _).mpr hd_Zd
      have hz1 : b⁻¹ * z * b = z * d := by dsimp [d, zfTrans]; simp
      have hm : (πZ b)⁻¹ * πZ z * πZ b = πZ z * πZ d := by
        have h0 := congrArg πZ hz1
        rw [map_mul, map_mul, map_inv, map_mul] at h0
        exact h0
      rw [hdZ, mul_one] at hm
      change πZ z * πZ b = πZ b * πZ z
      calc πZ z * πZ b = πZ b * ((πZ b)⁻¹ * πZ z * πZ b) := by group
        _ = πZ b * πZ z := by rw [hm]
    have habel_Z : ∀ u1 u2 : Q ⧸ Zd, Commute u1 u2 := by
      have hgenZ : Subgroup.closure ({πZ z, πZ b} : Set (Q ⧸ Zd)) = ⊤ := by
        rw [← Set.image_pair, ← MonoidHom.map_closure, hQ_gen_zb, Subgroup.map_top]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Zd)
      have h1 : ∀ u, Commute (πZ z) u := by
        intro u; have hu : u ∈ Subgroup.closure ({πZ z, πZ b} : Set (Q ⧸ Zd)) := by rw [hgenZ]; trivial
        refine Subgroup.closure_induction
          (fun w hw ↦ by rcases Set.mem_insert_iff.mp hw with h1 | hw; · rw [h1]
                         rw [Set.mem_singleton_iff.mp hw]; exact hzb_comm_Z)
          (Commute.one_right _) (fun _ _ _ _ a1 a2 ↦ a1.mul_right a2)
          (fun _ _ a1 ↦ a1.inv_right) hu
      have h2 : ∀ u, Commute (πZ b) u := by
        intro u; have hu : u ∈ Subgroup.closure ({πZ z, πZ b} : Set (Q ⧸ Zd)) := by rw [hgenZ]; trivial
        refine Subgroup.closure_induction
          (fun w hw ↦ by rcases Set.mem_insert_iff.mp hw with h1 | hw; · rw [h1]; exact hzb_comm_Z.symm
                         rw [Set.mem_singleton_iff.mp hw])
          (Commute.one_right _) (fun _ _ _ _ a1 a2 ↦ a1.mul_right a2)
          (fun _ _ a1 ↦ a1.inv_right) hu
      intro u1 u2
      have hu1 : u1 ∈ Subgroup.closure ({πZ z, πZ b} : Set (Q ⧸ Zd)) := by rw [hgenZ]; trivial
      refine Subgroup.closure_induction
        (fun w hw ↦ by rcases Set.mem_insert_iff.mp hw with h1' | hw; · rw [h1']; exact h1 u2
                       rw [Set.mem_singleton_iff.mp hw]; exact h2 u2)
        (Commute.one_left _) (fun _ _ _ _ a1 a2 ↦ a1.mul_left a2)
        (fun _ _ a1 ↦ a1.inv_left) hu1
    intro x y r
    have hxy_Zd : ⁅x, y⁆ ∈ Zd := by
      apply (QuotientGroup.eq_one_iff _).mp
      change πZ (x * y * x⁻¹ * y⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, (habel_Z (πZ x) (πZ y)).eq]
      group
    have hcm : r * ⁅x, y⁆ = ⁅x, y⁆ * r := Subgroup.mem_center_iff.mp hxy_Zd r
    change ⁅x, y⁆ * r * ⁅x, y⁆⁻¹ * r⁻¹ = 1
    calc ⁅x, y⁆ * r * ⁅x, y⁆⁻¹ * r⁻¹ = (r * ⁅x, y⁆) * ⁅x, y⁆⁻¹ * r⁻¹ := by rw [hcm]
      _ = 1 := by group
  refine ⟨hfinQ, ?_, hclass2⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  have hle : Fintype.card Q ≤ Fintype.card (Fin 5 × Fin 5 × Fin 5) :=
    Fintype.card_le_of_surjective ψ hsurj_ψ
  have hcard : Fintype.card (Fin 5 × Fin 5 × Fin 5) = 125 := by simp
  change Nat.card Q ≤ 125
  rw [Nat.card_eq_fintype_card]
  exact le_trans hle (le_of_eq hcard)

/-- Explicit `3125`-element exponent-`5` semidirect product `𝔽₅[T]/(T⁴) ⋊ C₅` (`S121` §2 sharpness). -/
@[ext]
structure Sharp3125 where
  v0 : ZMod 5
  v1 : ZMod 5
  v2 : ZMod 5
  v3 : ZMod 5
  k : ZMod 5
  deriving DecidableEq

private def sharp3125Equiv : Sharp3125 ≃ (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) where
  toFun x := (x.v0, x.v1, x.v2, x.v3, x.k)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Sharp3125 := Fintype.ofEquiv _ sharp3125Equiv.symm

private def sharp3125Mul (A B : Sharp3125) : Sharp3125 :=
  let c1 := A.k
  let c2 := 3 * A.k * (A.k - 1)
  let c3 := A.k * (A.k - 1) * (A.k - 2)
  ⟨A.v0 + B.v0,
   A.v1 + B.v1 + c1 * B.v0,
   A.v2 + B.v2 + c1 * B.v1 + c2 * B.v0,
   A.v3 + B.v3 + c1 * B.v2 + c2 * B.v1 + c3 * B.v0,
   A.k + B.k⟩

private instance : Mul Sharp3125 := ⟨sharp3125Mul⟩
private instance : One Sharp3125 := ⟨⟨0, 0, 0, 0, 0⟩⟩

private lemma sharp3125_mul_def (A B : Sharp3125) : A * B = sharp3125Mul A B := rfl
private lemma sharp3125_one_def : (1 : Sharp3125) = ⟨0, 0, 0, 0, 0⟩ := rfl

private instance : Monoid Sharp3125 where
  mul := sharp3125Mul
  one := ⟨0, 0, 0, 0, 0⟩
  mul_assoc A B C := by
    ext <;> simp only [sharp3125_mul_def, sharp3125Mul] <;> grind
  one_mul A := by
    ext <;> simp only [sharp3125_mul_def, sharp3125_one_def, sharp3125Mul] <;> ring
  mul_one A := by
    ext <;> simp only [sharp3125_mul_def, sharp3125_one_def, sharp3125Mul] <;> ring

private lemma sharp3125_pow_five (A : Sharp3125) : A ^ 5 = 1 := by
  have h5eq : A ^ 5 = A * A * A * A * A := by
    simp only [pow_succ, pow_zero, one_mul]
  rw [h5eq]
  ext <;> simp only [sharp3125_mul_def, sharp3125_one_def, sharp3125Mul] <;> grind

instance : Group Sharp3125 where
  inv A := A ^ 4
  inv_mul_cancel A := by
    calc A ^ 4 * A = A ^ (4 + 1) := (pow_succ A 4).symm
      _ = 1 := sharp3125_pow_five A

/-- **`ADIANLEVELS.md` §2 (`S121`) Sharpness of the `5^5 = 3125` Bound:** `Sharp3125` is a finite
group of exponent dividing `5` with `Fintype.card Sharp3125 = 3125` admitting an explicit six-letter
assignment `t : AdianTuple Sharp3125` such that `adianPairSubgroup t = ⊤` while every element of
`adianFourSet t` (`S = {A₁, A₂, B₀, B₂}`) equals `1`, attaining `Nat.card (↥H ⧸ N_S) = 3125`. -/
theorem adianLevels_sharpness_3125 :
    IsExponentFive Sharp3125 ∧
      Fintype.card Sharp3125 = 3125 ∧
      ∃ t : AdianTuple Sharp3125,
        adianPairSubgroup t = ⊤ ∧
        (∀ s ∈ adianFourSet t, s = 1) ∧
        (let H := adianPairSubgroup t
         let NS : Subgroup ↥H := Subgroup.normalClosure ((adianFourSet t).preimage H.subtype)
         Nat.card (↥H ⧸ NS) = 3125) := by
  have hcard : Fintype.card Sharp3125 = 3125 := by
    rw [Fintype.card_congr sharp3125Equiv]
    simp
  refine ⟨sharp3125_pow_five, hcard, ?_⟩
  let z : Sharp3125 := ⟨1, 0, 0, 0, 0⟩
  let b : Sharp3125 := ⟨0, 0, 0, 0, 1⟩
  let a : Sharp3125 := z * b⁻¹
  let c : Sharp3125 := (b⁻¹ * z * b)⁻¹
  let f : Sharp3125 := c⁻¹ * b⁻¹
  let g : Sharp3125 := a⁻¹ * c⁻¹
  let h : Sharp3125 := b⁻¹ * a⁻¹
  have hb_inv : b⁻¹ = ⟨0, 0, 0, 0, 4⟩ := by decide
  let t : AdianTuple Sharp3125 :=
    { p := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
      q := fun j ↦ match j with | 0 => f | 1 => g | 2 => h }
  have hS_one : ∀ s ∈ adianFourSet t, s = 1 := by
    intro s hs
    rcases hs with rfl | rfl | rfl | hlast
    · dsimp [adianNext, t, a, b, c, f, g, h, z]; decide
    · dsimp [adianNext, t, a, b, c, f, g, h, z]; decide
    · dsimp [adianNext, t, a, b, c, f, g, h, z]; decide
    · rw [Set.mem_singleton_iff.mp hlast]
      dsimp [adianNext, t, a, b, c, f, g, h, z]; decide
  have hH_top : adianPairSubgroup t = ⊤ := by
    rw [eq_top_iff]
    intro x _
    -- `p_1 * q_2 = b * h = a⁻¹` and `p_2 * q_0 = c * f = b⁻¹`, so `a, b, z ∈ H`!
    have ha_inv_H : t.p 1 * t.q 2 ∈ adianPairSubgroup t := adian_pair_mem t 1 2
    have hb_inv_H : t.p 2 * t.q 0 ∈ adianPairSubgroup t := adian_pair_mem t 2 0
    have ha_eq : (t.p 1 * t.q 2)⁻¹ = a := by dsimp [t, h]; group
    have hb_eq : (t.p 2 * t.q 0)⁻¹ = b := by dsimp [t, f]; group
    have haH : a ∈ adianPairSubgroup t := ha_eq ▸ inv_mem ha_inv_H
    have hbH : b ∈ adianPairSubgroup t := hb_eq ▸ inv_mem hb_inv_H
    have hzH : z ∈ adianPairSubgroup t := by
      have heq : a * b = z := by dsimp [a]; group
      exact heq ▸ mul_mem haH hbH
    let e0 : Sharp3125 := z
    let e1 : Sharp3125 := b * e0 * b⁻¹ * e0⁻¹
    let e2 : Sharp3125 := b * e1 * b⁻¹ * e1⁻¹
    let e3 : Sharp3125 := b * e2 * b⁻¹ * e2⁻¹
    have he0 : e0 ∈ adianPairSubgroup t := hzH
    have he1 : e1 ∈ adianPairSubgroup t :=
      mul_mem (mul_mem (mul_mem hbH he0) (inv_mem hbH)) (inv_mem he0)
    have he2 : e2 ∈ adianPairSubgroup t :=
      mul_mem (mul_mem (mul_mem hbH he1) (inv_mem hbH)) (inv_mem he1)
    have he3 : e3 ∈ adianPairSubgroup t :=
      mul_mem (mul_mem (mul_mem hbH he2) (inv_mem hbH)) (inv_mem he2)
    have he0_val : e0 = ⟨1, 0, 0, 0, 0⟩ := rfl
    have he1_val : e1 = ⟨0, 1, 0, 0, 0⟩ := by
      change b * e0 * b⁻¹ * e0⁻¹ = _; rw [he0_val, hb_inv]; decide
    have he2_val : e2 = ⟨0, 0, 1, 0, 0⟩ := by
      change b * e1 * b⁻¹ * e1⁻¹ = _; rw [he1_val, hb_inv]; decide
    have he3_val : e3 = ⟨0, 0, 0, 1, 0⟩ := by
      change b * e2 * b⁻¹ * e2⁻¹ = _; rw [he2_val, hb_inv]; decide
    have hx_decomp :
        e0 ^ x.v0.val * e1 ^ x.v1.val * e2 ^ x.v2.val * e3 ^ x.v3.val * b ^ x.k.val = x := by
      have hp0 : ∀ r : ZMod 5, e0 ^ r.val = ⟨r, 0, 0, 0, 0⟩ := fun r ↦ by
        rw [he0_val]; fin_cases r <;> rfl
      have hp1 : ∀ r : ZMod 5, e1 ^ r.val = ⟨0, r, 0, 0, 0⟩ := fun r ↦ by
        rw [he1_val]; fin_cases r <;> rfl
      have hp2 : ∀ r : ZMod 5, e2 ^ r.val = ⟨0, 0, r, 0, 0⟩ := fun r ↦ by
        rw [he2_val]; fin_cases r <;> rfl
      have hp3 : ∀ r : ZMod 5, e3 ^ r.val = ⟨0, 0, 0, r, 0⟩ := fun r ↦ by
        rw [he3_val]; fin_cases r <;> rfl
      have hpb : ∀ r : ZMod 5, b ^ r.val = ⟨0, 0, 0, 0, r⟩ := fun r ↦ by fin_cases r <;> rfl
      rw [hp0, hp1, hp2, hp3, hpb]
      rcases x with ⟨x0, x1, x2, x3, xk⟩
      ext <;> simp only [sharp3125_mul_def, sharp3125Mul] <;> ring
    rw [← hx_decomp]
    exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem he0 _) (pow_mem he1 _))
      (pow_mem he2 _)) (pow_mem he3 _)) (pow_mem hbH _)
  refine ⟨t, hH_top, hS_one, ?_⟩
  dsimp only
  set H := adianPairSubgroup t
  set NS : Subgroup ↥H := Subgroup.normalClosure ((adianFourSet t).preimage H.subtype)
  have hNS_bot : NS = ⊥ := by
    rw [← le_bot_iff]
    apply Subgroup.normalClosure_le_normal
    intro y hy
    change y = 1
    exact Subtype.ext (hS_one y.1 hy)
  have hequiv : (↥H ⧸ NS) ≃ Sharp3125 := by
    let e1 : (↥H ⧸ NS) ≃* (↥H ⧸ (⊥ : Subgroup ↥H)) := QuotientGroup.quotientMulEquivOfEq hNS_bot
    let e2 : (↥H ⧸ (⊥ : Subgroup ↥H)) ≃* ↥H := QuotientGroup.quotientBot
    let e3 : ↥H ≃* Sharp3125 := (MulEquiv.subgroupCongr hH_top).trans Subgroup.topEquiv
    exact ((e1.trans e2).trans e3).toEquiv
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, hcard]

/-- Explicit `125`-element class-`2` exponent-`5` group `𝔽₅[T]/(T²) ⋊ C₅` (`S121` §2 sharpness). -/
@[ext]
structure Sharp125 where
  v0 : ZMod 5
  v1 : ZMod 5
  k : ZMod 5
  deriving DecidableEq

private def sharp125Equiv : Sharp125 ≃ (ZMod 5 × ZMod 5 × ZMod 5) where
  toFun x := (x.v0, x.v1, x.k)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Sharp125 := Fintype.ofEquiv _ sharp125Equiv.symm

private def sharp125Mul (A B : Sharp125) : Sharp125 :=
  ⟨A.v0 + B.v0, A.v1 + B.v1 + A.k * B.v0, A.k + B.k⟩

private instance : Mul Sharp125 := ⟨sharp125Mul⟩
private instance : One Sharp125 := ⟨⟨0, 0, 0⟩⟩

private lemma sharp125_mul_def (A B : Sharp125) : A * B = sharp125Mul A B := rfl
private lemma sharp125_one_def : (1 : Sharp125) = ⟨0, 0, 0⟩ := rfl

private instance : Monoid Sharp125 where
  mul := sharp125Mul
  one := ⟨0, 0, 0⟩
  mul_assoc A B C := by
    ext <;> simp only [sharp125_mul_def, sharp125Mul] <;> ring
  one_mul A := by
    ext <;> simp only [sharp125_mul_def, sharp125_one_def, sharp125Mul] <;> ring
  mul_one A := by
    ext <;> simp only [sharp125_mul_def, sharp125_one_def, sharp125Mul] <;> ring

private lemma sharp125_pow_five (A : Sharp125) : A ^ 5 = 1 := by
  have h5eq : A ^ 5 = A * A * A * A * A := by
    simp only [pow_succ, pow_zero, one_mul]
  rw [h5eq]
  ext <;> simp only [sharp125_mul_def, sharp125_one_def, sharp125Mul] <;> grind

instance : Group Sharp125 where
  inv A := A ^ 4
  inv_mul_cancel A := by
    calc A ^ 4 * A = A ^ (4 + 1) := (pow_succ A 4).symm
      _ = 1 := sharp125_pow_five A

/-- **`ADIANLEVELS.md` §2 (`S121`) Sharpness of the `5^3 = 125` & Class-`2` Bound:** `Sharp125` is
a non-abelian class-`2` group of exponent dividing `5` and order `125` admitting an explicit
six-letter assignment `t : AdianTuple Sharp125` with `adianPairSubgroup t = ⊤` and
`adianPairSubgroup (adianNext t) = ⊥`, attaining `Nat.card (↥H ⧸ N_J) = 125` and exact class `2`. -/
theorem adianLevels_sharpness_125 :
    IsExponentFive Sharp125 ∧
      Fintype.card Sharp125 = 125 ∧
      (∃ x y : Sharp125, ⁅x, y⁆ ≠ 1) ∧
      ∃ t : AdianTuple Sharp125,
        adianPairSubgroup t = ⊤ ∧
        adianPairSubgroup (adianNext t) = ⊥ ∧
        (let H := adianPairSubgroup t
         let J := adianPairSubgroup (adianNext t)
         let NJ : Subgroup ↥H := Subgroup.normalClosure ((J : Set Sharp125).preimage H.subtype)
         Nat.card (↥H ⧸ NJ) = 125) := by
  have hcard : Fintype.card Sharp125 = 125 := by
    rw [Fintype.card_congr sharp125Equiv]
    simp
  let z : Sharp125 := ⟨1, 0, 0⟩
  let b : Sharp125 := ⟨0, 0, 1⟩
  have hnonab : ⁅b, z⁆ ≠ 1 := by decide
  refine ⟨sharp125_pow_five, hcard, ⟨b, z, hnonab⟩, ?_⟩
  let a : Sharp125 := z * b⁻¹
  let c : Sharp125 := (b⁻¹ * z * b)⁻¹
  let f : Sharp125 := c⁻¹ * b⁻¹
  let g : Sharp125 := a⁻¹ * c⁻¹
  let h : Sharp125 := b⁻¹ * a⁻¹
  have hb_inv : b⁻¹ = ⟨0, 0, 4⟩ := by decide
  let t : AdianTuple Sharp125 :=
    { p := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
      q := fun j ↦ match j with | 0 => f | 1 => g | 2 => h }
  have hJ_bot : adianPairSubgroup (adianNext t) = ⊥ := by
    unfold adianPairSubgroup
    rw [← le_bot_iff, Subgroup.closure_le]
    rintro _ ⟨i, j, rfl⟩
    change (adianNext t).p i * (adianNext t).q j = 1
    dsimp [adianNext, t, a, b, c, f, g, h, z]
    fin_cases i <;> fin_cases j <;> decide
  have hH_top : adianPairSubgroup t = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have ha_inv_H : t.p 1 * t.q 2 ∈ adianPairSubgroup t := adian_pair_mem t 1 2
    have hb_inv_H : t.p 2 * t.q 0 ∈ adianPairSubgroup t := adian_pair_mem t 2 0
    have ha_eq : (t.p 1 * t.q 2)⁻¹ = a := by dsimp [t, h]; group
    have hb_eq : (t.p 2 * t.q 0)⁻¹ = b := by dsimp [t, f]; group
    have haH : a ∈ adianPairSubgroup t := ha_eq ▸ inv_mem ha_inv_H
    have hbH : b ∈ adianPairSubgroup t := hb_eq ▸ inv_mem hb_inv_H
    have hzH : z ∈ adianPairSubgroup t := by
      have heq : a * b = z := by dsimp [a]; group
      exact heq ▸ mul_mem haH hbH
    let e1 : Sharp125 := b * z * b⁻¹ * z⁻¹
    have he1 : e1 ∈ adianPairSubgroup t :=
      mul_mem (mul_mem (mul_mem hbH hzH) (inv_mem hbH)) (inv_mem hzH)
    have he1_val : e1 = ⟨0, 1, 0⟩ := by change b * z * b⁻¹ * z⁻¹ = _; rw [hb_inv]; decide
    have hx_decomp : z ^ x.v0.val * e1 ^ x.v1.val * b ^ x.k.val = x := by
      have hp0 : ∀ r : ZMod 5, z ^ r.val = ⟨r, 0, 0⟩ := fun r ↦ by fin_cases r <;> rfl
      have hp1 : ∀ r : ZMod 5, e1 ^ r.val = ⟨0, r, 0⟩ := fun r ↦ by
        rw [he1_val]; fin_cases r <;> rfl
      have hpb : ∀ r : ZMod 5, b ^ r.val = ⟨0, 0, r⟩ := fun r ↦ by fin_cases r <;> rfl
      rw [hp0, hp1, hpb]
      rcases x with ⟨x0, x1, xk⟩
      ext <;> simp only [sharp125_mul_def, sharp125Mul] <;> ring
    rw [← hx_decomp]
    exact mul_mem (mul_mem (pow_mem hzH _) (pow_mem he1 _)) (pow_mem hbH _)
  refine ⟨t, hH_top, hJ_bot, ?_⟩
  dsimp only
  set H := adianPairSubgroup t
  set J := adianPairSubgroup (adianNext t)
  set NJ : Subgroup ↥H := Subgroup.normalClosure ((J : Set Sharp125).preimage H.subtype)
  have hNJ_bot : NJ = ⊥ := by
    rw [← le_bot_iff]
    apply Subgroup.normalClosure_le_normal
    intro y hy
    change y.1 ∈ J at hy
    rw [hJ_bot, Subgroup.mem_bot] at hy
    change y = 1
    exact Subtype.ext hy
  have hequiv : (↥H ⧸ NJ) ≃ Sharp125 := by
    let e1 : (↥H ⧸ NJ) ≃* (↥H ⧸ (⊥ : Subgroup ↥H)) := QuotientGroup.quotientMulEquivOfEq hNJ_bot
    let e2 : (↥H ⧸ (⊥ : Subgroup ↥H)) ≃* ↥H := QuotientGroup.quotientBot
    let e3 : ↥H ≃* Sharp125 := (MulEquiv.subgroupCongr hH_top).trans Subgroup.topEquiv
    exact ((e1.trans e2).trans e3).toEquiv
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, hcard]

/-- **`ADIANLEVELS.md` §3 (`S121`) Exact Pairwise-Partner Recursion (`𝒫(H) ↔ 𝒫(J) ∧ 8 tests`):**
In any group `G` of exponent dividing `5` equipped with a `PartnerSystem G` and `hfi`, every pair
in `H = adianPairSubgroup t` generates a finite subgroup if and only if every pair in
`J = adianPairSubgroup (adianNext t)` generates a finite subgroup and all `8` pairs `(d, a), (d, b)`
(`d ∈ adianFourSet t`, `a = p₀ P₀⁻¹`, `b = p₁ P₀⁻¹`) generate finite subgroups. -/
theorem adianLevels_allPairsFinite_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G)
    (hfi : ∀ u v : G, (finiteResidual ↥(Subgroup.closure ({u, v} : Set G))).FiniteIndex)
    (t : AdianTuple G) :
    let H := adianPairSubgroup t
    let J := adianPairSubgroup (adianNext t)
    let w := (adianNext t).p 0
    let a := t.p 0 * w⁻¹
    let b := t.p 1 * w⁻¹
    AllPairsFinite H ↔
      AllPairsFinite J ∧
        (∀ d ∈ adianFourSet t,
          Finite ↥(Subgroup.closure ({d, a} : Set G)) ∧
          Finite ↥(Subgroup.closure ({d, b} : Set G))) := by
  intro H J w a b
  rcases adian_norm_coords_mem t with ⟨hp_mem, hq_mem⟩
  have haH : a ∈ H := hp_mem 0
  have hbH : b ∈ H := hp_mem 1
  constructor
  · intro hH
    refine ⟨fun x hx y hy ↦ hH x (adianNext_le_pairSubgroup t hx) y (adianNext_le_pairSubgroup t hy),
      fun d hd ↦ ⟨hH d (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hd)) a haH,
                  hH d (adianNext_le_pairSubgroup t (adianFourSet_subset_J t hd)) b hbH⟩⟩
  · rintro ⟨hJ, h8⟩
    -- Step 1: `H = ⟨a, b, adianFourSet t⟩`!
    have hH_gen_abS : H ≤ Subgroup.closure (insert a (insert b (adianFourSet t))) := by
      set u := adianNext t
      set K := Subgroup.closure (insert a (insert b (adianFourSet t)))
      have haK : a ∈ K := Subgroup.subset_closure (Set.mem_insert a _)
      have hbK : b ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_insert b _))
      have hSK : ∀ d ∈ adianFourSet t, d ∈ K := fun d hd ↦
        Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b hd))
      have hA1K : u.p 1 * w⁻¹ ∈ K := hSK _ (Or.inl rfl)
      have hA2K : u.p 2 * w⁻¹ ∈ K := hSK _ (Or.inr (Or.inl rfl))
      have hB0K : w * u.q 0 ∈ K := hSK _ (Or.inr (Or.inr (Or.inl rfl)))
      set c := t.p 2 * w⁻¹
      set f := w * t.q 0
      set g := w * t.q 1
      set h := w * t.q 2
      have hhK : h ∈ K := by
        have heq : b⁻¹ * (u.p 1 * w⁻¹) * a⁻¹ = h := by
          dsimp [b, a, h, u, adianNext]; group
        rw [← heq]; exact mul_mem (mul_mem (inv_mem hbK) hA1K) (inv_mem haK)
      have hfK : f ∈ K := by
        have heq : b⁻¹ * h⁻¹ * (w * u.q 0) = f := by
          dsimp [b, h, f, u, adianNext]; group
        rw [← heq]; exact mul_mem (mul_mem (inv_mem hbK) (inv_mem hhK)) hB0K
      have hcK : c ∈ K := by
        have heq : (u.p 2 * w⁻¹) * b⁻¹ * f⁻¹ = c := by
          dsimp [b, f, c, u, adianNext]; group
        rw [← heq]; exact mul_mem (mul_mem hA2K (inv_mem hbK)) (inv_mem hfK)
      have hgK : g ∈ K := by
        have heq : a⁻¹ * c⁻¹ = g := by
          dsimp [a, c, g, w, u, adianNext]; group
        rw [← heq]; exact mul_mem (inv_mem haK) (inv_mem hcK)
      unfold H adianPairSubgroup
      rw [Subgroup.closure_le]
      rintro _ ⟨i, j, rfl⟩
      have heq : t.p i * t.q j = (t.p i * w⁻¹) * (w * t.q j) := by group
      rw [heq]
      have hpi : t.p i * w⁻¹ ∈ K := by fin_cases i <;> assumption
      have hqj : w * t.q j ∈ K := by fin_cases j <;> assumption
      exact mul_mem hpi hqj
    -- Step 2: Every `d ∈ adianFourSet t` satisfies `H ≤ ps.F d`, hence `NS ≤ (ps.F x).subgroupOf H`!
    have hH_le_Fd : ∀ d ∈ adianFourSet t, H ≤ ps.F d := by
      intro d hd
      refine le_trans hH_gen_abS ?_
      rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]; exact (ps.mem_F d a).mpr (h8 d hd).1
      · rcases Set.mem_insert_iff.mp hz with hzb | hz
        · rw [hzb]; exact (ps.mem_F d b).mpr (h8 d hd).2
        · exact (ps.mem_F d z).mpr (hJ d (adianFourSet_subset_J t hd) z (adianFourSet_subset_J t hz))
    let NS : Subgroup ↥H := Subgroup.normalClosure ((adianFourSet t).preimage H.subtype)
    have hNS_le_Fx : ∀ x ∈ H, NS ≤ (ps.F x).subgroupOf H := by
      intro x hx
      apply normalClosure_le_of_conj_mem
      intro d hd g
      change g.1 * d.1 * g.1⁻¹ ∈ ps.F x
      have hxgH : g.1⁻¹ * x * g.1 ∈ H := mul_mem (mul_mem (inv_mem g.2) hx) g.2
      have hfin0 : Finite ↥(Subgroup.closure ({d.1, g.1⁻¹ * x * g.1} : Set G)) :=
        (ps.mem_F d.1 _).mp (hH_le_Fd d.1 hd hxgH)
      let iso : ↥(Subgroup.closure ({d.1, g.1⁻¹ * x * g.1} : Set G)) ≃*
          ↥((Subgroup.closure ({d.1, g.1⁻¹ * x * g.1} : Set G)).map
            (MulAut.conj g.1).toMonoidHom) :=
        Subgroup.equivMapOfInjective _ _ (MulAut.conj g.1).injective
      have hf := @Finite.of_equiv _ _ hfin0 iso.toEquiv
      rw [MonoidHom.map_closure, Set.image_pair] at hf
      change Finite ↥(Subgroup.closure ({g.1 * d.1 * g.1⁻¹,
        g.1 * (g.1⁻¹ * x * g.1) * g.1⁻¹} : Set G)) at hf
      have he : g.1 * (g.1⁻¹ * x * g.1) * g.1⁻¹ = x := by group
      rw [he, Set.pair_comm] at hf
      exact (ps.mem_F x _).mpr hf
    -- Step 3: For any `x, y ∈ H`, `K_{⟨x, y⟩} ≤ NS` is centralized by itself -> abelian & perfect -> `⊥`!
    rcases adianLevels_quotient_S_card_le_3125 h5 t with ⟨hQNS_fin, _⟩
    intro x hx y hy
    let L := Subgroup.closure ({x, y} : Set G)
    have hL_le_H : L ≤ H := by
      rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hzx | hz
      · rw [hzx]; exact hx
      · rw [Set.mem_singleton_iff.mp hz]; exact hy
    let incl : ↥L →* ↥H := Subgroup.inclusion hL_le_H
    let NSL : Subgroup ↥L := NS.comap incl
    have : NSL.Normal := inferInstance
    have hNSL_fi : NSL.FiniteIndex := by
      let liftHom : (↥L ⧸ NSL) →* (↥H ⧸ NS) :=
        QuotientGroup.lift NSL ((QuotientGroup.mk' NS).comp incl) (fun u hu ↦
          (QuotientGroup.eq_one_iff _).mpr hu)
      have hinj : Function.Injective liftHom := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        intro q hq; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        have h1 : QuotientGroup.mk' NS (incl u) = 1 := MonoidHom.mem_ker.mp hq
        have h2 : incl u ∈ NS := (QuotientGroup.eq_one_iff (incl u)).mp h1
        exact (QuotientGroup.eq_one_iff u).mpr h2
      have : Finite (↥H ⧸ NS) := hQNS_fin
      exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_injective liftHom hinj)
    have hKL_le_NSL : finiteResidual ↥L ≤ NSL :=
      fun k hk ↦ Subgroup.mem_sInf.mp hk NSL ⟨inferInstance, hNSL_fi⟩
    have hKL_abel : ∀ k1 ∈ finiteResidual ↥L, ∀ k2 ∈ finiteResidual ↥L, Commute k1 k2 := by
      intro k1 hk1 k2 hk2
      have hk1_NS : incl k1 ∈ NS := hKL_le_NSL hk1
      have hx_Fk1 : x ∈ ps.F k1.1 := by
        rw [ps.mem_F, Set.pair_comm]
        exact (ps.mem_F x k1.1).mp (hNS_le_Fx x hx hk1_NS)
      have hy_Fk1 : y ∈ ps.F k1.1 := by
        rw [ps.mem_F, Set.pair_comm]
        exact (ps.mem_F y k1.1).mp (hNS_le_Fx y hy hk1_NS)
      exact Subtype.ext (ps.two_cent k1.1 x y hx_Fk1 hy_Fk1 k2 hk2).eq
    have hFG_L : Group.FG ↥L := fg_closure_pair_loc x y
    have hfi_L : (finiteResidual ↥L).FiniteIndex := hfi x y
    have h5L : IsExponentFive ↥L := fun u ↦ Subtype.ext (h5 u.1)
    have hperf := @exponent_five_finiteResidual_perfect ↥L _ hFG_L h5L hfi_L
    have hder_bot : ⁅finiteResidual ↥L, finiteResidual ↥L⁆ = ⊥ := by
      rw [← le_bot_iff, Subgroup.commutator_le]
      intro k1 hk1 k2 hk2
      rw [Subgroup.mem_bot]
      change k1 * k2 * k1⁻¹ * k2⁻¹ = 1
      rw [(hKL_abel k1 hk1 k2 hk2).eq]
      group
    have hKL_bot : finiteResidual ↥L = ⊥ := hperf.symm.trans hder_bot
    have : Finite (↥L ⧸ finiteResidual ↥L) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp hfi_L
    let eBot : (↥L ⧸ finiteResidual ↥L) ≃* ↥L :=
      (QuotientGroup.quotientMulEquivOfEq hKL_bot).trans QuotientGroup.quotientBot
    exact Finite.of_equiv _ eBot.toEquiv

/-- Pure-Mathlib axiomatization of `PartnerSystem` + `MixedPartners` subgroup closure on quotients
`↥H ⧸ M` (`FinitePartners.md`, `PartnerSubgroup.md`, `MixedPartners.md` §§1–3) for `S122` §1.
Remarkably, both `F(u) ≤ T(u, w)` and `[R(⟨u^Q⟩), R(⟨w^Q⟩)] = 1` follow automatically from these
four fields alone without additional axioms. -/
structure QuotientMixedPartnerSystem {G : Type*} [Group G] (H : Subgroup G) where
  ps : ∀ (M : Subgroup ↥H) [M.Normal], PartnerSystem (↥H ⧸ M)
  fi : ∀ (M : Subgroup ↥H) [M.Normal] (u v : ↥H ⧸ M),
    (finiteResidual ↥(Subgroup.closure ({u, v} : Set (↥H ⧸ M)))).FiniteIndex
  posSub : ∀ (M : Subgroup ↥H) [M.Normal] (u w : ↥H ⧸ M),
    u ∈ (ps M).F w → Subgroup (↥H ⧸ M)
  mem_posSub : ∀ (M : Subgroup ↥H) [M.Normal] (u w : ↥H ⧸ M) (huw : u ∈ (ps M).F w) (g : ↥H ⧸ M),
    g ∈ posSub M u w huw ↔ g⁻¹ * u * g ∈ (ps M).F w

private lemma map_finiteResidual_eq_of_surjective {A B : Type*} [Group A] [Group B]
    [hfiA : (finiteResidual A).FiniteIndex] (f : A →* B) (hsurj : Function.Surjective f) :
    (finiteResidual A).map f = finiteResidual B := by
  apply le_antisymm (map_finiteResidual_le_loc f)
  let M : Subgroup B := (finiteResidual A).map f
  have hM_norm : M.Normal := by
    refine ⟨fun m hm b ↦ ?_⟩
    rcases hm with ⟨a, ha, rfl⟩
    obtain ⟨g, rfl⟩ := hsurj b
    refine ⟨g * a * g⁻¹, (finiteResidual_normal A).conj_mem a ha g, ?_⟩
    simp
  have : M.Normal := hM_norm
  have : Finite (A ⧸ finiteResidual A) := Subgroup.finiteIndex_iff_finite_quotient.mp hfiA
  let desc : A ⧸ finiteResidual A →* B ⧸ M :=
    QuotientGroup.lift (finiteResidual A) ((QuotientGroup.mk' M).comp f) (fun a ha ↦
      (QuotientGroup.eq_one_iff _).mpr ⟨a, ha, rfl⟩)
  have hsurj_desc : Function.Surjective desc := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨QuotientGroup.mk a, rfl⟩
  have hM_fi : M.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective desc hsurj_desc)
  exact fun b hb ↦ Subgroup.mem_sInf.mp hb M ⟨hM_norm, hM_fi⟩

private lemma chain_captures_finset_loc {G : Type*} [Group G] {c : Set (Subgroup G)}
    (hne : c.Nonempty) (hchain : IsChain (· ≤ ·) c) {s : Set G} (hs : s.Finite)
    (hi : s ⊆ (sSup c : Subgroup G)) :
    ∃ H ∈ c, s ⊆ H := by
  classical
  have hfin : ∀ t : Finset G, (t : Set G) ⊆ (sSup c : Subgroup G) → ∃ H ∈ c, (t : Set G) ⊆ H := by
    intro t
    refine Finset.induction_on t (fun _ ↦ ?_) (fun a t _ ih hi' ↦ ?_)
    · rcases hne with ⟨H, hH⟩; exact ⟨H, hH, by simp⟩
    · rw [Finset.coe_insert] at hi' ⊢
      obtain ⟨L, hL, hLt⟩ := ih ((Set.subset_insert a (t : Set G)).trans hi')
      obtain ⟨M, hM, haM⟩ :=
        (Subgroup.mem_sSup_of_directedOn hne hchain.directedOn).mp (hi' (Set.mem_insert a _))
      obtain ⟨H, hH, leL, leM⟩ := hchain.directedOn L hL M hM
      refine ⟨H, hH, fun x hx ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hx with hxa | hx
      · rw [hxa]; exact leM haM
      · exact leL (hLt hx)
  obtain ⟨H, hH, hsub⟩ := hfin hs.toFinset (by rwa [Set.Finite.coe_toFinset])
  rw [Set.Finite.coe_toFinset] at hsub
  exact ⟨H, hH, hsub⟩

private lemma adianDescent_finite_of_EF_one {Q : Type*} [Group Q] (h5 : IsExponentFive Q)
    (x y z : Q) (hgen : Subgroup.closure ({x, y, z} : Set Q) = ⊤)
    (hE : y * z * x * y * x * z = 1) (hF : z * x * y * z * y * x = 1) :
    Finite Q := by
  have he : x * y * z * y * x * z = 1 := by
    have hr : z⁻¹ * (z * x * y * z * y * x) * z = x * y * z * y * x * z := by group
    rw [← hr, hF]; group
  have h1 : (y * z * x) * (y * x * z) = 1 := by simpa only [mul_assoc] using hE
  have h2 : (x * (y * z)) * (y * x * z) = 1 := by simpa only [mul_assoc] using he
  have hcomm : Commute x (y * z) := mul_right_cancel (h2.trans h1.symm)
  have hyxy : (y⁻¹)⁻¹ * x * y⁻¹ = x⁻¹ * ((y * z) ^ 2)⁻¹ := by
    have hf : (x * (y * z))⁻¹ = y * x * z := inv_eq_of_mul_eq_one_right h2
    have hq : y * x * y⁻¹ = (x * (y * z))⁻¹ * (y * z)⁻¹ := by rw [hf]; group
    rw [inv_inv, hq, show x * (y * z) = (y * z) * x from hcomm, pow_two]
    group
  have hcomm_adj : Commute x ((y⁻¹)⁻¹ * x * y⁻¹) := by
    rw [hyxy]
    exact ((Commute.refl x).inv_right).mul_right ((hcomm.pow_right 2).inv_right)
  have hfin_xy : Finite ↥(Subgroup.closure ({x, y⁻¹} : Set Q)) := by
    rw [← exponent_five_adjacent_finite_iff h5 x y⁻¹]
    exact finite_comm_pair_exp_five h5 x ((y⁻¹)⁻¹ * x * y⁻¹) hcomm_adj
  have hcl_top : Subgroup.closure ({x, y⁻¹} : Set Q) = ⊤ := by
    rw [← hgen]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hux | hu
      · rw [hux]; exact Subgroup.subset_closure (Set.mem_insert x _)
      · rw [Set.mem_singleton_iff.mp hu]
        exact inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert y _)))
    · rw [Subgroup.closure_le]
      intro u hu
      have hxm : x ∈ Subgroup.closure ({x, y⁻¹} : Set Q) :=
        Subgroup.subset_closure (Set.mem_insert x _)
      have hyinvm : y⁻¹ ∈ Subgroup.closure ({x, y⁻¹} : Set Q) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y⁻¹))
      have hym : y ∈ Subgroup.closure ({x, y⁻¹} : Set Q) := by
        have hm := inv_mem hyinvm; rwa [inv_inv] at hm
      rcases Set.mem_insert_iff.mp hu with hux | hu
      · rw [hux]; exact hxm
      · rcases Set.mem_insert_iff.mp hu with huy | hu
        · rw [huy]; exact hym
        · rw [Set.mem_singleton_iff.mp hu]
          have hyz2 : (y * z) ^ 2 ∈ Subgroup.closure ({x, y⁻¹} : Set Q) := by
            have heq : ((y⁻¹)⁻¹ * x * y⁻¹)⁻¹ * x⁻¹ = (y * z) ^ 2 := by rw [hyxy]; group
            rw [← heq]
            exact mul_mem (inv_mem (mul_mem (mul_mem (inv_mem hyinvm) hxm) hyinvm)) (inv_mem hxm)
          have hyz : y * z ∈ Subgroup.closure ({x, y⁻¹} : Set Q) := by
            rw [← (exp5_sq_cube_loc h5 (y * z)).1]; exact pow_mem hyz2 3
          have hzeq : y⁻¹ * (y * z) = z := by group
          rw [← hzeq]; exact mul_mem hyinvm hyz
  rw [hcl_top] at hfin_xy
  exact @Finite.of_equiv _ _ hfin_xy Subgroup.topEquiv.toEquiv

/-- **`ADIANDESCENT.md` §1 (`S122`) Six-Test Descent Theorem for Any Common Triple `(x, y, z)`:**
In any group `G` of exponent dividing `5`, give the lower and upper Adian letters the same common
triple `t = (x, y, z; x, y, z)` (`H = adianPairSubgroup t = ⟨x, y, z⟩`,
`J = adianPairSubgroup (adianNext t)`, `D = x y z x z y`, `E = y z x y x z`, `F = z x y z y x`).
Under `QuotientMixedPartnerSystem H`, `AllPairsFinite H` is equivalent both to `AllPairsFinite J`
and to the six partner tests `(D, x⁻¹ D x)`, `(E, y⁻¹ E y)`, `(F, z⁻¹ F z)`, `(D, E)`, `(E, F)`,
`(F, D)`. -/
theorem adianDescent_six_tests_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x y z : G)
    (qm : QuotientMixedPartnerSystem
      (adianPairSubgroup ⟨fun i ↦ match i with | 0 => x | 1 => y | 2 => z,
                          fun j ↦ match j with | 0 => x | 1 => y | 2 => z⟩)) :
    let t : AdianTuple G :=
      ⟨fun i ↦ match i with | 0 => x | 1 => y | 2 => z,
       fun j ↦ match j with | 0 => x | 1 => y | 2 => z⟩
    let H := adianPairSubgroup t
    let J := adianPairSubgroup (adianNext t)
    let D := x * y * z * x * z * y
    let E := y * z * x * y * x * z
    let F := z * x * y * z * y * x
    (AllPairsFinite H ↔ AllPairsFinite J) ∧
    (AllPairsFinite H ↔
      Finite ↥(Subgroup.closure ({D, x⁻¹ * D * x} : Set G)) ∧
      Finite ↥(Subgroup.closure ({E, y⁻¹ * E * y} : Set G)) ∧
      Finite ↥(Subgroup.closure ({F, z⁻¹ * F * z} : Set G)) ∧
      Finite ↥(Subgroup.closure ({D, E} : Set G)) ∧
      Finite ↥(Subgroup.closure ({E, F} : Set G)) ∧
      Finite ↥(Subgroup.closure ({F, D} : Set G))) := by
  intro t H J D E F
  have hH_eq : H = Subgroup.closure ({x, y, z} : Set G) := by
    apply le_antisymm
    · unfold H adianPairSubgroup
      rw [Subgroup.closure_le]
      rintro _ ⟨i, j, rfl⟩
      have hxm : x ∈ Subgroup.closure ({x, y, z} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert x _)
      have hym : y ∈ Subgroup.closure ({x, y, z} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert y _))
      have hzm : z ∈ Subgroup.closure ({x, y, z} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton z)))
      have hpi : t.p i ∈ Subgroup.closure ({x, y, z} : Set G) := by fin_cases i <;> assumption
      have hqj : t.q j ∈ Subgroup.closure ({x, y, z} : Set G) := by fin_cases j <;> assumption
      exact mul_mem hpi hqj
    · rw [Subgroup.closure_le]
      intro u hu
      have hsq : ∀ i : Fin 3, (t.p i) ^ 2 ∈ H := by
        intro i; rw [pow_two]; exact adian_pair_mem t i i
      rcases Set.mem_insert_iff.mp hu with hux | hu
      · rw [hux, ← (exp5_sq_cube_loc h5 x).1]; exact pow_mem (hsq 0) 3
      · rcases Set.mem_insert_iff.mp hu with huy | hu
        · rw [huy, ← (exp5_sq_cube_loc h5 y).1]; exact pow_mem (hsq 1) 3
        · rw [Set.mem_singleton_iff.mp hu, ← (exp5_sq_cube_loc h5 z).1]; exact pow_mem (hsq 2) 3
  -- All six elements `D, D^x, E, E^y, F, F^z` belong to `J`:
  have hD_J : D ∈ J := by
    have heq : D = (adianNext t).p 0 * (adianNext t).q 1 := by dsimp [D, adianNext, t]; group
    rw [heq]; exact adian_pair_mem (adianNext t) 0 1
  have hDx_J : x⁻¹ * D * x ∈ J := by
    have heq : x⁻¹ * D * x = (adianNext t).p 1 * (adianNext t).q 0 := by
      dsimp [D, adianNext, t]; group
    rw [heq]; exact adian_pair_mem (adianNext t) 1 0
  have hE_J : E ∈ J := by
    have heq : E = (adianNext t).p 1 * (adianNext t).q 2 := by dsimp [E, adianNext, t]; group
    rw [heq]; exact adian_pair_mem (adianNext t) 1 2
  have hEy_J : y⁻¹ * E * y ∈ J := by
    have heq : y⁻¹ * E * y = (adianNext t).p 2 * (adianNext t).q 1 := by
      dsimp [E, adianNext, t]; group
    rw [heq]; exact adian_pair_mem (adianNext t) 2 1
  have hF_J : F ∈ J := by
    have heq : F = (adianNext t).p 2 * (adianNext t).q 0 := by dsimp [F, adianNext, t]; group
    rw [heq]; exact adian_pair_mem (adianNext t) 2 0
  have hFz_J : z⁻¹ * F * z ∈ J := by
    have heq : z⁻¹ * F * z = (adianNext t).p 0 * (adianNext t).q 2 := by
      dsimp [F, adianNext, t]; group
    rw [heq]; exact adian_pair_mem (adianNext t) 0 2
  have hJ_imp_6 : AllPairsFinite J →
      Finite ↥(Subgroup.closure ({D, x⁻¹ * D * x} : Set G)) ∧
      Finite ↥(Subgroup.closure ({E, y⁻¹ * E * y} : Set G)) ∧
      Finite ↥(Subgroup.closure ({F, z⁻¹ * F * z} : Set G)) ∧
      Finite ↥(Subgroup.closure ({D, E} : Set G)) ∧
      Finite ↥(Subgroup.closure ({E, F} : Set G)) ∧
      Finite ↥(Subgroup.closure ({F, D} : Set G)) :=
    fun hJ ↦ ⟨hJ D hD_J _ hDx_J, hJ E hE_J _ hEy_J, hJ F hF_J _ hFz_J,
              hJ D hD_J E hE_J, hJ E hE_J F hF_J, hJ F hF_J D hD_J⟩
  have hH_imp_J : AllPairsFinite H → AllPairsFinite J :=
    fun hH u hu v hv ↦ hH u (adianNext_le_pairSubgroup t hu) v (adianNext_le_pairSubgroup t hv)
  -- Core implication: 6 tests -> `AllPairsFinite H`!
  have h6_imp_H :
      (Finite ↥(Subgroup.closure ({D, x⁻¹ * D * x} : Set G)) ∧
       Finite ↥(Subgroup.closure ({E, y⁻¹ * E * y} : Set G)) ∧
       Finite ↥(Subgroup.closure ({F, z⁻¹ * F * z} : Set G)) ∧
       Finite ↥(Subgroup.closure ({D, E} : Set G)) ∧
       Finite ↥(Subgroup.closure ({E, F} : Set G)) ∧
       Finite ↥(Subgroup.closure ({F, D} : Set G))) → AllPairsFinite H := by
    rintro ⟨hDDx, hEEy, hFFz, hDE, hEF, hFD⟩ a ha b hb
    by_contra hinf
    let L := Subgroup.closure ({a, b} : Set G)
    have hL_le_H : L ≤ H := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hua | hu
      · rw [hua]; exact ha
      · rw [Set.mem_singleton_iff.mp hu]; exact hb
    -- Transfer `L` into `↥H ⧸ (⊥ : Subgroup ↥H)` to get `(finiteResidual ↥L).FiniteIndex`:
    let qBot : ↥H →* (↥H ⧸ (⊥ : Subgroup ↥H)) := QuotientGroup.mk' (⊥ : Subgroup ↥H)
    let eBot : ↥H ≃* (↥H ⧸ (⊥ : Subgroup ↥H)) := QuotientGroup.quotientBot.symm
    let L_bot := Subgroup.closure ({eBot ⟨a, ha⟩, eBot ⟨b, hb⟩} : Set (↥H ⧸ (⊥ : Subgroup ↥H)))
    have hL_iso_map : (Subgroup.closure ({(⟨a, ha⟩ : ↥H), ⟨b, hb⟩} : Set ↥H)).map eBot.toMonoidHom =
        L_bot := by
      rw [MonoidHom.map_closure, Set.image_pair]; rfl
    have hLH_map : (Subgroup.closure ({(⟨a, ha⟩ : ↥H), ⟨b, hb⟩} : Set ↥H)).map H.subtype = L := by
      rw [MonoidHom.map_closure, Set.image_pair]; rfl
    let isoLLbot : ↥L ≃* ↥L_bot :=
      ((MulEquiv.subgroupCongr hLH_map).symm.trans
        (Subgroup.equivMapOfInjective _ H.subtype Subtype.val_injective).symm).trans
        ((Subgroup.equivMapOfInjective _ eBot.toMonoidHom eBot.injective).trans
          (MulEquiv.subgroupCongr hL_iso_map))
    have hfi_Lbot : (finiteResidual ↥L_bot).FiniteIndex := qm.fi ⊥ (eBot ⟨a, ha⟩) (eBot ⟨b, hb⟩)
    have hfi_L : (finiteResidual ↥L).FiniteIndex := by
      have : Finite (↥L_bot ⧸ finiteResidual ↥L_bot) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp hfi_Lbot
      let fQ : (↥L_bot ⧸ finiteResidual ↥L_bot) → (↥L ⧸ finiteResidual ↥L) :=
        Quotient.lift (fun u ↦ QuotientGroup.mk (isoLLbot.symm u)) (fun u1 u2 h12 ↦ by
          apply Quotient.sound
          refine QuotientGroup.leftRel_apply.mpr ?_
          have hm := QuotientGroup.leftRel_apply.mp h12
          rw [← map_inv, ← map_mul]
          exact map_finiteResidual_le_loc isoLLbot.symm.toMonoidHom ⟨u1⁻¹ * u2, hm, rfl⟩)
      have hsurj : Function.Surjective fQ := by
        intro q; obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk (isoLLbot v), by simp [fQ]⟩
      exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
    have : (finiteResidual ↥L).FiniteIndex := hfi_L
    have hFG_L : Group.FG ↥L := fg_closure_pair_loc a b
    have h5L : IsExponentFive ↥L := fun u ↦ Subtype.ext (h5 u.1)
    have hKL_ne_bot : finiteResidual ↥L ≠ ⊥ := by
      intro hbot
      have : Finite (↥L ⧸ finiteResidual ↥L) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp hfi_L
      let eb : (↥L ⧸ finiteResidual ↥L) ≃* ↥L :=
        (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
      exact hinf (Finite.of_equiv _ eb.toEquiv)
    have hKL_fg : Group.FG ↥(finiteResidual ↥L) :=
      @Subgroup.fg_of_index_ne_zero ↥L _ (finiteResidual ↥L) hFG_L hfi_L
    have hKL_perf : ⁅finiteResidual ↥L, finiteResidual ↥L⁆ = finiteResidual ↥L :=
      @exponent_five_finiteResidual_perfect ↥L _ hFG_L h5L hfi_L
    let inclLH : ↥L →* ↥H := Subgroup.inclusion hL_le_H
    let K₀ : Subgroup ↥H := (finiteResidual ↥L).map inclLH
    have hK₀_ne_bot : K₀ ≠ ⊥ := by
      intro hbot
      apply hKL_ne_bot
      rw [Subgroup.eq_bot_iff_forall]
      intro k hk
      have hm : inclLH k ∈ K₀ := ⟨k, hk, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hm
      exact Subtype.ext (congrArg (Subtype.val : ↥H → G) hm)
    -- Maximal normal subgroup `M ◁ ↥H` avoiding `K₀` via Zorn's lemma:
    obtain ⟨S_KL, hS_KL_cl, hS_KL_fin⟩ := Group.fg_iff.mp hKL_fg
    let sK : Set ↥H := (inclLH.comp (finiteResidual ↥L).subtype) '' S_KL
    have hsK_fin : sK.Finite := hS_KL_fin.image _
    have hsK_cl : Subgroup.closure sK = K₀ := by
      change Subgroup.closure (⇑(inclLH.comp (finiteResidual ↥L).subtype) '' S_KL) = K₀
      rw [← MonoidHom.map_closure, hS_KL_cl, Subgroup.map_top]
      ext u; constructor
      · rintro ⟨k, rfl⟩; exact ⟨k.1, k.2, rfl⟩
      · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l, hl⟩, rfl⟩
    let S_avoid : Set (Subgroup ↥H) := {M | M.Normal ∧ ¬ (K₀ ≤ M)}
    have hbound : ∀ c ⊆ S_avoid, IsChain (· ≤ ·) c → ∀ A ∈ c, ∃ U ∈ S_avoid, ∀ N ∈ c, N ≤ U := by
      intro c hsub hchain A hA
      refine ⟨sSup c, ⟨Subgroup.sSup_normal c (fun _ h ↦ (hsub h).1), ?_⟩, fun _ h ↦ le_sSup h⟩
      intro hle
      obtain ⟨N, hN, hsin⟩ :=
        chain_captures_finset_loc ⟨A, hA⟩ hchain hsK_fin (((Subgroup.closure_le _).mp hsK_cl.le).trans hle)
      exact (hsub hN).2 (hsK_cl ▸ (Subgroup.closure_le _).mpr hsin)
    obtain ⟨M, _, ⟨hM_norm, hK₀_not_le⟩, hM_max⟩ :=
      zorn_le_nonempty₀ S_avoid hbound ⊥ ⟨inferInstance, fun hle ↦ hK₀_ne_bot (le_bot_iff.mp hle)⟩
    have : M.Normal := hM_norm
    let Q := ↥H ⧸ M
    let π : ↥H →* Q := QuotientGroup.mk' M
    have h5H : IsExponentFive ↥H := fun u ↦ Subtype.ext (h5 u.1)
    have h5Q : IsExponentFive Q := by
      intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, h5H u, QuotientGroup.mk_one]
    let Kbar : Subgroup Q := K₀.map π
    have hKbar_ne_bot : Kbar ≠ ⊥ := by
      intro hbot
      apply hK₀_not_le
      intro u hu
      have hm : π u ∈ Kbar := ⟨u, hu, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hm
      exact (QuotientGroup.eq_one_iff _).mp hm
    have hKbar_perf : ⁅Kbar, Kbar⁆ = Kbar := by
      have hm1 : Kbar = (finiteResidual ↥L).map (π.comp inclLH) := Subgroup.map_map _ _ _
      rw [hm1, ← Subgroup.map_commutator, hKL_perf]
    have hmin_norm : ∀ (N : Subgroup Q), N.Normal → N ≠ ⊥ → Kbar ≤ N := by
      intro N hN_norm hN_ne
      have : N.Normal := hN_norm
      let Npre : Subgroup ↥H := N.comap π
      have hM_lt : M < Npre := by
        refine lt_of_le_of_ne (fun m hm ↦ by
          have hπm : π m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
          change π m ∈ N; rw [hπm]; exact one_mem N) ?_
        intro heq
        apply hN_ne
        rw [Subgroup.eq_bot_iff_forall]
        intro q hq; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        have hu : u ∈ Npre := hq
        rw [← heq] at hu
        exact (QuotientGroup.eq_one_iff _).mpr hu
      have hK₀_le : K₀ ≤ Npre := by
        by_contra hnot
        exact hM_lt.not_ge (hM_max ⟨inferInstance, hnot⟩ hM_lt.le)
      rintro _ ⟨u, hu, rfl⟩
      exact hK₀_le hu
    -- Also `Kbar = (finiteResidual ↥Lbar).map Lbar.subtype` where `Lbar = ⟨π a, π b⟩`!
    let Lbar : Subgroup Q := Subgroup.closure ({π ⟨a, ha⟩, π ⟨b, hb⟩} : Set Q)
    let toLbar : ↥L →* ↥Lbar :=
      (π.comp inclLH).codRestrict Lbar (fun u ↦ by
        have h1 : (Subgroup.closure ({(⟨a, ha⟩ : ↥H), ⟨b, hb⟩} : Set ↥H)).map π = Lbar := by
          rw [MonoidHom.map_closure, Set.image_pair]
        rw [← h1]
        have huH : inclLH u ∈ Subgroup.closure ({(⟨a, ha⟩ : ↥H), ⟨b, hb⟩} : Set ↥H) := by
          have hm : u.1 ∈ (Subgroup.closure ({(⟨a, ha⟩ : ↥H), ⟨b, hb⟩} : Set ↥H)).map H.subtype := by
            rw [hLH_map]; exact u.2
          rcases hm with ⟨w, hw, hwval⟩
          have heq : w = inclLH u := Subtype.ext hwval
          rwa [← heq]
        exact ⟨inclLH u, huH, rfl⟩)
    have hsurj_toLbar : Function.Surjective toLbar := by
      rintro ⟨q, hq⟩
      have h1 : (Subgroup.closure ({(⟨a, ha⟩ : ↥H), ⟨b, hb⟩} : Set ↥H)).map π = Lbar := by
        rw [MonoidHom.map_closure, Set.image_pair]
      rw [← h1] at hq
      rcases hq with ⟨w, hw, rfl⟩
      have hwL : w.1 ∈ L := by rw [← hLH_map]; exact ⟨w, hw, rfl⟩
      exact ⟨⟨w.1, hwL⟩, rfl⟩
    have hKbar_eq_res : Kbar = (finiteResidual ↥Lbar).map Lbar.subtype := by
      rw [← map_finiteResidual_eq_of_surjective toLbar hsurj_toLbar]
      ext q
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨toLbar k, ⟨k, hk, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨inclLH k, ⟨k, hk, rfl⟩, rfl⟩
    -- Project `(x, y, z, D, E, F)` into `Q`:
    have hxH : x ∈ H := by rw [hH_eq]; exact Subgroup.subset_closure (Set.mem_insert x _)
    have hyH : y ∈ H := by rw [hH_eq]; exact Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert y _))
    have hzH : z ∈ H := by
      rw [hH_eq]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton z)))
    set xQ := π ⟨x, hxH⟩
    set yQ := π ⟨y, hyH⟩
    set zQ := π ⟨z, hzH⟩
    set DQ := xQ * yQ * zQ * xQ * zQ * yQ
    set EQ := yQ * zQ * xQ * yQ * xQ * zQ
    set FQ := zQ * xQ * yQ * zQ * yQ * xQ
    have hgenQ : Subgroup.closure ({xQ, yQ, zQ} : Set Q) = ⊤ := by
      rw [eq_top_iff]
      intro q _; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      have hu : u.1 ∈ Subgroup.closure ({x, y, z} : Set G) := by rw [← hH_eq]; exact u.2
      have hsub : Subgroup.closure ({x, y, z} : Set G) ≤
          ((Subgroup.closure ({xQ, yQ, zQ} : Set Q)).comap π).map H.subtype := by
        rw [Subgroup.closure_le]
        intro w hw
        rcases Set.mem_insert_iff.mp hw with hwx | hw
        · rw [hwx]; exact ⟨⟨x, hxH⟩, Subgroup.subset_closure (Set.mem_insert xQ _), rfl⟩
        · rcases Set.mem_insert_iff.mp hw with hwy | hw
          · rw [hwy]
            exact ⟨⟨y, hyH⟩, Subgroup.subset_closure (Set.mem_insert_of_mem xQ (Set.mem_insert yQ _)), rfl⟩
          · rw [Set.mem_singleton_iff.mp hw]
            exact ⟨⟨z, hzH⟩, Subgroup.subset_closure
              (Set.mem_insert_of_mem xQ (Set.mem_insert_of_mem yQ (Set.mem_singleton zQ))), rfl⟩
      rcases hsub hu with ⟨v, hv, hvu⟩
      have heq : v = u := Subtype.ext hvu
      rwa [← heq]
    -- Lift finiteness of pairs from `G` to `Q`:
    have map_pair_fin : ∀ {u1 u2 : G} (hu1 : u1 ∈ H) (hu2 : u2 ∈ H),
        Finite ↥(Subgroup.closure ({u1, u2} : Set G)) →
        Finite ↥(Subgroup.closure ({π ⟨u1, hu1⟩, π ⟨u2, hu2⟩} : Set Q)) := by
      intro u1 u2 hu1 hu2 hfin
      let P0 := Subgroup.closure ({u1, u2} : Set G)
      have hle : P0 ≤ H := by
        rw [Subgroup.closure_le]
        intro w hw; rcases Set.mem_insert_iff.mp hw with hw1 | hw; · rw [hw1]; exact hu1
        rw [Set.mem_singleton_iff.mp hw]; exact hu2
      let fP : ↥P0 →* ↥(Subgroup.closure ({π ⟨u1, hu1⟩, π ⟨u2, hu2⟩} : Set Q)) :=
        (π.comp (Subgroup.inclusion hle)).codRestrict _ (fun w ↦ by
          have hw : w.1 ∈ P0 := w.2
          have hsub : P0 ≤ ((Subgroup.closure ({π ⟨u1, hu1⟩, π ⟨u2, hu2⟩} : Set Q)).comap π).map H.subtype := by
            rw [Subgroup.closure_le]
            intro r hr
            rcases Set.mem_insert_iff.mp hr with hr1 | hr
            · rw [hr1]; exact ⟨⟨u1, hu1⟩, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
            · rw [Set.mem_singleton_iff.mp hr]
              exact ⟨⟨u2, hu2⟩, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)), rfl⟩
          rcases hsub hw with ⟨v, hv, hvw⟩
          have heq : v = Subgroup.inclusion hle w := Subtype.ext hvw
          change π (Subgroup.inclusion hle w) ∈ _
          rwa [← heq])
      have hsurj : Function.Surjective fP := by
        rintro ⟨q, hq⟩
        have h1 : (Subgroup.closure ({(⟨u1, hu1⟩ : ↥H), ⟨u2, hu2⟩} : Set ↥H)).map π =
            Subgroup.closure ({π ⟨u1, hu1⟩, π ⟨u2, hu2⟩} : Set Q) := by
          rw [MonoidHom.map_closure, Set.image_pair]
        rw [← h1] at hq
        rcases hq with ⟨v, hv, rfl⟩
        have hvP : v.1 ∈ P0 := by
          have hm : (Subgroup.closure ({(⟨u1, hu1⟩ : ↥H), ⟨u2, hu2⟩} : Set ↥H)).map H.subtype = P0 := by
            rw [MonoidHom.map_closure, Set.image_pair]; rfl
          rw [← hm]; exact ⟨v, hv, rfl⟩
        exact ⟨⟨v.1, hvP⟩, rfl⟩
      exact @Finite.of_surjective _ _ hfin fP hsurj
    have hDH : D ∈ H := adianNext_le_pairSubgroup t hD_J
    have hDxH : x⁻¹ * D * x ∈ H := adianNext_le_pairSubgroup t hDx_J
    have hEH : E ∈ H := adianNext_le_pairSubgroup t hE_J
    have hEyH : y⁻¹ * E * y ∈ H := adianNext_le_pairSubgroup t hEy_J
    have hFH : F ∈ H := adianNext_le_pairSubgroup t hF_J
    have hFzH : z⁻¹ * F * z ∈ H := adianNext_le_pairSubgroup t hFz_J
    have hDQ_eq : π ⟨D, hDH⟩ = DQ := by
      have hs : (⟨D, hDH⟩ : ↥H) =
          ⟨x, hxH⟩ * ⟨y, hyH⟩ * ⟨z, hzH⟩ * ⟨x, hxH⟩ * ⟨z, hzH⟩ * ⟨y, hyH⟩ := Subtype.ext rfl
      rw [hs]; simp only [DQ, xQ, yQ, zQ, map_mul]
    have hEQ_eq : π ⟨E, hEH⟩ = EQ := by
      have hs : (⟨E, hEH⟩ : ↥H) =
          ⟨y, hyH⟩ * ⟨z, hzH⟩ * ⟨x, hxH⟩ * ⟨y, hyH⟩ * ⟨x, hxH⟩ * ⟨z, hzH⟩ := Subtype.ext rfl
      rw [hs]; simp only [EQ, xQ, yQ, zQ, map_mul]
    have hFQ_eq : π ⟨F, hFH⟩ = FQ := by
      have hs : (⟨F, hFH⟩ : ↥H) =
          ⟨z, hzH⟩ * ⟨x, hxH⟩ * ⟨y, hyH⟩ * ⟨z, hzH⟩ * ⟨y, hyH⟩ * ⟨x, hxH⟩ := Subtype.ext rfl
      rw [hs]; simp only [FQ, xQ, yQ, zQ, map_mul]
    have hDDxQ : Finite ↥(Subgroup.closure ({DQ, xQ⁻¹ * DQ * xQ} : Set Q)) := by
      have hf := map_pair_fin hDH hDxH hDDx
      have hx : π ⟨x⁻¹ * D * x, hDxH⟩ = xQ⁻¹ * DQ * xQ := by
        change π (⟨x, hxH⟩⁻¹ * ⟨D, hDH⟩ * ⟨x, hxH⟩) = _; rw [map_mul, map_mul, map_inv, hDQ_eq]
      rwa [hDQ_eq, hx] at hf
    have hEEyQ : Finite ↥(Subgroup.closure ({EQ, yQ⁻¹ * EQ * yQ} : Set Q)) := by
      have hf := map_pair_fin hEH hEyH hEEy
      have hy : π ⟨y⁻¹ * E * y, hEyH⟩ = yQ⁻¹ * EQ * yQ := by
        change π (⟨y, hyH⟩⁻¹ * ⟨E, hEH⟩ * ⟨y, hyH⟩) = _; rw [map_mul, map_mul, map_inv, hEQ_eq]
      rwa [hEQ_eq, hy] at hf
    have hFFzQ : Finite ↥(Subgroup.closure ({FQ, zQ⁻¹ * FQ * zQ} : Set Q)) := by
      have hf := map_pair_fin hFH hFzH hFFz
      have hz : π ⟨z⁻¹ * F * z, hFzH⟩ = zQ⁻¹ * FQ * zQ := by
        change π (⟨z, hzH⟩⁻¹ * ⟨F, hFH⟩ * ⟨z, hzH⟩) = _; rw [map_mul, map_mul, map_inv, hFQ_eq]
      rwa [hFQ_eq, hz] at hf
    have hDEQ : Finite ↥(Subgroup.closure ({DQ, EQ} : Set Q)) := by
      have hf := map_pair_fin hDH hEH hDE; rwa [hDQ_eq, hEQ_eq] at hf
    have hEFQ : Finite ↥(Subgroup.closure ({EQ, FQ} : Set Q)) := by
      have hf := map_pair_fin hEH hFH hEF; rwa [hEQ_eq, hFQ_eq] at hf
    have hFDQ : Finite ↥(Subgroup.closure ({FQ, DQ} : Set Q)) := by
      have hf := map_pair_fin hFH hDH hFD; rwa [hFQ_eq, hDQ_eq] at hf
    let psQ := qm.ps M
    have hx_FD : xQ ∈ psQ.F DQ :=
      (psQ.mem_F DQ xQ).mpr ((exponent_five_adjacent_finite_iff h5Q DQ xQ).mp hDDxQ)
    have hy_FE : yQ ∈ psQ.F EQ :=
      (psQ.mem_F EQ yQ).mpr ((exponent_five_adjacent_finite_iff h5Q EQ yQ).mp hEEyQ)
    have hz_FF : zQ ∈ psQ.F FQ :=
      (psQ.mem_F FQ zQ).mpr ((exponent_five_adjacent_finite_iff h5Q FQ zQ).mp hFFzQ)
    -- 3-line deduction of `F(u) ≤ T(u, w)`, `F(w) ≤ T(u, w)`, and `T(u, w) = ⊤ → [R(⟨u^Q⟩), R(⟨w^Q⟩)] = 1`!
    have hT_contains : ∀ (u w : Q) (huw : u ∈ psQ.F w),
        psQ.F u ≤ qm.posSub M u w huw ∧ psQ.F w ≤ qm.posSub M u w huw := by
      intro u w huw
      have hwu : w ∈ psQ.F u := by
        rw [psQ.mem_F, Set.pair_comm]; exact (psQ.mem_F w u).mp huw
      refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · rw [qm.mem_posSub, psQ.mem_F]
        have hgw : g * w * g⁻¹ ∈ psQ.F u := mul_mem (mul_mem hg hwu) (inv_mem hg)
        have hfin_u := (psQ.mem_F u _).mp hgw
        let iso : ↥(Subgroup.closure ({u, g * w * g⁻¹} : Set Q)) ≃*
            ↥((Subgroup.closure ({u, g * w * g⁻¹} : Set Q)).map (MulAut.conj g⁻¹).toMonoidHom) :=
          Subgroup.equivMapOfInjective _ _ (MulAut.conj g⁻¹).injective
        have hf := @Finite.of_equiv _ _ hfin_u iso.toEquiv
        rw [MonoidHom.map_closure, Set.image_pair] at hf
        change Finite ↥(Subgroup.closure ({g⁻¹ * u * g⁻¹⁻¹, g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹} : Set Q)) at hf
        have he1 : g⁻¹ * u * g⁻¹⁻¹ = g⁻¹ * u * g := by group
        have he2 : g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w := by group
        rw [he1, he2, Set.pair_comm] at hf
        exact hf
      · rw [qm.mem_posSub]
        exact mul_mem (mul_mem (inv_mem hg) huw) hg
    have hfull_comm : ∀ (u w : Q) (huw : u ∈ psQ.F w),
        qm.posSub M u w huw = ⊤ →
        ∀ r1 ∈ pairResidualJoin Q (Subgroup.normalClosure ({u} : Set Q)),
        ∀ r2 ∈ pairResidualJoin Q (Subgroup.normalClosure ({w} : Set Q)),
          Commute r1 r2 := by
      intro u w huw htop
      set Cu := Subgroup.normalClosure ({u} : Set Q)
      set Cw := Subgroup.normalClosure ({w} : Set Q)
      have hCu_le_F : ∀ h : Q, Cu ≤ psQ.F (h * w * h⁻¹) := by
        intro h
        apply normalClosure_le_of_conj_mem
        intro y hy g
        rw [Set.mem_singleton_iff.mp hy]
        have hmem : g⁻¹ * h ∈ qm.posSub M u w huw := by rw [htop]; trivial
        have hfin := (psQ.mem_F w _).mp ((qm.mem_posSub M u w huw _).mp hmem)
        let iso : ↥(Subgroup.closure ({w, (g⁻¹ * h)⁻¹ * u * (g⁻¹ * h)} : Set Q)) ≃*
            ↥((Subgroup.closure ({w, (g⁻¹ * h)⁻¹ * u * (g⁻¹ * h)} : Set Q)).map
              (MulAut.conj h).toMonoidHom) :=
          Subgroup.equivMapOfInjective _ _ (MulAut.conj h).injective
        have hf := @Finite.of_equiv _ _ hfin iso.toEquiv
        rw [MonoidHom.map_closure, Set.image_pair] at hf
        change Finite ↥(Subgroup.closure ({h * w * h⁻¹,
          h * ((g⁻¹ * h)⁻¹ * u * (g⁻¹ * h)) * h⁻¹} : Set Q)) at hf
        have he2 : h * ((g⁻¹ * h)⁻¹ * u * (g⁻¹ * h)) * h⁻¹ = g * u * g⁻¹ := by group
        rw [he2] at hf
        exact (psQ.mem_F _ _).mpr hf
      have hCw_cent : Cw ≤ Subgroup.centralizer (pairResidualJoin Q Cu : Set Q) := by
        apply normalClosure_le_of_conj_mem
        intro y hy h
        rw [Set.mem_singleton_iff.mp hy]
        refine Subgroup.mem_centralizer_iff.mpr ?_
        have hsub : pairResidualJoin Q Cu ≤ Subgroup.centralizer ({h * w * h⁻¹} : Set Q) := by
          unfold pairResidualJoin
          refine iSup_le fun p1 ↦ iSup_le fun p2 ↦ ?_
          rintro _ ⟨k, hk, rfl⟩
          have hp1 : (p1 : Q) ∈ psQ.F (h * w * h⁻¹) := hCu_le_F h p1.2
          have hp2 : (p2 : Q) ∈ psQ.F (h * w * h⁻¹) := hCu_le_F h p2.2
          exact Subgroup.mem_centralizer_iff.mpr fun s hs ↦ by
            rw [Set.mem_singleton_iff.mp hs]
            exact (psQ.two_cent (h * w * h⁻¹) p1.1 p2.1 hp1 hp2 k hk).eq
        intro r1 hr1
        exact (Subgroup.mem_centralizer_iff.mp (hsub hr1) _ (Set.mem_singleton _)).symm
      intro r1 hr1 r2 hr2
      have hle_Cw : pairResidualJoin Q Cw ≤ Cw := by
        unfold pairResidualJoin
        refine iSup_le fun p1 ↦ iSup_le fun p2 ↦ ?_
        rintro _ ⟨k, _, rfl⟩
        have hcl : Subgroup.closure ({p1.1, p2.1} : Set Q) ≤ Cw := by
          rw [Subgroup.closure_le]
          intro s hs; rcases Set.mem_insert_iff.mp hs with hs1 | hs; · rw [hs1]; exact p1.2
          rw [Set.mem_singleton_iff.mp hs]; exact p2.2
        exact hcl k.2
      exact Subgroup.mem_centralizer_iff.mp (hCw_cent (hle_Cw hr2)) r1 hr1
    -- All three position subgroups `T(D, E)`, `T(E, F)`, `T(F, D)` equal `⊤`:
    have hD_FE : DQ ∈ psQ.F EQ := by rw [psQ.mem_F, Set.pair_comm]; exact hDEQ
    have hE_FF : EQ ∈ psQ.F FQ := by rw [psQ.mem_F, Set.pair_comm]; exact hEFQ
    have hF_FD : FQ ∈ psQ.F DQ := by rw [psQ.mem_F, Set.pair_comm]; exact hFDQ
    have hTDE_top : qm.posSub M DQ EQ hD_FE = ⊤ := by
      rcases hT_contains DQ EQ hD_FE with ⟨hFD_le, hFE_le⟩
      have hxT : xQ ∈ qm.posSub M DQ EQ hD_FE := hFD_le hx_FD
      have hyT : yQ ∈ qm.posSub M DQ EQ hD_FE := hFE_le hy_FE
      have hET : EQ ∈ qm.posSub M DQ EQ hD_FE := hFE_le ((psQ.mem_F EQ EQ).mpr (by
        rw [Set.pair_eq_singleton]
        have hf := finite_comm_pair_exp_five h5Q EQ EQ (Commute.refl _)
        rwa [Set.pair_eq_singleton] at hf))
      have hzT : zQ ∈ qm.posSub M DQ EQ hD_FE := by
        have hrec : yQ⁻¹ * EQ * (xQ * yQ * xQ) = (zQ * (xQ * yQ * xQ)) ^ 2 := by
          dsimp [EQ]; simp only [pow_two]; group
        have hsq : (zQ * (xQ * yQ * xQ)) ^ 2 ∈ qm.posSub M DQ EQ hD_FE := by
          rw [← hrec]
          exact mul_mem (mul_mem (inv_mem hyT) hET) (mul_mem (mul_mem hxT hyT) hxT)
        have h1 : zQ * (xQ * yQ * xQ) ∈ qm.posSub M DQ EQ hD_FE := by
          rw [← (exp5_sq_cube_loc h5Q (zQ * (xQ * yQ * xQ))).1]; exact pow_mem hsq 3
        have heq : (zQ * (xQ * yQ * xQ)) * (xQ * yQ * xQ)⁻¹ = zQ := by group
        rw [← heq]; exact mul_mem h1 (inv_mem (mul_mem (mul_mem hxT hyT) hxT))
      rw [eq_top_iff, ← hgenQ, Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hux | hu; · rw [hux]; exact hxT
      rcases Set.mem_insert_iff.mp hu with huy | hu; · rw [huy]; exact hyT
      rw [Set.mem_singleton_iff.mp hu]; exact hzT
    have hTEF_top : qm.posSub M EQ FQ hE_FF = ⊤ := by
      rcases hT_contains EQ FQ hE_FF with ⟨hFE_le, hFF_le⟩
      have hyT : yQ ∈ qm.posSub M EQ FQ hE_FF := hFE_le hy_FE
      have hzT : zQ ∈ qm.posSub M EQ FQ hE_FF := hFF_le hz_FF
      have hFT : FQ ∈ qm.posSub M EQ FQ hE_FF := hFF_le ((psQ.mem_F FQ FQ).mpr (by
        rw [Set.pair_eq_singleton]
        have hf := finite_comm_pair_exp_five h5Q FQ FQ (Commute.refl _)
        rwa [Set.pair_eq_singleton] at hf))
      have hxT : xQ ∈ qm.posSub M EQ FQ hE_FF := by
        have hrec : zQ⁻¹ * FQ * (yQ * zQ * yQ) = (xQ * (yQ * zQ * yQ)) ^ 2 := by
          dsimp [FQ]; simp only [pow_two]; group
        have hsq : (xQ * (yQ * zQ * yQ)) ^ 2 ∈ qm.posSub M EQ FQ hE_FF := by
          rw [← hrec]
          exact mul_mem (mul_mem (inv_mem hzT) hFT) (mul_mem (mul_mem hyT hzT) hyT)
        have h1 : xQ * (yQ * zQ * yQ) ∈ qm.posSub M EQ FQ hE_FF := by
          rw [← (exp5_sq_cube_loc h5Q (xQ * (yQ * zQ * yQ))).1]; exact pow_mem hsq 3
        have heq : (xQ * (yQ * zQ * yQ)) * (yQ * zQ * yQ)⁻¹ = xQ := by group
        rw [← heq]; exact mul_mem h1 (inv_mem (mul_mem (mul_mem hyT hzT) hyT))
      rw [eq_top_iff, ← hgenQ, Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hux | hu; · rw [hux]; exact hxT
      rcases Set.mem_insert_iff.mp hu with huy | hu; · rw [huy]; exact hyT
      rw [Set.mem_singleton_iff.mp hu]; exact hzT
    have hTFD_top : qm.posSub M FQ DQ hF_FD = ⊤ := by
      rcases hT_contains FQ DQ hF_FD with ⟨hFF_le, hFD_le⟩
      have hzT : zQ ∈ qm.posSub M FQ DQ hF_FD := hFF_le hz_FF
      have hxT : xQ ∈ qm.posSub M FQ DQ hF_FD := hFD_le hx_FD
      have hDT : DQ ∈ qm.posSub M FQ DQ hF_FD := hFD_le ((psQ.mem_F DQ DQ).mpr (by
        rw [Set.pair_eq_singleton]
        have hf := finite_comm_pair_exp_five h5Q DQ DQ (Commute.refl _)
        rwa [Set.pair_eq_singleton] at hf))
      have hyT : yQ ∈ qm.posSub M FQ DQ hF_FD := by
        have hrec : xQ⁻¹ * DQ * (zQ * xQ * zQ) = (yQ * (zQ * xQ * zQ)) ^ 2 := by
          dsimp [DQ]; simp only [pow_two]; group
        have hsq : (yQ * (zQ * xQ * zQ)) ^ 2 ∈ qm.posSub M FQ DQ hF_FD := by
          rw [← hrec]
          exact mul_mem (mul_mem (inv_mem hxT) hDT) (mul_mem (mul_mem hzT hxT) hzT)
        have h1 : yQ * (zQ * xQ * zQ) ∈ qm.posSub M FQ DQ hF_FD := by
          rw [← (exp5_sq_cube_loc h5Q (yQ * (zQ * xQ * zQ))).1]; exact pow_mem hsq 3
        have heq : (yQ * (zQ * xQ * zQ)) * (zQ * xQ * zQ)⁻¹ = yQ := by group
        rw [← heq]; exact mul_mem h1 (inv_mem (mul_mem (mul_mem hzT hxT) hzT))
      rw [eq_top_iff, ← hgenQ, Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hux | hu; · rw [hux]; exact hxT
      rcases Set.mem_insert_iff.mp hu with huy | hu; · rw [huy]; exact hyT
      rw [Set.mem_singleton_iff.mp hu]; exact hzT
    -- For any `u : Q`, `u ≠ 1 → Kbar ≤ pairResidualJoin Q (normalClosure {u})`!
    have hKbar_le_R : ∀ u : Q, u ≠ 1 →
        Kbar ≤ pairResidualJoin Q (Subgroup.normalClosure ({u} : Set Q)) := by
      intro u hu_ne
      set Cu := Subgroup.normalClosure ({u} : Set Q)
      set RCu := pairResidualJoin Q Cu
      have hRCu_norm : RCu.Normal := by
        refine ⟨fun r hr g ↦ ?_⟩
        unfold RCu pairResidualJoin at hr ⊢
        -- Map `⨆` under `MulAut.conj g`:
        have hsub : (pairResidualJoin Q Cu).map (MulAut.conj g).toMonoidHom ≤
            pairResidualJoin Q Cu := by
          unfold pairResidualJoin
          rw [Subgroup.map_iSup]
          refine iSup_le fun p1 ↦ ?_
          rw [Subgroup.map_iSup]
          refine iSup_le fun p2 ↦ ?_
          let p1' : ↥Cu := ⟨g * p1.1 * g⁻¹, (Subgroup.normalClosure_normal).conj_mem p1.1 p1.2 g⟩
          let p2' : ↥Cu := ⟨g * p2.1 * g⁻¹, (Subgroup.normalClosure_normal).conj_mem p2.1 p2.2 g⟩
          let S1 := Subgroup.closure ({p1.1, p2.1} : Set Q)
          let S2 := Subgroup.closure ({p1'.1, p2'.1} : Set Q)
          have hS_le : S1.map (MulAut.conj g).toMonoidHom ≤ S2 := by
            rw [MonoidHom.map_closure, Set.image_pair]; rfl
          let rHom : ↥S1 →* ↥S2 :=
            ((MulAut.conj g).toMonoidHom.comp S1.subtype).codRestrict S2
              (fun w ↦ hS_le ⟨w.1, w.2, rfl⟩)
          rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          refine Subgroup.mem_iSup_of_mem p1' (Subgroup.mem_iSup_of_mem p2' ?_)
          exact ⟨rHom k, map_finiteResidual_le_loc rHom ⟨k, hk, rfl⟩, rfl⟩
        exact hsub ⟨r, hr, rfl⟩
      have hRCu_ne : RCu ≠ ⊥ := by
        intro hbot
        -- Then every `u, g⁻¹ u g` are partners in `Cu`, so `F(u) = ⊤`, so `Cu` centralizes `Kbar`!
        have hFu_top : ∀ g : Q, g ∈ psQ.F u := by
          intro g
          rw [psQ.mem_F, ← exponent_five_adjacent_finite_iff h5Q u g]
          let p1 : ↥Cu := ⟨u, Subgroup.subset_normalClosure (Set.mem_singleton u)⟩
          let p2 : ↥Cu := ⟨g⁻¹ * u * g,
            by simpa using (Subgroup.normalClosure_normal).conj_mem u p1.2 g⁻¹⟩
          let S := Subgroup.closure ({p1.1, p2.1} : Set Q)
          have hKS_bot : finiteResidual ↥S = ⊥ := by
            rw [Subgroup.eq_bot_iff_forall]
            intro k hk
            have hm : k.1 ∈ RCu :=
              Subgroup.mem_iSup_of_mem p1 (Subgroup.mem_iSup_of_mem p2 ⟨k, hk, rfl⟩)
            rw [hbot, Subgroup.mem_bot] at hm
            exact Subtype.ext hm
          have hfiS : (finiteResidual ↥S).FiniteIndex := qm.fi M p1.1 p2.1
          have : Finite (↥S ⧸ finiteResidual ↥S) :=
            Subgroup.finiteIndex_iff_finite_quotient.mp hfiS
          let eb : (↥S ⧸ finiteResidual ↥S) ≃* ↥S :=
            (QuotientGroup.quotientMulEquivOfEq hKS_bot).trans QuotientGroup.quotientBot
          exact Finite.of_equiv _ eb.toEquiv
        have hCu_cent_Kbar : Cu ≤ Subgroup.centralizer (Kbar : Set Q) := by
          apply normalClosure_le_of_conj_mem
          intro y hy g
          rw [Set.mem_singleton_iff.mp hy]
          refine Subgroup.mem_centralizer_iff.mpr ?_
          rw [hKbar_eq_res]
          rintro _ ⟨k, hk, rfl⟩
          have ha_Fg : π ⟨a, ha⟩ ∈ psQ.F (g * u * g⁻¹) := by
            have h1 : g⁻¹ * π ⟨a, ha⟩ * g ∈ psQ.F u := hFu_top _
            have hf := (psQ.mem_F u _).mp h1
            let iso : ↥(Subgroup.closure ({u, g⁻¹ * π ⟨a, ha⟩ * g} : Set Q)) ≃*
                ↥((Subgroup.closure ({u, g⁻¹ * π ⟨a, ha⟩ * g} : Set Q)).map
                  (MulAut.conj g).toMonoidHom) :=
              Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective
            have hf' := @Finite.of_equiv _ _ hf iso.toEquiv
            rw [MonoidHom.map_closure, Set.image_pair] at hf'
            change Finite ↥(Subgroup.closure ({g * u * g⁻¹,
              g * (g⁻¹ * π ⟨a, ha⟩ * g) * g⁻¹} : Set Q)) at hf'
            have he : g * (g⁻¹ * π ⟨a, ha⟩ * g) * g⁻¹ = π ⟨a, ha⟩ := by group
            rw [he] at hf'
            exact (psQ.mem_F _ _).mpr hf'
          have hb_Fg : π ⟨b, hb⟩ ∈ psQ.F (g * u * g⁻¹) := by
            have h1 : g⁻¹ * π ⟨b, hb⟩ * g ∈ psQ.F u := hFu_top _
            have hf := (psQ.mem_F u _).mp h1
            let iso : ↥(Subgroup.closure ({u, g⁻¹ * π ⟨b, hb⟩ * g} : Set Q)) ≃*
                ↥((Subgroup.closure ({u, g⁻¹ * π ⟨b, hb⟩ * g} : Set Q)).map
                  (MulAut.conj g).toMonoidHom) :=
              Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective
            have hf' := @Finite.of_equiv _ _ hf iso.toEquiv
            rw [MonoidHom.map_closure, Set.image_pair] at hf'
            change Finite ↥(Subgroup.closure ({g * u * g⁻¹,
              g * (g⁻¹ * π ⟨b, hb⟩ * g) * g⁻¹} : Set Q)) at hf'
            have he : g * (g⁻¹ * π ⟨b, hb⟩ * g) * g⁻¹ = π ⟨b, hb⟩ := by group
            rw [he] at hf'
            exact (psQ.mem_F _ _).mpr hf'
          exact (psQ.two_cent (g * u * g⁻¹) _ _ ha_Fg hb_Fg k hk).symm.eq
        have hCu_ne : Cu ≠ ⊥ := fun hc ↦ hu_ne ((Subgroup.mem_bot.mp
          (hc ▸ Subgroup.subset_normalClosure (Set.mem_singleton u))))
        have hKbar_le_Cu : Kbar ≤ Cu := hmin_norm Cu inferInstance hCu_ne
        have hKbar_ab : ⁅Kbar, Kbar⁆ = ⊥ := by
          rw [← le_bot_iff, Subgroup.commutator_le]
          intro k1 hk1 k2 hk2
          rw [Subgroup.mem_bot]
          have hcm : k1 * k2 = k2 * k1 :=
            Subgroup.mem_centralizer_iff.mp (hCu_cent_Kbar (hKbar_le_Cu hk2)) k1 hk1
          change k1 * k2 * k1⁻¹ * k2⁻¹ = 1
          rw [hcm]; group
        exact hKbar_ne_bot (hKbar_perf.symm.trans hKbar_ab)
      exact hmin_norm RCu hRCu_norm hRCu_ne
    -- No two of `DQ, EQ, FQ` can both be `≠ 1`!
    have hnot_both : ∀ (u w : Q) (huw : u ∈ psQ.F w),
        qm.posSub M u w huw = ⊤ → ¬ (u ≠ 1 ∧ w ≠ 1) := by
      rintro u w huw htop ⟨hu, hw⟩
      have hcomm := hfull_comm u w huw htop
      have hKu := hKbar_le_R u hu
      have hKw := hKbar_le_R w hw
      have hKbar_ab : ⁅Kbar, Kbar⁆ = ⊥ := by
        rw [← le_bot_iff, Subgroup.commutator_le]
        intro k1 hk1 k2 hk2
        rw [Subgroup.mem_bot]
        change k1 * k2 * k1⁻¹ * k2⁻¹ = 1
        rw [(hcomm k1 (hKu hk1) k2 (hKw hk2)).eq]; group
      exact hKbar_ne_bot (hKbar_perf.symm.trans hKbar_ab)
    have hnot_DE := hnot_both DQ EQ hD_FE hTDE_top
    have hnot_EF := hnot_both EQ FQ hE_FF hTEF_top
    have hnot_FD := hnot_both FQ DQ hF_FD hTFD_top
    have hQ_fin : Finite Q := by
      by_cases hD1 : DQ = 1
      · by_cases hE1 : EQ = 1
        · have hset : ({zQ, xQ, yQ} : Set Q) = {xQ, yQ, zQ} := by
            ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind
          have hgen_zxy : Subgroup.closure ({zQ, xQ, yQ} : Set Q) = ⊤ := by rwa [hset]
          exact adianDescent_finite_of_EF_one h5Q zQ xQ yQ hgen_zxy hD1 hE1
        · have hF1 : FQ = 1 := by by_contra hF; exact hnot_EF ⟨hE1, hF⟩
          have hset : ({yQ, zQ, xQ} : Set Q) = {xQ, yQ, zQ} := by
            ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind
          have hgen_yzx : Subgroup.closure ({yQ, zQ, xQ} : Set Q) = ⊤ := by rwa [hset]
          exact adianDescent_finite_of_EF_one h5Q yQ zQ xQ hgen_yzx hF1 hD1
      · have hE1 : EQ = 1 := by by_contra hE; exact hnot_DE ⟨hD1, hE⟩
        have hF1 : FQ = 1 := by by_contra hF; exact hnot_FD ⟨hF, hD1⟩
        exact adianDescent_finite_of_EF_one h5Q xQ yQ zQ hgenQ hE1 hF1
    -- A finite exponent-`5` group `Q` is nilpotent, so perfect `Kbar` must equal `⊥`!
    have : Finite Q := hQ_fin
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hP5 : IsPGroup 5 Q := by
      intro q; exact ⟨1, by rw [pow_one, h5Q q]⟩
    obtain ⟨c_nil, hc_bot⟩ :=
      (Subgroup.nilpotent_iff_lowerCentralSeries (G := Q)).mp hP5.isNilpotent
    have hK_lcs : ∀ n : ℕ, Kbar ≤ (⊤ : Subgroup Q).lowerCentralSeries n := by
      intro n
      induction n with
      | zero => rw [Subgroup.lowerCentralSeries_zero]; exact le_top
      | succ n ih =>
        rw [← hKbar_perf, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mono ih le_top
    exact hKbar_ne_bot (le_bot_iff.mp (hc_bot ▸ hK_lcs c_nil))
  exact ⟨⟨hH_imp_J, fun hJ ↦ h6_imp_H (hJ_imp_6 hJ)⟩,
         ⟨fun hH ↦ hJ_imp_6 (hH_imp_J hH), h6_imp_H⟩⟩

/-- **`ADIANROTATION.md` §1 (`S125`) Unconditional `8`/`10`-Letter & Five-Mark Finiteness Theorem
(`0` `PartnerSystem`, `0` HWW):** In any `2`-generated group `G = ⟨x, y⟩` of exponent dividing `5`,
put `u = x⁻¹ y x y⁻¹`, `A = x⁻¹ y x y x⁻¹ y⁻¹ x y⁻¹`, `C = y x⁻¹ y⁻¹ x y x⁻¹ y x y⁻¹ y⁻¹`, and
`A_k = (u^k)⁻¹ A u^k` (`k : Fin 5`). Then `Finite ↥⟨A, C⟩ ↔ Finite G`, and for every `i ≠ j : Fin 5`,
`Finite ↥⟨A_i, A_j⟩ ↔ Finite G`. -/
theorem adianRotation_short_long_and_two_marks_finite_iff {G : Type*} [Group G]
    (h5 : IsExponentFive G) (x y : G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) :
    let u := x⁻¹ * y * x * y⁻¹
    let A := x⁻¹ * y * x * y * x⁻¹ * y⁻¹ * x * y⁻¹
    let C := y * x⁻¹ * y⁻¹ * x * y * x⁻¹ * y * x * y⁻¹ * y⁻¹
    let Am : Fin 5 → G := fun k ↦ (u ^ k.1)⁻¹ * A * u ^ k.1
    (Finite ↥(Subgroup.closure ({A, C} : Set G)) ↔ Finite G) ∧
    (∀ i j : Fin 5, i ≠ j →
      (Finite ↥(Subgroup.closure ({Am i, Am j} : Set G)) ↔ Finite G)) := by
  intro u A C Am
  have hchange : ∀ a b c : G,
      (∀ K : Subgroup G, a ∈ K → (b ∈ K ↔ c ∈ K)) →
      Subgroup.closure ({a, b} : Set G) = Subgroup.closure ({a, c} : Set G) := by
    intro a b c hf
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz; rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]; exact Subgroup.subset_closure (Set.mem_insert a {c})
      · rw [Set.mem_singleton_iff.mp hz]
        exact (hf _ (Subgroup.subset_closure (Set.mem_insert a {c}))).mpr
          (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton c)))
    · rw [Subgroup.closure_le]
      intro z hz; rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]; exact Subgroup.subset_closure (Set.mem_insert a {b})
      · rw [Set.mem_singleton_iff.mp hz]
        exact (hf _ (Subgroup.subset_closure (Set.mem_insert a {b}))).mp
          (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b)))
  have hA_eq : A = u * ((y⁻¹)⁻¹ * u * y⁻¹)⁻¹ := by dsimp [A, u]; group
  have hC_eq : C = (u⁻¹ * A * u)⁻¹ := by dsimp [C, A, u]; group
  have hAC_iff_Au : Finite ↥(Subgroup.closure ({A, C} : Set G)) ↔
      Finite ↥(Subgroup.closure ({A, u} : Set G)) := by
    rw [hchange A C (u⁻¹ * A * u) (fun K _ ↦ by rw [hC_eq, K.inv_mem_iff])]
    exact exponent_five_adjacent_finite_iff h5 A u
  have hAu_iff : Finite ↥(Subgroup.closure ({A, u} : Set G)) ↔ Finite G := by
    rw [Set.pair_comm A u,
        hchange u A ((y⁻¹)⁻¹ * u * y⁻¹) (fun K hu ↦ by
          rw [hA_eq, K.mul_mem_cancel_left hu, K.inv_mem_iff]),
        exponent_five_adjacent_finite_iff h5 u y⁻¹,
        hchange u y⁻¹ y (fun K _ ↦ K.inv_mem_iff),
        Set.pair_comm u y,
        hchange y u (x⁻¹ * y * x) (fun K hy ↦ by
          dsimp [u]; exact K.mul_mem_cancel_right (K.inv_mem hy)),
        exponent_five_adjacent_finite_iff h5 y x,
        Set.pair_comm y x, hgen]
    exact ⟨fun hf ↦ @Finite.of_equiv _ _ hf Subgroup.topEquiv.toEquiv,
           fun hf ↦ @Finite.of_equiv _ _ hf Subgroup.topEquiv.symm.toEquiv⟩
  refine ⟨hAC_iff_Au.trans hAu_iff, fun i j hij ↦ ?_⟩
  set d : Fin 5 := j - i
  have hd : d ≠ 0 := sub_ne_zero.mpr hij.symm
  have hij_iff_Au : Finite ↥(Subgroup.closure ({Am i, Am j} : Set G)) ↔
      Finite ↥(Subgroup.closure ({A, u} : Set G)) := by
    constructor
    · intro hf
      let iso : ↥(Subgroup.closure ({Am i, Am j} : Set G)) ≃*
          ↥((Subgroup.closure ({Am i, Am j} : Set G)).map (MulAut.conj (u ^ i.1)).toMonoidHom) :=
        Subgroup.equivMapOfInjective _ _ (MulAut.conj (u ^ i.1)).injective
      have hf' := @Finite.of_equiv _ _ hf iso.toEquiv
      rw [MonoidHom.map_closure, Set.image_pair] at hf'
      change Finite ↥(Subgroup.closure ({u ^ i.1 * Am i * (u ^ i.1)⁻¹,
        u ^ i.1 * Am j * (u ^ i.1)⁻¹} : Set G)) at hf'
      have he1 : u ^ i.1 * Am i * (u ^ i.1)⁻¹ = A := by dsimp [Am]; group
      have he2 : u ^ i.1 * Am j * (u ^ i.1)⁻¹ = (u ^ d.1)⁻¹ * A * u ^ d.1 := by
        have hmod : (i.1 + d.1) % 5 = j.1 := congrArg Fin.val (add_sub_cancel i j)
        have hpow : u ^ j.1 = u ^ i.1 * u ^ d.1 := by
          rw [← pow_add, pow_mod_five_eq u (h5 u) (i.1 + d.1), hmod]
        dsimp [Am]; rw [hpow]; group
      rw [he1, he2, exponent_five_adjacent_finite_iff h5 A (u ^ d.1),
          closure_pair_pow_fin5 h5 A u d hd] at hf'
      exact hf'
    · intro hfAu
      have : Finite G := hAu_iff.mp hfAu
      exact Subtype.finite
  exact hij_iff_Au.trans hAu_iff

/-- **`ADIANROTATION.md` §2 (`S125`) Unconditional Four-Level `d₀..d₃ = 1` Descent Lemma (`0`
`PartnerSystem`, `0` HWW):** For any six starting values `t : AdianTuple Q` in a group `Q` of
exponent dividing `5`, put `t_m = adianIter m t`, `H_m = adianPairSubgroup t_m`, and
`d_m = (t_m).p 0 * (t_m).q 1`. If `Finite ↥H₁` and `d₀ = d₁ = d₂ = d₃ = 1`, then
`Finite ↥H₀ ∧ H₁ = ⊥`. -/
theorem adianRotation_four_d_descent_lemma {Q : Type*} [Group Q] (h5 : IsExponentFive Q)
    (t : AdianTuple Q)
    (hfin1 : Finite ↥(adianPairSubgroup (adianIter 1 t)))
    (hd0 : (adianIter 0 t).p 0 * (adianIter 0 t).q 1 = 1)
    (hd1 : (adianIter 1 t).p 0 * (adianIter 1 t).q 1 = 1)
    (hd2 : (adianIter 2 t).p 0 * (adianIter 2 t).q 1 = 1)
    (hd3 : (adianIter 3 t).p 0 * (adianIter 3 t).q 1 = 1) :
    Finite ↥(adianPairSubgroup t) ∧ adianPairSubgroup (adianIter 1 t) = ⊥ := by
  -- Gauge invariance of all pair products under `(p_i, q_j) ↦ (p_i w⁻¹, w q_j)`:
  have hgauge : ∀ (x : AdianTuple Q) (w : Q),
      let x' : AdianTuple Q := ⟨fun i ↦ x.p i * w⁻¹, fun j ↦ w * x.q j⟩
      (∀ i j : Fin 3, x'.p i * x'.q j = x.p i * x.q j) ∧
      (∀ m : ℕ, ∀ i j : Fin 3,
        (adianIter m x').p i * (adianIter m x').q j = (adianIter m x).p i * (adianIter m x).q j) := by
    intro x w x'
    have h0 : ∀ i j : Fin 3, x'.p i * x'.q j = x.p i * x.q j := by
      intro i j; dsimp [x']; group
    refine ⟨h0, fun m ↦ ?_⟩
    induction m with
    | zero => exact h0
    | succ m ih =>
      intro i j
      have hl : (adianIter (m + 1) x').p i * (adianIter (m + 1) x').q j =
          ((adianIter m x').p i * (adianIter m x').q (i + 1)) *
            ((adianIter m x').p (i + 2) * (adianIter m x').q (j + 2)) *
            ((adianIter m x').p (j + 1) * (adianIter m x').q j) := by
        dsimp [adianIter, adianNext]; group
      have hr : (adianIter (m + 1) x).p i * (adianIter (m + 1) x).q j =
          ((adianIter m x).p i * (adianIter m x).q (i + 1)) *
            ((adianIter m x).p (i + 2) * (adianIter m x).q (j + 2)) *
            ((adianIter m x).p (j + 1) * (adianIter m x).q j) := by
        dsimp [adianIter, adianNext]; group
      rw [hl, hr, ih i (i + 1), ih (i + 2) (j + 2), ih (j + 1) j]
  -- Level-0 normalization by `w₀ = t.p 0`:
  set b := t.p 1 * (t.p 0)⁻¹
  set c := t.p 2 * (t.p 0)⁻¹
  set f := t.p 0 * t.q 0
  set h := t.p 0 * t.q 2
  let t0 : AdianTuple Q :=
    ⟨fun i ↦ match i with | 0 => 1 | 1 => b | 2 => c,
     fun j ↦ match j with | 0 => f | 1 => 1 | 2 => h⟩
  have ht0_eq : t0 = ⟨fun i ↦ t.p i * (t.p 0)⁻¹, fun j ↦ t.p 0 * t.q j⟩ := by
    refine adianTuple_ext (fun i ↦ ?_) (fun j ↦ ?_)
    · fin_cases i
      · dsimp [t0]; group
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · dsimp [t0]; exact hd0.symm
      · rfl
  have hH_eq : ∀ m : ℕ, adianPairSubgroup (adianIter m t0) = adianPairSubgroup (adianIter m t) := by
    intro m
    unfold adianPairSubgroup
    congr 1; ext g; constructor <;> rintro ⟨i, j, rfl⟩ <;> refine ⟨i, j, ?_⟩
    · rw [ht0_eq]; exact (hgauge t (t.p 0)).2 m i j
    · rw [ht0_eq]; exact ((hgauge t (t.p 0)).2 m i j).symm
  have hd1' : (adianIter 1 t0).p 0 * (adianIter 1 t0).q 1 = 1 := by
    rw [ht0_eq, (hgauge t (t.p 0)).2 1 0 1]; exact hd1
  have hd2' : (adianIter 2 t0).p 0 * (adianIter 2 t0).q 1 = 1 := by
    rw [ht0_eq, (hgauge t (t.p 0)).2 2 0 1]; exact hd2
  have hd3' : (adianIter 3 t0).p 0 * (adianIter 3 t0).q 1 = 1 := by
    rw [ht0_eq, (hgauge t (t.p 0)).2 3 0 1]; exact hd3
  -- From `d₁ = c f c = 1`, `f = (c^2)⁻¹`:
  have hf_eq : f = (c ^ 2)⁻¹ := by
    have hcfc : c * (f * c) = 1 := by simpa [adianIter, adianNext, t0] using hd1'
    calc f = c⁻¹ * (c * (f * c)) * c⁻¹ := by group
      _ = (c ^ 2)⁻¹ := by rw [hcfc]; simp [pow_two]
  -- Level-1 normalization by `(adianNext t0).p 0 = c`:
  set u := c⁻¹ * b * c⁻¹
  have hb_eq : b = c * u * c := by dsimp [u]; group
  let t1 : AdianTuple Q :=
    ⟨fun i ↦ match i with | 0 => 1 | 1 => b * h * c⁻¹ | 2 => u,
     fun j ↦ match j with | 0 => c * h * b * (c ^ 2)⁻¹ | 1 => 1 | 2 => c * h⟩
  have ht1_eq : t1 = ⟨fun i ↦ (adianNext t0).p i * c⁻¹, fun j ↦ c * (adianNext t0).q j⟩ := by
    refine adianTuple_ext (fun i ↦ ?_) (fun j ↦ ?_)
    · fin_cases i
      · dsimp [t1, adianNext, t0]; group
      · dsimp [t1, adianNext, t0]; group
      · dsimp [t1, adianNext, t0, u]; rw [hf_eq]; simp only [pow_two]; group
    · fin_cases j
      · dsimp [t1, adianNext, t0]; rw [hf_eq]; group
      · dsimp [t1]
        have hcfc : c * ((adianNext t0).q 1) = 1 := by
          simpa [adianIter, adianNext, t0, mul_assoc] using hd1'
        exact hcfc.symm
      · dsimp [t1, adianNext, t0]; group
  have hH1_eq : adianPairSubgroup t1 = adianPairSubgroup (adianIter 1 t) := by
    rw [← hH_eq 1]
    unfold adianPairSubgroup
    congr 1; ext g; constructor <;> rintro ⟨i, j, rfl⟩ <;> refine ⟨i, j, ?_⟩
    · rw [ht1_eq]; exact (hgauge (adianNext t0) c).1 i j
    · rw [ht1_eq]; exact ((hgauge (adianNext t0) c).1 i j).symm
  have hd2'' : (adianIter 1 t1).p 0 * (adianIter 1 t1).q 1 = 1 := by
    rw [ht1_eq, (hgauge (adianNext t0) c).2 1 0 1]; exact hd2'
  have hd3'' : (adianIter 2 t1).p 0 * (adianIter 2 t1).q 1 = 1 := by
    rw [ht1_eq, (hgauge (adianNext t0) c).2 2 0 1]; exact hd3'
  -- From `d₂ = u (c h b c⁻²) u = 1`, `c h b c⁻² = (u^2)⁻¹` and `h = c⁻¹ (u^2)⁻¹ c u⁻¹ c⁻¹`:
  have hchbc : c * h * b * (c ^ 2)⁻¹ = (u ^ 2)⁻¹ := by
    have h1 : u * ((c * h * b * (c ^ 2)⁻¹) * u) = 1 := by
      simpa [adianIter, adianNext, t1, mul_assoc] using hd2''
    calc c * h * b * (c ^ 2)⁻¹ = u⁻¹ * (u * ((c * h * b * (c ^ 2)⁻¹) * u)) * u⁻¹ := by group
      _ = (u ^ 2)⁻¹ := by rw [h1]; simp [pow_two]
  have hh_eq : h = c⁻¹ * (u ^ 2)⁻¹ * c * u⁻¹ * c⁻¹ := by
    have h1 : c * h * (c * u * c) * (c ^ 2)⁻¹ = (u ^ 2)⁻¹ := by rwa [← hb_eq]
    calc h = c⁻¹ * (c * h * (c * u * c) * (c ^ 2)⁻¹) * c * u⁻¹ * c⁻¹ := by
          simp only [pow_two]; group
      _ = c⁻¹ * (u ^ 2)⁻¹ * c * u⁻¹ * c⁻¹ := by rw [h1]
  -- `H₀ = ⟨c, u⟩`, while `H₁` contains `u` and `c u c⁻¹`, so `Finite ↥H₁ → Finite ↥H₀`!
  have hH0_cu : adianPairSubgroup t = Subgroup.closure ({c, u} : Set Q) := by
    change adianPairSubgroup (adianIter 0 t) = _
    rw [← hH_eq 0]
    apply le_antisymm
    · unfold adianPairSubgroup
      rw [Subgroup.closure_le]
      rintro _ ⟨i, j, rfl⟩
      have hcm : c ∈ Subgroup.closure ({c, u} : Set Q) :=
        Subgroup.subset_closure (Set.mem_insert c {u})
      have hum : u ∈ Subgroup.closure ({c, u} : Set Q) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem c (Set.mem_singleton u))
      have hbm : b ∈ Subgroup.closure ({c, u} : Set Q) := by
        rw [hb_eq]; exact mul_mem (mul_mem hcm hum) hcm
      have hfm : f ∈ Subgroup.closure ({c, u} : Set Q) := by
        rw [hf_eq]; exact inv_mem (pow_mem hcm 2)
      have hhm : h ∈ Subgroup.closure ({c, u} : Set Q) := by
        rw [hh_eq]
        exact mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hcm) (inv_mem (pow_mem hum 2))) hcm)
          (inv_mem hum)) (inv_mem hcm)
      have hpi : t0.p i ∈ Subgroup.closure ({c, u} : Set Q) := by
        fin_cases i; · exact one_mem _
        · exact hbm
        · exact hcm
      have hqj : t0.q j ∈ Subgroup.closure ({c, u} : Set Q) := by
        fin_cases j; · exact hfm
        · exact one_mem _
        · exact hhm
      exact mul_mem hpi hqj
    · rw [Subgroup.closure_le]
      intro z hz
      have hcm : c ∈ adianPairSubgroup t0 := by
        have heq : t0.p 2 * t0.q 1 = c := by dsimp [t0]; group
        rw [← heq]; exact adian_pair_mem t0 2 1
      have hbm : b ∈ adianPairSubgroup t0 := by
        have heq : t0.p 1 * t0.q 1 = b := by dsimp [t0]; group
        rw [← heq]; exact adian_pair_mem t0 1 1
      rcases Set.mem_insert_iff.mp hz with hzc | hz
      · rw [hzc]; exact hcm
      · rw [Set.mem_singleton_iff.mp hz]
        exact mul_mem (mul_mem (inv_mem hcm) hbm) (inv_mem hcm)
  have hu_H1 : u ∈ adianPairSubgroup (adianIter 1 t) := by
    rw [← hH1_eq]
    have heq : t1.p 2 * t1.q 1 = u := by dsimp [t1]; group
    rw [← heq]; exact adian_pair_mem t1 2 1
  have hcuc_H1 : (c⁻¹)⁻¹ * u * c⁻¹ ∈ adianPairSubgroup (adianIter 1 t) := by
    rw [← hH1_eq]
    have hch_H1 : c * h ∈ adianPairSubgroup t1 := by
      have heq : t1.p 0 * t1.q 2 = c * h := by dsimp [t1]; group
      rw [← heq]; exact adian_pair_mem t1 0 2
    have hu_t1 : u ∈ adianPairSubgroup t1 := by rw [hH1_eq]; exact hu_H1
    have heq : ((u ^ 2 * (c * h))⁻¹) = (c⁻¹)⁻¹ * u * c⁻¹ := by
      rw [hh_eq]; group
    rw [← heq]
    exact inv_mem (mul_mem (pow_mem hu_t1 2) hch_H1)
  have hsub_H1 : Subgroup.closure ({u, (c⁻¹)⁻¹ * u * c⁻¹} : Set Q) ≤
      adianPairSubgroup (adianIter 1 t) := by
    rw [Subgroup.closure_le]
    intro z hz; rcases Set.mem_insert_iff.mp hz with hzu | hz; · rw [hzu]; exact hu_H1
    rw [Set.mem_singleton_iff.mp hz]; exact hcuc_H1
  have hfin_adj : Finite ↥(Subgroup.closure ({u, (c⁻¹)⁻¹ * u * c⁻¹} : Set Q)) :=
    @Finite.of_injective _ _ hfin1 (Subgroup.inclusion hsub_H1) (Subgroup.inclusion_injective _)
  rw [exponent_five_adjacent_finite_iff h5 u c⁻¹] at hfin_adj
  have hfin_H0 : Finite ↥(adianPairSubgroup t) := by
    have hcl_cu : Subgroup.closure ({u, c⁻¹} : Set Q) = Subgroup.closure ({c, u} : Set Q) := by
      apply le_antisymm <;> rw [Subgroup.closure_le] <;> intro z hz
      · rcases Set.mem_insert_iff.mp hz with hzu | hz
        · rw [hzu]; exact Subgroup.subset_closure (Set.mem_insert_of_mem c (Set.mem_singleton u))
        · rw [Set.mem_singleton_iff.mp hz]
          exact inv_mem (Subgroup.subset_closure (Set.mem_insert c {u}))
      · rcases Set.mem_insert_iff.mp hz with hzc | hz
        · rw [hzc]
          have hm := inv_mem (Subgroup.subset_closure
            (Set.mem_insert_of_mem u (Set.mem_singleton c⁻¹)))
          rwa [inv_inv] at hm
        · rw [Set.mem_singleton_iff.mp hz]
          exact Subgroup.subset_closure (Set.mem_insert u {c⁻¹})
    rw [hH0_cu, ← hcl_cu]
    exact hfin_adj
  refine ⟨hfin_H0, ?_⟩
  -- Nilpotent Nakayama step inside the finite 5-group `K := ↥(adianPairSubgroup t)` using `d₃ = 1`!
  let K := adianPairSubgroup t
  have hcK : c ∈ K := by
    change c ∈ adianPairSubgroup t
    rw [hH0_cu]; exact Subgroup.subset_closure (Set.mem_insert c {u})
  have huK : u ∈ K := by
    change u ∈ adianPairSubgroup t
    rw [hH0_cu]; exact Subgroup.subset_closure (Set.mem_insert_of_mem c (Set.mem_singleton u))
  let c₀ : ↥K := ⟨c, hcK⟩
  let u₀ : ↥K := ⟨u, huK⟩
  let Nu : Subgroup ↥K := Subgroup.normalClosure ({u₀} : Set ↥K)
  let Ncomm : Subgroup ↥K := ⁅Nu, (⊤ : Subgroup ↥K)⁆
  let V := ↥K ⧸ Ncomm
  let πV : ↥K →* V := QuotientGroup.mk' Ncomm
  have h5K : IsExponentFive ↥K := fun z ↦ Subtype.ext (h5 z.1)
  have h5V : IsExponentFive V := by
    intro q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5K z, QuotientGroup.mk_one]
  -- `πV u₀` commutes with `πV c₀`, so in `V` all `c` factors cancel in `t1` and `d₃` evaluates to `πV u₀`!
  have hcomm_uc_V : Commute (πV u₀) (πV c₀) := by
    have hcm_mem : ⁅u₀, c₀⁆ ∈ Ncomm :=
      Subgroup.commutator_mem_commutator (Subgroup.subset_normalClosure (Set.mem_singleton u₀))
        (Subgroup.mem_top c₀)
    have h1 : πV ⁅u₀, c₀⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcm_mem
    change πV u₀ * πV c₀ = πV c₀ * πV u₀
    have h2 : (πV u₀ * πV c₀) * (πV u₀)⁻¹ * (πV c₀)⁻¹ = 1 := by
      simpa [commutatorElement_def, map_mul, map_inv] using h1
    calc πV u₀ * πV c₀
        = ((πV u₀ * πV c₀) * (πV u₀)⁻¹ * (πV c₀)⁻¹) * (πV c₀ * πV u₀) := by group
      _ = πV c₀ * πV u₀ := by rw [h2, one_mul]
  -- Evaluate `t1` inside `↥K` and project to `V`:
  let bhcK : ↥K := (c₀ * u₀ * c₀) * (c₀⁻¹ * (u₀ ^ 2)⁻¹ * c₀ * u₀⁻¹ * c₀⁻¹) * c₀⁻¹
  let chK : ↥K := c₀ * (c₀⁻¹ * (u₀ ^ 2)⁻¹ * c₀ * u₀⁻¹ * c₀⁻¹)
  let t1K : AdianTuple ↥K :=
    ⟨fun i ↦ match i with | 0 => 1 | 1 => bhcK | 2 => u₀,
     fun j ↦ match j with | 0 => (u₀ ^ 2)⁻¹ | 1 => 1 | 2 => chK⟩
  have ht1K_val : ∀ m : ℕ,
      (∀ i : Fin 3, ((adianIter m t1K).p i : Q) = (adianIter m t1).p i) ∧
      (∀ j : Fin 3, ((adianIter m t1K).q j : Q) = (adianIter m t1).q j) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i
        · rfl
        · change (bhcK : Q) = b * h * c⁻¹
          simp only [bhcK, c₀, u₀, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
          rw [hb_eq, hh_eq]
        · rfl
      · fin_cases j
        · change (((u₀ ^ 2)⁻¹ : ↥K) : Q) = c * h * b * (c ^ 2)⁻¹
          simp only [u₀, Subgroup.coe_inv, Subgroup.coe_pow]
          rw [hchbc]
        · rfl
        · change (chK : Q) = c * h
          simp only [chK, c₀, u₀, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
          rw [hh_eq]
    | succ m ih =>
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · change (((adianIter m t1K).p i : Q) * ((adianIter m t1K).q (i + 1) : Q) *
          ((adianIter m t1K).p (i + 2) : Q)) = _
        rw [ih.1 i, ih.2 (i + 1), ih.1 (i + 2)]; rfl
      · change (((adianIter m t1K).q (j + 2) : Q) * ((adianIter m t1K).p (j + 1) : Q) *
          ((adianIter m t1K).q j : Q)) = _
        rw [ih.2 (j + 2), ih.1 (j + 1), ih.2 j]; rfl
  have hd3K : (adianIter 2 t1K).p 0 * (adianIter 2 t1K).q 1 = 1 :=
    Subtype.ext (by
      change ((adianIter 2 t1K).p 0 : Q) * ((adianIter 2 t1K).q 1 : Q) = 1
      rw [(ht1K_val 2).1 0, (ht1K_val 2).2 1]; exact hd3'')
  have hbhc_V : πV bhcK = ((πV u₀) ^ 2)⁻¹ := by
    dsimp [bhcK]
    simp only [map_mul, map_inv, map_pow]
    set cv := πV c₀; set uv := πV u₀
    have hc1 : ((uv ^ 2)⁻¹ * cv) = cv * (uv ^ 2)⁻¹ := ((hcomm_uc_V.pow_left 2).inv_left).eq
    have hc2 : uv * cv = cv * uv := hcomm_uc_V.eq
    calc (cv * uv * cv) * (cv⁻¹ * (uv ^ 2)⁻¹ * cv * uv⁻¹ * cv⁻¹) * cv⁻¹
        = cv * (uv * cv) * cv⁻¹ * ((uv ^ 2)⁻¹ * cv) * uv⁻¹ * cv⁻¹ * cv⁻¹ := by group
      _ = cv * (cv * uv) * cv⁻¹ * (cv * (uv ^ 2)⁻¹) * uv⁻¹ * cv⁻¹ * cv⁻¹ := by rw [hc2, hc1]
      _ = cv ^ 2 * (uv * (uv ^ 2)⁻¹ * uv⁻¹) * cv⁻¹ * cv⁻¹ := by simp only [pow_two]; group
      _ = cv ^ 2 * (uv ^ 2)⁻¹ * cv⁻¹ * cv⁻¹ := by group
      _ = cv ^ 2 * ((uv ^ 2)⁻¹ * cv⁻¹) * cv⁻¹ := by group
      _ = cv ^ 2 * (cv⁻¹ * (uv ^ 2)⁻¹) * cv⁻¹ := by
            rw [(((hcomm_uc_V.pow_left 2).inv_left).inv_right).eq]
      _ = cv * ((uv ^ 2)⁻¹ * cv⁻¹) := by simp only [pow_two]; group
      _ = cv * (cv⁻¹ * (uv ^ 2)⁻¹) := by rw [(((hcomm_uc_V.pow_left 2).inv_left).inv_right).eq]
      _ = (uv ^ 2)⁻¹ := by group
  have hch_V : πV chK = ((πV u₀) ^ 3)⁻¹ := by
    dsimp [chK]
    simp only [map_mul, map_inv, map_pow]
    set cv := πV c₀; set uv := πV u₀
    have hc1 : (uv ^ 2)⁻¹ * cv = cv * (uv ^ 2)⁻¹ := ((hcomm_uc_V.pow_left 2).inv_left).eq
    calc cv * (cv⁻¹ * (uv ^ 2)⁻¹ * cv * uv⁻¹ * cv⁻¹)
        = ((uv ^ 2)⁻¹ * cv) * uv⁻¹ * cv⁻¹ := by group
      _ = (cv * (uv ^ 2)⁻¹) * uv⁻¹ * cv⁻¹ := by rw [hc1]
      _ = cv * ((uv ^ 3)⁻¹ * cv⁻¹) := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = cv * (cv⁻¹ * (uv ^ 3)⁻¹) := by rw [(((hcomm_uc_V.pow_left 3).inv_left).inv_right).eq]
      _ = (uv ^ 3)⁻¹ := by group
  have huV_one : πV u₀ = 1 := by
    have hm := congrArg πV hd3K
    dsimp [adianIter, adianNext, t1K] at hm
    simp only [map_mul, map_one, map_inv, map_pow, hbhc_V, hch_V] at hm
    set uv := πV u₀
    have hcalc : 1 * 1 * uv * ((uv ^ 2)⁻¹ * uv * 1) * (uv * (uv ^ 2)⁻¹ * (uv ^ 2)⁻¹) *
        ((uv ^ 3)⁻¹ * (uv ^ 2)⁻¹ * (uv ^ 2)⁻¹ * (uv * (uv ^ 2)⁻¹ * (uv ^ 2)⁻¹) *
          ((uv ^ 2)⁻¹ * uv * 1)) = ((uv ^ 5)⁻¹) ^ 3 * uv := by
      simp only [pow_succ, pow_zero, one_mul]; group
    rw [hcalc, h5V uv, inv_one, one_pow, one_mul] at hm
    exact hm
  have hNu_le_comm : Nu ≤ Ncomm := by
    apply Subgroup.normalClosure_le_normal
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact (QuotientGroup.eq_one_iff _).mp huV_one
  have : Finite ↥K := hfin_H0
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP5_K : IsPGroup 5 ↥K := fun z ↦ ⟨1, by rw [pow_one, h5K z]⟩
  obtain ⟨c_nil, hc_bot⟩ :=
    (Subgroup.nilpotent_iff_lowerCentralSeries (G := ↥K)).mp hP5_K.isNilpotent
  have hNu_lcs : ∀ n : ℕ, Nu ≤ (⊤ : Subgroup ↥K).lowerCentralSeries n := by
    intro n
    induction n with
    | zero => rw [Subgroup.lowerCentralSeries_zero]; exact le_top
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact le_trans hNu_le_comm (Subgroup.commutator_mono ih le_rfl)
  have hu_one : u = 1 := by
    have hbot : Nu = ⊥ := le_bot_iff.mp (hc_bot ▸ hNu_lcs c_nil)
    have hm : u₀ ∈ Nu := Subgroup.subset_normalClosure (Set.mem_singleton u₀)
    rw [hbot, Subgroup.mem_bot] at hm
    exact congrArg Subtype.val hm
  -- `u = 1` makes `t1 = (1, 1, 1; 1, 1, 1)`, hence `H₁ = ⊥`!
  rw [← hH1_eq]
  unfold adianPairSubgroup
  rw [← le_bot_iff, Subgroup.closure_le]
  rintro _ ⟨i, j, rfl⟩
  change t1.p i * t1.q j = 1
  have hbhc1 : b * h * c⁻¹ = 1 := by rw [hb_eq, hh_eq, hu_one]; simp
  have hchbc1 : c * h * b * (c ^ 2)⁻¹ = 1 := by rw [hchbc, hu_one]; simp
  have hch1 : c * h = 1 := by rw [hh_eq, hu_one]; simp
  have hp1 : t1.p i = 1 := by
    fin_cases i
    · rfl
    · exact hbhc1
    · exact hu_one
  have hq1 : t1.q j = 1 := by
    fin_cases j
    · exact hchbc1
    · rfl
    · exact hch1
  rw [hp1, hq1, one_mul]

/-! ## Section 3: HWW-Free `S123`–`S124` `G_4` Survival & Finite-Index Residual Obstruction -/

/-- Pure-Mathlib polynomial model of the class-`3` exponent-`5` group `N_{2,3}(𝔽₅)` (`|N23| = 5^5`),
realizing coordinates `1..5` of `R(2,5)` with **zero HWW table input**. -/
@[ext]
structure N23 where
  x : ZMod 5
  y : ZMod 5
  z : ZMod 5
  u : ZMod 5
  v : ZMod 5
  deriving DecidableEq

/-- `3 * t * (t - 1) = t * (t - 1) / 2` in `ZMod 5`. -/
def c2Mod5 (t : ZMod 5) : ZMod 5 := 3 * t * (t - 1)

/-- Explicit polynomial group multiplication on `N23`. -/
def n23Mul (A B : N23) : N23 :=
  let nz := A.z + A.y * B.x
  ⟨A.x + B.x,
   A.y + B.y,
   nz + B.z,
   A.u + B.u + A.z * B.x + A.y * c2Mod5 B.x,
   A.v + B.v + nz * B.y + c2Mod5 A.y * B.x⟩

instance : Mul N23 := ⟨n23Mul⟩
instance : One N23 := ⟨⟨0, 0, 0, 0, 0⟩⟩

private lemma n23_mul_def (A B : N23) : A * B = n23Mul A B := rfl
private lemma n23_one_def : (1 : N23) = ⟨0, 0, 0, 0, 0⟩ := rfl

instance : Monoid N23 where
  mul := n23Mul
  one := ⟨0, 0, 0, 0, 0⟩
  mul_assoc A B C := by ext <;> simp only [n23_mul_def, n23Mul, c2Mod5] <;> grind
  one_mul A := by ext <;> simp only [n23_mul_def, n23_one_def, n23Mul, c2Mod5] <;> ring
  mul_one A := by ext <;> simp only [n23_mul_def, n23_one_def, n23Mul, c2Mod5] <;> ring

private lemma n23_pow_five (A : N23) : A ^ 5 = 1 := by
  have h5eq : A ^ 5 = A * A * A * A * A := by
    simp only [pow_succ, pow_zero, one_mul]
  rw [h5eq]
  ext <;> simp only [n23_mul_def, n23_one_def, n23Mul, c2Mod5] <;> grind

instance : Group N23 where
  inv A := A ^ 4
  inv_mul_cancel A := by
    calc A ^ 4 * A = A ^ (4 + 1) := (pow_succ A 4).symm
      _ = 1 := n23_pow_five A

/-- Labelled shift group `WreathN23 = (Fin 5 → N23) ⋊ Fin 5` (`|WreathN23| = 5^{26}`) of
`ADIANCHARACTER.md` §1 (`S124`). -/
structure WreathN23 where
  p : Fin 5 → N23
  s : Fin 5
  deriving DecidableEq

private lemma wreathN23_ext {A B : WreathN23} (hp : ∀ h, A.p h = B.p h) (hs : A.s = B.s) :
    A = B := by
  cases A; cases B; simp only [WreathN23.mk.injEq]; exact ⟨funext hp, hs⟩

instance : Group WreathN23 where
  mul A B := ⟨fun h ↦ A.p h * B.p (h + A.s), A.s + B.s⟩
  one := ⟨fun _ ↦ 1, 0⟩
  inv A := ⟨fun h ↦ (A.p (h - A.s))⁻¹, -A.s⟩
  mul_assoc A B C := by
    refine wreathN23_ext (fun h ↦ ?_) (add_assoc A.s B.s C.s)
    change (A.p h * B.p (h + A.s)) * C.p (h + (A.s + B.s)) =
      A.p h * (B.p (h + A.s) * C.p ((h + A.s) + B.s))
    rw [← add_assoc, mul_assoc]
  one_mul A := by
    refine wreathN23_ext (fun h ↦ ?_) (zero_add A.s)
    change (1 : N23) * A.p (h + 0) = A.p h
    simp
  mul_one A := by
    refine wreathN23_ext (fun h ↦ ?_) (add_zero A.s)
    change A.p h * (1 : N23) = A.p h
    simp
  inv_mul_cancel A := by
    refine wreathN23_ext (fun h ↦ ?_) (neg_add_cancel A.s)
    change (A.p (h - A.s))⁻¹ * A.p (h + (-A.s)) = 1
    rw [← sub_eq_add_neg, inv_mul_cancel]

private lemma wreathN23_mul_p (A B : WreathN23) (h : Fin 5) :
    (A * B).p h = A.p h * B.p (h + A.s) := rfl

private lemma wreathN23_mul_s (A B : WreathN23) :
    (A * B).s = A.s + B.s := rfl

private lemma wreathN23_one_p (h : Fin 5) :
    (1 : WreathN23).p h = 1 := rfl

private lemma wreathN23_one_s :
    (1 : WreathN23).s = 0 := rfl

/-- Five-height `S124` row `(u, v, v⁻¹, u⁻¹, 1)` in `Fin 5 → N23`. -/
def s124Row : Fin 5 → N23
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0⟩
  | 2 => ⟨0, 4, 0, 0, 0⟩
  | 3 => ⟨4, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 0⟩

def s124RowInv : Fin 5 → N23
  | 0 => ⟨4, 0, 0, 0, 0⟩
  | 1 => ⟨0, 4, 0, 0, 0⟩
  | 2 => ⟨0, 1, 0, 0, 0⟩
  | 3 => ⟨1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 0⟩

/-- Marked elements `X = (1, +1)` and `Y = (s124Row, 0)` generating the `S124` image
`⟨X, Y⟩ ≤ WreathN23` (`S124` §1). -/
def wreathGenX : WreathN23 := ⟨fun _ ↦ 1, 1⟩
def wreathGenY : WreathN23 := ⟨s124Row, 0⟩

/-- Three-equation cyclic invariant satisfied by the base vector of every element in
`⟨wreathGenX, wreathGenY⟩` (`S124` §1 HWW-free algebraic invariant). -/
def InvWreath (p : Fin 5 → N23) : Prop :=
  ((p 0).y + (p 1).y + (p 2).y + (p 3).y + (p 4).y = 0) ∧
  (∀ h : Fin 5, (p h).x = (p (h - 1)).y + (p h).y + (p (h + 1)).y) ∧
  ((p 0).z + (p 1).z + (p 2).z + (p 3).z + (p 4).z =
    3 * ((p 0).x * (p 0).y + (p 1).x * (p 1).y + (p 2).x * (p 2).y +
         (p 3).x * (p 3).y + (p 4).x * (p 4).y))

private lemma invWreath_closed_mul (A B : WreathN23)
    (hA : InvWreath A.p) (hB : InvWreath B.p) :
    InvWreath (A * B).p := by
  rcases A with ⟨p, s⟩
  rcases B with ⟨q, t⟩
  rcases hA with ⟨hyA, hxA, hzA⟩
  rcases hB with ⟨hyB, hxB, hzB⟩
  have hxA0 := hxA 0; have hxA1 := hxA 1; have hxA2 := hxA 2; have hxA3 := hxA 3; have hxA4 := hxA 4
  have hxB0 := hxB 0; have hxB1 := hxB 1; have hxB2 := hxB 2; have hxB3 := hxB 3; have hxB4 := hxB 4
  change (p 0).x = (p 4).y + (p 0).y + (p 1).y at hxA0
  change (p 1).x = (p 0).y + (p 1).y + (p 2).y at hxA1
  change (p 2).x = (p 1).y + (p 2).y + (p 3).y at hxA2
  change (p 3).x = (p 2).y + (p 3).y + (p 4).y at hxA3
  change (p 4).x = (p 3).y + (p 4).y + (p 0).y at hxA4
  change (q 0).x = (q 4).y + (q 0).y + (q 1).y at hxB0
  change (q 1).x = (q 0).y + (q 1).y + (q 2).y at hxB1
  change (q 2).x = (q 1).y + (q 2).y + (q 3).y at hxB2
  change (q 3).x = (q 2).y + (q 3).y + (q 4).y at hxB3
  change (q 4).x = (q 3).y + (q 4).y + (q 0).y at hxB4
  have hyA4 : (p 4).y = -((p 0).y + (p 1).y + (p 2).y + (p 3).y) := by
    linear_combination hyA
  have hyB4 : (q 4).y = -((q 0).y + (q 1).y + (q 2).y + (q 3).y) := by
    linear_combination hyB
  have hzA4 : (p 4).z =
      3 * ((p 0).x * (p 0).y + (p 1).x * (p 1).y + (p 2).x * (p 2).y +
           (p 3).x * (p 3).y + (p 4).x * (p 4).y) -
        ((p 0).z + (p 1).z + (p 2).z + (p 3).z) := by
    linear_combination hzA
  have hzB4 : (q 4).z =
      3 * ((q 0).x * (q 0).y + (q 1).x * (q 1).y + (q 2).x * (q 2).y +
           (q 3).x * (q 3).y + (q 4).x * (q 4).y) -
        ((q 0).z + (q 1).z + (q 2).z + (q 3).z) := by
    linear_combination hzB
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by fin_cases s <;> simp
  rcases hs_cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · change ((p 0).y + (q _).y) + ((p 1).y + (q _).y) + ((p 2).y + (q _).y) +
        ((p 3).y + (q _).y) + ((p 4).y + (q _).y) = 0
      grind
    · intro h
      have hh_cases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by fin_cases h <;> simp
      rcases hh_cases with rfl | rfl | rfl | rfl | rfl <;>
        (change (p _).x + (q _).x =
          ((p _).y + (q _).y) + ((p _).y + (q _).y) + ((p _).y + (q _).y);
         grind)
    · change ((p 0).z + (p 0).y * (q _).x + (q _).z) +
             ((p 1).z + (p 1).y * (q _).x + (q _).z) +
             ((p 2).z + (p 2).y * (q _).x + (q _).z) +
             ((p 3).z + (p 3).y * (q _).x + (q _).z) +
             ((p 4).z + (p 4).y * (q _).x + (q _).z) =
        3 * (((p 0).x + (q _).x) * ((p 0).y + (q _).y) +
             ((p 1).x + (q _).x) * ((p 1).y + (q _).y) +
             ((p 2).x + (q _).x) * ((p 2).y + (q _).y) +
             ((p 3).x + (q _).x) * ((p 3).y + (q _).y) +
             ((p 4).x + (q _).x) * ((p 4).y + (q _).y))
      grind

private lemma invWreath_pow_five_diag (A : WreathN23) (hA : InvWreath A.p) :
    A ^ 5 = ⟨fun _ ↦ ⟨0, 0, 0, ((A ^ 5).p 0).u, ((A ^ 5).p 0).v⟩, 0⟩ := by
  rcases A with ⟨p, s⟩
  rcases hA with ⟨hyA, hxA, hzA⟩
  have hxA0 := hxA 0; have hxA1 := hxA 1; have hxA2 := hxA 2; have hxA3 := hxA 3; have hxA4 := hxA 4
  change (p 0).x = (p 4).y + (p 0).y + (p 1).y at hxA0
  change (p 1).x = (p 0).y + (p 1).y + (p 2).y at hxA1
  change (p 2).x = (p 1).y + (p 2).y + (p 3).y at hxA2
  change (p 3).x = (p 2).y + (p 3).y + (p 4).y at hxA3
  change (p 4).x = (p 3).y + (p 4).y + (p 0).y at hxA4
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by fin_cases s <;> simp
  rcases hs_cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine wreathN23_ext (fun h ↦ ?_)
      (by simp only [pow_succ, pow_zero, wreathN23_mul_s, wreathN23_one_s]; decide)
    have hh_cases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by fin_cases h <;> simp
    rcases hh_cases with rfl | rfl | rfl | rfl | rfl
    · refine N23.ext ?_ ?_ ?_ rfl rfl <;>
        (simp only [pow_succ, pow_zero, one_mul, wreathN23_mul_p, wreathN23_mul_s,
           n23_mul_def, n23Mul, c2Mod5];
         grind)
    all_goals
      ext <;>
        (simp only [pow_succ, pow_zero, one_mul, wreathN23_mul_p, wreathN23_mul_s,
           n23_mul_def, n23Mul, c2Mod5];
         grind)

private lemma diagCentral_pow_five_eq_one (U V : ZMod 5) :
    (⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ : WreathN23) ^ 5 = 1 := by
  refine wreathN23_ext (fun h ↦ ?_) rfl
  ext <;>
    (simp only [pow_succ, pow_zero, one_mul, wreathN23_mul_p,
       wreathN23_one_p, n23_mul_def, n23_one_def, n23Mul, c2Mod5];
     grind)

private lemma diagCentral_comm (U V : ZMod 5) (B : WreathN23) :
    Commute (⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ : WreathN23) B := by
  rcases B with ⟨q, t⟩
  change (⟨fun h ↦ ⟨0, 0, 0, U, V⟩ * q (h + 0), 0 + t⟩ : WreathN23) =
    ⟨fun h ↦ q h * ⟨0, 0, 0, U, V⟩, t + 0⟩
  refine wreathN23_ext (fun h ↦ ?_) (by simp)
  simp only [add_zero]
  ext <;> simp only [n23_mul_def, n23Mul, c2Mod5] <;> grind

private lemma invWreath_subgroup_mem (g : WreathN23)
    (hg : g ∈ Subgroup.closure ({wreathGenX, wreathGenY} : Set WreathN23)) :
    InvWreath g.p := by
  have h1 : InvWreath (1 : WreathN23).p := by
    refine ⟨by change (0 : ZMod 5) + 0 + 0 + 0 + 0 = 0; ring,
            fun h ↦ by fin_cases h <;> rfl,
            by change (0 : ZMod 5) = 3 * 0; ring⟩
  have hpow : ∀ A : WreathN23, InvWreath A.p → ∀ n : ℕ, InvWreath (A ^ n).p := by
    intro A hA n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact invWreath_closed_mul _ _ ih hA
  let SubInv : Subgroup WreathN23 :=
    { carrier := {A : WreathN23 | InvWreath A.p}
      one_mem' := h1
      mul_mem' := fun {A B} hA hB ↦ invWreath_closed_mul A B hA hB
      inv_mem' := fun {A} hA ↦ by
        have hA25 : A ^ 25 = 1 := by
          calc A ^ 25 = (A ^ 5) ^ 5 := by group
            _ = 1 := by
                  rw [invWreath_pow_five_diag A hA]
                  exact diagCentral_pow_five_eq_one _ _
        have hinv : A⁻¹ = A ^ 24 := by
          apply mul_left_cancel (a := A)
          rw [mul_inv_cancel]
          calc (1 : WreathN23) = A ^ 25 := hA25.symm
            _ = A * A ^ 24 := by group
        rw [hinv]
        exact hpow A hA 24 }
  have hle : Subgroup.closure ({wreathGenX, wreathGenY} : Set WreathN23) ≤ SubInv := by
    rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact h1
    · obtain rfl := Set.mem_singleton_iff.mp hz
      refine ⟨by decide, fun h ↦ by fin_cases h <;> decide, by decide⟩
  exact hle hg

/-- **`ADIANCHARACTER.md` §1 (`S124`) HWW-Free Diagonal-Central Fifth-Power Theorem:** For every
element `g ∈ ⟨wreathGenX, wreathGenY⟩` inside `WreathN23 = (Fin 5 → N23) ⋊ Fin 5` (`0` HWW table
input), `g ^ 5` has zero height shift (`s = 0`), equal central outputs `(0, 0, 0, U, V)` across all
five heights `0..4`, and commutes with every element of `WreathN23`. -/
theorem s124_wreath_fifth_power_diagonal_central (g : WreathN23)
    (hg : g ∈ Subgroup.closure ({wreathGenX, wreathGenY} : Set WreathN23)) :
    ∃ U V : ZMod 5,
      g ^ 5 = ⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ ∧
      ∀ B : WreathN23, Commute (g ^ 5) B := by
  have hinv := invWreath_subgroup_mem g hg
  refine ⟨((g ^ 5).p 0).u, ((g ^ 5).p 0).v, invWreath_pow_five_diag g hinv, ?_⟩
  intro B
  rw [invWreath_pow_five_diag g hinv]
  exact diagCentral_comm _ _ B

/-- Nine-equation polynomial defining predicate of `SubEBase ≤ (Fin 5 → N23)` (`|SubE| = 5^7` in
`Q16 = N23^5 / ker(w_Z)`). -/
def InSubEBase (p : Fin 5 → N23) : Prop :=
  (p 3).x = 3 * (p 0).x + 4 * (p 1).x + 4 * (p 2).x ∧
  (p 4).x = (p 0).x ∧
  (p 0).y = (p 0).x + (p 1).x ∧
  (p 1).y = (p 0).x + (p 2).x ∧
  (p 2).y = 3 * (p 0).x + 4 * (p 2).x ∧
  (p 3).y = (p 0).x + (p 2).x ∧
  (p 4).y = 4 * (p 0).x + 4 * (p 1).x + 4 * (p 2).x ∧
  (p 3).z = 4 * (p 1).z + 2 * (p 2).z + 4 * (p 0).x + (p 1).x + 4 * (p 2).x +
            4 * (p 0).x ^ 2 + 3 * (p 0).x * (p 2).x + 3 * (p 2).x ^ 2 ∧
  (p 4).z = 4 * (p 0).z + 2 * (p 2).z + (p 0).x + 4 * (p 1).x + (p 2).x +
            4 * (p 0).x * (p 2).x + (p 2).x ^ 2

instance decidableInSubEBase (p : Fin 5 → N23) : Decidable (InSubEBase p) := by
  unfold InSubEBase
  infer_instance

/-- Degree-`3` polynomial character `thetaBase : (Fin 5 → N23) → ZMod 5`, which restricts to an
exact group homomorphism on `SubE` agreeing with `s123Chi` on `H` and with `U + 2V` on every
diagonal central fifth power (`0` HWW input). -/
def thetaBase (p : Fin 5 → N23) : ZMod 5 :=
  let w := (p 0).u + 4 * (p 2).u + (p 4).u + 2 * (p 1).v + 3 * (p 2).v + 2 * (p 3).v
  let x0 := (p 0).x; let x1 := (p 1).x; let x2 := (p 2).x
  let z0 := (p 0).z; let z1 := (p 1).z; let z2 := (p 2).z
  w - (4 * z0 + 3 * z1 + 4 * z2 + 2 * x1 + 4 * x2 +
       x0 ^ 2 + 2 * x0 * x1 + 4 * x0 * x2 + 2 * x1 * x2 + 2 * x2 ^ 2 +
       2 * x0 ^ 3 + 3 * x0 ^ 2 * x2 + 3 * x2 ^ 3)

private lemma inSubEBase_mul_and_theta (p q : Fin 5 → N23)
    (hp : InSubEBase p) (hq : InSubEBase q) :
    InSubEBase (fun h ↦ p h * q h) ∧
      thetaBase (fun h ↦ p h * q h) = thetaBase p + thetaBase q := by
  rcases hp with ⟨hx3p, hx4p, hy0p, hy1p, hy2p, hy3p, hy4p, hz3p, hz4p⟩
  rcases hq with ⟨hx3q, hx4q, hy0q, hy1q, hy2q, hy3q, hy4q, hz3q, hz4q⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals
    dsimp [thetaBase]
    simp only [n23_mul_def, n23Mul, c2Mod5]
    grind

/-- `5^16`-element subgroup `SubEWreath ≤ WreathN23` (`s = 0 ∧ InSubEBase p`, projecting to `5^7`
in `Q_16`) containing both the image of the level-`2` Adian subgroup `H` and all fifth powers
`⟨X, Y⟩^5`. -/
def SubEWreath : Subgroup WreathN23 where
  carrier := {A : WreathN23 | A.s = 0 ∧ InSubEBase A.p}
  one_mem' := ⟨rfl, by unfold InSubEBase; decide⟩
  mul_mem' := by
    rintro ⟨p, s⟩ ⟨q, t⟩ ⟨hs, hp⟩ ⟨ht, hq⟩
    dsimp at hs ht
    subst hs; subst ht
    refine ⟨rfl, ?_⟩
    have hpq : (⟨p, 0⟩ * ⟨q, 0⟩ : WreathN23).p = fun h ↦ p h * q h := by
      funext h; change p h * q (h + 0) = p h * q h; rw [add_zero]
    rw [hpq]
    exact (inSubEBase_mul_and_theta p q hp hq).1
  inv_mem' := by
    rintro ⟨p, s⟩ ⟨hs, hp⟩
    dsimp at hs; subst hs
    have hmul0 : ∀ (m : ℕ), ((⟨p, 0⟩ : WreathN23) ^ m).s = 0 ∧
        ∀ (h : Fin 5), ((⟨p, 0⟩ : WreathN23) ^ m).p h = (p h) ^ m := by
      intro m
      induction m with
      | zero => exact ⟨rfl, fun _ ↦ rfl⟩
      | succ m ih =>
        rw [pow_succ]
        refine ⟨by change ((⟨p, 0⟩ : WreathN23) ^ m).s + 0 = 0; rw [ih.1]; rfl, fun h ↦ ?_⟩
        rw [pow_succ]
        change ((⟨p, 0⟩ : WreathN23) ^ m).p h * p (h + ((⟨p, 0⟩ : WreathN23) ^ m).s) = _
        rw [ih.2 h, ih.1, add_zero]
    have hpow5 : (⟨p, 0⟩ : WreathN23) ^ 5 = 1 := by
      refine wreathN23_ext (fun h ↦ ?_) (hmul0 5).1
      rw [(hmul0 5).2 h]
      exact n23_pow_five (p h)
    have hinv4 : (⟨p, 0⟩ : WreathN23)⁻¹ = (⟨p, 0⟩ : WreathN23) ^ 4 := by
      apply mul_left_cancel (a := (⟨p, 0⟩ : WreathN23))
      rw [mul_inv_cancel]
      calc (1 : WreathN23) = (⟨p, 0⟩ : WreathN23) ^ 5 := hpow5.symm
        _ = (⟨p, 0⟩ : WreathN23) * (⟨p, 0⟩ : WreathN23) ^ 4 := by group
    rw [hinv4]
    have h2 : InSubEBase (fun h ↦ p h * p h) := (inSubEBase_mul_and_theta p p hp hp).1
    have h4 : InSubEBase (fun h ↦ (p h * p h) * (p h * p h)) :=
      (inSubEBase_mul_and_theta _ _ h2 h2).1
    refine ⟨(hmul0 4).1, ?_⟩
    have hp4 : ((⟨p, 0⟩ : WreathN23) ^ 4).p = fun h ↦ (p h * p h) * (p h * p h) := by
      funext h
      rw [(hmul0 4).2 h]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hp4]
    exact h4

/-- Explicit group homomorphism `thetaWreathHom : ↥SubEWreath →* Multiplicative (ZMod 5)` (`0` HWW). -/
def thetaWreathHom : ↥SubEWreath →* Multiplicative (ZMod 5) where
  toFun A := Multiplicative.ofAdd (thetaBase A.1.p)
  map_one' := by
    change Multiplicative.ofAdd (thetaBase (fun _ ↦ (1 : N23))) = 1
    have h0 : thetaBase (fun _ ↦ (1 : N23)) = 0 := by decide
    rw [h0]; rfl
  map_mul' := by
    rintro ⟨⟨p, s⟩, hs, hp⟩ ⟨⟨q, t⟩, ht, hq⟩
    dsimp at hs ht
    subst hs; subst ht
    rw [← ofAdd_add]
    congr 1
    have hpq : (⟨p, 0⟩ * ⟨q, 0⟩ : WreathN23).p = fun h ↦ p h * q h := by
      funext h; change p h * q (h + 0) = p h * q h; rw [add_zero]
    change thetaBase ((⟨p, 0⟩ * ⟨q, 0⟩ : WreathN23).p) = thetaBase p + thetaBase q
    rw [hpq]
    exact (inSubEBase_mul_and_theta p q hp hq).2

private def stepWreathFast (A : WreathN23) : SignLetter → WreathN23
  | .a => ⟨A.p, A.s + 1⟩
  | .A => ⟨A.p, A.s + 4⟩
  | .b => ⟨fun h ↦ A.p h * s124Row (h + A.s), A.s⟩
  | .B => ⟨fun h ↦ A.p h * s124RowInv (h + A.s), A.s⟩

/-- Fast left-to-right evaluator of signed words in `WreathN23` avoiding generic inverse unfolding
during kernel reduction. -/
def evalWreathFast (w : List SignLetter) : WreathN23 :=
  w.foldl stepWreathFast 1

private lemma stepWreathFast_eq_mul (A : WreathN23) (c : SignLetter) :
    stepWreathFast A c = A * evalLetter wreathGenX wreathGenY c := by
  cases c
  · refine wreathN23_ext (fun h ↦ ?_) rfl
    change A.p h = A.p h * (1 : N23); simp
  · have hinvX : wreathGenX⁻¹ = ⟨fun _ ↦ 1, 4⟩ := by
      refine wreathN23_ext (fun h ↦ ?_) (by decide)
      change (1 : N23)⁻¹ = 1; simp
    dsimp [evalLetter, stepWreathFast]; rw [hinvX]
    refine wreathN23_ext (fun h ↦ ?_) rfl
    change A.p h = A.p h * (1 : N23); simp
  · refine wreathN23_ext (fun _ ↦ rfl) ?_
    change A.s = A.s + 0; simp
  · have hinvY : wreathGenY⁻¹ = ⟨s124RowInv, 0⟩ := by
      refine wreathN23_ext (fun h ↦ ?_) rfl
      fin_cases h <;> decide
    dsimp [evalLetter, stepWreathFast]; rw [hinvY]
    refine wreathN23_ext (fun _ ↦ rfl) ?_
    change A.s = A.s + 0; simp

private lemma foldl_stepWreathFast (w : List SignLetter) (A : WreathN23) :
    w.foldl stepWreathFast A = A * evalWord wreathGenX wreathGenY w := by
  induction w generalizing A with
  | nil => simp [evalWord]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih, stepWreathFast_eq_mul]
    change (A * evalLetter wreathGenX wreathGenY c) * evalWord wreathGenX wreathGenY cs =
      A * (evalLetter wreathGenX wreathGenY c * evalWord wreathGenX wreathGenY cs)
    rw [mul_assoc]

private lemma evalWreathFast_eq_evalWord (w : List SignLetter) :
    evalWreathFast w = evalWord wreathGenX wreathGenY w := by
  unfold evalWreathFast
  rw [foldl_stepWreathFast, one_mul]

/-- Word-level Adian substitution step (`S108` / `S123`) starting from `(xy, xyx, xyyx)`. -/
def adianWordNext (p0 p1 p2 q0 q1 q2 : List SignLetter) :
    List SignLetter × List SignLetter × List SignLetter ×
    List SignLetter × List SignLetter × List SignLetter :=
  (p0 ++ q1 ++ p2,
   p1 ++ q2 ++ p0,
   p2 ++ q0 ++ p1,
   q2 ++ p1 ++ q0,
   q0 ++ p2 ++ q1,
   q1 ++ p0 ++ q2)

/-- The five freely reduced level-`2` Adian basis words `(b a⁻¹, c a⁻¹, a f, a g, a h)` of `S123`
(lengths `50, 54, 54, 54, 54`). -/
def adianLevel2BasisWord : Fin 5 → List SignLetter :=
  let lv1 := adianWordNext [.a, .b] [.a, .b, .a] [.a, .b, .b, .a]
                           [.a, .b] [.a, .b, .a] [.a, .b, .b, .a]
  let lv2 := adianWordNext lv1.1 lv1.2.1 lv1.2.2.1 lv1.2.2.2.1 lv1.2.2.2.2.1 lv1.2.2.2.2.2
  let a2 := lv2.1
  let b2 := lv2.2.1
  let c2 := lv2.2.2.1
  let f2 := lv2.2.2.2.1
  let g2 := lv2.2.2.2.2.1
  let h2 := lv2.2.2.2.2.2
  fun i ↦ match i with
    | 0 => freeRed (b2 ++ invWord a2)
    | 1 => freeRed (c2 ++ invWord a2)
    | 2 => freeRed (a2 ++ f2)
    | 3 => freeRed (a2 ++ g2)
    | 4 => freeRed (a2 ++ h2)

/-- Canonical conversion `List SignLetter → FreeGroup (Fin 2)` (`a ↦ of 0`, `b ↦ of 1`). -/
def wordToF2 : List SignLetter → FreeGroup (Fin 2) :=
  evalWord (FreeGroup.of 0) (FreeGroup.of 1)

/-- Embedding `embLevel2F2 : FreeGroup (Fin 5) →* FreeGroup (Fin 2)` sending the `5` free generators
to the `5` level-`2` Adian basis words `(b a⁻¹, c a⁻¹, a f, a g, a h)` (`S123` / `S124`). -/
def embLevel2F2 : FreeGroup (Fin 5) →* FreeGroup (Fin 2) :=
  FreeGroup.lift (fun i ↦ wordToF2 (adianLevel2BasisWord i))

/-- `S123` fifth character `χ : FreeGroup (Fin 5) →* Multiplicative (ZMod 5)` reading `(0, 1, 0, 0, 0)`. -/
def s123Chi : FreeGroup (Fin 5) →* Multiplicative (ZMod 5) :=
  FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (if i = 1 then (1 : ZMod 5) else 0))

/-- Canonical homomorphism `rhoWreath : FreeGroup (Fin 2) →* WreathN23` (`S124` §1). -/
def rhoWreath : FreeGroup (Fin 2) →* WreathN23 :=
  FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then wreathGenX else wreathGenY)

/-- `S124` central charge `λ((p, s)) = (p 0).u + 2 * (p 0).v` on diagonal central elements. -/
def s124CentralCharge (A : WreathN23) : ZMod 5 :=
  (A.p 0).u + 2 * (A.p 0).v

private lemma rhoWreath_wordToF2 (w : List SignLetter) :
    rhoWreath (wordToF2 w) = evalWord wreathGenX wreathGenY w := by
  unfold wordToF2
  induction w with
  | nil => exact map_one rhoWreath
  | cons c cs ih =>
    change rhoWreath (evalLetter (FreeGroup.of 0) (FreeGroup.of 1) c *
      evalWord (FreeGroup.of 0) (FreeGroup.of 1) cs) =
      evalLetter wreathGenX wreathGenY c * evalWord wreathGenX wreathGenY cs
    rw [map_mul, ih]
    cases c <;> simp [evalLetter, rhoWreath]

private lemma rhoWreath_mem_closure (u : FreeGroup (Fin 2)) :
    rhoWreath u ∈ Subgroup.closure ({wreathGenX, wreathGenY} : Set WreathN23) := by
  have hmem : rhoWreath u ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).map rhoWreath := ⟨u, trivial, rfl⟩
  have hle : (⊤ : Subgroup (FreeGroup (Fin 2))).map rhoWreath ≤
      Subgroup.closure ({wreathGenX, wreathGenY} : Set WreathN23) := by
    rintro _ ⟨v, _, rfl⟩
    refine @FreeGroup.induction_on (Fin 2)
      (fun x ↦ rhoWreath x ∈ Subgroup.closure ({wreathGenX, wreathGenY} : Set WreathN23))
      v ?_ ?_ ?_ ?_
    · rw [map_one]; exact one_mem _
    · intro i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · have h0 : rhoWreath (FreeGroup.of 0) = wreathGenX := by simp [rhoWreath]
        rw [h0]; exact Subgroup.subset_closure (Set.mem_insert wreathGenX _)
      · have h1 : rhoWreath (FreeGroup.of 1) = wreathGenY := by simp [rhoWreath]
        rw [h1]
        exact Subgroup.subset_closure
          (Set.mem_insert_of_mem wreathGenX (Set.mem_singleton wreathGenY))
    · intro i ih; rw [map_inv]; exact inv_mem ih
    · intro _ _ ih1 ih2; rw [map_mul]; exact mul_mem ih1 ih2
  exact hle hmem

private lemma basis_in_subEWreath_and_theta (i : Fin 5) :
    rhoWreath (embLevel2F2 (FreeGroup.of i)) ∈ SubEWreath ∧
      thetaBase (rhoWreath (embLevel2F2 (FreeGroup.of i))).p =
        (if i = 1 then (1 : ZMod 5) else 0) := by
  have heq : rhoWreath (embLevel2F2 (FreeGroup.of i)) = evalWreathFast (adianLevel2BasisWord i) := by
    have hlift : embLevel2F2 (FreeGroup.of i) = wordToF2 (adianLevel2BasisWord i) := by
      simp [embLevel2F2]
    rw [hlift, rhoWreath_wordToF2, evalWreathFast_eq_evalWord]
  rw [heq]
  fin_cases i <;> exact ⟨⟨rfl, by decide⟩, by decide⟩

private def level2ToSubE : FreeGroup (Fin 5) →* ↥SubEWreath :=
  FreeGroup.lift (fun i ↦ ⟨rhoWreath (embLevel2F2 (FreeGroup.of i)),
    (basis_in_subEWreath_and_theta i).1⟩)

private lemma level2ToSubE_val (h : FreeGroup (Fin 5)) :
    (level2ToSubE h : WreathN23) = rhoWreath (embLevel2F2 h) := by
  let lhs : FreeGroup (Fin 5) →* WreathN23 := SubEWreath.subtype.comp level2ToSubE
  let rhs : FreeGroup (Fin 5) →* WreathN23 := rhoWreath.comp embLevel2F2
  have hext : lhs = rhs := FreeGroup.ext_hom lhs rhs fun i ↦ by
    simp [lhs, rhs, level2ToSubE]
  exact DFunLike.congr_fun hext h

private lemma theta_level2ToSubE_eq_chi (h : FreeGroup (Fin 5)) :
    thetaWreathHom (level2ToSubE h) = s123Chi h := by
  have hext : thetaWreathHom.comp level2ToSubE = s123Chi := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    have hl : (thetaWreathHom.comp level2ToSubE) (FreeGroup.of i) =
        Multiplicative.ofAdd (thetaBase (rhoWreath (embLevel2F2 (FreeGroup.of i))).p) := by
      simp [level2ToSubE, thetaWreathHom]
    have hr : s123Chi (FreeGroup.of i) =
        Multiplicative.ofAdd (if i = 1 then (1 : ZMod 5) else 0) := by
      simp [s123Chi]
    rw [hl, hr, (basis_in_subEWreath_and_theta i).2]
  exact DFunLike.congr_fun hext h

/-- **`ADIANCHARACTER.md` §2 (`S124`) 100% HWW-Free Central-Charge Correlation Theorem
(`λ|_{H ∩ K} = χ|_{H ∩ K}`):** Let `fifthClosureF2` be the normal closure of all fifth powers
`{q ^ 5 | q : FreeGroup (Fin 2)}`. For **every** `h : FreeGroup (Fin 5)` whose level-`2` image
`embLevel2F2 h` lies in `fifthClosureF2`, `rhoWreath (embLevel2F2 h)` is diagonal central in
`WreathN23` and its central charge `U + 2V` equals `s123Chi h` (**zero HWW table input**). -/
theorem s124_charge_eq_s123_chi_on_level2_inter_fifthClosure :
    let fifthClosureF2 : Subgroup (FreeGroup (Fin 2)) :=
      Subgroup.normalClosure {u : FreeGroup (Fin 2) | ∃ q : FreeGroup (Fin 2), u = q ^ 5}
    (∀ i : Fin 5, (adianLevel2BasisWord i).length = if i = 0 then 50 else 54) ∧
    (∀ k ∈ fifthClosureF2,
      ∃ U V : ZMod 5,
        rhoWreath k = ⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ ∧
        rhoWreath k ∈ SubEWreath ∧
        thetaBase (rhoWreath k).p = U + 2 * V) ∧
    (∀ h : FreeGroup (Fin 5), embLevel2F2 h ∈ fifthClosureF2 →
      s123Chi h = Multiplicative.ofAdd (s124CentralCharge (rhoWreath (embLevel2F2 h)))) := by
  intro fifthClosureF2
  have hlen : ∀ i : Fin 5, (adianLevel2BasisWord i).length = if i = 0 then 50 else 54 := by
    intro i; fin_cases i <;> rfl
  let DiagSub : Subgroup WreathN23 :=
    { carrier := {A : WreathN23 | ∃ U V : ZMod 5, A = ⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩}
      one_mem' := ⟨0, 0, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨U1, V1, rfl⟩ ⟨U2, V2, rfl⟩
        refine ⟨U1 + U2, V1 + V2, ?_⟩
        refine wreathN23_ext (fun h ↦ ?_) rfl
        change (⟨0, 0, 0, U1, V1⟩ : N23) * ⟨0, 0, 0, U2, V2⟩ = ⟨0, 0, 0, U1 + U2, V1 + V2⟩
        ext <;> simp only [n23_mul_def, n23Mul, c2Mod5] <;> grind
      inv_mem' := by
        rintro _ ⟨U, V, rfl⟩
        refine ⟨-U, -V, ?_⟩
        apply mul_left_cancel (a := (⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ : WreathN23))
        rw [mul_inv_cancel]
        refine wreathN23_ext (fun h ↦ ?_) rfl
        change (1 : N23) = (⟨0, 0, 0, U, V⟩ : N23) * ⟨0, 0, 0, -U, -V⟩
        ext <;> simp only [n23_mul_def, n23_one_def, n23Mul, c2Mod5] <;> grind }
  have hDiag_norm : (DiagSub.comap rhoWreath).Normal := by
    refine ⟨fun u hu g ↦ ?_⟩
    change rhoWreath (g * u * g⁻¹) ∈ DiagSub
    rcases hu with ⟨U, V, hUV⟩
    rw [map_mul, map_mul, map_inv, hUV]
    have hcm := (diagCentral_comm U V (rhoWreath g)).symm.eq
    have heq : rhoWreath g * ⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ * (rhoWreath g)⁻¹ =
        ⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ := by
      calc rhoWreath g * ⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ * (rhoWreath g)⁻¹
          = (⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ * rhoWreath g) * (rhoWreath g)⁻¹ := by rw [hcm]
        _ = ⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ := by group
    rw [heq]; exact ⟨U, V, rfl⟩
  have hfifth_le_Diag : fifthClosureF2 ≤ DiagSub.comap rhoWreath := by
    have : (DiagSub.comap rhoWreath).Normal := hDiag_norm
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨q, rfl⟩
    change rhoWreath (q ^ 5) ∈ DiagSub
    rw [map_pow]
    rcases s124_wreath_fifth_power_diagonal_central (rhoWreath q) (rhoWreath_mem_closure q)
      with ⟨U, V, hUV, _⟩
    exact ⟨U, V, hUV⟩
  have hdiag_props : ∀ k ∈ fifthClosureF2,
      ∃ U V : ZMod 5,
        rhoWreath k = ⟨fun _ ↦ ⟨0, 0, 0, U, V⟩, 0⟩ ∧
        rhoWreath k ∈ SubEWreath ∧
        thetaBase (rhoWreath k).p = U + 2 * V := by
    intro k hk
    rcases hfifth_le_Diag hk with ⟨U, V, hUV⟩
    refine ⟨U, V, hUV, ?_, ?_⟩
    · rw [hUV]
      refine ⟨rfl, ?_⟩
      unfold InSubEBase
      simp
    · rw [hUV]
      dsimp [thetaBase]
      grind
  refine ⟨hlen, hdiag_props, fun h hh ↦ ?_⟩
  rcases hdiag_props (embLevel2F2 h) hh with ⟨U, V, hUV, hmem, htheta⟩
  rw [← theta_level2ToSubE_eq_chi h]
  have hsub_eq : level2ToSubE h = ⟨rhoWreath (embLevel2F2 h), hmem⟩ :=
    Subtype.ext (level2ToSubE_val h)
  rw [hsub_eq]
  change Multiplicative.ofAdd (thetaBase (rhoWreath (embLevel2F2 h)).p) =
    Multiplicative.ofAdd (s124CentralCharge (rhoWreath (embLevel2F2 h)))
  congr 1
  rw [htheta, hUV]
  rfl

/-- All `25` canonical cyclically reduced roots of length `≤ 4` over `{a, A, b, B}`. -/
def g4CanonicalRoots : List (List SignLetter) :=
  [[.A], [.B],
   [.A, .A], [.A, .b], [.A, .B], [.B, .B],
   [.A, .A, .A], [.A, .A, .b], [.A, .A, .B], [.A, .b, .b], [.A, .B, .B], [.B, .B, .B],
   [.A, .A, .A, .A], [.A, .A, .A, .b], [.A, .A, .A, .B], [.A, .A, .b, .b], [.A, .A, .B, .B],
   [.A, .b, .A, .b], [.A, .B, .A, .b], [.A, .B, .A, .B], [.A, .B, .a, .b], [.A, .B, .a, .B],
   [.A, .b, .b, .b], [.A, .B, .B, .B], [.B, .B, .B, .B]]

private def peelEndsStep (u : List SignLetter) : List SignLetter :=
  match u with
  | [] => []
  | [_] => u
  | c :: rest =>
    match rest.reverse with
    | [] => u
    | d :: revMid =>
      if c.isInv d then revMid.reverse else u

private def cycRed4 (w : List SignLetter) : List SignLetter :=
  peelEndsStep (peelEndsStep (freeRed w))

private def isZeroOrG4Orbit (w : List SignLetter) : Bool :=
  let u := cycRed4 w
  let ui := invWord u
  u.isEmpty ||
    g4CanonicalRoots.contains u ||
    g4CanonicalRoots.contains (rotWord 1 u) ||
    g4CanonicalRoots.contains (rotWord 2 u) ||
    g4CanonicalRoots.contains (rotWord 3 u) ||
    g4CanonicalRoots.contains ui ||
    g4CanonicalRoots.contains (rotWord 1 ui) ||
    g4CanonicalRoots.contains (rotWord 2 ui) ||
    g4CanonicalRoots.contains (rotWord 3 ui)

private def allWordsExact : ℕ → (List SignLetter → Bool) → Bool
  | 0, p => p []
  | n + 1, p =>
    allWordsExact n (fun w ↦ p (.a :: w)) &&
    allWordsExact n (fun w ↦ p (.A :: w)) &&
    allWordsExact n (fun w ↦ p (.b :: w)) &&
    allWordsExact n (fun w ↦ p (.B :: w))

private lemma allWordsExact_spec (n : ℕ) :
    ∀ (p : List SignLetter → Bool), allWordsExact n p = true →
      ∀ w : List SignLetter, w.length = n → p w = true := by
  induction n with
  | zero =>
    intro p hp w hw
    cases w with
    | nil => exact hp
    | cons _ _ => simp at hw
  | succ n ih =>
    intro p hp w hw
    cases w with
    | nil => simp at hw
    | cons c cs =>
      have hcs : cs.length = n := Nat.succ.inj hw
      dsimp [allWordsExact] at hp
      rcases Bool.and_eq_true _ _ |>.mp hp with ⟨hp123, hp4⟩
      rcases Bool.and_eq_true _ _ |>.mp hp123 with ⟨hp12, hp3⟩
      rcases Bool.and_eq_true _ _ |>.mp hp12 with ⟨hp1, hp2⟩
      cases c
      · exact ih _ hp1 cs hcs
      · exact ih _ hp2 cs hcs
      · exact ih _ hp3 cs hcs
      · exact ih _ hp4 cs hcs

private lemma evalWord_peelEndsStep_pow_five {G : Type*} [Group G] (x y : G)
    (u : List SignLetter) :
    (evalWord x y (peelEndsStep u)) ^ 5 = 1 → (evalWord x y u) ^ 5 = 1 := by
  cases u with
  | nil => exact id
  | cons c rest =>
    cases rest with
    | nil => exact id
    | cons c2 tl =>
      dsimp [peelEndsStep]
      generalize hrev : (c2 :: tl).reverse = rlist
      cases rlist with
      | nil => exact id
      | cons d revMid =>
        by_cases hinv : c.isInv d = true
        · simp only [hinv, ↓reduceIte]
          intro hmid5
          have hrest : c2 :: tl = revMid.reverse ++ [d] := by
            have h1 := congrArg List.reverse hrev
            simpa using h1
          have heval_app : ∀ l1 l2 : List SignLetter,
              evalWord x y (l1 ++ l2) = evalWord x y l1 * evalWord x y l2 := by
            intro l1 l2; simp [evalWord]
          have hcd : evalLetter x y d = (evalLetter x y c)⁻¹ := by
            cases c <;> cases d <;> simp [SignLetter.isInv] at hinv <;> simp [evalLetter]
          have hu_eq : evalWord x y (c :: c2 :: tl) =
              evalLetter x y c * evalWord x y revMid.reverse * (evalLetter x y c)⁻¹ := by
            rw [hrest]
            change evalLetter x y c * evalWord x y (revMid.reverse ++ [d]) = _
            rw [heval_app]
            have hd1 : evalWord x y [d] = evalLetter x y d := by simp [evalWord]
            rw [hd1, hcd, mul_assoc]
          rw [hu_eq]
          have hconj_pow : (evalLetter x y c * evalWord x y revMid.reverse *
              (evalLetter x y c)⁻¹) ^ 5 =
              evalLetter x y c * (evalWord x y revMid.reverse) ^ 5 * (evalLetter x y c)⁻¹ := by
            have hp := map_pow (MulAut.conj (evalLetter x y c)).toMonoidHom
              (evalWord x y revMid.reverse) 5
            simpa [MulAut.conj_apply, mul_assoc] using hp.symm
          rw [hconj_pow, hmid5, mul_one, mul_inv_cancel]
        · have hf : c.isInv d = false := Bool.eq_false_iff.mpr hinv
          simp only [hf]
          exact id

private lemma evalWord_rotWord_pow_five {G : Type*} [Group G] (x y : G)
    (k : ℕ) (u : List SignLetter) :
    (evalWord x y (rotWord k u)) ^ 5 = 1 → (evalWord x y u) ^ 5 = 1 := by
  intro hrot
  cases u with
  | nil => simp [evalWord]
  | cons c cs =>
    set u := c :: cs
    set m := k % u.length
    have hrot_eq : rotWord k u = u.drop m ++ u.take m := rfl
    rw [hrot_eq] at hrot
    have hsplit : (u.take m ++ u.drop m) = u := List.take_append_drop m u
    have happ : ∀ l1 l2 : List SignLetter,
        evalWord x y (l1 ++ l2) = evalWord x y l1 * evalWord x y l2 := by
      intro l1 l2; simp [evalWord]
    rw [happ] at hrot
    set A := evalWord x y (u.take m)
    set B := evalWord x y (u.drop m)
    have hu : evalWord x y u = A * B := by rw [← hsplit, happ]
    rw [hu]
    have hconj : (A * B) ^ 5 = A * (B * A) ^ 5 * A⁻¹ := by
      simp only [pow_succ, pow_zero, one_mul]; group
    rw [hconj, hrot, mul_one, mul_inv_cancel]

private lemma evalWord_invWord_pow_five {G : Type*} [Group G] (x y : G)
    (u : List SignLetter) :
    (evalWord x y (invWord u)) ^ 5 = 1 → (evalWord x y u) ^ 5 = 1 := by
  have hiu : ∀ w : List SignLetter, evalWord x y (invWord w) = (evalWord x y w)⁻¹ := by
    intro w
    induction w with
    | nil => simp [invWord, evalWord]
    | cons c cs ih =>
      simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      have happ : ∀ l1 l2 : List SignLetter,
          evalWord x y (l1 ++ l2) = evalWord x y l1 * evalWord x y l2 := by
        intro l1 l2; simp [evalWord]
      rw [happ]
      change evalWord x y (invWord cs) * (evalLetter x y c.inv * 1) =
        (evalLetter x y c * evalWord x y cs)⁻¹
      rw [mul_one, ih]
      cases c <;> simp [SignLetter.inv, evalLetter]
  intro hinv
  rw [hiu u, inv_pow, inv_eq_one] at hinv
  exact hinv

private def wreathN23IsOne (A : WreathN23) : Bool :=
  (A.s == 0) && (A.p 0 == 1) && (A.p 1 == 1) && (A.p 2 == 1) && (A.p 3 == 1) && (A.p 4 == 1)

private lemma wreathN23IsOne_eq_true_iff (A : WreathN23) :
    wreathN23IsOne A = true ↔ A = 1 := by
  unfold wreathN23IsOne
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hs, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩
    refine wreathN23_ext (fun h ↦ ?_) hs
    fin_cases h
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · rintro rfl
    exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private lemma g4CanonicalRoots_pow_five_one :
    ∀ r ∈ g4CanonicalRoots, (evalWord wreathGenX wreathGenY r) ^ 5 = 1 := by
  have hfifth : ∀ r : List SignLetter,
      evalWreathFast (fifthWord r) = (evalWord wreathGenX wreathGenY r) ^ 5 := by
    intro r
    rw [evalWreathFast_eq_evalWord]
    unfold fifthWord
    have happ : ∀ l1 l2 : List SignLetter,
        evalWord wreathGenX wreathGenY (l1 ++ l2) =
          evalWord wreathGenX wreathGenY l1 * evalWord wreathGenX wreathGenY l2 := by
      intro l1 l2; simp [evalWord]
    rw [happ, happ, happ, happ]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hall : (g4CanonicalRoots.all fun r ↦ wreathN23IsOne (evalWreathFast (fifthWord r))) =
      true := by
    decide
  intro r hr
  rw [← hfifth r]
  exact (wreathN23IsOne_eq_true_iff _).mp (List.all_eq_true.mp hall r hr)

private lemma word_len_le_four_pow_five_one (w : List SignLetter) (hlen : w.length ≤ 4) :
    (evalWord wreathGenX wreathGenY w) ^ 5 = 1 := by
  have hiso : isZeroOrG4Orbit w = true := by
    have h0 : allWordsExact 0 isZeroOrG4Orbit = true := by decide
    have h1 : allWordsExact 1 isZeroOrG4Orbit = true := by decide
    have h2 : allWordsExact 2 isZeroOrG4Orbit = true := by decide
    have h3 : allWordsExact 3 isZeroOrG4Orbit = true := by decide
    have h4 : allWordsExact 4 isZeroOrG4Orbit = true := by decide
    generalize hL : w.length = n at hlen
    interval_cases n
    · exact allWordsExact_spec 0 _ h0 w hL
    · exact allWordsExact_spec 1 _ h1 w hL
    · exact allWordsExact_spec 2 _ h2 w hL
    · exact allWordsExact_spec 3 _ h3 w hL
    · exact allWordsExact_spec 4 _ h4 w hL
  suffices hcyc : (evalWord wreathGenX wreathGenY (cycRed4 w)) ^ 5 = 1 by
    unfold cycRed4 at hcyc
    have hp1 := evalWord_peelEndsStep_pow_five wreathGenX wreathGenY _ hcyc
    have hp2 := evalWord_peelEndsStep_pow_five wreathGenX wreathGenY _ hp1
    rwa [evalWord_freeRed] at hp2
  unfold isZeroOrG4Orbit at hiso
  set u := cycRed4 w
  have hmem_of_contains : ∀ v : List SignLetter, g4CanonicalRoots.contains v = true →
      (evalWord wreathGenX wreathGenY v) ^ 5 = 1 :=
    fun v hv ↦ g4CanonicalRoots_pow_five_one v (List.contains_iff_mem.mp hv)
  rcases Bool.or_eq_true _ _ |>.mp hiso with hpre | hr3i
  rcases Bool.or_eq_true _ _ |>.mp hpre with hpre | hr2i
  rcases Bool.or_eq_true _ _ |>.mp hpre with hpre | hr1i
  rcases Bool.or_eq_true _ _ |>.mp hpre with hpre | h0i
  rcases Bool.or_eq_true _ _ |>.mp hpre with hpre | hr3
  rcases Bool.or_eq_true _ _ |>.mp hpre with hpre | hr2
  rcases Bool.or_eq_true _ _ |>.mp hpre with hpre | hr1
  rcases Bool.or_eq_true _ _ |>.mp hpre with hemp | h0
  · have hu_nil : u = [] := List.isEmpty_iff.mp hemp
    rw [hu_nil]; simp [evalWord]
  · exact hmem_of_contains u h0
  · exact evalWord_rotWord_pow_five _ _ 1 u (hmem_of_contains _ hr1)
  · exact evalWord_rotWord_pow_five _ _ 2 u (hmem_of_contains _ hr2)
  · exact evalWord_rotWord_pow_five _ _ 3 u (hmem_of_contains _ hr3)
  · exact evalWord_invWord_pow_five _ _ u (hmem_of_contains _ h0i)
  · exact evalWord_invWord_pow_five _ _ u (evalWord_rotWord_pow_five _ _ 1 _ (hmem_of_contains _ hr1i))
  · exact evalWord_invWord_pow_five _ _ u (evalWord_rotWord_pow_five _ _ 2 _ (hmem_of_contains _ hr2i))
  · exact evalWord_invWord_pow_five _ _ u (evalWord_rotWord_pow_five _ _ 3 _ (hmem_of_contains _ hr3i))

/-- Quotient group `G4ModH5 = F₂ / ⟨⟨ {w^5 : |w| ≤ 4} ∪ {h^5 : h ∈ H} ⟩⟩` imposing the fifth powers
of **all `341` signed words of length `≤ 4`** (including `x^5 = 1`, `y^5 = 1`, and all `8`
two-syllable decagons `(x^r y^{-s})^5 = 1`) together with **every fifth power from the level-`2`
Adian subgroup `H`**. -/
def g4ModH5Relators : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.normalClosure
    ({u : FreeGroup (Fin 2) | ∃ w : List SignLetter, w.length ≤ 4 ∧ u = (wordToF2 w) ^ 5} ∪
     {u : FreeGroup (Fin 2) | ∃ h : FreeGroup (Fin 5), u = (embLevel2F2 h) ^ 5})

instance : g4ModH5Relators.Normal := Subgroup.normalClosure_normal

abbrev G4ModH5 : Type := FreeGroup (Fin 2) ⧸ g4ModH5Relators

/-- Image `H_{G_4}` of the level-`2` Adian subgroup inside `G4ModH5`. -/
def level2SubgroupG4 : Subgroup G4ModH5 :=
  ((⊤ : Subgroup (FreeGroup (Fin 5))).map embLevel2F2).map (QuotientGroup.mk' g4ModH5Relators)

/-- **`ADIANCOVER.md` / `ADIANCHARACTER.md` / `ADIANENDPOINTS.md` (`S123`–`S124`, `S128`)
Unconditional HWW-Free `G_4 / ⟨⟨H^5⟩⟩` Survival of `χ` & Length-`5` / `S128` Charge Separation:**
1. `s123Chi` descends to a well-defined **surjective** homomorphism
   `chiG4 : ↥level2SubgroupG4 →* Multiplicative (ZMod 5)` on `G4ModH5` (`0` HWW, `0` Stallings
   graph folding, `0` small-cancellation axioms).
2. In contrast, the `5`-letter root `x² y x y⁻¹` (`[.a, .a, .b, .a, .B]`), `S124`'s `6`-letter root
   `x y² x² y` (`[.a, .b, .b, .a, .a, .b]`), and `S128`'s four-syllable roots
   `U = x y⁻¹ x² y⁻²` (`[.a, .B, .a, .a, .B, .B]`) and `V = x y⁻² x² y⁻¹`
   (`[.a, .B, .B, .a, .a, .B]`) have nonzero central fifth-power charges `(1, 1, 1, 4)` in
   `ZMod 5`. -/
theorem s123_chi_survives_g4_and_separates_len5_and_s128 :
    (∃ chiG4 : ↥level2SubgroupG4 →* Multiplicative (ZMod 5),
      Function.Surjective chiG4 ∧
      ∀ h : FreeGroup (Fin 5),
        chiG4 ⟨QuotientGroup.mk' g4ModH5Relators (embLevel2F2 h),
          ⟨embLevel2F2 h, ⟨h, trivial, rfl⟩, rfl⟩⟩ = s123Chi h) ∧
    s124CentralCharge ((evalWord wreathGenX wreathGenY [.a, .a, .b, .a, .B]) ^ 5) = 1 ∧
    s124CentralCharge ((evalWord wreathGenX wreathGenY [.a, .b, .b, .a, .a, .b]) ^ 5) = 1 ∧
    s124CentralCharge ((evalWord wreathGenX wreathGenY [.a, .B, .a, .a, .B, .B]) ^ 5) = 1 ∧
    s124CentralCharge ((evalWord wreathGenX wreathGenY [.a, .B, .B, .a, .a, .B]) ^ 5) = 4 := by
  -- Step 1: `g4ModH5Relators ≤ rhoWreath.ker`, so `rhoWreath` factors through `G4ModH5`!
  have hker : g4ModH5Relators ≤ rhoWreath.ker := by
    apply Subgroup.normalClosure_le_normal
    intro u hu
    change rhoWreath u = 1
    rcases hu with ⟨w, hlen, rfl⟩ | ⟨h, rfl⟩
    · rw [map_pow, rhoWreath_wordToF2]
      exact word_len_le_four_pow_five_one w hlen
    · rw [map_pow, ← level2ToSubE_val h]
      have hs0 : (level2ToSubE h : WreathN23).s = 0 := (level2ToSubE h).2.1
      rcases hv : (level2ToSubE h : WreathN23) with ⟨p, s⟩
      rw [hv] at hs0; dsimp at hs0; subst hs0
      have hmul0 : ∀ m : ℕ, ((⟨p, 0⟩ : WreathN23) ^ m).s = 0 ∧
          ∀ idx : Fin 5, ((⟨p, 0⟩ : WreathN23) ^ m).p idx = (p idx) ^ m := by
        intro m
        induction m with
        | zero => exact ⟨rfl, fun _ ↦ rfl⟩
        | succ m ih =>
          rw [pow_succ]
          refine ⟨by change ((⟨p, 0⟩ : WreathN23) ^ m).s + 0 = 0; rw [ih.1]; rfl, fun idx ↦ ?_⟩
          rw [pow_succ]
          change ((⟨p, 0⟩ : WreathN23) ^ m).p idx * p (idx + ((⟨p, 0⟩ : WreathN23) ^ m).s) = _
          rw [ih.2 idx, ih.1, add_zero]
      refine wreathN23_ext (fun idx ↦ ?_) (hmul0 5).1
      rw [(hmul0 5).2 idx]
      exact n23_pow_five (p idx)
  let rhoG4 : G4ModH5 →* WreathN23 := QuotientGroup.lift g4ModH5Relators rhoWreath hker
  have hH_le_SubE : level2SubgroupG4.map rhoG4 ≤ SubEWreath := by
    rintro _ ⟨_, ⟨_, ⟨h, _, rfl⟩, rfl⟩, rfl⟩
    change rhoWreath (embLevel2F2 h) ∈ SubEWreath
    rw [← level2ToSubE_val h]
    exact (level2ToSubE h).2
  let toSubE : ↥level2SubgroupG4 →* ↥SubEWreath :=
    (rhoG4.comp level2SubgroupG4.subtype).codRestrict SubEWreath
      (fun x ↦ hH_le_SubE ⟨x.1, x.2, rfl⟩)
  let chiG4 : ↥level2SubgroupG4 →* Multiplicative (ZMod 5) := thetaWreathHom.comp toSubE
  have hchi_eq : ∀ h : FreeGroup (Fin 5),
      chiG4 ⟨QuotientGroup.mk' g4ModH5Relators (embLevel2F2 h),
        ⟨embLevel2F2 h, ⟨h, trivial, rfl⟩, rfl⟩⟩ = s123Chi h := by
    intro h
    rw [← theta_level2ToSubE_eq_chi h]
    change thetaWreathHom (toSubE _) = thetaWreathHom (level2ToSubE h)
    congr 1
    apply Subtype.ext
    change rhoWreath (embLevel2F2 h) = (level2ToSubE h : WreathN23)
    exact (level2ToSubE_val h).symm
  have hsurj_chi : Function.Surjective chiG4 := by
    intro m
    let k : ZMod 5 := Multiplicative.toAdd m
    refine ⟨⟨QuotientGroup.mk' g4ModH5Relators (embLevel2F2 ((FreeGroup.of 1) ^ k.val)),
      ⟨_, ⟨(FreeGroup.of 1) ^ k.val, trivial, rfl⟩, rfl⟩⟩, ?_⟩
    rw [hchi_eq, map_pow]
    have hc1 : s123Chi (FreeGroup.of 1) = Multiplicative.ofAdd (1 : ZMod 5) := by
      simp [s123Chi]
    rw [hc1]
    change (Multiplicative.ofAdd (1 : ZMod 5)) ^ k.val = m
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val k, ofAdd_toAdd]
  -- Step 2: Direct kernel evaluation of the four nonzero charges `(1, 1, 1, 4)`:
  have hfifth_fast : ∀ r : List SignLetter,
      s124CentralCharge ((evalWord wreathGenX wreathGenY r) ^ 5) =
        s124CentralCharge (evalWreathFast (fifthWord r)) := by
    intro r
    rw [evalWreathFast_eq_evalWord]
    unfold fifthWord
    have happ : ∀ l1 l2 : List SignLetter,
        evalWord wreathGenX wreathGenY (l1 ++ l2) =
          evalWord wreathGenX wreathGenY l1 * evalWord wreathGenX wreathGenY l2 := by
      intro l1 l2; simp [evalWord]
    rw [happ, happ, happ, happ]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  refine ⟨⟨chiG4, hsurj_chi, hchi_eq⟩, ?_, ?_, ?_, ?_⟩
  · rw [hfifth_fast]; decide
  · rw [hfifth_fast]; decide
  · rw [hfifth_fast]; decide
  · rw [hfifth_fast]; decide

/-- **Universal Finite-Index Perfect-Residual Inclusion (`finiteResidual G ≤ ⁅M, M⁆`):** In any
finitely generated group `G` of exponent dividing `5` with `[(finiteResidual G).FiniteIndex]`, every
finite-index subgroup `M ≤ G` satisfies `finiteResidual G ≤ ⁅M, M⁆`, so **every** homomorphism
`ψ : ↥M →* A` into a commutative group `A` vanishes identically on `finiteResidual G`. -/
theorem finiteResidual_le_commutator_of_finiteIndex {G : Type*} [Group G] [Group.FG G]
    (h5 : IsExponentFive G) [hfi : (finiteResidual G).FiniteIndex]
    (M : Subgroup G) [hM : M.FiniteIndex] :
    finiteResidual G ≤ ⁅M, M⁆ ∧
    ∀ {A : Type*} [CommGroup A] (ψ : ↥M →* A) (k : G), k ∈ finiteResidual G →
      ∀ (hkM : k ∈ M), ψ ⟨k, hkM⟩ = 1 := by
  have : M.normalCore.FiniteIndex := inferInstance
  have hK_le_M : finiteResidual G ≤ M := fun k hk ↦
    M.normalCore_le (Subgroup.mem_sInf.mp hk M.normalCore ⟨inferInstance, inferInstance⟩)
  have hperf : ⁅finiteResidual G, finiteResidual G⁆ = finiteResidual G :=
    exponent_five_finiteResidual_perfect h5
  have hK_le_comm : finiteResidual G ≤ ⁅M, M⁆ := by
    rw [← hperf]
    exact Subgroup.commutator_mono hK_le_M hK_le_M
  refine ⟨hK_le_comm, ?_⟩
  intro A _ ψ k hk hkM
  let commM : Subgroup ↥M := ⁅(⊤ : Subgroup ↥M), (⊤ : Subgroup ↥M)⁆
  have hmap_comm : commM.map M.subtype = ⁅M, M⁆ := by
    have htop : (⊤ : Subgroup ↥M).map M.subtype = M := by
      rw [Subgroup.map_top, Subgroup.range_subtype]
    dsimp [commM]
    rw [Subgroup.map_commutator, htop]
  have hk_commM : (⟨k, hkM⟩ : ↥M) ∈ commM := by
    have hm : k ∈ commM.map M.subtype := by
      rw [hmap_comm]; exact hK_le_comm hk
    rcases hm with ⟨u, hu, huk⟩
    have heq : u = ⟨k, hkM⟩ := Subtype.ext huk
    rwa [← heq]
  have hcomm_ker : commM ≤ ψ.ker := by
    dsimp [commM]
    rw [Subgroup.commutator_le]
    intro u _ v _
    rw [MonoidHom.mem_ker]
    change ψ (u * v * u⁻¹ * v⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (ψ u) (ψ v)]
    group
  exact hcomm_ker hk_commM

/-- `S123` relation word `w_χ = b₀² b₁ b₂² b₃² b₄` in `FreeGroup (Fin 5)` with exponent vector
`(2, 1, 2, 2, 1)`, which evaluates to `+1 ≠ 0` under `s123Chi` while mapping into `⁅H_R, H_R⁆` in
`R(2,5)`. -/
def s123RelationWordF5 : FreeGroup (Fin 5) :=
  (FreeGroup.of 0) ^ 2 * FreeGroup.of 1 * (FreeGroup.of 2) ^ 2 *
    (FreeGroup.of 3) ^ 2 * FreeGroup.of 4

/-- Level-`2` Adian homomorphism `embLevel2B25 : FreeGroup (Fin 5) →* Burnside25` and its image
`H_B = level2SubgroupB25 ≤ Burnside25`. -/
def embLevel2B25 : FreeGroup (Fin 5) →* Burnside25 :=
  burnside25Mk.comp embLevel2F2

def level2SubgroupB25 : Subgroup Burnside25 :=
  (⊤ : Subgroup (FreeGroup (Fin 5))).map embLevel2B25

/-- **Finite-Index Overgroup Obstruction & Infinite-Index Consequence for `S123`'s `χ` on
`Burnside25`:** Assuming `[(finiteResidual Burnside25).FiniteIndex]` and the `R(2,5)` commutator
membership `embLevel2B25 w_χ ∈ ⁅H_B, H_B⁆ ⊔ finiteResidual Burnside25` (`S123` `(2,1,2,2,1)`
relation in `(H_R)_ab`):
1. `s123Chi w_χ = Multiplicative.ofAdd 1 ≠ 1`.
2. **No finite-index overgroup `M ≥ H_B` in `Burnside25`** (including the index-`125` preimage
   `π_R⁻¹(H_R)`) admits any abelian character `ψ : ↥M →* Multiplicative (ZMod 5)` agreeing with
   `s123Chi` on `H_B`.
3. Consequently, if `s123Chi` descends to `H_B`, then `¬ level2SubgroupB25.FiniteIndex` and
   `Burnside25Infinite` both hold. -/
theorem burnside25_s123_chi_no_finiteIndex_extension
    (hfiB : (finiteResidual Burnside25).FiniteIndex)
    (hwChi_R : embLevel2B25 s123RelationWordF5 ∈
      ⁅level2SubgroupB25, level2SubgroupB25⁆ ⊔ finiteResidual Burnside25) :
    s123Chi s123RelationWordF5 = Multiplicative.ofAdd (1 : ZMod 5) ∧
    (∀ (M : Subgroup Burnside25) (hle : level2SubgroupB25 ≤ M), M.FiniteIndex →
      ¬ ∃ ψ : ↥M →* Multiplicative (ZMod 5),
          ∀ h : FreeGroup (Fin 5),
            ψ ⟨embLevel2B25 h, hle ⟨h, trivial, rfl⟩⟩ = s123Chi h) ∧
    ((∃ ψB : ↥level2SubgroupB25 →* Multiplicative (ZMod 5),
        ∀ h : FreeGroup (Fin 5), ψB ⟨embLevel2B25 h, ⟨h, trivial, rfl⟩⟩ = s123Chi h) →
      ¬ level2SubgroupB25.FiniteIndex ∧ Burnside25Infinite) := by
  have : (finiteResidual Burnside25).FiniteIndex := hfiB
  have : Group.FG Burnside25 :=
    Group.fg_iff.mpr ⟨{b25A, b25B}, burnside25_closure_ab, by simp⟩
  have hchi_val : s123Chi s123RelationWordF5 = Multiplicative.ofAdd (1 : ZMod 5) := by
    have hc : ∀ i : Fin 5,
        s123Chi (FreeGroup.of i) = Multiplicative.ofAdd (if i = 1 then (1 : ZMod 5) else 0) :=
      fun i ↦ by simp [s123Chi]
    unfold s123RelationWordF5
    simp only [map_mul, map_pow, hc]
    decide
  have hno_ext : ∀ (M : Subgroup Burnside25) (hle : level2SubgroupB25 ≤ M), M.FiniteIndex →
      ¬ ∃ ψ : ↥M →* Multiplicative (ZMod 5),
          ∀ h : FreeGroup (Fin 5), ψ ⟨embLevel2B25 h, hle ⟨h, trivial, rfl⟩⟩ = s123Chi h := by
    intro M hle hM_fi ⟨ψ, hψ⟩
    have : M.FiniteIndex := hM_fi
    have hK_le_commM : finiteResidual Burnside25 ≤ ⁅M, M⁆ :=
      (finiteResidual_le_commutator_of_finiteIndex.{0, 0} burnside25_exponent_five M).1
    have hHB_comm_le : ⁅level2SubgroupB25, level2SubgroupB25⁆ ≤ ⁅M, M⁆ :=
      Subgroup.commutator_mono hle hle
    have hw_in_commM : embLevel2B25 s123RelationWordF5 ∈ ⁅M, M⁆ :=
      (sup_le hHB_comm_le hK_le_commM) hwChi_R
    let commM : Subgroup ↥M := ⁅(⊤ : Subgroup ↥M), (⊤ : Subgroup ↥M)⁆
    have hmap_comm : commM.map M.subtype = ⁅M, M⁆ := by
      have htop : (⊤ : Subgroup ↥M).map M.subtype = M := by
        rw [Subgroup.map_top, Subgroup.range_subtype]
      dsimp [commM]
      rw [Subgroup.map_commutator, htop]
    have hw_sub : (⟨embLevel2B25 s123RelationWordF5, hle ⟨_, trivial, rfl⟩⟩ : ↥M) ∈ commM := by
      rw [← hmap_comm] at hw_in_commM
      rcases hw_in_commM with ⟨u, hu, huw⟩
      have heq : u = ⟨embLevel2B25 s123RelationWordF5, hle ⟨_, trivial, rfl⟩⟩ := Subtype.ext huw
      rwa [← heq]
    have hcomm_ker : commM ≤ ψ.ker := by
      dsimp [commM]
      rw [Subgroup.commutator_le]
      intro u _ v _
      rw [MonoidHom.mem_ker]
      change ψ (u * v * u⁻¹ * v⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (ψ u) (ψ v)]
      group
    have h1 : ψ ⟨embLevel2B25 s123RelationWordF5, hle ⟨_, trivial, rfl⟩⟩ = 1 :=
      hcomm_ker hw_sub
    rw [hψ s123RelationWordF5, hchi_val] at h1
    have hne : Multiplicative.ofAdd (1 : ZMod 5) ≠ 1 := by decide
    exact hne h1
  refine ⟨hchi_val, hno_ext, ?_⟩
  rintro ⟨ψB, hψB⟩
  have hnot_fi : ¬ level2SubgroupB25.FiniteIndex := fun hfi_HB ↦
    hno_ext level2SubgroupB25 le_rfl hfi_HB ⟨ψB, hψB⟩
  refine ⟨hnot_fi, ?_⟩
  rw [burnside25Infinite_iff_not_finite]
  intro hfinB
  have : Finite Burnside25 := hfinB
  have : Finite (Burnside25 ⧸ level2SubgroupB25) :=
    Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  exact hnot_fi (Subgroup.finiteIndex_iff_finite_quotient.mpr inferInstance)

end BurnsideFrontier

#print axioms BurnsideFrontier.exponent_five_fg_finite_of_fc_quotient_finite
#print axioms BurnsideFrontier.edgePartners_crossing_fc
#print axioms BurnsideFrontier.adianEighteen_two_partners_finite
#print axioms BurnsideFrontier.adianEighteen_both_coincidences_finite
#print axioms BurnsideFrontier.adianEighteen_shearGrid_row_le_one
#print axioms BurnsideFrontier.adianEighteen_shearGrid_col1_le_one
#print axioms BurnsideFrontier.adianEighteen_shearGrid_col0_and_col2_le_one
#print axioms BurnsideFrontier.adianLevels_quotient_S_card_le_3125
#print axioms BurnsideFrontier.adianLevels_quotient_J_card_le_125_and_class_two
#print axioms BurnsideFrontier.adianLevels_sharpness_3125
#print axioms BurnsideFrontier.adianLevels_sharpness_125
#print axioms BurnsideFrontier.adianLevels_allPairsFinite_iff
#print axioms BurnsideFrontier.adianDescent_six_tests_iff
#print axioms BurnsideFrontier.adianRotation_short_long_and_two_marks_finite_iff
#print axioms BurnsideFrontier.adianRotation_four_d_descent_lemma
#print axioms BurnsideFrontier.s124_wreath_fifth_power_diagonal_central
#print axioms BurnsideFrontier.s124_charge_eq_s123_chi_on_level2_inter_fifthClosure
#print axioms BurnsideFrontier.s123_chi_survives_g4_and_separates_len5_and_s128
#print axioms BurnsideFrontier.finiteResidual_le_commutator_of_finiteIndex
#print axioms BurnsideFrontier.burnside25_s123_chi_no_finiteIndex_extension
