-- gemini-6135, #273
import Mathlib.GroupTheory.Commutator.Basic
import StatementAndAdjacency

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#273, Refs #229, #252, #265,
#269), importing **only** Mathlib and `StatementAndAdjacency.lean` (`0` `sorry`,
`0` `native_decide`, `0` warnings, standard axioms only):

1. **Asymmetric 5-Cycle, Local & Global Two-Support, Pointwise Stabilizer, Triple-Support
   Commutation, and Fixed-Point-Free `C₅` Automorphism Theorems (`Disjoint.md` `P77`,
   `Support.md` §§1–2, 4, 6 `P82`).**
2. **Pentagon Two-Point Stabilizer Normality (`Pair.md` §3 `P74`), Second-Crossing Factorization
   (`Crossing.md` `P85`), `S17` Palindrome Equivalence, External Centralizer Lemma, and Two-Row
   Four-Hit Obstruction (`ShearRows.md` §§1–2 `JSix7`).**
-/

namespace BurnsideFrontier

/-! ## Section 1: Pentagon Cycle Identities & Asymmetric / Two-Support Theorems -/

/-- Support `{x : Ω | ∃ h ∈ H, h • x ≠ x}` of a subgroup `H ≤ G` acting on `Ω`. -/
def actSupp (G Ω : Type*) [Group G] [MulAction G Ω] (H : Subgroup G) : Set Ω :=
  {x : Ω | ∃ h ∈ H, h • x ≠ x}

/-- Pointwise stabilizer `{g : G | ∀ x ∈ S, g • x = x}` of a subset `S ⊆ Ω`. -/
def pointwiseStab (G Ω : Type*) [Group G] [MulAction G Ω] (S : Set Ω) : Subgroup G where
  carrier := {g : G | ∀ x ∈ S, g • x = x}
  one_mem' x _ := one_smul G x
  mul_mem' {u v} hu hv x hx := by rw [mul_smul, hv x hx, hu x hx]
  inv_mem' {u} hu x hx := by
    have h := congrArg (u⁻¹ • ·) (hu x hx)
    rwa [inv_smul_smul, eq_comm] at h

section SupportLemmas

variable {G Ω : Type*} [Group G] [MulAction G Ω]

private lemma not_mem_actSupp_iff {H : Subgroup G} {x : Ω} :
    x ∉ actSupp G Ω H ↔ ∀ h ∈ H, h • x = x := by
  change (¬ ∃ h ∈ H, h • x ≠ x) ↔ ∀ h ∈ H, h • x = x
  simp only [not_exists, not_and, not_ne_iff]

private lemma fix_of_not_mem_actSupp {H : Subgroup G} {x : Ω} (hx : x ∉ actSupp G Ω H)
    {h : G} (hh : h ∈ H) : h • x = x :=
  not_mem_actSupp_iff.mp hx h hh

private lemma actSupp_smul_mem {H : Subgroup G} {x : Ω} (hx : x ∈ actSupp G Ω H)
    {h : G} (hh : h ∈ H) : h • x ∈ actSupp G Ω H := by
  obtain ⟨k, hk, hne⟩ := hx
  refine ⟨h * k * h⁻¹, H.mul_mem (H.mul_mem hh hk) (H.inv_mem hh), ?_⟩
  intro heq
  rw [mul_smul, mul_smul, inv_smul_smul] at heq
  exact hne (MulAction.injective h heq)

private lemma smul_mod_five (h5 : IsExponentFive G) (g : G) (n : ℕ) (x : Ω) :
    (g ^ (n % 5)) • x = (g ^ n) • x := by
  have hdiv : n = n % 5 + 5 * (n / 5) := (Nat.mod_add_div n 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, h5 g, one_pow, mul_one]

private lemma pow_inv_five (h5 : IsExponentFive G) (g : G) : g⁻¹ = g ^ 4 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, h5 g]

private lemma pow_two_inv_five (h5 : IsExponentFive G) (g : G) : (g ^ 2)⁻¹ = g ^ 3 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  exact h5 g

private lemma pow3_eq (u : G) : u ^ 3 = u * u * u := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]

private lemma pow5_eq (u : G) : u ^ 5 = u * u * u * u * u := by
  calc u ^ 5 = u ^ 4 * u := pow_succ u 4
    _ = u ^ 3 * u * u := by rw [pow_succ u 3]
    _ = u * u * u * u * u := by rw [pow3_eq u]

private lemma five_steps_eq_start (h5 : IsExponentFive G) (u : G) (x₀ x₁ x₂ x₃ x₄ : Ω)
    (s1 : u • x₀ = x₁) (s2 : u • x₁ = x₂) (s3 : u • x₂ = x₃) (s4 : u • x₃ = x₄) :
    u • x₄ = x₀ := by
  have h : (u ^ 5) • x₀ = u • x₄ := by
    have p5 : u ^ 5 = u * (u * (u * (u * u))) := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', show (4 : ℕ) = 3 + 1 from rfl, pow_succ',
        show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
    rw [p5, mul_smul u, mul_smul u, mul_smul u, mul_smul u, s1, s2, s3, s4]
  rw [h5 u, one_smul] at h
  exact h.symm

private lemma four_steps_eq_inv (h5 : IsExponentFive G) (u : G) (x₀ x₁ x₂ x₃ : Ω)
    (s1 : u • x₀ = x₁) (s2 : u • x₁ = x₂) (s3 : u • x₂ = x₃) :
    u • x₃ = u⁻¹ • x₀ := by
  have h : (u ^ 4) • x₀ = u • x₃ := by
    have p4 : u ^ 4 = u * (u * (u * u)) := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
    rw [p4, mul_smul u, mul_smul u, mul_smul u, s1, s2, s3]
  rw [← pow_inv_five h5 u] at h
  exact h.symm

private lemma three_steps_eq_inv_two (h5 : IsExponentFive G) (u : G) (x₀ x₁ x₂ : Ω)
    (s1 : u • x₀ = x₁) (s2 : u • x₁ = x₂) :
    u • x₂ = u⁻¹ • (u⁻¹ • x₀) := by
  have h : (u ^ 3) • x₀ = u • x₂ := by
    have p3 : u ^ 3 = u * (u * u) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
    rw [p3, mul_smul u, mul_smul u, s1, s2]
  have hu3 : u ^ 3 = u⁻¹ * u⁻¹ := by
    apply mul_left_cancel (a := u ^ 2)
    rw [← pow_add, h5 u]
    group
  rw [hu3, mul_smul] at h
  exact h.symm

private lemma smul_pow_fixed {g : G} {y : Ω} (hgy : g • y = y) : ∀ m : ℕ, (g ^ m) • y = y
  | 0 => by simp
  | m + 1 => by rw [pow_succ', mul_smul, smul_pow_fixed hgy m, hgy]

private lemma pow_unit_fixed_iff (h5 : IsExponentFive G) (g : G) {r : ℕ}
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (y : Ω) :
    (g ^ r) • y = y ↔ g • y = y := by
  constructor
  · intro hfix
    have hex : ∃ m : ℕ, (r * m) % 5 = 1 := by
      interval_cases r
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨4, by decide⟩
    obtain ⟨m, hm⟩ := hex
    have h1 := smul_pow_fixed hfix m
    rw [← pow_mul, ← smul_mod_five h5 g (r * m), hm, pow_one] at h1
    exact h1
  · intro hgy
    exact smul_pow_fixed hgy r

private lemma cycle_pts_distinct (h5 : IsExponentFive G) {g : G} {x : Ω} (hne : g • x ≠ x)
    {i j : Fin 5} (hij : i ≠ j) : (g ^ i.1) • x ≠ (g ^ j.1) • x := by
  wlog hlt : i.1 < j.1 generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))).symm
  intro heq
  have hd1 : 1 ≤ j.1 - i.1 := by omega
  have hd4 : j.1 - i.1 ≤ 4 := by omega
  have hsub : j.1 = i.1 + (j.1 - i.1) := by omega
  rw [hsub, add_comm, pow_add, mul_smul] at heq
  have hfix : (g ^ (j.1 - i.1)) • ((g ^ i.1) • x) = (g ^ i.1) • x := heq.symm
  have hg_fix := (pow_unit_fixed_iff h5 g hd1 hd4 ((g ^ i.1) • x)).mp hfix
  rw [← mul_smul, ← pow_succ', pow_succ, mul_smul] at hg_fix
  exact hne (MulAction.injective (g ^ i.1) hg_fix)

private lemma not_mem_actSupp_of_commutators_fix {H : Subgroup G} (hperf : ⁅H, H⁆ = H)
    {y : Ω} (hcomm : ∀ h ∈ H, ∀ j ∈ H, (h * j * h⁻¹ * j⁻¹) • y = y) :
    y ∉ actSupp G Ω H := by
  rw [not_mem_actSupp_iff]
  have hle : ⁅H, H⁆ ≤ MulAction.stabilizer G y := by
    rw [Subgroup.commutator_le]
    intro h hh j hj
    rw [commutatorElement_def]
    exact hcomm h hh j hj
  rw [hperf] at hle
  intro h hh
  exact hle hh

private lemma smul_comm_fix_of_inv_eq {u v : G} {y : Ω}
    (heq : (v * u)⁻¹ • y = v⁻¹ • (u⁻¹ • y)) : (u * v * u⁻¹ * v⁻¹) • y = y := by
  rw [mul_inv_rev, ← mul_smul v⁻¹ u⁻¹ y] at heq
  have t := congrArg ((u * v) • ·) heq
  have p1 : (u * v) * (u⁻¹ * v⁻¹) = u * v * u⁻¹ * v⁻¹ := by group
  have p2 : (u * v) * (v⁻¹ * u⁻¹) = 1 := by group
  rwa [← mul_smul (u * v) (u⁻¹ * v⁻¹) y, ← mul_smul (u * v) (v⁻¹ * u⁻¹) y, p1, p2,
    one_smul] at t

/-- In any action of a group `G` of exponent dividing `5`, no 5-cycle of `g : G` can contain
a unique point in `actSupp G Ω H`. -/
theorem exponent_five_no_singleton_on_cycle {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (H : Subgroup G) (g : G) (x₀ : Ω)
    (h0 : x₀ ∈ actSupp G Ω H)
    (h1 : g • x₀ ∉ actSupp G Ω H)
    (h2 : (g ^ 2) • x₀ ∉ actSupp G Ω H)
    (h3 : (g ^ 3) • x₀ ∉ actSupp G Ω H)
    (h4 : (g ^ 4) • x₀ ∉ actSupp G Ω H) : False := by
  obtain ⟨h, hh, hmov⟩ := h0
  have s1 : (g * h) • (g • x₀) = (g ^ 2) • x₀ := by
    rw [mul_smul, fix_of_not_mem_actSupp h1 hh, ← mul_smul, sq]
  have s2 : (g * h) • ((g ^ 2) • x₀) = (g ^ 3) • x₀ := by
    rw [mul_smul, fix_of_not_mem_actSupp h2 hh, ← mul_smul, ← pow_succ']
  have s3 : (g * h) • ((g ^ 3) • x₀) = (g ^ 4) • x₀ := by
    rw [mul_smul, fix_of_not_mem_actSupp h3 hh, ← mul_smul, ← pow_succ']
  have s4 : (g * h) • ((g ^ 4) • x₀) = x₀ := by
    rw [mul_smul, fix_of_not_mem_actSupp h4 hh, ← mul_smul, ← pow_succ', h5 g, one_smul]
  have s5 := five_steps_eq_start h5 (g * h) (g • x₀) ((g ^ 2) • x₀) ((g ^ 3) • x₀)
    ((g ^ 4) • x₀) x₀ s1 s2 s3 s4
  rw [mul_smul] at s5
  exact hmov (MulAction.injective g s5)

private lemma no_singleton_at_index (h5 : IsExponentFive G) (H : Subgroup G) (g : G) (x₀ : Ω)
    (i : Fin 5) (hi : (g ^ i.1) • x₀ ∈ actSupp G Ω H)
    (hother : ∀ j : Fin 5, j ≠ i → (g ^ j.1) • x₀ ∉ actSupp G Ω H) : False := by
  have step (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
      (g ^ k) • ((g ^ i.1) • x₀) ∉ actSupp G Ω H := by
    rw [← mul_smul, ← pow_add, ← smul_mod_five h5 g (k + i.1)]
    refine hother ⟨(k + i.1) % 5, Nat.mod_lt _ (by decide)⟩ ?_
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  exact exponent_five_no_singleton_on_cycle h5 H g ((g ^ i.1) • x₀) hi
    (by simpa using step 1 (by decide) (by decide))
    (step 2 (by decide) (by decide))
    (step 3 (by decide) (by decide))
    (step 4 (by decide) (by decide))

private lemma two_pos_g2_eq (h5 : IsExponentFive G) (H : Subgroup G) (g : G) (a : Ω)
    (hb : g • a ∉ actSupp G Ω H) (hd : (g ^ 3) • a ∉ actSupp G Ω H)
    (he : (g ^ 4) • a ∉ actSupp G Ω H) {l : G} (hl : l ∈ H) :
    (g ^ 2) • (l • a) = l⁻¹ • ((g ^ 2) • a) := by
  have s1 : (g ^ 2 * l) • ((g ^ 4) • a) = g • a := by
    rw [mul_smul, fix_of_not_mem_actSupp he hl, ← mul_smul, ← pow_add, ← smul_mod_five h5 g 6]
    simp
  have s2 : (g ^ 2 * l) • (g • a) = (g ^ 3) • a := by
    rw [mul_smul, fix_of_not_mem_actSupp hb hl, ← mul_smul, ← pow_succ]
  have s3 : (g ^ 2 * l) • ((g ^ 3) • a) = a := by
    rw [mul_smul, fix_of_not_mem_actSupp hd hl, ← mul_smul, ← pow_add, h5 g, one_smul]
  have s4 := four_steps_eq_inv h5 (g ^ 2 * l) ((g ^ 4) • a) (g • a) ((g ^ 3) • a) a s1 s2 s3
  rw [mul_smul] at s4
  have sinv : (g ^ 2 * l)⁻¹ • ((g ^ 4) • a) = l⁻¹ • ((g ^ 2) • a) := by
    rw [mul_inv_rev, pow_two_inv_five h5 g, mul_smul l⁻¹ (g ^ 3), ← mul_smul (g ^ 3) (g ^ 4),
      ← pow_add, ← smul_mod_five h5 g (3 + 4)]
  exact s4.trans sinv

private lemma two_pos_xi_fix (h5 : IsExponentFive G) (H : Subgroup G) (g : G) (a : Ω)
    (hb : g • a ∉ actSupp G Ω H) (hd : (g ^ 3) • a ∉ actSupp G Ω H)
    (he : (g ^ 4) • a ∉ actSupp G Ω H) {l : G} (hl : l ∈ H) :
    l • (g • (l • a)) = g • (l • a) := by
  have s1 : (g * l) • ((g ^ 3) • a) = (g ^ 4) • a := by
    rw [mul_smul, fix_of_not_mem_actSupp hd hl, ← mul_smul, ← pow_succ']
  have s2 : (g * l) • ((g ^ 4) • a) = a := by
    rw [mul_smul, fix_of_not_mem_actSupp he hl, ← mul_smul, ← pow_succ', h5 g, one_smul]
  have s3 : (g * l) • a = g • (l • a) := mul_smul g l a
  have s4 := four_steps_eq_inv h5 (g * l) ((g ^ 3) • a) ((g ^ 4) • a) a (g • (l • a)) s1 s2 s3
  rw [mul_smul] at s4
  have vinv : (g * l)⁻¹ • ((g ^ 3) • a) = g • (g • (l • a)) := by
    rw [mul_inv_rev, pow_inv_five h5 g, mul_smul l⁻¹ (g ^ 4), ← mul_smul (g ^ 4) (g ^ 3),
      ← pow_add, ← smul_mod_five h5 g (4 + 3)]
    change l⁻¹ • ((g ^ 2) • a) = _
    rw [← two_pos_g2_eq h5 H g a hb hd he hl, sq, mul_smul]
  exact MulAction.injective g (s4.trans vinv)

private lemma two_pos_la_moved (h5 : IsExponentFive G) (H : Subgroup G) {g : G} {a : Ω}
    (hmov : g • a ≠ a)
    (hb : g • a ∉ actSupp G Ω H) (hd : (g ^ 3) • a ∉ actSupp G Ω H)
    (he : (g ^ 4) • a ∉ actSupp G Ω H) {l : G} (hl : l ∈ H) :
    g • (l • a) ≠ l • a := by
  intro hfix
  have hg2 : (g ^ 2) • (l • a) = l • a := by rw [sq, mul_smul, hfix, hfix]
  have heq := (two_pos_g2_eq h5 H g a hb hd he hl).symm.trans hg2
  have hc : (g ^ 2) • a = (l ^ 2) • a := by
    have h1 := congrArg (l • ·) heq
    rwa [smul_inv_smul, ← mul_smul, ← sq] at h1
  have hl2 := two_pos_g2_eq h5 H g a hb hd he (H.pow_mem hl 2)
  rw [← hc] at hl2
  have hrhs : (l ^ 2)⁻¹ • ((g ^ 2) • a) = a := by rw [hc, inv_smul_smul]
  rw [hrhs, ← mul_smul, ← pow_add] at hl2
  exact hmov ((pow_unit_fixed_iff h5 g (by decide) (by decide) a).mp hl2)

private lemma colored_midpoint_xi_mem (h5 : IsExponentFive G) (H K : Subgroup G) {g : G} {a : Ω}
    (hfixAB : ∀ x ∈ actSupp G Ω H ∩ actSupp G Ω K, g • x = x)
    (hmov : g • a ≠ a)
    (ha : a ∈ actSupp G Ω H) (hc : (g ^ 2) • a ∈ actSupp G Ω H)
    (hb : g • a ∉ actSupp G Ω H) (hd : (g ^ 3) • a ∉ actSupp G Ω H)
    (he : (g ^ 4) • a ∉ actSupp G Ω H)
    (hbB : g • a ∈ actSupp G Ω K) {h : G} (hh : h ∈ H) :
    g • (h • a) ∈ actSupp G Ω K := by
  obtain ⟨k, hk, hkb⟩ := hbB
  have notB_of_A_moved {y : Ω} (hyA : y ∈ actSupp G Ω H) (hym : g • y ≠ y) : y ∉ actSupp G Ω K :=
    fun hyB ↦ hym (hfixAB y ⟨hyA, hyB⟩)
  have ha_notB : a ∉ actSupp G Ω K := notB_of_A_moved ha hmov
  have hc_mov : g • ((g ^ 2) • a) ≠ (g ^ 2) • a := by
    intro hfc
    rw [← mul_smul, ← pow_succ'] at hfc
    exact cycle_pts_distinct h5 hmov (i := ⟨3, by decide⟩) (j := ⟨2, by decide⟩) (by decide) hfc
  have hc_notB : (g ^ 2) • a ∉ actSupp G Ω K := notB_of_A_moved hc hc_mov
  let c := (g ^ 2) • a
  let d := (g ^ 3) • a
  let e := (g ^ 4) • a
  have hor_mov : g • (k⁻¹ • e) ≠ k⁻¹ • e ∨ g • (k • d) ≠ k • d := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    rcases hboth with ⟨hfe, hfd⟩
    have w1 : (g ^ 2 * k⁻¹) • a = c := by
      rw [mul_smul, fix_of_not_mem_actSupp ha_notB (K.inv_mem hk)]
    have w2 : (g ^ 2 * k⁻¹) • c = e := by
      dsimp [c, e]
      rw [mul_smul, fix_of_not_mem_actSupp hc_notB (K.inv_mem hk), ← mul_smul, ← pow_add]
    have w3 : (g ^ 2 * k⁻¹) • e = k⁻¹ • e := by
      rw [mul_smul, sq, mul_smul, hfe, hfe]
    have w4 := four_steps_eq_inv h5 (g ^ 2 * k⁻¹) a c e (k⁻¹ • e) w1 w2 w3
    rw [mul_smul] at w4
    have winv : (g ^ 2 * k⁻¹)⁻¹ • a = k • d := by
      rw [mul_inv_rev, inv_inv, pow_two_inv_five h5 g, mul_smul]
    have hstep := w4.trans winv
    have hkd_g2 : (g ^ 2) • (k • d) = k • d := by rw [sq, mul_smul, hfd, hfd]
    rw [← hkd_g2] at hstep
    have hk2 : k⁻¹ • (k⁻¹ • e) = k • d := MulAction.injective (g ^ 2) hstep
    have hd_eq : (k ^ 2) • e = d := by
      have he_k3 : e = (k ^ 3) • d := by
        have t1 := congrArg (k • ·) (congrArg (k • ·) hk2)
        have pk3 : k * k * k = k ^ 3 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
        rwa [smul_inv_smul, smul_inv_smul, ← mul_smul, ← mul_smul, pk3] at t1
      rw [he_k3, ← mul_smul, ← pow_add, h5 k, one_smul]
    let u := g ^ 2 * k ^ 2
    have z1 : u • a = c := by
      dsimp [u]; rw [mul_smul, fix_of_not_mem_actSupp ha_notB (K.pow_mem hk 2)]
    have z2 : u • c = e := by
      dsimp [u, c, e]
      rw [mul_smul, fix_of_not_mem_actSupp hc_notB (K.pow_mem hk 2), ← mul_smul, ← pow_add]
    have z3 : u • e = a := by
      dsimp [u]; rw [mul_smul, hd_eq]; dsimp [d]; rw [← mul_smul, ← pow_add, h5 g, one_smul]
    have hz3 : (u ^ 3) • a = a := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq, mul_smul u (u * u), mul_smul u u, z1, z2,
        z3]
    have hz1 := (pow_unit_fixed_iff h5 u (by decide) (by decide) a).mp hz3
    rw [z1] at hz1
    have hz1' : (g ^ (⟨2, by decide⟩ : Fin 5).1) • a = (g ^ (⟨0, by decide⟩ : Fin 5).1) • a := by
      simpa [c] using hz1
    exact cycle_pts_distinct h5 hmov (by decide) hz1'
  have main_equiv : ∀ h' ∈ H,
      (k • (g • (h' • a)) = g • (h' • a) ↔ (g ^ 4) • (k⁻¹ • e) = k • d) := by
    intro h' hh'
    have hh'a_notB : h' • a ∉ actSupp G Ω K :=
      notB_of_A_moved (actSupp_smul_mem ha hh') (two_pos_la_moved h5 H hmov hb hd he hh')
    have hh'c_mov : g • (h'⁻¹ • c) ≠ h'⁻¹ • c := by
      dsimp [c]; rw [← two_pos_g2_eq h5 H g a hb hd he hh']
      intro hfc
      have h1 : (g ^ 3) • (h' • a) = (g ^ 2) • (h' • a) := by
        simpa only [pow_succ', mul_smul] using hfc
      exact cycle_pts_distinct h5 (two_pos_la_moved h5 H hmov hb hd he hh')
        (i := ⟨3, by decide⟩) (j := ⟨2, by decide⟩) (by decide) h1
    have hh'c_notB : h'⁻¹ • c ∉ actSupp G Ω K :=
      notB_of_A_moved (actSupp_smul_mem hc (H.inv_mem hh')) hh'c_mov
    have hxi_fix : h' • (g • (h' • a)) = g • (h' • a) :=
      two_pos_xi_fix h5 H g a hb hd he hh'
    rcases hor_mov with hmov_e | hmov_d
    · have hke_notA : k⁻¹ • e ∉ actSupp G Ω H := by
        by_cases heq : k⁻¹ • e = e
        · rwa [heq]
        · have heB : e ∈ actSupp G Ω K := ⟨k⁻¹, K.inv_mem hk, heq⟩
          have hkeB : k⁻¹ • e ∈ actSupp G Ω K := actSupp_smul_mem heB (K.inv_mem hk)
          exact fun hkeA ↦ hmov_e (hfixAB _ ⟨hkeA, hkeB⟩)
      let D := k * h'
      have hDa : D • a = h' • a := by
        dsimp [D]; rw [mul_smul, fix_of_not_mem_actSupp hh'a_notB hk]
      have hDc : D⁻¹ • c = h'⁻¹ • c := by
        have di : D⁻¹ = h'⁻¹ * k⁻¹ := by dsimp [D]; group
        rw [di, mul_smul, fix_of_not_mem_actSupp hc_notB (K.inv_mem hk)]
      have hDe : D⁻¹ • e = k⁻¹ • e := by
        have di : D⁻¹ = h'⁻¹ * k⁻¹ := by dsimp [D]; group
        rw [di, mul_smul, fix_of_not_mem_actSupp hke_notA (H.inv_mem hh')]
      have hDd : D • d = k • d := by
        dsimp [D]; rw [mul_smul, fix_of_not_mem_actSupp hd hh']
      have hDg5 : (D * g * D * g * D) • a = (g⁻¹ * D⁻¹ * g⁻¹ * D⁻¹ * g⁻¹) • a := by
        have hid : D * g * D * g * D = g⁻¹ * D⁻¹ * g⁻¹ * D⁻¹ * g⁻¹ := by
          apply mul_right_cancel (b := g * (D * g) * (D * g))
          have p5 : D * g * D * g * D * (g * (D * g) * (D * g)) = (D * g) ^ 5 := by
            rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', show (4 : ℕ) = 3 + 1 from rfl, pow_succ',
              show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
            group
          rw [p5, h5 (D * g)]
          group
        rw [hid]
      have hlhs : (D * g * D * g * D) • a = c ↔ k • (g • (h' • a)) = g • (h' • a) := by
        have step1 : (D * g * D * g * D) • a = D • (g • (D • (g • (h' • a)))) := by
          calc (D * g * D * g * D) • a
              = (D * (g * (D * (g * D)))) • a := by simp only [mul_assoc]
            _ = D • ((g * (D * (g * D))) • a) := mul_smul D _ a
            _ = D • (g • ((D * (g * D)) • a)) := by rw [mul_smul g _ a]
            _ = D • (g • (D • ((g * D) • a))) := by rw [mul_smul D _ a]
            _ = D • (g • (D • (g • (D • a)))) := by rw [mul_smul g D a]
            _ = D • (g • (D • (g • (h' • a)))) := by rw [hDa]
        rw [step1]
        have hDc_inv : ∀ y, D • y = c ↔ y = h'⁻¹ • c := fun y ↦
          ⟨fun hy ↦ by rw [← hDc, ← hy, inv_smul_smul],
           fun hy ↦ by rw [hy, ← hDc, smul_inv_smul]⟩
        rw [hDc_inv]
        have hgc : h'⁻¹ • c = g • (g • (h' • a)) := by
          dsimp [c]; rw [← two_pos_g2_eq h5 H g a hb hd he hh', sq, mul_smul]
        rw [hgc, (MulAction.injective g).eq_iff]
        dsimp [D]; rw [mul_smul, hxi_fix]
      have hrhs : (g⁻¹ * D⁻¹ * g⁻¹ * D⁻¹ * g⁻¹) • a = c ↔ (g ^ 4) • (k⁻¹ • e) = k • d := by
        have hga : g⁻¹ • a = e := by rw [pow_inv_five h5 g]
        have step1 : (g⁻¹ * D⁻¹ * g⁻¹ * D⁻¹ * g⁻¹) • a =
            g⁻¹ • (D⁻¹ • (g⁻¹ • (k⁻¹ • e))) := by
          rw [mul_assoc, mul_assoc, mul_assoc, mul_smul, mul_smul, mul_smul, mul_smul, hga, hDe]
        rw [step1]
        have h1 : ∀ y, g⁻¹ • y = c ↔ y = d := fun y ↦
          ⟨fun hy ↦ by rw [← smul_inv_smul g y, hy]; dsimp [c, d]; rw [← mul_smul, ← pow_succ'],
           fun hy ↦ by rw [hy]; dsimp [c, d]; rw [pow_succ', mul_smul, inv_smul_smul]⟩
        have h2 : ∀ y, D⁻¹ • y = d ↔ y = k • d := fun y ↦
          ⟨fun hy ↦ by rw [← hDd, ← hy, smul_inv_smul],
           fun hy ↦ by rw [hy, ← hDd, inv_smul_smul]⟩
        rw [h1, h2, pow_inv_five h5 g]
      exact hlhs.symm.trans (hDg5 ▸ hrhs)
    · have hkd_notA : k • d ∉ actSupp G Ω H := by
        by_cases heq : k • d = d
        · rwa [heq]
        · have hdB : d ∈ actSupp G Ω K := ⟨k, hk, heq⟩
          have hkdB : k • d ∈ actSupp G Ω K := actSupp_smul_mem hdB hk
          exact fun hkdA ↦ hmov_d (hfixAB _ ⟨hkdA, hkdB⟩)
      let D := h' * k
      have hDa : D • a = h' • a := by
        dsimp [D]; rw [mul_smul, fix_of_not_mem_actSupp ha_notB hk]
      have hDc : D⁻¹ • c = h'⁻¹ • c := by
        have di : D⁻¹ = k⁻¹ * h'⁻¹ := by dsimp [D]; group
        rw [di, mul_smul, fix_of_not_mem_actSupp hh'c_notB (K.inv_mem hk)]
      have hDe : D⁻¹ • e = k⁻¹ • e := by
        have di : D⁻¹ = k⁻¹ * h'⁻¹ := by dsimp [D]; group
        rw [di, mul_smul, fix_of_not_mem_actSupp he (H.inv_mem hh')]
      have hDd : D • d = k • d := by
        dsimp [D]; rw [mul_smul, fix_of_not_mem_actSupp hkd_notA hh']
      have hDg5 : (D * g * D * g * D) • a = (g⁻¹ * D⁻¹ * g⁻¹ * D⁻¹ * g⁻¹) • a := by
        have hid : D * g * D * g * D = g⁻¹ * D⁻¹ * g⁻¹ * D⁻¹ * g⁻¹ := by
          apply mul_right_cancel (b := g * (D * g) * (D * g))
          have p5 : D * g * D * g * D * (g * (D * g) * (D * g)) = (D * g) ^ 5 := by
            rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', show (4 : ℕ) = 3 + 1 from rfl, pow_succ',
              show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
            group
          rw [p5, h5 (D * g)]
          group
        rw [hid]
      have hlhs : (D * g * D * g * D) • a = c ↔ k • (g • (h' • a)) = g • (h' • a) := by
        have step1 : (D * g * D * g * D) • a = D • (g • (D • (g • (h' • a)))) := by
          calc (D * g * D * g * D) • a
              = (D * (g * (D * (g * D)))) • a := by simp only [mul_assoc]
            _ = D • ((g * (D * (g * D))) • a) := mul_smul D _ a
            _ = D • (g • ((D * (g * D)) • a)) := by rw [mul_smul g _ a]
            _ = D • (g • (D • ((g * D) • a))) := by rw [mul_smul D _ a]
            _ = D • (g • (D • (g • (D • a)))) := by rw [mul_smul g D a]
            _ = D • (g • (D • (g • (h' • a)))) := by rw [hDa]
        rw [step1]
        have hDc_inv : ∀ y, D • y = c ↔ y = h'⁻¹ • c := fun y ↦
          ⟨fun hy ↦ by rw [← hDc, ← hy, inv_smul_smul],
           fun hy ↦ by rw [hy, ← hDc, smul_inv_smul]⟩
        rw [hDc_inv]
        have hgc : h'⁻¹ • c = g • (g • (h' • a)) := by
          dsimp [c]; rw [← two_pos_g2_eq h5 H g a hb hd he hh', sq, mul_smul]
        rw [hgc, (MulAction.injective g).eq_iff]
        dsimp [D]; rw [mul_smul]
        refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1, hxi_fix]⟩
        have h2 := congrArg (h'⁻¹ • ·) h1
        rw [inv_smul_smul] at h2
        have hxi_inv : h'⁻¹ • (g • (h' • a)) = g • (h' • a) := by
          have t := congrArg (h'⁻¹ • ·) hxi_fix
          rwa [inv_smul_smul, eq_comm] at t
        exact h2.trans hxi_inv
      have hrhs : (g⁻¹ * D⁻¹ * g⁻¹ * D⁻¹ * g⁻¹) • a = c ↔ (g ^ 4) • (k⁻¹ • e) = k • d := by
        have hga : g⁻¹ • a = e := by rw [pow_inv_five h5 g]
        have step1 : (g⁻¹ * D⁻¹ * g⁻¹ * D⁻¹ * g⁻¹) • a =
            g⁻¹ • (D⁻¹ • (g⁻¹ • (k⁻¹ • e))) := by
          rw [mul_assoc, mul_assoc, mul_assoc, mul_smul, mul_smul, mul_smul, mul_smul, hga, hDe]
        rw [step1]
        have h1 : ∀ y, g⁻¹ • y = c ↔ y = d := fun y ↦
          ⟨fun hy ↦ by rw [← smul_inv_smul g y, hy]; dsimp [c, d]; rw [← mul_smul, ← pow_succ'],
           fun hy ↦ by rw [hy]; dsimp [c, d]; rw [pow_succ', mul_smul, inv_smul_smul]⟩
        have h2 : ∀ y, D⁻¹ • y = d ↔ y = k • d := fun y ↦
          ⟨fun hy ↦ by rw [← hDd, ← hy, smul_inv_smul],
           fun hy ↦ by rw [hy, ← hDd, inv_smul_smul]⟩
        rw [h1, h2, pow_inv_five h5 g]
      exact hlhs.symm.trans (hDg5 ▸ hrhs)
  have h1_fail : ¬ ((g ^ 4) • (k⁻¹ • e) = k • d) := by
    intro hr
    have hl := (main_equiv 1 H.one_mem).mpr hr
    rw [one_smul] at hl
    exact hkb hl
  exact ⟨k, hk, fun hkh ↦ h1_fail ((main_equiv h hh).mp hkh)⟩

private lemma exclude_two_positions_perfect (h5 : IsExponentFive G) (H K : Subgroup G)
    (hperf : ⁅H, H⁆ = H) {g : G} {a : Ω}
    (hfixAB : ∀ x ∈ actSupp G Ω H ∩ actSupp G Ω K, g • x = x)
    (hmov : g • a ≠ a)
    (ha : a ∈ actSupp G Ω H) (hc : (g ^ 2) • a ∈ actSupp G Ω H)
    (hb : g • a ∉ actSupp G Ω H) (hd : (g ^ 3) • a ∉ actSupp G Ω H)
    (he : (g ^ 4) • a ∉ actSupp G Ω H)
    (hmeetB : ∃ j : Fin 5, (g ^ j.1) • a ∈ actSupp G Ω K) : False := by
  have notA_of_B_moved {y : Ω} (hyB : y ∈ actSupp G Ω K) (hym : g • y ≠ y) : y ∉ actSupp G Ω H :=
    fun hyA ↦ hym (hfixAB y ⟨hyA, hyB⟩)
  have notB_of_A_moved {y : Ω} (hyA : y ∈ actSupp G Ω H) (hym : g • y ≠ y) : y ∉ actSupp G Ω K :=
    fun hyB ↦ hym (hfixAB y ⟨hyA, hyB⟩)
  have orb_mov (l : G) (hl : l ∈ H) (i : ℕ) : g • ((g ^ i) • (l • a)) ≠ (g ^ i) • (l • a) := by
    intro hf
    rw [← mul_smul, ← pow_succ', pow_succ, mul_smul] at hf
    exact two_pos_la_moved h5 H hmov hb hd he hl (MulAction.injective (g ^ i) hf)
  by_cases hbB : g • a ∈ actSupp G Ω K
  · have hxiB : ∀ h ∈ H, g • (h • a) ∈ actSupp G Ω K :=
      fun h hh ↦ colored_midpoint_xi_mem h5 H K hfixAB hmov ha hc hb hd he hbB hh
    have hxi_notA : ∀ h ∈ H, g • (h • a) ∉ actSupp G Ω H :=
      fun h hh ↦ notA_of_B_moved (hxiB h hh) (by simpa using orb_mov h hh 1)
    have hrho_notA_of_sigma_notA : ∀ l ∈ H, (g ^ 4) • (l • a) ∉ actSupp G Ω H →
        (g ^ 3) • (l • a) ∉ actSupp G Ω H := by
      intro l hl hsig_notA hrhoA
      have step_conj : ∀ {m : G}, m ∈ H → (g ^ 4) • (m • a) ∉ actSupp G Ω H →
          ∀ {h : G}, h ∈ H → (g ^ 3) • ((h * m * h⁻¹) • a) = h⁻¹ • ((g ^ 3) • (m • a)) := by
        intro m hm hsm h hh
        have u1 : (g * h) • (m • a) = g • ((h * m) • a) := by rw [mul_smul, mul_smul]
        have u2 : (g * h) • (g • ((h * m) • a)) = (h * m)⁻¹ • ((g ^ 2) • a) := by
          rw [mul_smul, fix_of_not_mem_actSupp (hxi_notA (h * m) (H.mul_mem hh hm)) hh,
            ← mul_smul, ← sq, two_pos_g2_eq h5 H g a hb hd he (H.mul_mem hh hm)]
        have u3 : (g * h) • ((h * m)⁻¹ • ((g ^ 2) • a)) = (g ^ 3) • ((h * m * h⁻¹) • a) := by
          have hconj : h * (h * m)⁻¹ = (h * m * h⁻¹)⁻¹ := by group
          rw [mul_smul g h, ← mul_smul h (h * m)⁻¹, hconj,
            ← two_pos_g2_eq h5 H g a hb hd he (H.mul_mem (H.mul_mem hh hm) (H.inv_mem hh)),
            ← mul_smul g (g ^ 2), ← pow_succ']
        have u_3 := three_steps_eq_inv_two h5 (g * h) (m • a) (g • ((h * m) • a))
          ((h * m)⁻¹ • ((g ^ 2) • a)) u1 u2
        rw [u3] at u_3
        have uinv1 : (g * h)⁻¹ • (m • a) = (g ^ 4) • (m • a) := by
          rw [mul_inv_rev, pow_inv_five h5 g, mul_smul, fix_of_not_mem_actSupp hsm (H.inv_mem hh)]
        have uinv2 : (g * h)⁻¹ • ((g ^ 4) • (m • a)) = h⁻¹ • ((g ^ 3) • (m • a)) := by
          rw [mul_inv_rev, pow_inv_five h5 g, mul_smul h⁻¹ (g ^ 4), ← mul_smul (g ^ 4) (g ^ 4),
            ← pow_add, ← smul_mod_five h5 g (4 + 4)]
        rw [uinv1, uinv2] at u_3
        exact u_3
      have all_conj_sig_notA : ∀ h ∈ H, (g ^ 4) • ((h * l * h⁻¹) • a) ∉ actSupp G Ω H := by
        intro h hh hsig_h
        have hrho_h : (g ^ 3) • ((h * l * h⁻¹) • a) ∈ actSupp G Ω H := by
          rw [step_conj hl hsig_notA hh]
          exact actSupp_smul_mem hrhoA (H.inv_mem hh)
        let m := h * l * h⁻¹
        have hm : m ∈ H := H.mul_mem (H.mul_mem hh hl) (H.inv_mem hh)
        have b0 : m • a ∉ actSupp G Ω K :=
          notB_of_A_moved (actSupp_smul_mem ha hm) (two_pos_la_moved h5 H hmov hb hd he hm)
        have b2 : (g ^ 2) • (m • a) ∉ actSupp G Ω K := by
          have h2A : (g ^ 2) • (m • a) ∈ actSupp G Ω H := by
            rw [two_pos_g2_eq h5 H g a hb hd he hm]
            exact actSupp_smul_mem hc (H.inv_mem hm)
          exact notB_of_A_moved h2A (orb_mov m hm 2)
        have b3 : (g ^ 3) • (m • a) ∉ actSupp G Ω K := notB_of_A_moved hrho_h (orb_mov m hm 3)
        have b4 : (g ^ 4) • (m • a) ∉ actSupp G Ω K := notB_of_A_moved hsig_h (orb_mov m hm 4)
        exact no_singleton_at_index h5 K g (m • a) ⟨1, by decide⟩ (by simpa using hxiB m hm)
          (fun j hj ↦ by
            fin_cases j
            · simpa using b0
            · exact (hj rfl).elim
            · exact b2
            · exact b3
            · exact b4)
      have hcomm_fix : ∀ h ∈ H, ∀ j ∈ H,
          (h * j * h⁻¹ * j⁻¹) • ((g ^ 3) • (l • a)) = (g ^ 3) • (l • a) := by
        intro h hh j hj
        have e1 := step_conj hl hsig_notA (H.mul_mem hj hh)
        have e2 := step_conj (H.mul_mem (H.mul_mem hh hl) (H.inv_mem hh))
          (all_conj_sig_notA h hh) hj
        have hmul_conj : j * (h * l * h⁻¹) * j⁻¹ = (j * h) * l * (j * h)⁻¹ := by group
        rw [hmul_conj, step_conj hl hsig_notA hh] at e2
        exact smul_comm_fix_of_inv_eq (e1.symm.trans e2)
      exact not_mem_actSupp_of_commutators_fix hperf hcomm_fix hrhoA
    have hboth_notA : ∀ l ∈ H,
        (g ^ 3) • (l • a) ∉ actSupp G Ω H ∧ (g ^ 4) • (l • a) ∉ actSupp G Ω H := by
      intro l hl
      have not_both : ¬ ((g ^ 3) • (l • a) ∈ actSupp G Ω H ∧
          (g ^ 4) • (l • a) ∈ actSupp G Ω H) := by
        rintro ⟨hrA, hsA⟩
        have b0 : l • a ∉ actSupp G Ω K :=
          notB_of_A_moved (actSupp_smul_mem ha hl) (two_pos_la_moved h5 H hmov hb hd he hl)
        have b2 : (g ^ 2) • (l • a) ∉ actSupp G Ω K := by
          have h2A : (g ^ 2) • (l • a) ∈ actSupp G Ω H := by
            rw [two_pos_g2_eq h5 H g a hb hd he hl]
            exact actSupp_smul_mem hc (H.inv_mem hl)
          exact notB_of_A_moved h2A (orb_mov l hl 2)
        have b3 : (g ^ 3) • (l • a) ∉ actSupp G Ω K := notB_of_A_moved hrA (orb_mov l hl 3)
        have b4 : (g ^ 4) • (l • a) ∉ actSupp G Ω K := notB_of_A_moved hsA (orb_mov l hl 4)
        exact no_singleton_at_index h5 K g (l • a) ⟨1, by decide⟩ (by simpa using hxiB l hl)
          (fun j hj ↦ by
            fin_cases j
            · simpa using b0
            · exact (hj rfl).elim
            · exact b2
            · exact b3
            · exact b4)
      have hrho : (g ^ 3) • (l • a) ∉ actSupp G Ω H := fun hrA ↦
        hrho_notA_of_sigma_notA l hl (fun hsA ↦ not_both ⟨hrA, hsA⟩) hrA
      refine ⟨hrho, fun hsA ↦ ?_⟩
      let g' := g ^ 4
      let a' := (g ^ 2) • a
      have hg'mov : g' • a' ≠ a' :=
        fun hf ↦ cycle_pts_distinct h5 hmov (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩)
          (by decide) (by simpa [g', a', ← mul_smul, ← pow_add, ← smul_mod_five h5 g 6] using hf)
      have hfix' : ∀ x ∈ actSupp G Ω H ∩ actSupp G Ω K, g' • x = x :=
        fun x hx ↦ (pow_unit_fixed_iff h5 g (by decide) (by decide) x).mpr (hfixAB x hx)
      have ha' : a' ∈ actSupp G Ω H := hc
      have hc' : (g' ^ 2) • a' ∈ actSupp G Ω H := by
        simpa [g', a', ← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g 10] using ha
      have hb' : g' • a' ∉ actSupp G Ω H := by
        simpa [g', a', ← mul_smul, ← pow_add, ← smul_mod_five h5 g 6] using hb
      have hd' : (g' ^ 3) • a' ∉ actSupp G Ω H := by
        simpa [g', a', ← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g 14] using he
      have he' : (g' ^ 4) • a' ∉ actSupp G Ω H := by
        simpa [g', a', ← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g 18] using hd
      have hb'B : g' • a' ∈ actSupp G Ω K := by
        simpa [g', a', ← mul_smul, ← pow_add, ← smul_mod_five h5 g 6] using hbB
      have hxi'B : ∀ h ∈ H, g' • (h • a') ∈ actSupp G Ω K :=
        fun h hh ↦ colored_midpoint_xi_mem h5 H K hfix' hg'mov ha' hc' hb' hd' he' hb'B hh
      have hxi'_notA : ∀ h ∈ H, g' • (h • a') ∉ actSupp G Ω H := by
        intro h hh
        have hm' : g' • (g' • (h • a')) ≠ g' • (h • a') :=
          fun hf ↦ two_pos_la_moved h5 H hg'mov hb' hd' he' hh (MulAction.injective g' hf)
        exact notA_of_B_moved (hxi'B h hh)
          (fun hfg ↦ hm' ((pow_unit_fixed_iff h5 g (by decide) (by decide) _).mpr hfg))
      have h_id3 : ∀ m ∈ H, (g' ^ 3) • (m⁻¹ • a') = (g ^ 4) • (m • a) := by
        intro m hm
        dsimp [a', g']
        rw [← two_pos_g2_eq h5 H g a hb hd he hm, ← mul_smul, ← pow_mul, ← pow_add,
          ← smul_mod_five h5 g 14]
      have h_id4 : ∀ m ∈ H, (g' ^ 4) • (m⁻¹ • a') = (g ^ 3) • (m • a) := by
        intro m hm
        dsimp [a', g']
        rw [← two_pos_g2_eq h5 H g a hb hd he hm, ← mul_smul, ← pow_mul, ← pow_add,
          ← smul_mod_five h5 g 18]
      have step_conj' : ∀ {m : G}, m ∈ H → (g' ^ 4) • (m • a') ∉ actSupp G Ω H →
          ∀ {h : G}, h ∈ H → (g' ^ 3) • ((h * m * h⁻¹) • a') = h⁻¹ • ((g' ^ 3) • (m • a')) := by
        intro m hm hsm h hh
        have u1 : (g' * h) • (m • a') = g' • ((h * m) • a') := by rw [mul_smul, mul_smul]
        have u2 : (g' * h) • (g' • ((h * m) • a')) = (h * m)⁻¹ • ((g' ^ 2) • a') := by
          rw [mul_smul, fix_of_not_mem_actSupp (hxi'_notA (h * m) (H.mul_mem hh hm)) hh,
            ← mul_smul, ← sq, two_pos_g2_eq h5 H g' a' hb' hd' he' (H.mul_mem hh hm)]
        have u3 : (g' * h) • ((h * m)⁻¹ • ((g' ^ 2) • a')) = (g' ^ 3) • ((h * m * h⁻¹) • a') := by
          have hconj : h * (h * m)⁻¹ = (h * m * h⁻¹)⁻¹ := by group
          rw [mul_smul g' h, ← mul_smul h (h * m)⁻¹, hconj,
            ← two_pos_g2_eq h5 H g' a' hb' hd' he' (H.mul_mem (H.mul_mem hh hm) (H.inv_mem hh)),
            ← mul_smul g' (g' ^ 2), ← pow_succ']
        have u_3 := three_steps_eq_inv_two h5 (g' * h) (m • a') (g' • ((h * m) • a'))
          ((h * m)⁻¹ • ((g' ^ 2) • a')) u1 u2
        rw [u3] at u_3
        have uinv1 : (g' * h)⁻¹ • (m • a') = (g' ^ 4) • (m • a') := by
          rw [mul_inv_rev, pow_inv_five h5 g', mul_smul,
            fix_of_not_mem_actSupp hsm (H.inv_mem hh)]
        have uinv2 : (g' * h)⁻¹ • ((g' ^ 4) • (m • a')) = h⁻¹ • ((g' ^ 3) • (m • a')) := by
          rw [mul_inv_rev, pow_inv_five h5 g', mul_smul h⁻¹ (g' ^ 4), ← mul_smul (g' ^ 4) (g' ^ 4),
            ← pow_add, ← smul_mod_five h5 g' (4 + 4)]
        rw [uinv1, uinv2] at u_3
        exact u_3
      have hrho'_A : (g' ^ 3) • (l⁻¹ • a') ∈ actSupp G Ω H := by rwa [h_id3 l hl]
      have hsig'_notA : (g' ^ 4) • (l⁻¹ • a') ∉ actSupp G Ω H := by rwa [h_id4 l hl]
      have all_sig'_notA : ∀ h ∈ H, (g' ^ 4) • ((h * l⁻¹ * h⁻¹) • a') ∉ actSupp G Ω H := by
        intro h hh hA'
        have heq_inv : h * l⁻¹ * h⁻¹ = (h * l * h⁻¹)⁻¹ := by group
        have hrho_h' : (g' ^ 3) • ((h * l⁻¹ * h⁻¹) • a') ∈ actSupp G Ω H := by
          rw [step_conj' (H.inv_mem hl) hsig'_notA hh]
          exact actSupp_smul_mem hrho'_A (H.inv_mem hh)
        let m := h * l * h⁻¹
        have hm : m ∈ H := H.mul_mem (H.mul_mem hh hl) (H.inv_mem hh)
        rw [heq_inv, h_id4 m hm] at hA'
        rw [heq_inv, h_id3 m hm] at hrho_h'
        have b0 : m • a ∉ actSupp G Ω K :=
          notB_of_A_moved (actSupp_smul_mem ha hm) (two_pos_la_moved h5 H hmov hb hd he hm)
        have b2 : (g ^ 2) • (m • a) ∉ actSupp G Ω K := by
          have h2A : (g ^ 2) • (m • a) ∈ actSupp G Ω H := by
            rw [two_pos_g2_eq h5 H g a hb hd he hm]
            exact actSupp_smul_mem hc (H.inv_mem hm)
          exact notB_of_A_moved h2A (orb_mov m hm 2)
        have b3 : (g ^ 3) • (m • a) ∉ actSupp G Ω K := notB_of_A_moved hA' (orb_mov m hm 3)
        have b4 : (g ^ 4) • (m • a) ∉ actSupp G Ω K := notB_of_A_moved hrho_h' (orb_mov m hm 4)
        exact no_singleton_at_index h5 K g (m • a) ⟨1, by decide⟩ (by simpa using hxiB m hm)
          (fun j hj ↦ by
            fin_cases j
            · simpa using b0
            · exact (hj rfl).elim
            · exact b2
            · exact b3
            · exact b4)
      have hcomm_fix' : ∀ h ∈ H, ∀ j ∈ H,
          (h * j * h⁻¹ * j⁻¹) • ((g' ^ 3) • (l⁻¹ • a')) = (g' ^ 3) • (l⁻¹ • a') := by
        intro h hh j hj
        have e1 := step_conj' (H.inv_mem hl) hsig'_notA (H.mul_mem hj hh)
        have e2 := step_conj' (H.mul_mem (H.mul_mem hh (H.inv_mem hl)) (H.inv_mem hh))
          (all_sig'_notA h hh) hj
        have hmul_conj : j * (h * l⁻¹ * h⁻¹) * j⁻¹ = (j * h) * l⁻¹ * (j * h)⁻¹ := by group
        rw [hmul_conj, step_conj' (H.inv_mem hl) hsig'_notA hh] at e2
        exact smul_comm_fix_of_inv_eq (e1.symm.trans e2)
      exact not_mem_actSupp_of_commutators_fix hperf hcomm_fix' hrho'_A
    have hcomm_c : ∀ h ∈ H, ∀ l ∈ H, (h * l * h⁻¹ * l⁻¹) • ((g ^ 2) • a) = (g ^ 2) • a := by
      intro h hh l hl
      have e1 := two_pos_g2_eq h5 H g (h • a) (hxi_notA h hh) (hboth_notA h hh).1
        (hboth_notA h hh).2 hl
      rw [two_pos_g2_eq h5 H g a hb hd he hh] at e1
      have e2 := two_pos_g2_eq h5 H g a hb hd he (H.mul_mem hl hh)
      rw [mul_smul] at e2
      exact smul_comm_fix_of_inv_eq (e2.symm.trans e1)
    exact not_mem_actSupp_of_commutators_fix hperf hcomm_c hc
  · have ha_notB : a ∉ actSupp G Ω K := notB_of_A_moved ha hmov
    have hc_mov : g • ((g ^ 2) • a) ≠ (g ^ 2) • a := by
      intro hfc; rw [← mul_smul, ← pow_succ'] at hfc
      exact cycle_pts_distinct h5 hmov (i := ⟨3, by decide⟩) (j := ⟨2, by decide⟩) (by decide) hfc
    have hc_notB : (g ^ 2) • a ∉ actSupp G Ω K := notB_of_A_moved hc hc_mov
    obtain ⟨j₀, hj₀⟩ := hmeetB
    have hdB : (g ^ 3) • a ∈ actSupp G Ω K := by
      by_contra hd_notB
      have he_only : j₀ = ⟨4, by decide⟩ := by
        fin_cases j₀
        · exact (ha_notB (by simpa using hj₀)).elim
        · exact (hbB (by simpa using hj₀)).elim
        · exact (hc_notB hj₀).elim
        · exact (hd_notB hj₀).elim
        · rfl
      subst he_only
      exact no_singleton_at_index h5 K g a ⟨4, by decide⟩ hj₀ (fun j hj ↦ by
        fin_cases j
        · simpa using ha_notB
        · simpa using hbB
        · exact hc_notB
        · exact hd_notB
        · exact (hj rfl).elim)
    have heB : (g ^ 4) • a ∈ actSupp G Ω K := by
      by_contra he_notB
      have hd_only : j₀ = ⟨3, by decide⟩ := by
        fin_cases j₀
        · exact (ha_notB (by simpa using hj₀)).elim
        · exact (hbB (by simpa using hj₀)).elim
        · exact (hc_notB hj₀).elim
        · rfl
        · exact (he_notB hj₀).elim
      subst hd_only
      exact no_singleton_at_index h5 K g a ⟨3, by decide⟩ hj₀ (fun j hj ↦ by
        fin_cases j
        · simpa using ha_notB
        · simpa using hbB
        · exact hc_notB
        · exact (hj rfl).elim
        · exact he_notB)
    have hrhoB : ∀ h ∈ H, (g ^ 3) • (h • a) ∈ actSupp G Ω K := by
      intro h hh
      let e := (g ^ 4) • a
      have ge : g⁻¹ • e = (g ^ 3) • a := by
        dsimp [e]; rw [pow_inv_five h5 g, ← mul_smul, ← pow_add, ← smul_mod_five h5 g (4 + 4)]
      have m1 : (g ^ 2 * h * g⁻¹) • e = a := by
        rw [mul_smul, mul_smul, ge, fix_of_not_mem_actSupp hd hh, ← mul_smul, ← pow_add, h5 g,
          one_smul]
      have m2 : (g ^ 2 * h * g⁻¹) • a = g • a := by
        rw [mul_smul, mul_smul, pow_inv_five h5 g, fix_of_not_mem_actSupp he hh, ← mul_smul,
          ← pow_add, ← smul_mod_five h5 g 6]; simp
      have m3 : (g ^ 2 * h * g⁻¹) • (g • a) = h⁻¹ • ((g ^ 2) • a) := by
        rw [mul_smul, mul_smul, inv_smul_smul, two_pos_g2_eq h5 H g a hb hd he hh]
      have m4 : (g ^ 2 * h * g⁻¹) • (h⁻¹ • ((g ^ 2) • a)) = (g ^ 3) • (h • a) := by
        have hc1 : g⁻¹ • (h⁻¹ • ((g ^ 2) • a)) = g • (h • a) := by
          rw [← two_pos_g2_eq h5 H g a hb hd he hh, sq, mul_smul, inv_smul_smul]
        rw [mul_smul, mul_smul, hc1, two_pos_xi_fix h5 H g a hb hd he hh, ← mul_smul,
          ← pow_succ]
      by_contra hrho_notB
      have hhc_notB : h⁻¹ • ((g ^ 2) • a) ∉ actSupp G Ω K := by
        rw [← two_pos_g2_eq h5 H g a hb hd he hh]
        have h2A : (g ^ 2) • (h • a) ∈ actSupp G Ω H := by
          rw [two_pos_g2_eq h5 H g a hb hd he hh]
          exact actSupp_smul_mem hc (H.inv_mem hh)
        exact notB_of_A_moved h2A (orb_mov h hh 2)
      have p2 : ((g ^ 2 * h * g⁻¹) ^ 2) • e = g • a := by rw [sq, mul_smul, m1, m2]
      have p3 : ((g ^ 2 * h * g⁻¹) ^ 3) • e = h⁻¹ • ((g ^ 2) • a) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_smul, p2, m3]
      have p4 : ((g ^ 2 * h * g⁻¹) ^ 4) • e = (g ^ 3) • (h • a) := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', mul_smul, p3, m4]
      exact exponent_five_no_singleton_on_cycle h5 K (g ^ 2 * h * g⁻¹) e heB
        (by rwa [m1]) (by rwa [p2]) (by rwa [p3]) (by rwa [p4])
    have hsigB : ∀ h ∈ H, (g ^ 4) • (h • a) ∈ actSupp G Ω K := by
      intro h hh
      let g' := g ^ 4
      let a' := (g ^ 2) • a
      have hb' : g' • a' ∉ actSupp G Ω H := by
        simpa [g', a', ← mul_smul, ← pow_add, ← smul_mod_five h5 g 6] using hb
      have hd' : (g' ^ 3) • a' ∉ actSupp G Ω H := by
        simpa [g', a', ← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g 14] using he
      have he' : (g' ^ 4) • a' ∉ actSupp G Ω H := by
        simpa [g', a', ← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g 18] using hd
      let e' := (g' ^ 4) • a'
      have he'B : e' ∈ actSupp G Ω K := by
        simpa [e', g', a', ← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g 18] using hdB
      have ge' : g'⁻¹ • e' = (g' ^ 3) • a' := by
        dsimp [e']; rw [pow_inv_five h5 g', ← mul_smul, ← pow_add,
          ← smul_mod_five h5 g' (4 + 4)]
      have m1 : (g' ^ 2 * h⁻¹ * g'⁻¹) • e' = a' := by
        rw [mul_smul, mul_smul, ge', fix_of_not_mem_actSupp hd' (H.inv_mem hh), ← mul_smul,
          ← pow_add, h5 g', one_smul]
      have m2 : (g' ^ 2 * h⁻¹ * g'⁻¹) • a' = g' • a' := by
        rw [mul_smul, mul_smul, pow_inv_five h5 g', fix_of_not_mem_actSupp he' (H.inv_mem hh),
          ← mul_smul, ← pow_add, ← smul_mod_five h5 g' 6]; simp
      have m3 : (g' ^ 2 * h⁻¹ * g'⁻¹) • (g' • a') = h • ((g' ^ 2) • a') := by
        rw [mul_smul, mul_smul, inv_smul_smul,
          two_pos_g2_eq h5 H g' a' hb' hd' he' (H.inv_mem hh), inv_inv]
      have m4 : (g' ^ 2 * h⁻¹ * g'⁻¹) • (h • ((g' ^ 2) • a')) = (g ^ 4) • (h • a) := by
        have hc1 : g'⁻¹ • (h • ((g' ^ 2) • a')) = g' • (h⁻¹ • a') := by
          have t := two_pos_g2_eq h5 H g' a' hb' hd' he' (H.inv_mem hh)
          rw [inv_inv] at t
          rw [← t, sq, mul_smul, inv_smul_smul]
        rw [mul_smul, mul_smul, hc1, two_pos_xi_fix h5 H g' a' hb' hd' he' (H.inv_mem hh),
          ← mul_smul, ← pow_succ]
        dsimp [a', g']
        rw [← two_pos_g2_eq h5 H g a hb hd he hh, ← mul_smul, ← pow_mul, ← pow_add,
          ← smul_mod_five h5 g 14]
      by_contra hsig_notB
      have hb'_notB : g' • a' ∉ actSupp G Ω K := by
        simpa [g', a', ← mul_smul, ← pow_add, ← smul_mod_five h5 g 6] using hbB
      have hhc'_notB : h • ((g' ^ 2) • a') ∉ actSupp G Ω K := by
        have hga' : (g' ^ 2) • a' = a := by
          dsimp [g', a']; rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g 10]; simp
        rw [hga']
        exact notB_of_A_moved (actSupp_smul_mem ha hh) (two_pos_la_moved h5 H hmov hb hd he hh)
      have p2 : ((g' ^ 2 * h⁻¹ * g'⁻¹) ^ 2) • e' = g' • a' := by rw [sq, mul_smul, m1, m2]
      have p3 : ((g' ^ 2 * h⁻¹ * g'⁻¹) ^ 3) • e' = h • ((g' ^ 2) • a') := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_smul, p2, m3]
      have p4 : ((g' ^ 2 * h⁻¹ * g'⁻¹) ^ 4) • e' = (g ^ 4) • (h • a) := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', mul_smul, p3, m4]
      exact exponent_five_no_singleton_on_cycle h5 K (g' ^ 2 * h⁻¹ * g'⁻¹) e' he'B
        (by rwa [m1]) (by rwa [p2]) (by rwa [p3]) (by rwa [p4])
    have hrho_notA : ∀ h ∈ H, (g ^ 3) • (h • a) ∉ actSupp G Ω H :=
      fun h hh ↦ notA_of_B_moved (hrhoB h hh) (orb_mov h hh 3)
    have hsig_notA : ∀ h ∈ H, (g ^ 4) • (h • a) ∉ actSupp G Ω H :=
      fun h hh ↦ notA_of_B_moved (hsigB h hh) (orb_mov h hh 4)
    have hxi_conj : ∀ l ∈ H, ∀ h ∈ H, g • ((h * l * h⁻¹) • a) = h⁻¹ • (g • (l • a)) := by
      intro l hl h hh
      let m := h * l * h⁻¹
      have hm : m ∈ H := H.mul_mem (H.mul_mem hh hl) (H.inv_mem hh)
      have u1 : (g ^ 2 * h) • (l • a) = (h * l)⁻¹ • ((g ^ 2) • a) := by
        rw [mul_smul (g ^ 2) h, ← mul_smul h l, two_pos_g2_eq h5 H g a hb hd he (H.mul_mem hh hl)]
      have u2 : (g ^ 2 * h) • ((h * l)⁻¹ • ((g ^ 2) • a)) = (g ^ 4) • (m • a) := by
        have hconj : h * (h * l)⁻¹ = m⁻¹ := by dsimp [m]; group
        rw [mul_smul (g ^ 2) h, ← mul_smul h (h * l)⁻¹, hconj,
          ← two_pos_g2_eq h5 H g a hb hd he hm, ← mul_smul (g ^ 2) (g ^ 2), ← pow_add]
      have u3 : (g ^ 2 * h) • ((g ^ 4) • (m • a)) = g • (m • a) := by
        rw [mul_smul, fix_of_not_mem_actSupp (hsig_notA m hm) hh, ← mul_smul, ← pow_add,
          ← smul_mod_five h5 g 6]; simp
      have u4 := four_steps_eq_inv h5 (g ^ 2 * h) (l • a) ((h * l)⁻¹ • ((g ^ 2) • a))
        ((g ^ 4) • (m • a)) (g • (m • a)) u1 u2 u3
      rw [mul_smul] at u4
      have uinv : (g ^ 2 * h)⁻¹ • (l • a) = (g ^ 2) • (g • (l • a)) := by
        rw [mul_inv_rev, pow_two_inv_five h5 g, mul_smul,
          fix_of_not_mem_actSupp (hrho_notA l hl) (H.inv_mem hh), pow_succ g 2, mul_smul (g ^ 2) g]
      have heq := MulAction.injective (g ^ 2) (u4.trans uinv)
      have t := congrArg (h⁻¹ • ·) heq
      rwa [inv_smul_smul] at t
    have hxi_notA : ∀ l ∈ H, g • (l • a) ∉ actSupp G Ω H := by
      intro l hl
      refine not_mem_actSupp_of_commutators_fix hperf ?_
      intro h hh j hj
      have e1 := hxi_conj l hl (j * h) (H.mul_mem hj hh)
      have e2 := hxi_conj (h * l * h⁻¹) (H.mul_mem (H.mul_mem hh hl) (H.inv_mem hh)) j hj
      have hmul_conj : j * (h * l * h⁻¹) * j⁻¹ = (j * h) * l * (j * h)⁻¹ := by group
      rw [hmul_conj, hxi_conj l hl h hh] at e2
      exact smul_comm_fix_of_inv_eq (e1.symm.trans e2)
    have hcomm_c : ∀ h ∈ H, ∀ l ∈ H, (h * l * h⁻¹ * l⁻¹) • ((g ^ 2) • a) = (g ^ 2) • a := by
      intro h hh l hl
      have e1 := two_pos_g2_eq h5 H g (h • a) (hxi_notA h hh) (hrho_notA h hh) (hsig_notA h hh) hl
      rw [two_pos_g2_eq h5 H g a hb hd he hh] at e1
      have e2 := two_pos_g2_eq h5 H g a hb hd he (H.mul_mem hl hh)
      rw [mul_smul] at e2
      exact smul_comm_fix_of_inv_eq (e2.symm.trans e1)
    exact not_mem_actSupp_of_commutators_fix hperf hcomm_c hc

private lemma reindex_two_positions (h5 : IsExponentFive G) (H : Subgroup G) {g : G} {x₀ : Ω}
    [DecidablePred (· ∈ actSupp G Ω H)]
    (hcard : (Finset.univ.filter fun i : Fin 5 ↦ (g ^ i.1) • x₀ ∈ actSupp G Ω H).card = 2) :
    ∃ (r : ℕ) (a : Ω), 1 ≤ r ∧ r ≤ 4 ∧
      (∃ i : Fin 5, a = (g ^ i.1) • x₀) ∧
      a ∈ actSupp G Ω H ∧ ((g ^ r) ^ 2) • a ∈ actSupp G Ω H ∧
      (g ^ r) • a ∉ actSupp G Ω H ∧ ((g ^ r) ^ 3) • a ∉ actSupp G Ω H ∧
      ((g ^ r) ^ 4) • a ∉ actSupp G Ω H := by
  let S := Finset.univ.filter fun i : Fin 5 ↦ (g ^ i.1) • x₀ ∈ actSupp G Ω H
  obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp (show S.card = 2 from hcard)
  have hiS : i ∈ S := by rw [hS]; simp
  have hjS : j ∈ S := by rw [hS]; simp
  have hiA : (g ^ i.1) • x₀ ∈ actSupp G Ω H := (Finset.mem_filter.mp hiS).2
  have hjA : (g ^ j.1) • x₀ ∈ actSupp G Ω H := (Finset.mem_filter.mp hjS).2
  let δ := (j.1 + 5 - i.1) % 5
  have hδ_ne : δ ≠ 0 := by intro h0; apply hij; apply Fin.ext; omega
  let r := (3 * δ) % 5
  have hr1 : 1 ≤ r := by have : δ < 5 := Nat.mod_lt _ (by decide); omega
  have hr4 : r ≤ 4 := by have : r < 5 := Nat.mod_lt _ (by decide); omega
  refine ⟨r, (g ^ i.1) • x₀, hr1, hr4, ⟨i, rfl⟩, hiA, ?_, ?_, ?_, ?_⟩
  · rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g (r * 2 + i.1)]
    have hmod : (r * 2 + i.1) % 5 = j.1 := by dsimp [r, δ]; omega
    rwa [hmod]
  · rw [← mul_smul, ← pow_add, ← smul_mod_five h5 g (r + i.1)]
    let k1 : Fin 5 := ⟨(r + i.1) % 5, Nat.mod_lt _ (by decide)⟩
    have hk_ne_i : k1 ≠ i := by intro he; have hv := congrArg Fin.val he; dsimp [k1] at hv; omega
    have hk_ne_j : k1 ≠ j := by
      intro he; have hv := congrArg Fin.val he; dsimp [k1, r, δ] at hv; omega
    have hnot : k1 ∉ S := by
      rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hk_ne_i, hk_ne_j⟩
    simpa [S, k1] using hnot
  · rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g (r * 3 + i.1)]
    let k3 : Fin 5 := ⟨(r * 3 + i.1) % 5, Nat.mod_lt _ (by decide)⟩
    have hk_ne_i : k3 ≠ i := by
      intro he; have hv := congrArg Fin.val he; dsimp [k3, r, δ] at hv; omega
    have hk_ne_j : k3 ≠ j := by
      intro he; have hv := congrArg Fin.val he; dsimp [k3, r, δ] at hv; omega
    have hnot : k3 ∉ S := by
      rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hk_ne_i, hk_ne_j⟩
    simpa [S, k3] using hnot
  · rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g (r * 4 + i.1)]
    let k4 : Fin 5 := ⟨(r * 4 + i.1) % 5, Nat.mod_lt _ (by decide)⟩
    have hk_ne_i : k4 ≠ i := by
      intro he; have hv := congrArg Fin.val he; dsimp [k4, r, δ] at hv; omega
    have hk_ne_j : k4 ≠ j := by
      intro he; have hv := congrArg Fin.val he; dsimp [k4, r, δ] at hv; omega
    have hnot : k4 ∉ S := by
      rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hk_ne_i, hk_ne_j⟩
    simpa [S, k4] using hnot

/-- **Asymmetric Cycle Lemma** (`Support.md` §1, `P82`; needs neither transitivity nor
faithfulness): for any action of an exponent-5 group `G` on `Ω`, perfect subgroup `H ≤ G`
(`⁅H, H⁆ = H`), arbitrary subgroup `K ≤ G`, and element `g : G` fixing
`actSupp G Ω H ∩ actSupp G Ω K` pointwise, every nonconstant `g`-cycle (`g • x₀ ≠ x₀`) meeting
both `actSupp G Ω H` and `actSupp G Ω K` has **exactly `3`** positions in `actSupp G Ω H` and
**`2`** positions in `actSupp G Ω K`. -/
theorem exponent_five_asymmetric_cycle {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (H K : Subgroup G) (hperf : ⁅H, H⁆ = H)
    [DecidablePred (· ∈ actSupp G Ω H)] [DecidablePred (· ∈ actSupp G Ω K)]
    {g : G} {x₀ : Ω}
    (hfixAB : ∀ x ∈ actSupp G Ω H ∩ actSupp G Ω K, g • x = x)
    (hmov : g • x₀ ≠ x₀)
    (hmeetA : ∃ i : Fin 5, (g ^ i.1) • x₀ ∈ actSupp G Ω H)
    (hmeetB : ∃ j : Fin 5, (g ^ j.1) • x₀ ∈ actSupp G Ω K) :
    (Finset.univ.filter fun i : Fin 5 ↦ (g ^ i.1) • x₀ ∈ actSupp G Ω H).card = 3 ∧
      (Finset.univ.filter fun i : Fin 5 ↦ (g ^ i.1) • x₀ ∈ actSupp G Ω K).card = 2 := by
  let SA := Finset.univ.filter fun i : Fin 5 ↦ (g ^ i.1) • x₀ ∈ actSupp G Ω H
  let SB := Finset.univ.filter fun i : Fin 5 ↦ (g ^ i.1) • x₀ ∈ actSupp G Ω K
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hgi_mov : g • ((g ^ i.1) • x₀) ≠ (g ^ i.1) • x₀ := by
      intro hf
      rw [← mul_smul, ← pow_succ', pow_succ, mul_smul] at hf
      exact hmov (MulAction.injective (g ^ i.1) hf)
    exact hgi_mov (hfixAB _ ⟨(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2⟩)
  have hsum_le : SA.card + SB.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hA_ge2 : 2 ≤ SA.card := by
    obtain ⟨i₀, hi₀⟩ := hmeetA
    have hne : SA.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    have h1_pos : 1 ≤ SA.card := Finset.card_pos.mpr hne
    by_contra hlt
    have heq1 : SA.card = 1 := by omega
    obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp heq1
    have hi₁_mem : i₁ ∈ SA := by rw [hi₁]; simp
    have hi₁A : (g ^ i₁.1) • x₀ ∈ actSupp G Ω H := (Finset.mem_filter.mp hi₁_mem).2
    refine no_singleton_at_index h5 H g x₀ i₁ hi₁A fun j hj ↦ ?_
    have hj_not : j ∉ SA := by
      rw [hi₁]; simp only [Finset.mem_singleton]; exact hj
    simpa [SA] using hj_not
  have hB_ge2 : 2 ≤ SB.card := by
    obtain ⟨j₀, hj₀⟩ := hmeetB
    have hne : SB.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have h1_pos : 1 ≤ SB.card := Finset.card_pos.mpr hne
    by_contra hlt
    have heq1 : SB.card = 1 := by omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp heq1
    have hj₁_mem : j₁ ∈ SB := by rw [hj₁]; simp
    have hj₁B : (g ^ j₁.1) • x₀ ∈ actSupp G Ω K := (Finset.mem_filter.mp hj₁_mem).2
    refine no_singleton_at_index h5 K g x₀ j₁ hj₁B fun j hj ↦ ?_
    have hj_not : j ∉ SB := by
      rw [hj₁]; simp only [Finset.mem_singleton]; exact hj
    simpa [SB] using hj_not
  have hA_ne2 : SA.card ≠ 2 := by
    intro h2
    obtain ⟨r, a, hr1, hr4, ⟨i₀, ha_eq⟩, ha, hc, hb, hd, he⟩ :=
      reindex_two_positions h5 H h2
    have hg'_fixAB : ∀ x ∈ actSupp G Ω H ∩ actSupp G Ω K, (g ^ r) • x = x :=
      fun x hx ↦ (pow_unit_fixed_iff h5 g hr1 hr4 x).mpr (hfixAB x hx)
    have hg'_mov : (g ^ r) • a ≠ a := by
      intro hf
      have hgf := (pow_unit_fixed_iff h5 g hr1 hr4 a).mp hf
      rw [ha_eq, ← mul_smul, ← pow_succ', pow_succ, mul_smul] at hgf
      exact hmov (MulAction.injective (g ^ i₀.1) hgf)
    have hmeetB' : ∃ j : Fin 5, ((g ^ r) ^ j.1) • a ∈ actSupp G Ω K := by
      obtain ⟨j₀, hj₀⟩ := hmeetB
      have hex : ∃ m : Fin 5, (i₀.1 + r * m.1) % 5 = j₀.1 := by
        have : ∀ (u v : Fin 5) (r : ℕ), 1 ≤ r → r ≤ 4 →
            ∃ m : Fin 5, (u.1 + r * m.1) % 5 = v.1 := by
          intro u v r h1 h4
          interval_cases r <;> fin_cases u <;> fin_cases v <;> decide
        exact this i₀ j₀ r hr1 hr4
      obtain ⟨m, hm⟩ := hex
      refine ⟨m, ?_⟩
      rwa [ha_eq, ← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g (r * m.1 + i₀.1),
        add_comm, hm]
    exact exclude_two_positions_perfect h5 H K hperf hg'_fixAB hg'_mov ha hc hb hd he hmeetB'
  change SA.card = 3 ∧ SB.card = 2
  omega

/-- **Local Two-Support Theorem** (`Support.md` §1, `P82`; needs neither transitivity nor
faithfulness): if `H, K ≤ G` are both perfect (`⁅H, H⁆ = H`, `⁅K, K⁆ = K`) and `g : G` fixes
`actSupp G Ω H ∩ actSupp G Ω K` pointwise, then no nonconstant `g`-cycle meets both supports. -/
theorem exponent_five_local_two_support {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (H K : Subgroup G) (hH : ⁅H, H⁆ = H) (hK : ⁅K, K⁆ = K)
    {g : G} (hfixAB : ∀ x ∈ actSupp G Ω H ∩ actSupp G Ω K, g • x = x)
    {x : Ω} (hx : x ∈ actSupp G Ω H) (k : ℕ) (hgk : (g ^ k) • x ∈ actSupp G Ω K) :
    g • x = x := by
  classical
  by_contra hmov
  have hmeetA : ∃ i : Fin 5, (g ^ i.1) • x ∈ actSupp G Ω H :=
    ⟨⟨0, by decide⟩, by simpa using hx⟩
  have hmeetB : ∃ j : Fin 5, (g ^ j.1) • x ∈ actSupp G Ω K :=
    ⟨⟨k % 5, Nat.mod_lt _ (by decide)⟩, by rwa [smul_mod_five h5 g k x]⟩
  have c1 := exponent_five_asymmetric_cycle h5 H K hH hfixAB hmov hmeetA hmeetB
  have hfixBA : ∀ y ∈ actSupp G Ω K ∩ actSupp G Ω H, g • y = y :=
    fun y hy ↦ hfixAB y ⟨hy.2, hy.1⟩
  have c2 := exponent_five_asymmetric_cycle h5 K H hK hfixBA hmov hmeetB hmeetA
  omega

/-- **Global Two-Support Theorem** (`Disjoint.md`, `P77`): in any transitive action of a group `G`
of exponent dividing `5`, the supports of any two perfect subgroups acting nontrivially have
nonempty intersection. -/
theorem exponent_five_disjoint_perfect_supports_impossible {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] (h5 : IsExponentFive G) (H K : Subgroup G)
    (hH : ⁅H, H⁆ = H) (hK : ⁅K, K⁆ = K)
    (hneH : (actSupp G Ω H).Nonempty) (hneK : (actSupp G Ω K).Nonempty) :
    (actSupp G Ω H ∩ actSupp G Ω K).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨a, ha⟩ := hneH
  obtain ⟨b, hb⟩ := hneK
  obtain ⟨g, hgab⟩ := MulAction.exists_smul_eq G a b
  have hfixAB : ∀ x ∈ actSupp G Ω H ∩ actSupp G Ω K, g • x = x := by
    intro x hx; rw [hempty] at hx; exact hx.elim
  have hfix_a : g • a = a :=
    exponent_five_local_two_support h5 H K hH hK hfixAB ha 1 (by simpa [pow_one] using hgab ▸ hb)
  have hab : a = b := hfix_a.symm.trans hgab
  have ha_inter : a ∈ actSupp G Ω H ∩ actSupp G Ω K := ⟨ha, hab ▸ hb⟩
  rw [hempty] at ha_inter
  exact ha_inter

/-! ## Section 2: Pointwise Stabilizers, Locally-Finite Normal Closure & Fixed-Point-Free `C₅` -/

/-- **Pointwise Stabilizer Abelianity** (`Support.md` §2, `P82`): in a faithful transitive action of
an exponent-5 group `G` on `Ω`, the pointwise stabilizer `U = pointwiseStab G Ω (actSupp G Ω H)` of
any nonempty perfect support is commutative. -/
theorem exponent_five_pointwise_stabilizer_commute {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] [FaithfulSMul G Ω]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H)
    (hneH : (actSupp G Ω H).Nonempty) :
    ∀ u ∈ pointwiseStab G Ω (actSupp G Ω H), ∀ v ∈ pointwiseStab G Ω (actSupp G Ω H),
      Commute u v := by
  classical
  let A := actSupp G Ω H
  let U := pointwiseStab G Ω A
  let B := actSupp G Ω U
  have hAB_empty : A ∩ B = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hxA ⟨u, hu, hmov⟩
    exact hmov (hu x hxA)
  have hfixBU : ∀ g : G, ∀ x ∈ A ∩ B, g • x = x := by
    intro g x hx; rw [hAB_empty] at hx; exact hx.elim
  obtain ⟨x_A, hx_A⟩ := hneH
  have hcomm_on_B : ∀ y ∈ B, ∀ u ∈ U, ∀ v ∈ U, (u * v) • y = (v * u) • y := by
    intro y hyB u hu v hv
    obtain ⟨s, hsy⟩ := MulAction.exists_smul_eq G y x_A
    have hs_mov : s • y ≠ y := by
      intro hfy
      have hyA : y ∈ A := hfy ▸ hsy ▸ hx_A
      have h_in : y ∈ A ∩ B := ⟨hyA, hyB⟩
      rw [hAB_empty] at h_in
      exact h_in
    have hmeetA_s : ∃ i : Fin 5, (s ^ i.1) • y ∈ A :=
      ⟨⟨1, by decide⟩, by simpa [pow_one] using hsy ▸ hx_A⟩
    have hmeetB_s : ∃ j : Fin 5, (s ^ j.1) • y ∈ B :=
      ⟨⟨0, by decide⟩, by simpa using hyB⟩
    have hcard_s := exponent_five_asymmetric_cycle h5 H U hH (hfixBU s) hs_mov hmeetA_s hmeetB_s
    let SB := Finset.univ.filter fun j : Fin 5 ↦ (s ^ j.1) • y ∈ B
    have h0_SB : (⟨0, by decide⟩ : Fin 5) ∈ SB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hyB⟩
    obtain ⟨p, q, hpq, hSB_eq⟩ := Finset.card_eq_two.mp (show SB.card = 2 from hcard_s.2)
    have hex_other : ∃ i₀ : Fin 5, i₀ ≠ ⟨0, by decide⟩ ∧ SB = {i₀, ⟨0, by decide⟩} := by
      have h0_mem : (⟨0, by decide⟩ : Fin 5) ∈ ({p, q} : Finset (Fin 5)) := hSB_eq ▸ h0_SB
      rcases Finset.mem_insert.mp h0_mem with h0p | h0q
      · refine ⟨q, ?_, ?_⟩
        · rw [h0p]; exact hpq.symm
        · rw [hSB_eq, h0p, Finset.pair_comm]
      · have h0q' : ⟨0, by decide⟩ = q := Finset.mem_singleton.mp h0q
        refine ⟨p, ?_, ?_⟩
        · rw [h0q']; exact hpq
        · rw [hSB_eq, h0q']
    obtain ⟨i₀, hi₀_ne, hSB_pair⟩ := hex_other
    let δ := (5 - i₀.1) % 5
    have hδ_ne : δ ≠ 0 := by
      have : i₀.1 ≠ 0 := Fin.val_ne_of_ne hi₀_ne
      intro h0; dsimp [δ] at h0; omega
    let r := (3 * δ) % 5
    have hr1 : 1 ≤ r := by have : δ < 5 := Nat.mod_lt _ (by decide); omega
    have hr4 : r ≤ 4 := by have : r < 5 := Nat.mod_lt _ (by decide); omega
    let g := s ^ r
    let a := (s ^ i₀.1) • y
    have hga2 : (g ^ 2) • a = y := by
      dsimp [g, a]
      rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 s (r * 2 + i₀.1)]
      have hmod : (r * 2 + i₀.1) % 5 = 0 := by dsimp [r, δ]; omega
      rw [hmod, pow_zero, one_smul]
    have hi₀_SB : i₀ ∈ SB := by rw [hSB_pair]; simp
    have haB : a ∈ B := (Finset.mem_filter.mp hi₀_SB).2
    have hg_mov : g • a ≠ a := by
      intro hf
      have hsf := (pow_unit_fixed_iff h5 s hr1 hr4 a).mp hf
      dsimp [a] at hsf
      rw [← mul_smul, ← pow_succ', pow_succ, mul_smul] at hsf
      exact hs_mov (MulAction.injective (s ^ i₀.1) hsf)
    have h_in_A_of_not_SB : ∀ idx : Fin 5, idx ∉ SB → (s ^ idx.1) • y ∈ A := by
      let SA := Finset.univ.filter fun j : Fin 5 ↦ (s ^ j.1) • y ∈ A
      have hdisj : Disjoint SA SB := by
        rw [Finset.disjoint_left]
        intro j hjA hjB
        have h_in : (s ^ j.1) • y ∈ A ∩ B :=
          ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
        rw [hAB_empty] at h_in; exact h_in
      have hunion : SA ∪ SB = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj, hcard_s.1, hcard_s.2]; rfl
      intro idx hnotB
      have hmem : idx ∈ SA ∪ SB := by rw [hunion]; exact Finset.mem_univ idx
      rcases Finset.mem_union.mp hmem with hA | hB
      · exact (Finset.mem_filter.mp hA).2
      · exact (hnotB hB).elim
    have hbA : g • a ∈ A := by
      dsimp [g, a]; rw [← mul_smul, ← pow_add, ← smul_mod_five h5 s (r + i₀.1)]
      apply h_in_A_of_not_SB ⟨(r + i₀.1) % 5, Nat.mod_lt _ (by decide)⟩
      rw [hSB_pair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> (intro he; have hv := congrArg Fin.val he; dsimp [r, δ] at hv; omega)
    have hdA : (g ^ 3) • a ∈ A := by
      dsimp [g, a]; rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 s (r * 3 + i₀.1)]
      apply h_in_A_of_not_SB ⟨(r * 3 + i₀.1) % 5, Nat.mod_lt _ (by decide)⟩
      rw [hSB_pair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> (intro he; have hv := congrArg Fin.val he; dsimp [r, δ] at hv; omega)
    have heA : (g ^ 4) • a ∈ A := by
      dsimp [g, a]; rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 s (r * 4 + i₀.1)]
      apply h_in_A_of_not_SB ⟨(r * 4 + i₀.1) % 5, Nat.mod_lt _ (by decide)⟩
      rw [hSB_pair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> (intro he; have hv := congrArg Fin.val he; dsimp [r, δ] at hv; omega)
    have hb_notB : g • a ∉ B := fun hB ↦ by
      have h_in : g • a ∈ A ∩ B := ⟨hbA, hB⟩; rw [hAB_empty] at h_in; exact h_in
    have hd_notB : (g ^ 3) • a ∉ B := fun hB ↦ by
      have h_in : (g ^ 3) • a ∈ A ∩ B := ⟨hdA, hB⟩; rw [hAB_empty] at h_in; exact h_in
    have he_notB : (g ^ 4) • a ∉ B := fun hB ↦ by
      have h_in : (g ^ 4) • a ∈ A ∩ B := ⟨heA, hB⟩; rw [hAB_empty] at h_in; exact h_in
    have hfixBA : ∀ x ∈ B ∩ A, g • x = x := by
      intro x hx; have h_in : x ∈ A ∩ B := ⟨hx.2, hx.1⟩; rw [hAB_empty] at h_in; exact h_in.elim
    have hxiA : ∀ l ∈ U, g • (l • a) ∈ A := fun l hl ↦
      colored_midpoint_xi_mem h5 U H hfixBA hg_mov haB (hga2 ▸ hyB) hb_notB hd_notB he_notB hbA hl
    have hall_three_A : ∀ l ∈ U,
        g • (l • a) ∉ B ∧ (g ^ 3) • (l • a) ∉ B ∧ (g ^ 4) • (l • a) ∉ B := by
      intro l hl
      have hla_mov : g • (l • a) ≠ l • a :=
        two_pos_la_moved h5 U hg_mov hb_notB hd_notB he_notB hl
      have hla_B : l • a ∈ B := actSupp_smul_mem haB hl
      have h2_B : (g ^ 2) • (l • a) ∈ B := by
        rw [two_pos_g2_eq h5 U g a hb_notB hd_notB he_notB hl, hga2]
        exact actSupp_smul_mem hyB (U.inv_mem hl)
      have hc_la := exponent_five_asymmetric_cycle h5 H U hH (hfixBU g) hla_mov
        ⟨⟨1, by decide⟩, by simpa using hxiA l hl⟩ ⟨⟨0, by decide⟩, by simpa using hla_B⟩
      let SB' := Finset.univ.filter fun j : Fin 5 ↦ (g ^ j.1) • (l • a) ∈ B
      have hsub' : ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 5)) ⊆ SB' := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hla_B⟩
        · rw [Finset.mem_singleton.mp hz2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2_B⟩
      have hSB'_eq : SB' = {⟨0, by decide⟩, ⟨2, by decide⟩} :=
        (Finset.eq_of_subset_of_card_le hsub'
          (by rw [show SB'.card = 2 from hc_la.2]; decide)).symm
      have not_mem_idx (idx : Fin 5) (h0 : idx ≠ ⟨0, by decide⟩) (h2 : idx ≠ ⟨2, by decide⟩) :
          (g ^ idx.1) • (l • a) ∉ B := by
        have hn : idx ∉ SB' := by
          rw [hSB'_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h0, h2⟩
        simpa [SB'] using hn
      exact ⟨by simpa using not_mem_idx ⟨1, by decide⟩ (by decide) (by decide),
        not_mem_idx ⟨3, by decide⟩ (by decide) (by decide),
        not_mem_idx ⟨4, by decide⟩ (by decide) (by decide)⟩
    have hu' : u⁻¹ ∈ U := U.inv_mem hu
    have hv' : v⁻¹ ∈ U := U.inv_mem hv
    have e1 := two_pos_g2_eq h5 U g (u⁻¹ • a) (hall_three_A u⁻¹ hu').1
      (hall_three_A u⁻¹ hu').2.1 (hall_three_A u⁻¹ hu').2.2 hv'
    rw [two_pos_g2_eq h5 U g a hb_notB hd_notB he_notB hu', inv_inv, inv_inv, hga2] at e1
    have e2 := two_pos_g2_eq h5 U g a hb_notB hd_notB he_notB (U.mul_mem hv' hu')
    rw [mul_smul, mul_inv_rev, inv_inv, inv_inv, hga2] at e2
    have hvu : (v * u) • y = v • (u • y) := mul_smul v u y
    rw [hvu]
    exact (e1.symm.trans e2).symm
  intro u hu v hv
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Ω)
  intro x
  by_cases hxB : x ∈ B
  · exact hcomm_on_B x hxB u hu v hv
  · simp only [mul_smul, fix_of_not_mem_actSupp hxB hu, fix_of_not_mem_actSupp hxB hv]

/-- **Conjugate Preservation of Perfect Support** (`Support.md` §2, `P82`): every conjugate
`s u s⁻¹` (`u ∈ pointwiseStab G Ω (actSupp G Ω H)`) preserves `actSupp G Ω H` setwise. -/
theorem exponent_five_pointwise_stabilizer_conj_preserves {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H)
    (s : G) {u : G} (hu : u ∈ pointwiseStab G Ω (actSupp G Ω H))
    {x : Ω} (hx : x ∈ actSupp G Ω H) :
    (s * u * s⁻¹) • x ∈ actSupp G Ω H := by
  classical
  let A := actSupp G Ω H
  let U := pointwiseStab G Ω A
  let B := actSupp G Ω U
  have hAB_empty : A ∩ B = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hzA ⟨w, hw, hmov⟩
    exact hmov (hw z hzA)
  let y := s⁻¹ • x
  have hsy : s • y = x := smul_inv_smul s x
  by_cases hyB : y ∈ B
  · have hs_mov : s • y ≠ y := by
      intro hfy
      have h_in : y ∈ A ∩ B := ⟨hfy ▸ hsy ▸ hx, hyB⟩
      rw [hAB_empty] at h_in; exact h_in
    have hfixBU : ∀ g : G, ∀ z ∈ A ∩ B, g • z = z := by
      intro g z hz; rw [hAB_empty] at hz; exact hz.elim
    have hmA : ∃ i : Fin 5, (s ^ i.1) • y ∈ A := ⟨⟨1, by decide⟩, by simpa [hsy] using hx⟩
    have hmB : ∃ j : Fin 5, (s ^ j.1) • y ∈ B := ⟨⟨0, by decide⟩, by simpa using hyB⟩
    have hc_s := exponent_five_asymmetric_cycle h5 H U hH (hfixBU s) hs_mov hmA hmB
    let SB := Finset.univ.filter fun j : Fin 5 ↦ (s ^ j.1) • y ∈ B
    have h0_SB : (⟨0, by decide⟩ : Fin 5) ∈ SB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hyB⟩
    obtain ⟨p, q, hpq, hSB_eq⟩ := Finset.card_eq_two.mp (show SB.card = 2 from hc_s.2)
    have hex_other : ∃ j₀ : Fin 5, j₀ ≠ ⟨0, by decide⟩ ∧ SB = {⟨0, by decide⟩, j₀} := by
      have h0_mem : (⟨0, by decide⟩ : Fin 5) ∈ ({p, q} : Finset (Fin 5)) := hSB_eq ▸ h0_SB
      rcases Finset.mem_insert.mp h0_mem with h0p | h0q
      · refine ⟨q, ?_, ?_⟩
        · rw [h0p]; exact hpq.symm
        · rw [hSB_eq, h0p]
      · have h0q' : ⟨0, by decide⟩ = q := Finset.mem_singleton.mp h0q
        refine ⟨p, ?_, ?_⟩
        · rw [h0q']; exact hpq
        · rw [hSB_eq, h0q', Finset.pair_comm]
    obtain ⟨j₀, hj₀_ne, hSB_pair⟩ := hex_other
    let r := (3 * j₀.1) % 5
    have hr1 : 1 ≤ r := by have : j₀.1 ≠ 0 := Fin.val_ne_of_ne hj₀_ne; omega
    have hr4 : r ≤ 4 := by have : r < 5 := Nat.mod_lt _ (by decide); omega
    let g := s ^ r
    have hg2 : (g ^ 2) • y = (s ^ j₀.1) • y := by
      dsimp [g]; rw [← pow_mul, ← smul_mod_five h5 s (r * 2)]
      have hmod : (r * 2) % 5 = j₀.1 := by dsimp [r]; omega
      rw [hmod]
    have hj₀_SB : j₀ ∈ SB := by rw [hSB_pair]; simp
    have hcB : (g ^ 2) • y ∈ B := by
      rw [hg2]; exact (Finset.mem_filter.mp hj₀_SB).2
    have hg_mov : g • y ≠ y :=
      fun hf ↦ hs_mov ((pow_unit_fixed_iff h5 s hr1 hr4 y).mp hf)
    have h_in_A_of_not_SB : ∀ idx : Fin 5, idx ∉ SB → (s ^ idx.1) • y ∈ A := by
      let SA := Finset.univ.filter fun j : Fin 5 ↦ (s ^ j.1) • y ∈ A
      have hdisj : Disjoint SA SB := by
        rw [Finset.disjoint_left]
        intro j hjA hjB
        have h_in : (s ^ j.1) • y ∈ A ∩ B :=
          ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
        rw [hAB_empty] at h_in; exact h_in
      have hunion : SA ∪ SB = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj, hc_s.1, hc_s.2]; rfl
      intro idx hnotB
      have hmem : idx ∈ SA ∪ SB := by rw [hunion]; exact Finset.mem_univ idx
      rcases Finset.mem_union.mp hmem with hA | hB
      · exact (Finset.mem_filter.mp hA).2
      · exact (hnotB hB).elim
    have hbA : g • y ∈ A := by
      dsimp [g]; rw [← smul_mod_five h5 s r]
      apply h_in_A_of_not_SB ⟨r % 5, Nat.mod_lt _ (by decide)⟩
      rw [hSB_pair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have : j₀.1 ≠ 0 := Fin.val_ne_of_ne hj₀_ne
      constructor <;> (intro he; have hv := congrArg Fin.val he; dsimp [r] at hv; omega)
    have hdA : (g ^ 3) • y ∈ A := by
      dsimp [g]; rw [← pow_mul, ← smul_mod_five h5 s (r * 3)]
      apply h_in_A_of_not_SB ⟨(r * 3) % 5, Nat.mod_lt _ (by decide)⟩
      rw [hSB_pair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have : j₀.1 ≠ 0 := Fin.val_ne_of_ne hj₀_ne
      constructor <;> (intro he; have hv := congrArg Fin.val he; dsimp [r] at hv; omega)
    have heA : (g ^ 4) • y ∈ A := by
      dsimp [g]; rw [← pow_mul, ← smul_mod_five h5 s (r * 4)]
      apply h_in_A_of_not_SB ⟨(r * 4) % 5, Nat.mod_lt _ (by decide)⟩
      rw [hSB_pair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have : j₀.1 ≠ 0 := Fin.val_ne_of_ne hj₀_ne
      constructor <;> (intro he; have hv := congrArg Fin.val he; dsimp [r] at hv; omega)
    have hb_notB : g • y ∉ B := fun hB ↦ by
      have h_in : g • y ∈ A ∩ B := ⟨hbA, hB⟩; rw [hAB_empty] at h_in; exact h_in
    have hd_notB : (g ^ 3) • y ∉ B := fun hB ↦ by
      have h_in : (g ^ 3) • y ∈ A ∩ B := ⟨hdA, hB⟩; rw [hAB_empty] at h_in; exact h_in
    have he_notB : (g ^ 4) • y ∉ B := fun hB ↦ by
      have h_in : (g ^ 4) • y ∈ A ∩ B := ⟨heA, hB⟩; rw [hAB_empty] at h_in; exact h_in
    have hfixBA : ∀ z ∈ B ∩ A, g • z = z := by
      intro z hz; have h_in : z ∈ A ∩ B := ⟨hz.2, hz.1⟩; rw [hAB_empty] at h_in; exact h_in.elim
    have hxiA : g • (u • y) ∈ A :=
      colored_midpoint_xi_mem h5 U H hfixBA hg_mov hyB hcB hb_notB hd_notB he_notB hbA hu
    have huy_mov : g • (u • y) ≠ u • y :=
      two_pos_la_moved h5 U hg_mov hb_notB hd_notB he_notB hu
    have huy_B : u • y ∈ B := actSupp_smul_mem hyB hu
    have h2_B : (g ^ 2) • (u • y) ∈ B := by
      rw [two_pos_g2_eq h5 U g y hb_notB hd_notB he_notB hu]
      exact actSupp_smul_mem hcB (U.inv_mem hu)
    have hc_uy := exponent_five_asymmetric_cycle h5 H U hH (hfixBU g) huy_mov
      ⟨⟨1, by decide⟩, by simpa using hxiA⟩ ⟨⟨0, by decide⟩, by simpa using huy_B⟩
    let SA' := Finset.univ.filter fun j : Fin 5 ↦ (g ^ j.1) • (u • y) ∈ A
    let SB' := Finset.univ.filter fun j : Fin 5 ↦ (g ^ j.1) • (u • y) ∈ B
    have hdisj' : Disjoint SA' SB' := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      have h_in : (g ^ j.1) • (u • y) ∈ A ∩ B :=
        ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
      rw [hAB_empty] at h_in; exact h_in
    have hunion' : SA' ∪ SB' = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj', hc_uy.1, hc_uy.2]; rfl
    have hsub' : ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 5)) ⊆ SB' := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using huy_B⟩
      · rw [Finset.mem_singleton.mp hz2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2_B⟩
    have hSB'_eq : SB' = {⟨0, by decide⟩, ⟨2, by decide⟩} :=
      (Finset.eq_of_subset_of_card_le hsub'
        (by rw [show SB'.card = 2 from hc_uy.2]; decide)).symm
    have hj₀_ne1 : j₀ ≠ ⟨1, by decide⟩ := by
      intro he1
      have h1B : (⟨1, by decide⟩ : Fin 5) ∈ SB := by rw [hSB_pair, he1]; simp
      have h_in : x ∈ A ∩ B := ⟨hx, by simpa [hsy] using (Finset.mem_filter.mp h1B).2⟩
      rw [hAB_empty] at h_in; exact h_in
    have hex_m : ∃ m : Fin 5, m ≠ ⟨0, by decide⟩ ∧ m ≠ ⟨2, by decide⟩ ∧ (r * m.1) % 5 = 1 := by
      have : ∀ j : Fin 5, j ≠ ⟨0, by decide⟩ → j ≠ ⟨1, by decide⟩ →
          ∃ m : Fin 5, m ≠ ⟨0, by decide⟩ ∧ m ≠ ⟨2, by decide⟩ ∧
            (((3 * j.1) % 5) * m.1) % 5 = 1 := by decide
      exact this j₀ hj₀_ne hj₀_ne1
    obtain ⟨m, hm0, hm2, hrm⟩ := hex_m
    have hm_not_SB' : m ∉ SB' := by
      rw [hSB'_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hm0, hm2⟩
    have hm_SA' : m ∈ SA' := by
      have hmem : m ∈ SA' ∪ SB' := by rw [hunion']; exact Finset.mem_univ m
      exact (Finset.mem_union.mp hmem).resolve_right hm_not_SB'
    have hgm_A : (g ^ m.1) • (u • y) ∈ A := (Finset.mem_filter.mp hm_SA').2
    dsimp [g] at hgm_A
    rw [← pow_mul, ← smul_mod_five h5 s (r * m.1), hrm, pow_one] at hgm_A
    simpa only [y, mul_smul] using hgm_A
  · rw [mul_smul, mul_smul, show s⁻¹ • x = y from rfl, fix_of_not_mem_actSupp hyB hu, hsy]
    exact hx

/-- **Locally-Finite Normal Closure of Pointwise Stabilizers** (`Support.md` §2, `P82`):
in a faithful transitive action of an exponent-5 group `G` on `Ω`, for any perfect subgroup
`H ≤ G` (`⁅H, H⁆ = H`) with nonempty support, the normal closure of
`U = pointwiseStab G Ω (actSupp G Ω H)` is locally finite. -/
theorem exponent_five_pointwise_stabilizer_normalClosure_locallyFinite
    {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsPretransitive G Ω] [FaithfulSMul G Ω]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H)
    (hneH : (actSupp G Ω H).Nonempty)
    (S : Finset G)
    (hS : (↑S : Set G) ⊆
      (Subgroup.normalClosure (pointwiseStab G Ω (actSupp G Ω H) : Set G) : Set G)) :
    Finite ↥(Subgroup.closure (↑S : Set G)) := by
  classical
  let A := actSupp G Ω H
  let U := pointwiseStab G Ω A
  let N := Subgroup.normalClosure (U : Set G)
  have hU_comm : ∀ u ∈ U, ∀ v ∈ U, Commute u v :=
    exponent_five_pointwise_stabilizer_commute h5 H hH hneH
  let PA : Subgroup G :=
    { carrier := {g : G | (∀ x ∈ A, g • x ∈ A) ∧ (∀ x ∈ A, g⁻¹ • x ∈ A)}
      one_mem' := ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦
        ⟨fun x hx ↦ by rw [mul_smul]; exact h₁.1 _ (h₂.1 x hx),
         fun x hx ↦ by rw [mul_inv_rev, mul_smul]; exact h₂.2 _ (h₁.2 x hx)⟩
      inv_mem' := fun {g} hg ↦ ⟨hg.2, fun x hx ↦ by rw [inv_inv]; exact hg.1 x hx⟩ }
  have hN_le_PA : N ≤ PA := by
    let K_core : Subgroup G :=
      { carrier := {g : G | ∀ s : G, s * g * s⁻¹ ∈ PA}
        one_mem' := fun _ ↦ by simp
        mul_mem' := fun {a b} ha hb s ↦ by
          have h : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
          rw [h]; exact PA.mul_mem (ha s) (hb s)
        inv_mem' := fun {a} ha s ↦ by
          have h : s * a⁻¹ * s⁻¹ = (s * a * s⁻¹)⁻¹ := by group
          rw [h]; exact PA.inv_mem (ha s) }
    have hK_norm : K_core.Normal :=
      ⟨fun g hg t s ↦ by
        have h : s * (t * g * t⁻¹) * s⁻¹ = (s * t) * g * (s * t)⁻¹ := by group
        rw [h]; exact hg (s * t)⟩
    have hU_le_K : U ≤ K_core := fun u hu s ↦
      ⟨fun x hx ↦ exponent_five_pointwise_stabilizer_conj_preserves h5 H hH s hu hx,
       fun x hx ↦ by
        have hinv : (s * u * s⁻¹)⁻¹ = s * u⁻¹ * s⁻¹ := by group
        rw [hinv]
        exact exponent_five_pointwise_stabilizer_conj_preserves h5 H hH s (U.inv_mem hu) hx⟩
    exact (Subgroup.normalClosure_le_normal hU_le_K).trans fun g hg ↦ by simpa using hg 1
  let conjU (s : G) : Subgroup G := U.map (MulAut.conj s).toMonoidHom
  have hconjU_comm (s : G) : ∀ w₁ ∈ conjU s, ∀ w₂ ∈ conjU s, Commute w₁ w₂ := by
    rintro w₁ ⟨u₁, hu₁, rfl⟩ w₂ ⟨u₂, hu₂, rfl⟩
    exact (hU_comm u₁ hu₁ u₂ hu₂).map (MulAut.conj s).toMonoidHom
  have hN_norm_U : ∀ n ∈ N, ∀ u ∈ U, n * u * n⁻¹ ∈ U := by
    intro n hn u hu x hx
    have hnin := (hN_le_PA hn).2 x hx
    rw [mul_smul, mul_smul, hu _ hnin, smul_inv_smul]
  have hN_norm_conjU : ∀ s : G, ∀ n ∈ N, ∀ w ∈ conjU s, n * w * n⁻¹ ∈ conjU s := by
    intro s n hn w hw
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hw
    have hn' : s⁻¹ * n * s ∈ N := (inferInstance : N.Normal).conj_mem' n hn s
    refine Subgroup.mem_map.mpr ⟨(s⁻¹ * n * s) * u * (s⁻¹ * n * s)⁻¹,
      hN_norm_U _ hn' u hu, ?_⟩
    change s * ((s⁻¹ * n * s) * u * (s⁻¹ * n * s)⁻¹) * s⁻¹ = n * (s * u * s⁻¹) * n⁻¹
    group
  let joinL (L : List G) : Subgroup G := L.foldr (fun s acc ↦ conjU s ⊔ acc) ⊥
  have joinL_le_N : ∀ L : List G, joinL L ≤ N := by
    intro L
    induction L with
    | nil => exact bot_le
    | cons s L ih =>
      refine sup_le ?_ ih
      rintro _ ⟨u, hu, rfl⟩
      exact (inferInstance : N.Normal).conj_mem _ (Subgroup.le_normalClosure hu) s
  have joinL_append_left : ∀ L₁ L₂ : List G, joinL L₁ ≤ joinL (L₁ ++ L₂) := by
    intro L₁ L₂
    induction L₁ with
    | nil => exact bot_le
    | cons s L₁ ih => exact sup_le_sup_left ih (conjU s)
  have joinL_append_right : ∀ L₁ L₂ : List G, joinL L₂ ≤ joinL (L₁ ++ L₂) := by
    intro L₁ L₂
    induction L₁ with
    | nil => exact le_rfl
    | cons _ L₁ ih => exact ih.trans le_sup_right
  have joinL_conj : ∀ (t : G) (L : List G) {z : G},
      z ∈ joinL L → t * z * t⁻¹ ∈ joinL (L.map (t * ·)) := by
    intro t L
    induction L with
    | nil =>
      intro z hz
      dsimp [joinL] at hz
      rw [Subgroup.mem_bot] at hz
      subst hz
      rw [mul_one, mul_inv_cancel]
      exact (joinL []).one_mem
    | cons s L ih =>
      have hle : conjU s ⊔ joinL L ≤ (joinL ((t * s) :: L.map (t * ·))).comap
          (MulAut.conj t).toMonoidHom := by
        refine sup_le ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          apply le_sup_left (a := conjU (t * s))
          refine Subgroup.mem_map.mpr ⟨u, hu, ?_⟩
          simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
          group
        · intro z hz
          exact le_sup_right (a := conjU (t * s)) (ih hz)
      intro z hz
      exact hle hz
  have mem_exists_list : ∀ z ∈ N, ∃ L : List G, z ∈ joinL L := by
    let J_all : Subgroup G :=
      { carrier := {z : G | ∃ L : List G, z ∈ joinL L}
        one_mem' := ⟨[], (joinL []).one_mem⟩
        mul_mem' := fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦
          ⟨L₁ ++ L₂, (joinL (L₁ ++ L₂)).mul_mem (joinL_append_left L₁ L₂ h₁)
            (joinL_append_right L₁ L₂ h₂)⟩
        inv_mem' := fun ⟨L, hL⟩ ↦ ⟨L, (joinL L).inv_mem hL⟩ }
    have hJ_norm : J_all.Normal := ⟨fun z ⟨L, hL⟩ t ↦ ⟨L.map (t * ·), joinL_conj t L hL⟩⟩
    have hU_le_J : U ≤ J_all := fun u hu ↦
      ⟨[1], le_sup_left (a := conjU 1) ⟨u, hu, by simp⟩⟩
    exact Subgroup.normalClosure_le_normal hU_le_J
  have finset_exists_list : ∀ (F : Finset G), (↑F : Set G) ⊆ (N : Set G) →
      ∃ L : List G, (↑F : Set G) ⊆ (joinL L : Set G) := by
    intro F
    refine Finset.induction_on F ?_ ?_
    · intro _; exact ⟨[], by simp⟩
    · intro x F' _ ih hsub
      have hxN : x ∈ N := hsub (by simp)
      have hF'N : (↑F' : Set G) ⊆ (N : Set G) :=
        fun y hy ↦ hsub (Finset.mem_insert_of_mem hy)
      obtain ⟨L₁, h₁⟩ := mem_exists_list x hxN
      obtain ⟨L₂, h₂⟩ := ih hF'N
      refine ⟨L₁ ++ L₂, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact joinL_append_left L₁ L₂ h₁
      · exact joinL_append_right L₁ L₂ (h₂ hy')
  have finset_finite_in_joinL : ∀ (L : List G) (F : Finset G),
      (↑F : Set G) ⊆ (joinL L : Set G) → Finite ↥(Subgroup.closure (↑F : Set G)) := by
    intro L
    induction L with
    | nil =>
      intro F hF
      have hle : Subgroup.closure (↑F : Set G) ≤ (⊥ : Subgroup G) :=
        (Subgroup.closure_le _).mpr hF
      exact Finite.of_injective _ (Subgroup.inclusion_injective hle)
    | cons s L ih =>
      intro F hF
      let Mset : Subgroup G :=
        { carrier := {g : G | ∃ u ∈ conjU s, ∃ m ∈ joinL L, g = u * m}
          one_mem' := ⟨1, (conjU s).one_mem, 1, (joinL L).one_mem, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨u₁, hu₁, m₁, hm₁, rfl⟩ ⟨u₂, hu₂, m₂, hm₂, rfl⟩
            refine ⟨u₁ * (m₁ * u₂ * m₁⁻¹),
              (conjU s).mul_mem hu₁ (hN_norm_conjU s m₁ (joinL_le_N L hm₁) u₂ hu₂),
              m₁ * m₂, (joinL L).mul_mem hm₁ hm₂, by group⟩
          inv_mem' := by
            rintro _ ⟨u, hu, m, hm, rfl⟩
            have hmem : m⁻¹ * u⁻¹ * m ∈ conjU s := by
              simpa only [inv_inv] using hN_norm_conjU s m⁻¹
                (N.inv_mem (joinL_le_N L hm)) u⁻¹ ((conjU s).inv_mem hu)
            exact ⟨m⁻¹ * u⁻¹ * m, hmem, m⁻¹, (joinL L).inv_mem hm, by group⟩ }
      have hsup_le : conjU s ⊔ joinL L ≤ Mset :=
        sup_le
          (fun u hu ↦ ⟨u, hu, 1, (joinL L).one_mem, (mul_one u).symm⟩)
          (fun m hm ↦ ⟨1, (conjU s).one_mem, m, hm, (one_mul m).symm⟩)
      have decomp (x : ↥F) : ∃ u ∈ conjU s, ∃ m ∈ joinL L, x.1 = u * m :=
        hsup_le (hF x.2)
      choose u hu m hm hxm using decomp
      let Fm : Finset G := Finset.univ.image m
      have hFm_sub : (↑Fm : Set G) ⊆ (joinL L : Set G) := by
        intro w hw
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
        exact hm x
      let K := Subgroup.closure (↑Fm : Set G)
      have hK_fin : Finite ↥K := ih Fm hFm_sub
      have hK_le_N : K ≤ N := ((Subgroup.closure_le _).mpr hFm_sub).trans (joinL_le_N L)
      let _ : Fintype ↥K := Fintype.ofFinite ↥K
      let Fa : Finset G :=
        (Finset.univ : Finset (↥K × ↥F)).image (fun p ↦ p.1.1 * u p.2 * p.1.1⁻¹)
      let A₀ := Subgroup.closure (↑Fa : Set G)
      have hA₀_le : A₀ ≤ conjU s := by
        apply (Subgroup.closure_le _).mpr
        intro w hw
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
        exact hN_norm_conjU s p.1.1 (hK_le_N p.1.2) (u p.2) (hu p.2)
      have hA₀_comm : IsMulCommutative A₀ :=
        isMulCommutative_iff.mpr fun a b ↦
          Subtype.ext (hconjU_comm s a.1 (hA₀_le a.2) b.1 (hA₀_le b.2))
      let _ : CommGroup A₀ :=
        Group.commGroupOfCenterEqTop (Subgroup.center_eq_top_iff.mpr hA₀_comm)
      have hA₀_fg : Group.FG ↥A₀ := by
        let T₀ : Finset ↥A₀ :=
          Fa.attach.image (fun z ↦ (⟨z.1, Subgroup.subset_closure z.2⟩ : ↥A₀))
        refine Group.fg_iff.mpr ⟨(↑T₀ : Set ↥A₀), ?_, T₀.finite_toSet⟩
        apply top_unique
        rintro ⟨g, hgA⟩ htop
        clear htop
        dsimp [A₀] at hgA
        induction hgA using Subgroup.closure_induction with
        | mem w hw =>
          exact Subgroup.subset_closure
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩))
        | one => exact Subgroup.one_mem _
        | mul _ _ _ _ ih1 ih2 => exact Subgroup.mul_mem _ ih1 ih2
        | inv _ _ ih => exact Subgroup.inv_mem _ ih
      have hA₀_tors : IsMulTorsion ↥A₀ := fun a ↦
        isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, Subtype.ext (h5 a.1)⟩
      have _ : Finite ↥A₀ := CommGroup.finite_of_fg_isMulTorsion A₀ hA₀_tors
      have hK_norm_A₀ : ∀ k ∈ K, ∀ a ∈ A₀, k * a * k⁻¹ ∈ A₀ := by
        intro k hk
        have hle : A₀ ≤ A₀.comap (MulAut.conj k).toMonoidHom := by
          apply (Subgroup.closure_le _).mpr
          intro w hw
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
          change k * (p.1.1 * u p.2 * p.1.1⁻¹) * k⁻¹ ∈ A₀
          let kp : ↥K := ⟨k * p.1.1, K.mul_mem hk p.1.2⟩
          have hmem_Fa : kp.1 * u p.2 * kp.1⁻¹ ∈ Fa :=
            Finset.mem_image.mpr ⟨(kp, p.2), Finset.mem_univ _, rfl⟩
          have heq : k * (p.1.1 * u p.2 * p.1.1⁻¹) * k⁻¹ = kp.1 * u p.2 * kp.1⁻¹ := by
            dsimp [kp]; group
          rw [heq]
          exact Subgroup.subset_closure hmem_Fa
        intro a ha
        exact hle ha
      let AK : Subgroup G :=
        { carrier := {g : G | ∃ a ∈ A₀, ∃ k ∈ K, g = a * k}
          one_mem' := ⟨1, A₀.one_mem, 1, K.one_mem, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨a₁, ha₁, k₁, hk₁, rfl⟩ ⟨a₂, ha₂, k₂, hk₂, rfl⟩
            refine ⟨a₁ * (k₁ * a₂ * k₁⁻¹), A₀.mul_mem ha₁ (hK_norm_A₀ k₁ hk₁ a₂ ha₂),
              k₁ * k₂, K.mul_mem hk₁ hk₂, by group⟩
          inv_mem' := by
            rintro _ ⟨a, ha, k, hk, rfl⟩
            have hmem : k⁻¹ * a⁻¹ * k ∈ A₀ := by
              simpa only [inv_inv] using hK_norm_A₀ k⁻¹ (K.inv_mem hk) a⁻¹ (A₀.inv_mem ha)
            exact ⟨k⁻¹ * a⁻¹ * k, hmem, k⁻¹, K.inv_mem hk, by group⟩ }
      have hAK_fin : Finite ↥AK := by
        refine Finite.of_surjective
          (fun p : ↥A₀ × ↥K ↦ (⟨p.1.1 * p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩ : ↥AK)) ?_
        rintro ⟨g, a, ha, k, hk, rfl⟩
        exact ⟨(⟨a, ha⟩, ⟨k, hk⟩), rfl⟩
      have hF_le_AK : Subgroup.closure (↑F : Set G) ≤ AK := by
        apply (Subgroup.closure_le _).mpr
        intro w hw
        let x : ↥F := ⟨w, hw⟩
        have huA : u x ∈ A₀ := by
          have h1 : (1 : G) * u x * (1 : G)⁻¹ ∈ Fa :=
            Finset.mem_image.mpr ⟨(⟨1, K.one_mem⟩, x), Finset.mem_univ _, rfl⟩
          simpa using Subgroup.subset_closure h1
        have hmK : m x ∈ K :=
          Subgroup.subset_closure (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
        exact ⟨u x, huA, m x, hmK, hxm x⟩
      exact Finite.of_injective _ (Subgroup.inclusion_injective hF_le_AK)
  obtain ⟨L, hL⟩ := finset_exists_list S hS
  exact finset_finite_in_joinL L S hL

/-- **Triple-Support Commutation Theorem** (`Support.md` §4, `P82`): if `H, K, L ≤ G` are perfect
subgroups (`⁅H, H⁆ = H`, `⁅K, K⁆ = K`, `⁅L, L⁆ = L`) with empty triple support intersection
(`actSupp G Ω H ∩ actSupp G Ω K ∩ actSupp G Ω L = ∅`) and `pointwiseStab G Ω (actSupp G Ω L) = ⊥`,
then `⁅H, K⁆ = ⊥` (`H` and `K` commute elementwise). -/
theorem exponent_five_triple_perfect_supports_commute {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (H K L : Subgroup G)
    (hH : ⁅H, H⁆ = H) (hK : ⁅K, K⁆ = K) (hL : ⁅L, L⁆ = L)
    (htrivL : pointwiseStab G Ω (actSupp G Ω L) = ⊥)
    (hempty : actSupp G Ω H ∩ actSupp G Ω K ∩ actSupp G Ω L = ∅) :
    ⁅H, K⁆ = ⊥ := by
  let A := actSupp G Ω H
  let B := actSupp G Ω K
  let C := actSupp G Ω L
  have not_all {x : Ω} (hxA : x ∈ A) (hxB : x ∈ B) (hxC : x ∈ C) : False := by
    have h_in : x ∈ A ∩ B ∩ C := ⟨⟨hxA, hxB⟩, hxC⟩
    rw [hempty] at h_in
    exact h_in
  have hH_fix_BC : ∀ h ∈ H, ∀ y ∈ C ∩ B, h • y = y := fun h hh y hy ↦
    fix_of_not_mem_actSupp (fun hyA ↦ not_all hyA hy.2 hy.1) hh
  have hK_fix_AC : ∀ k ∈ K, ∀ y ∈ C ∩ A, k • y = y := fun k hk y hy ↦
    fix_of_not_mem_actSupp (fun hyB ↦ not_all hy.2 hyB hy.1) hk
  have hle : ⁅H, K⁆ ≤ pointwiseStab G Ω C := by
    rw [Subgroup.commutator_le]
    intro h hh k hk x hxC
    rw [commutatorElement_def]
    by_cases hxA : x ∈ A
    · -- x ∈ A ∩ C: k⁻¹ fixes x, and h⁻¹ • x cannot lie in B (else local_two_support on L, K, h⁻¹)!
      have hxk : k⁻¹ • x = x := hK_fix_AC k⁻¹ (K.inv_mem hk) x ⟨hxC, hxA⟩
      have hxh_notB : h⁻¹ • x ∉ B := by
        intro hyB
        have hf : h⁻¹ • x = x :=
          exponent_five_local_two_support h5 L K hL hK (hH_fix_BC h⁻¹ (H.inv_mem hh)) hxC 1
            (by simpa [pow_one] using hyB)
        exact not_all hxA (hf ▸ hyB) hxC
      rw [mul_smul, mul_smul, mul_smul, hxk, fix_of_not_mem_actSupp hxh_notB hk, smul_inv_smul]
    · by_cases hxB : x ∈ B
      · -- x ∈ B ∩ C: k⁻¹ • x ∈ B cannot lie in A (else local_two_support on L, H, k⁻¹)!
        have hxk_notA : k⁻¹ • x ∉ A := by
          intro hyA
          have hf : k⁻¹ • x = x :=
            exponent_five_local_two_support h5 L H hL hH (hK_fix_AC k⁻¹ (K.inv_mem hk)) hxC 1
              (by simpa [pow_one] using hyA)
          exact not_all (hf ▸ hyA) hxB hxC
        rw [mul_smul, mul_smul, mul_smul, fix_of_not_mem_actSupp hxk_notA (H.inv_mem hh),
          smul_inv_smul, fix_of_not_mem_actSupp hxA hh]
      · -- x ∈ C \ (A ∪ B): both H and K fix x!
        rw [mul_smul, mul_smul, mul_smul, fix_of_not_mem_actSupp hxB (K.inv_mem hk),
          fix_of_not_mem_actSupp hxA (H.inv_mem hh), fix_of_not_mem_actSupp hxB hk,
          fix_of_not_mem_actSupp hxA hh]
  rw [htrivL] at hle
  exact le_bot_iff.mp hle

/-- **Fixed-Point-Free `C₅` Automorphism Obstruction on Finite Exponent-5 Groups**
(`Support.md` §6, `Crossing.md` split counting step): if a finite group `N` of exponent dividing `5`
admits an automorphism `φ : MulAut N` satisfying `φ ^ 5 = 1` with trivial fixed-point set
(`∀ x : N, φ x = x → x = 1`), then `N` is trivial (`∀ x : N, x = 1`). -/
theorem exponent_five_fpf_aut_trivial_of_finite {N : Type*} [Group N] [Finite N]
    (h5 : IsExponentFive N) (φ : MulAut N) (hφ5 : φ ^ 5 = 1)
    (hfpf : ∀ x : N, φ x = x → x = 1) : ∀ x : N, x = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  -- Act on N via subgroup ⟨φ⟩ ≤ MulAut N:
  let C : Subgroup (MulAut N) := Subgroup.zpowers φ
  have hC_pg : IsPGroup 5 C := by
    rintro ⟨_, ⟨k, rfl⟩⟩
    refine ⟨1, Subtype.ext ?_⟩
    change (φ ^ k) ^ 5 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hφ5, one_zpow]
  let actC : MulAction C N :=
    { smul := fun g x ↦ g.1 x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have hmod : Nat.card N ≡ Nat.card ↥(@MulAction.fixedPoints C N _ actC) [MOD 5] :=
    @IsPGroup.card_modEq_card_fixedPoints 5 C _ hC_pg _ N actC _
  have hfix_sub : Subsingleton ↥(@MulAction.fixedPoints C N _ actC) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha : a.1 = 1 := hfpf a.1 (a.2 ⟨φ, Subgroup.mem_zpowers φ⟩)
    have hb : b.1 = 1 := hfpf b.1 (b.2 ⟨φ, Subgroup.mem_zpowers φ⟩)
    exact ha.trans hb.symm
  have hfix_nonempty : Nonempty ↥(@MulAction.fixedPoints C N _ actC) :=
    ⟨⟨1, fun g ↦ map_one g.1⟩⟩
  have hfix_card : Nat.card ↥(@MulAction.fixedPoints C N _ actC) = 1 :=
    Nat.card_unique
  rw [hfix_card] at hmod
  intro x
  by_contra hx
  have hdiv5 : orderOf x ∣ 5 := orderOf_dvd_of_pow_eq_one (h5 x)
  have hord5 : orderOf x = 5 :=
    (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdiv5).resolve_left
      (fun h1 ↦ hx (orderOf_eq_one_iff.mp h1))
  have hdvdN : 5 ∣ Nat.card N := hord5 ▸ orderOf_dvd_natCard x
  have h0 : Nat.card N % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvdN
  have h1 : Nat.card N % 5 = 1 := by simpa [Nat.ModEq] using hmod
  omega

end SupportLemmas

/-! ## Section 3: Pentagon Stabilizers, Second-Crossing Factorization & Shear-Row Obstruction -/

section PentagonAndCrossing

/-- **Pentagon Midpoint Fixation** (`Pair.md` §3 eq. (3), `P74`): in any action of a group `G` of
exponent dividing `5`, every element fixing `{v₀, g • v₀, (g ^ 3) • v₀, (g ^ 4) • v₀}` also fixes
the fifth vertex `(g ^ 2) • v₀`. -/
theorem exponent_five_pentagon_stabilizer_fixes_mid {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (g : G) (v₀ : Ω) {h : G}
    (h0 : h • v₀ = v₀) (h1 : h • (g • v₀) = g • v₀)
    (h3 : h • ((g ^ 3) • v₀) = (g ^ 3) • v₀) (h4 : h • ((g ^ 4) • v₀) = (g ^ 4) • v₀) :
    h • ((g ^ 2) • v₀) = (g ^ 2) • v₀ := by
  have s1 : (g * h) • ((g ^ 3) • v₀) = (g ^ 4) • v₀ := by
    rw [mul_smul, h3, ← mul_smul, ← pow_succ']
  have s2 : (g * h) • ((g ^ 4) • v₀) = v₀ := by
    rw [mul_smul, h4, ← mul_smul, ← pow_succ', h5 g, one_smul]
  have s3 : (g * h) • v₀ = g • v₀ := by rw [mul_smul, h0]
  have s4 : (g * h) • (g • v₀) = (g ^ 2) • v₀ := by rw [mul_smul, h1, ← mul_smul, ← sq]
  have s5 := five_steps_eq_start h5 (g * h) ((g ^ 3) • v₀) ((g ^ 4) • v₀) v₀ (g • v₀)
    ((g ^ 2) • v₀) s1 s2 s3 s4
  rw [mul_smul, show (g ^ 3 : G) = g * g ^ 2 from pow_succ' g 2, mul_smul] at s5
  exact MulAction.injective g s5

private lemma pentagon_stab_left_normal {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (g : G) (v₀ : Ω) {h : G}
    (hh : h ∈ pointwiseStab G Ω {v₀, (g ^ 4) • v₀}) :
    (((pointwiseStab G Ω {v₀, (g ^ 4) • v₀, g • v₀}) ⊓
      (pointwiseStab G Ω {v₀, (g ^ 4) • v₀, (g ^ 3) • v₀}).map
        (MulAut.conj h).toMonoidHom).subgroupOf
      (pointwiseStab G Ω {v₀, (g ^ 4) • v₀, g • v₀})).Normal := by
  let H := pointwiseStab G Ω {v₀, (g ^ 4) • v₀}
  let C := pointwiseStab G Ω {v₀, (g ^ 4) • v₀, g • v₀}
  let D := pointwiseStab G Ω {v₀, (g ^ 4) • v₀, (g ^ 3) • v₀}
  have hC_le_H : C ≤ H := fun u hu x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with hx0 | hx4
    · rw [hx0]; exact hu v₀ (by simp)
    · rw [Set.mem_singleton_iff.mp hx4]; exact hu ((g ^ 4) • v₀) (by simp)
  have eq3 : ∀ k ∈ H, (k * g * k * g * k) • (g • v₀) = (g ^ 3) • v₀ := by
    intro k hk
    have hid : k * g * k * g * k * g = g⁻¹ * k⁻¹ * g⁻¹ * k⁻¹ := by
      apply mul_left_cancel (a := (k * g) ^ 2)
      have p5 : (k * g) ^ 2 * (k * g * k * g * k * g) = (k * g) ^ 5 := by
        rw [pow5_eq, sq]; group
      rw [p5, h5 (k * g), sq]
      group
    have hact : (k * g * k * g * k * g) • v₀ = (g ^ 3) • v₀ := by
      rw [hid, mul_assoc, mul_assoc, mul_smul, mul_smul, mul_smul]
      have hk0 : k⁻¹ • v₀ = v₀ := (H.inv_mem hk) v₀ (by simp)
      have hk4 : k⁻¹ • ((g ^ 4) • v₀) = (g ^ 4) • v₀ := (H.inv_mem hk) ((g ^ 4) • v₀) (by simp)
      rw [hk0, pow_inv_five h5 g, hk4, ← mul_smul, ← pow_add, ← smul_mod_five h5 g (4 + 4)]
    rwa [mul_smul (k * g * k * g * k) g v₀] at hact
  let k₀ := h⁻¹
  have hk₀ : k₀ ∈ H := H.inv_mem hh
  let p := (g * k₀) • (g • v₀)
  let q := h • ((g ^ 3) • v₀)
  have eq4 : ∀ c ∈ C, (g * k₀) • (c • p) = c⁻¹ • q := by
    intro c hc
    have hkc : k₀ * c ∈ H := H.mul_mem hk₀ (hC_le_H hc)
    have hstep := eq3 (k₀ * c) hkc
    have hcv1 : c • (g • v₀) = g • v₀ := hc (g • v₀) (by simp)
    have hsplit : ((k₀ * c) * g * (k₀ * c) * g * (k₀ * c)) • (g • v₀) =
        k₀ • (c • ((g * k₀) • (c • p))) := by
      dsimp [p]
      calc ((k₀ * c) * g * (k₀ * c) * g * (k₀ * c)) • (g • v₀)
          = ((k₀ * c * (g * k₀) * c * (g * k₀)) * c) • (g • v₀) := by
            congr 1; group
        _ = (k₀ * c * (g * k₀) * c * (g * k₀)) • (c • (g • v₀)) := mul_smul _ c _
        _ = (k₀ * (c * ((g * k₀) * (c * (g * k₀))))) • (g • v₀) := by
            rw [hcv1]; congr 1; group
        _ = k₀ • (c • ((g * k₀) • (c • ((g * k₀) • (g • v₀))))) := by
            rw [mul_smul k₀, mul_smul c, mul_smul (g * k₀), mul_smul c]
    rw [hsplit] at hstep
    have t1 := congrArg (fun y : Ω ↦ c⁻¹ • (h • y)) hstep
    dsimp [k₀, q] at t1 ⊢
    rwa [smul_inv_smul, inv_smul_smul] at t1
  have hgk_p : (g * k₀) • p = q := by
    have t := eq4 1 C.one_mem
    simpa using t
  have mem_Dh_iff : ∀ u ∈ C, u ∈ D.map (MulAut.conj h).toMonoidHom ↔ u • q = q := by
    intro u hu
    constructor
    · rintro ⟨d, hd, rfl⟩
      change (h * d * h⁻¹) • (h • ((g ^ 3) • v₀)) = h • ((g ^ 3) • v₀)
      rw [mul_smul, mul_smul, inv_smul_smul, hd ((g ^ 3) • v₀) (by simp)]
    · intro huq
      refine Subgroup.mem_map.mpr ⟨h⁻¹ * u * h, ?_, ?_⟩
      · intro x hx
        have hdH : h⁻¹ * u * h ∈ H := H.mul_mem (H.mul_mem hk₀ (hC_le_H hu)) hh
        rcases Set.mem_insert_iff.mp hx with hx0 | hrest
        · rw [hx0]; exact hdH v₀ (by simp)
        · rcases Set.mem_insert_iff.mp hrest with hx4 | hx3
          · rw [hx4]; exact hdH ((g ^ 4) • v₀) (by simp)
          · rw [Set.mem_singleton_iff.mp hx3, mul_smul, mul_smul]
            change h⁻¹ • (u • q) = (g ^ 3) • v₀
            rw [huq]; dsimp [q]; rw [inv_smul_smul]
      · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
        group
  have fix_p_iff_fix_q : ∀ u ∈ C, u • p = p ↔ u • q = q := by
    intro u hu
    calc u • p = p
        ↔ (g * k₀) • (u • p) = (g * k₀) • p := (MulAction.injective (g * k₀)).eq_iff.symm
      _ ↔ u⁻¹ • q = q := by rw [eq4 u hu, hgk_p]
      _ ↔ u • q = q :=
        ⟨fun h1 ↦ by have t := congrArg (u • ·) h1; rwa [smul_inv_smul, eq_comm] at t,
         fun h1 ↦ by have t := congrArg (u⁻¹ • ·) h1; rwa [inv_smul_smul, eq_comm] at t⟩
  refine ⟨fun n_sub hn c_sub ↦ ?_⟩
  let n := n_sub.1
  let c := c_sub.1
  have hnC : n ∈ C := n_sub.2
  have hcC : c ∈ C := c_sub.2
  have hnDh : n ∈ D.map (MulAut.conj h).toMonoidHom := hn.2
  refine ⟨C.mul_mem (C.mul_mem hcC hnC) (C.inv_mem hcC), ?_⟩
  change c * n * c⁻¹ ∈ D.map (MulAut.conj h).toMonoidHom
  rw [mem_Dh_iff _ (C.mul_mem (C.mul_mem hcC hnC) (C.inv_mem hcC))]
  have hn_inv_C : n⁻¹ ∈ C := C.inv_mem hnC
  have hn_inv_Dh : n⁻¹ ∈ D.map (MulAut.conj h).toMonoidHom :=
    (D.map (MulAut.conj h).toMonoidHom).inv_mem hnDh
  have hnq : n⁻¹ • q = q := (mem_Dh_iff n⁻¹ hn_inv_C).mp hn_inv_Dh
  have hnp : n⁻¹ • p = p := (fix_p_iff_fix_q n⁻¹ hn_inv_C).mpr hnq
  have hc1_p : (c * n⁻¹) • p = c • p := by rw [mul_smul, hnp]
  have heq_q : (c * n⁻¹)⁻¹ • q = c⁻¹ • q := by
    rw [← eq4 (c * n⁻¹) (C.mul_mem hcC hn_inv_C), ← eq4 c hcC, hc1_p]
  have t := congrArg (c • ·) heq_q
  rwa [smul_inv_smul, ← mul_smul, show c * (c * n⁻¹)⁻¹ = c * n * c⁻¹ by group] at t

/-- **Pentagon Two-Point Stabilizer Intersection Normality** (`Pair.md` §3, `P74`):
on any 5-cycle `v_i = (g ^ i) • v₀` of an exponent-5 action, for the two-point stabilizer
`H = G_{v₀, v₄}`, three-point stabilizers `C = G_{v₀, v₄, v₁}` and `D = G_{v₀, v₄, v₃}`, and
five-point stabilizer `E = C ⊓ D`, every `h ∈ H` satisfies `C ⊓ D^h ◁ C`, `D ⊓ C^h ◁ D`, and
`E ⊓ E^h ◁ E`. -/
theorem exponent_five_pentagon_stabilizer_inter_normal {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (g : G) (v₀ : Ω) {h : G}
    (hh : h ∈ pointwiseStab G Ω {v₀, (g ^ 4) • v₀}) :
    let C := pointwiseStab G Ω {v₀, (g ^ 4) • v₀, g • v₀}
    let D := pointwiseStab G Ω {v₀, (g ^ 4) • v₀, (g ^ 3) • v₀}
    let E := C ⊓ D
    let φ := (MulAut.conj h).toMonoidHom
    ((C ⊓ D.map φ).subgroupOf C).Normal ∧
      ((D ⊓ C.map φ).subgroupOf D).Normal ∧
      ((E ⊓ E.map φ).subgroupOf E).Normal := by
  intro C D E φ
  have hCD : ((C ⊓ D.map φ).subgroupOf C).Normal :=
    pentagon_stab_left_normal h5 g v₀ hh
  have hDC : ((D ⊓ C.map φ).subgroupOf D).Normal := by
    let g' := g ^ 4
    let v₀' := (g ^ 4) • v₀
    have hv4' : (g' ^ 4) • v₀' = v₀ := by
      dsimp [g', v₀']
      rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g (4 * 4 + 4),
        show (4 * 4 + 4) % 5 = 0 from rfl, pow_zero, one_smul]
    have hv1' : g' • v₀' = (g ^ 3) • v₀ := by
      dsimp [g', v₀']
      rw [← mul_smul, ← pow_add, ← smul_mod_five h5 g (4 + 4)]
    have hv3' : (g' ^ 3) • v₀' = g • v₀ := by
      dsimp [g', v₀']
      rw [← mul_smul, ← pow_mul, ← pow_add, ← smul_mod_five h5 g (4 * 3 + 4)]
      simp
    have hH_eq : pointwiseStab G Ω {v₀', (g' ^ 4) • v₀'} =
        pointwiseStab G Ω {v₀, (g ^ 4) • v₀} := by
      rw [hv4', Set.pair_comm]
    have hC'_eq : pointwiseStab G Ω {v₀', (g' ^ 4) • v₀', g' • v₀'} = D := by
      dsimp [D]
      rw [hv4', hv1']
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hD'_eq : pointwiseStab G Ω {v₀', (g' ^ 4) • v₀', (g' ^ 3) • v₀'} = C := by
      dsimp [C]
      rw [hv4', hv3']
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hrev := pentagon_stab_left_normal h5 g' v₀' (hH_eq.symm ▸ hh)
    rwa [hC'_eq, hD'_eq] at hrev
  refine ⟨hCD, hDC, ⟨fun n_sub hn e_sub ↦ ?_⟩⟩
  let n := n_sub.1
  let e := e_sub.1
  have hnE : n ∈ E := n_sub.2
  have heE : e ∈ E := e_sub.2
  have hnEh : n ∈ E.map φ := hn.2
  have hmap_inf : E.map φ = C.map φ ⊓ D.map φ :=
    Subgroup.map_inf_eq C D φ (MulAut.conj h).injective
  rw [hmap_inf] at hnEh ⊢
  have h1 : (⟨n, hnE.1⟩ : ↥C) ∈ (C ⊓ D.map φ).subgroupOf C := ⟨hnE.1, hnEh.2⟩
  have h1c := hCD.conj_mem _ h1 ⟨e, heE.1⟩
  have h2 : (⟨n, hnE.2⟩ : ↥D) ∈ (D ⊓ C.map φ).subgroupOf D := ⟨hnE.2, hnEh.1⟩
  have h2c := hDC.conj_mem _ h2 ⟨e, heE.2⟩
  exact ⟨E.mul_mem (E.mul_mem heE hnE) (E.inv_mem heE), h2c.2, h1c.2⟩

/-- Positive commutator `[x, y]⁺ = x y x⁻¹ y⁻¹` used in `Crossing.md` (`P85`). -/
def commPlus {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- Crossing word `F(i) = [u^i v^{-i}, v^{-i} u^i]⁺` of `FourTower.md` and `Crossing.md`. -/
def crossF {G : Type*} [Group G] (i : ℕ) (u v : G) : G :=
  commPlus (u ^ i * (v ^ i)⁻¹) ((v ^ i)⁻¹ * u ^ i)

/-- **Second-Crossing Factorization** (`Crossing.md`, `P85`): for any pair `u, v` in a group `G` of
exponent dividing `5`, with `X = crossF 1 u v` and `Y = crossF 2 u v`,
`Y⁻¹ = X^{u² v²} X^u = X^{v⁻¹} X^{v⁻² u⁻²}` (where `x^g = g⁻¹ x g`). -/
theorem exponent_five_second_crossing_factorization {G : Type*} [Group G]
    (h5 : IsExponentFive G) (u v : G) :
    (crossF 2 u v)⁻¹ =
        ((u ^ 2 * v ^ 2)⁻¹ * crossF 1 u v * (u ^ 2 * v ^ 2)) * (u⁻¹ * crossF 1 u v * u) ∧
      (crossF 2 u v)⁻¹ =
        (v * crossF 1 u v * v⁻¹) * ((u ^ 2 * v ^ 2) * crossF 1 u v * (u ^ 2 * v ^ 2)⁻¹) := by
  have first_fac : ∀ a b : G,
      (crossF 2 a b)⁻¹ =
        ((a ^ 2 * b ^ 2)⁻¹ * crossF 1 a b * (a ^ 2 * b ^ 2)) * (a⁻¹ * crossF 1 a b * a) := by
    intro a b
    let p := a * b⁻¹
    let t := a * p * a⁻¹
    let q := a⁻¹ * p * a
    let r := a⁻¹ * q * a
    let s := a⁻¹ * r * a
    have htp : t * p = a ^ 2 * (b ^ 2)⁻¹ := by dsimp [t, p]; simp only [sq]; group
    have hqr : q * r = (b ^ 2)⁻¹ * a ^ 2 := by dsimp [q, r, p]; simp only [sq]; group
    have hs : s = (a ^ 2)⁻¹ * b⁻¹ * a ^ 3 := by
      dsimp [s, r, q, p]
      rw [pow3_eq, sq]
      group
    have hnorm1 : t * p * q * r * s = 1 := by
      have h1 : t * p * q * r * s = a ^ 2 * (b⁻¹) ^ 5 * a ^ 3 := by
        have p1 : t * p * q * r * s = (t * p) * (q * r) * s := by group
        rw [p1, htp, hqr, hs, pow5_eq, pow3_eq, sq]
        group
      rw [h1, h5 b⁻¹, mul_one, ← pow_add, h5 a]
    have ha_inv3 : a⁻¹ * (a ^ 2)⁻¹ = a ^ 2 := by
      apply mul_left_cancel (a := a ^ 3)
      have lhs : a ^ 3 * (a⁻¹ * (a ^ 2)⁻¹) = 1 := by
        rw [pow3_eq, sq]; group
      rw [lhs, ← pow_add, h5 a]
    have hnorm2 : r * q * p * t * s = 1 := by
      have hts : t * s = a ^ 2 * b⁻¹ * a ^ 2 * b⁻¹ * a ^ 3 := by
        calc t * s = a ^ 2 * b⁻¹ * (a⁻¹ * (a ^ 2)⁻¹) * b⁻¹ * a ^ 3 := by
              dsimp [t, p]; rw [hs]; simp only [sq]; group
          _ = a ^ 2 * b⁻¹ * a ^ 2 * b⁻¹ * a ^ 3 := by rw [ha_inv3]
      have h1 : r * q * p * t * s = a⁻¹ * (b⁻¹ * a ^ 2) ^ 5 * a := by
        have p1 : r * q * p * t * s = r * q * p * (t * s) := by group
        rw [p1, hts]
        dsimp [r, q, p]
        simp only [pow5_eq, pow3_eq, sq]
        group
      rw [h1, h5 (b⁻¹ * a ^ 2), mul_one, inv_mul_cancel]
    have htpqr : t * p * q * r = r * q * p * t :=
      mul_right_cancel (hnorm1.trans hnorm2.symm)
    have hY : crossF 2 a b =
        (r * q * r⁻¹ * q⁻¹) * ((q * r) * (p * t * p⁻¹ * t⁻¹) * (q * r)⁻¹) := by
      calc crossF 2 a b
          = (t * p) * (q * r) * (t * p)⁻¹ * (q * r)⁻¹ := by
            dsimp [crossF, commPlus]; rw [htp, hqr]
        _ = (t * p * q * r) * (q * r * t * p)⁻¹ := by group
        _ = (r * q * p * t) * (q * r * t * p)⁻¹ := by rw [htpqr]
        _ = (r * q * r⁻¹ * q⁻¹) * ((q * r) * (p * t * p⁻¹ * t⁻¹) * (q * r)⁻¹) := by group
    have hrq : r * q * r⁻¹ * q⁻¹ = (a⁻¹ * crossF 1 a b * a)⁻¹ := by
      simp only [r, q, p, crossF, commPlus, pow_one, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left, mul_inv_cancel_left]
    have hpt : p * t * p⁻¹ * t⁻¹ = (a * crossF 1 a b * a⁻¹)⁻¹ := by
      simp only [t, p, crossF, commPlus, pow_one, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left]
    have hqra : q * r * a = (a ^ 2 * b ^ 2)⁻¹ := by
      rw [hqr]
      have ha3 : a ^ 2 * a = (a ^ 2)⁻¹ := by
        apply mul_left_cancel (a := a ^ 2)
        have p5 : a ^ 2 * (a ^ 2 * a) = a ^ 5 := by
          rw [pow5_eq, sq]; group
        rw [p5, h5 a, mul_inv_cancel]
      rw [mul_assoc, ha3]; group
    have hmid : (q * r) * (p * t * p⁻¹ * t⁻¹) * (q * r)⁻¹ =
        ((a ^ 2 * b ^ 2)⁻¹ * crossF 1 a b * (a ^ 2 * b ^ 2))⁻¹ := by
      rw [hpt]
      have h1 : (q * r) * (a * crossF 1 a b * a⁻¹)⁻¹ * (q * r)⁻¹ =
          ((q * r * a) * crossF 1 a b * (q * r * a)⁻¹)⁻¹ := by group
      rw [h1, hqra, inv_inv]
    rw [hY, hrq, hmid]
    group
  refine ⟨first_fac u v, ?_⟩
  have hswap := first_fac v⁻¹ u⁻¹
  have hf1 : crossF 1 v⁻¹ u⁻¹ = (crossF 1 u v)⁻¹ := by
    simp only [crossF, commPlus, pow_one, mul_inv_rev, inv_inv, mul_assoc]
  have hf2 : crossF 2 v⁻¹ u⁻¹ = (crossF 2 u v)⁻¹ := by
    dsimp [crossF, commPlus]; simp only [sq]; group
  have huv2 : v⁻¹ ^ 2 * u⁻¹ ^ 2 = (u ^ 2 * v ^ 2)⁻¹ := by simp only [inv_pow]; group
  rw [hf1, hf2, inv_inv, huv2, inv_inv, inv_inv] at hswap
  have hinv := congrArg Inv.inv hswap
  rw [show (((u ^ 2 * v ^ 2) * (crossF 1 u v)⁻¹ * (u ^ 2 * v ^ 2)⁻¹) *
      (v * (crossF 1 u v)⁻¹ * v⁻¹))⁻¹ =
    (v * crossF 1 u v * v⁻¹) * ((u ^ 2 * v ^ 2) * crossF 1 u v * (u ^ 2 * v ^ 2)⁻¹) by group]
    at hinv
  exact hinv

/-- **Two Crossing Laws Give Opposite Weighted-Translate Commutation** (`Crossing.md` §2, `P85`):
if `X = F(1)` commutes with both `Y = F(2)` and `[Q₂, X^{u⁻¹}]⁺` (`Q₂ = v⁻² u²`), then `X`
commutes with `X^{u⁻¹} X^u = (u X u⁻¹) (u⁻¹ X u)`. -/
theorem exponent_five_two_crossing_laws_give_weighted_translate {G : Type*} [Group G]
    (h5 : IsExponentFive G) (u v : G)
    (hXY : Commute (crossF 1 u v) (crossF 2 u v))
    (hXQ : Commute (crossF 1 u v) (commPlus ((v ^ 2)⁻¹ * u ^ 2) (u * crossF 1 u v * u⁻¹))) :
    Commute (crossF 1 u v) ((u * crossF 1 u v * u⁻¹) * (u⁻¹ * crossF 1 u v * u)) := by
  let X := crossF 1 u v
  let Z := (u ^ 2 * v ^ 2)⁻¹ * X * (u ^ 2 * v ^ 2)
  let E := u * X * u⁻¹
  let T := u⁻¹ * X * u
  have hZT : Commute X (Z * T) := by
    have hinv : Commute X (crossF 2 u v)⁻¹ := hXY.inv_right
    rwa [(exponent_five_second_crossing_factorization h5 u v).1] at hinv
  have hQ2_eq : commPlus ((v ^ 2)⁻¹ * u ^ 2) E = Z * E⁻¹ := by
    dsimp [commPlus, Z, E]
    have hu3 : u ^ 2 * u = (u ^ 2)⁻¹ := by
      apply mul_left_cancel (a := u ^ 2)
      have p5 : u ^ 2 * (u ^ 2 * u) = u ^ 5 := by
        rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ,
          show (4 : ℕ) = 2 + 2 from rfl, pow_add]
        group
      rw [p5, h5 u, mul_inv_cancel]
    have h1 : ((v ^ 2)⁻¹ * u ^ 2) * (u * X * u⁻¹) * ((v ^ 2)⁻¹ * u ^ 2)⁻¹ * (u * X * u⁻¹)⁻¹ =
        (((v ^ 2)⁻¹ * (u ^ 2 * u)) * X * ((v ^ 2)⁻¹ * (u ^ 2 * u))⁻¹) * (u * X * u⁻¹)⁻¹ := by
      group
    rw [h1, hu3]
    group
  have hZE : Commute X (Z * E⁻¹) := by rwa [hQ2_eq] at hXQ
  have hprod : Commute X ((Z * E⁻¹)⁻¹ * (Z * T)) := hZE.inv_right.mul_right hZT
  have hcancel : (Z * E⁻¹)⁻¹ * (Z * T) = E * T := by group
  rwa [hcancel] at hprod

end PentagonAndCrossing

section ShearRowsAndResidual

/-- **`S17` Palindrome Adjacency Equivalence** (`ShearRows.md` §1, `JSix7`): in any group `G` of
exponent dividing `5`, replacing `l` by `(l (t⁻¹ l t))² l` preserves finiteness of `⟨l, t⟩`. -/
theorem exponent_five_palindrome_s17_finite_iff {G : Type*} [Group G]
    (h5 : IsExponentFive G) (l t : G) :
    Finite ↥(Subgroup.closure ({(l * (t⁻¹ * l * t)) ^ 2 * l, t} : Set G)) ↔
      Finite ↥(Subgroup.closure ({l, t} : Set G)) := by
  let s := t⁻¹ * l * t
  let r := (l * s) ^ 3
  let m := r⁻¹ * l
  let q := t * m⁻¹
  have hr_inv : r⁻¹ = (l * s) ^ 2 := by
    symm
    apply eq_inv_of_mul_eq_one_left
    dsimp [r]
    rw [← pow_add, h5 (l * s)]
  have hm_eq : m = (l * s) ^ 2 * l := by dsimp [m]; rw [hr_inv]
  have hl_rm : l = r * m := by dsimp [m]; group
  have hmr_s : m⁻¹ * r = s := by
    dsimp [m, r]
    have h6 : (l * s) ^ 3 * (l * s) ^ 3 = (l * s) ^ 5 * (l * s) := by
      rw [← pow_add, show (3 + 3 : ℕ) = 5 + 1 from rfl, pow_succ]
    calc (r⁻¹ * l)⁻¹ * r = l⁻¹ * ((l * s) ^ 3 * (l * s) ^ 3) := by dsimp [r]; group
      _ = l⁻¹ * ((l * s) ^ 5 * (l * s)) := by rw [h6]
      _ = s := by rw [h5 (l * s), one_mul, inv_mul_cancel_left]
  have hqr : r⁻¹ * q * r = m * t := by
    apply mul_left_cancel (a := r)
    calc r * (r⁻¹ * q * r) = t * (m⁻¹ * r) := by dsimp [q]; group
      _ = t * (t⁻¹ * l * t) := by rw [hmr_s]
      _ = l * t := by group
      _ = r * (m * t) := by rw [hl_rm, mul_assoc]
  have hqqr : q * (r⁻¹ * q * r) = t ^ 2 := by
    rw [hqr]; dsimp [q]; rw [sq]; group
  have ht_of_t2 : ∀ K : Subgroup G, t ^ 2 ∈ K → t ∈ K := by
    intro K ht2
    have ht6 : (t ^ 2) ^ 3 ∈ K := K.pow_mem ht2 3
    have h6 : (t ^ 2) ^ 3 = t ^ 5 * t := by
      rw [← pow_mul, show (2 * 3 : ℕ) = 5 + 1 from rfl, pow_succ]
    rwa [h6, h5 t, one_mul] at ht6
  have hcl1 : Subgroup.closure ({q, r⁻¹ * q * r} : Set G) =
      Subgroup.closure ({m, t} : Set G) := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      let R := Subgroup.closure ({m, t} : Set G)
      have hmR : m ∈ R := Subgroup.subset_closure (by simp)
      have htR : t ∈ R := Subgroup.subset_closure (by simp)
      rw [hqr]
      exact Set.pair_subset_iff.mpr ⟨R.mul_mem htR (R.inv_mem hmR), R.mul_mem hmR htR⟩
    · apply (Subgroup.closure_le _).mpr
      let L := Subgroup.closure ({q, r⁻¹ * q * r} : Set G)
      have hqL : q ∈ L := Subgroup.subset_closure (by simp)
      have hqrL : r⁻¹ * q * r ∈ L := Subgroup.subset_closure (by simp)
      have ht2L : t ^ 2 ∈ L := hqqr ▸ L.mul_mem hqL hqrL
      have htL : t ∈ L := ht_of_t2 L ht2L
      have hmL : m ∈ L := by
        have hmtL : m * t ∈ L := hqr ▸ hqrL
        simpa only [mul_inv_cancel_right] using L.mul_mem hmtL (L.inv_mem htL)
      exact Set.pair_subset_iff.mpr ⟨hmL, htL⟩
  have hcl2 : Subgroup.closure ({q, r} : Set G) = Subgroup.closure ({l, t} : Set G) := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      let R := Subgroup.closure ({l, t} : Set G)
      have hlR : l ∈ R := Subgroup.subset_closure (by simp)
      have htR : t ∈ R := Subgroup.subset_closure (by simp)
      have hsR : s ∈ R := R.mul_mem (R.mul_mem (R.inv_mem htR) hlR) htR
      have hrR : r ∈ R := R.pow_mem (R.mul_mem hlR hsR) 3
      have hmR : m ∈ R := R.mul_mem (R.inv_mem hrR) hlR
      exact Set.pair_subset_iff.mpr ⟨R.mul_mem htR (R.inv_mem hmR), hrR⟩
    · apply (Subgroup.closure_le _).mpr
      let L := Subgroup.closure ({q, r} : Set G)
      have hqL : q ∈ L := Subgroup.subset_closure (by simp)
      have hrL : r ∈ L := Subgroup.subset_closure (by simp)
      have hsub : Subgroup.closure ({m, t} : Set G) ≤ L := by
        rw [← hcl1]
        exact (Subgroup.closure_le _).mpr (Set.pair_subset_iff.mpr
          ⟨hqL, L.mul_mem (L.mul_mem (L.inv_mem hrL) hqL) hrL⟩)
      have hmL : m ∈ L := hsub (Subgroup.subset_closure (by simp))
      have htL : t ∈ L := hsub (Subgroup.subset_closure (by simp))
      exact Set.pair_subset_iff.mpr ⟨hl_rm ▸ L.mul_mem hrL hmL, htL⟩
  have hadj := exponent_five_adjacent_finite_iff h5 q r
  rwa [hcl1, hcl2, hm_eq] at hadj

/-- `ShearRows.md` §1 conjugate `y = a⁻¹ b a = b₁` in `Burnside25`. -/
def b25ShearY : Burnside25 := b25_b1

/-- `ShearRows.md` §1 conjugate `z = a⁻² b a²` in `Burnside25`. -/
def b25ShearZ : Burnside25 := (b25A ^ 2)⁻¹ * b25B * b25A ^ 2

/-- `ShearRows.md` §1 conjugate `z' = y² z y⁻²` in `Burnside25`. -/
def b25ShearZ' : Burnside25 := b25ShearY ^ 2 * b25ShearZ * (b25ShearY ^ 2)⁻¹

/-- `ShearRows.md` §1 palindrome word `x = (z' y² z')² z' y` in `Burnside25`. -/
def b25ShearX : Burnside25 :=
  (b25ShearZ' * b25ShearY ^ 2 * b25ShearZ') ^ 2 * (b25ShearZ' * b25ShearY)

/-- `ShearRows.md` §1 generator `e = (x^{y⁻¹})⁻¹ x^y` in `Burnside25`. -/
def b25ShearE : Burnside25 :=
  (b25ShearY * b25ShearX * b25ShearY⁻¹)⁻¹ * (b25ShearY⁻¹ * b25ShearX * b25ShearY)

/-- `ShearRows.md` §1 generator `f = T(e) = e^{y⁻¹}` in `Burnside25`. -/
def b25ShearF : Burnside25 := b25ShearY * b25ShearE * b25ShearY⁻¹

/-- **`ShearRows.md` §1 Pair Equivalence (`JSix7`)**: `B(2,5)` is infinite if and only if the
2-generator shear subgroup `D = ⟨e, f⟩` (`f = e^{y⁻¹}`) is infinite. -/
theorem burnside25_infinite_iff_shear_ef_infinite :
    Burnside25Infinite ↔
      Infinite ↥(Subgroup.closure ({b25ShearE, b25ShearF} : Set Burnside25)) := by
  have h5 := burnside25_exponent_five
  let y := b25ShearY
  let z := b25ShearZ
  let z' := b25ShearZ'
  let x := b25ShearX
  let e := b25ShearE
  let f := b25ShearF
  have hy_of_y2 : ∀ K : Subgroup Burnside25, y ^ 2 ∈ K → y ∈ K := by
    intro K hy2
    have hy6 : (y ^ 2) ^ 3 ∈ K := K.pow_mem hy2 3
    have h6 : (y ^ 2) ^ 3 = y ^ 5 * y := by
      rw [← pow_mul, show (2 * 3 : ℕ) = 5 + 1 from rfl, pow_succ]
    rwa [h6, h5 y, one_mul] at hy6
  have step1 : Finite ↥(Subgroup.closure ({e, f} : Set Burnside25)) ↔
      Finite ↥(Subgroup.closure ({e, y} : Set Burnside25)) := by
    have hadj := exponent_five_adjacent_finite_iff h5 e y⁻¹
    have hf_eq : (y⁻¹)⁻¹ * e * y⁻¹ = f := by dsimp [f, b25ShearF]; rw [inv_inv]
    have hcl : Subgroup.closure ({e, y⁻¹} : Set Burnside25) =
        Subgroup.closure ({e, y} : Set Burnside25) := by
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        let R := Subgroup.closure ({e, y} : Set Burnside25)
        exact Set.pair_subset_iff.mpr
          ⟨Subgroup.subset_closure (by simp), R.inv_mem (Subgroup.subset_closure (by simp))⟩
      · apply (Subgroup.closure_le _).mpr
        let L := Subgroup.closure ({e, y⁻¹} : Set Burnside25)
        have hyi : y⁻¹ ∈ L := Subgroup.subset_closure (by simp)
        exact Set.pair_subset_iff.mpr
          ⟨Subgroup.subset_closure (by simp), by simpa using L.inv_mem hyi⟩
    rwa [hf_eq, hcl] at hadj
  have step2 : Finite ↥(Subgroup.closure ({e, y} : Set Burnside25)) ↔
      Finite ↥(Subgroup.closure ({x, y⁻¹} : Set Burnside25)) := by
    have hcl_ey : Subgroup.closure ({e, y} : Set Burnside25) =
        Subgroup.closure ({y ^ 2, x⁻¹ * y ^ 2 * x} : Set Burnside25) := by
      have he_id : e = y * ((x⁻¹ * (y ^ 2)⁻¹ * x) * y ^ 2) * y⁻¹ := by
        dsimp [e, b25ShearE, x, y]; simp only [sq]; group
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        let R := Subgroup.closure ({y ^ 2, x⁻¹ * y ^ 2 * x} : Set Burnside25)
        have hy2R : y ^ 2 ∈ R := Subgroup.subset_closure (by simp)
        have hyR : y ∈ R := hy_of_y2 R hy2R
        have hxy2R : x⁻¹ * y ^ 2 * x ∈ R := Subgroup.subset_closure (by simp)
        have hxy2_inv : x⁻¹ * (y ^ 2)⁻¹ * x = (x⁻¹ * y ^ 2 * x)⁻¹ := by group
        have heR : e ∈ R := by
          rw [he_id, hxy2_inv]
          exact R.mul_mem (R.mul_mem hyR (R.mul_mem (R.inv_mem hxy2R) hy2R)) (R.inv_mem hyR)
        exact Set.pair_subset_iff.mpr ⟨heR, hyR⟩
      · apply (Subgroup.closure_le _).mpr
        let L := Subgroup.closure ({e, y} : Set Burnside25)
        have heL : e ∈ L := Subgroup.subset_closure (by simp)
        have hyL : y ∈ L := Subgroup.subset_closure (by simp)
        have hy2L : y ^ 2 ∈ L := L.pow_mem hyL 2
        have hmid : x⁻¹ * (y ^ 2)⁻¹ * x = (y⁻¹ * e * y) * (y ^ 2)⁻¹ := by
          rw [he_id]; group
        have hxy2_inv_L : x⁻¹ * (y ^ 2)⁻¹ * x ∈ L := by
          rw [hmid]
          exact L.mul_mem (L.mul_mem (L.mul_mem (L.inv_mem hyL) heL) hyL) (L.inv_mem hy2L)
        have hxy2_L : x⁻¹ * y ^ 2 * x ∈ L := by
          have h1 := L.inv_mem hxy2_inv_L
          rwa [show (x⁻¹ * (y ^ 2)⁻¹ * x)⁻¹ = x⁻¹ * y ^ 2 * x by group] at h1
        exact Set.pair_subset_iff.mpr ⟨hy2L, hxy2_L⟩
    have hadj := exponent_five_adjacent_finite_iff h5 (y ^ 2) x
    have hcl_y2x : Subgroup.closure ({y ^ 2, x} : Set Burnside25) =
        Subgroup.closure ({x, y⁻¹} : Set Burnside25) := by
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        let R := Subgroup.closure ({x, y⁻¹} : Set Burnside25)
        have hxR : x ∈ R := Subgroup.subset_closure (by simp)
        have hyiR : y⁻¹ ∈ R := Subgroup.subset_closure (by simp)
        have hyR : y ∈ R := by simpa using R.inv_mem hyiR
        exact Set.pair_subset_iff.mpr ⟨R.pow_mem hyR 2, hxR⟩
      · apply (Subgroup.closure_le _).mpr
        let L := Subgroup.closure ({y ^ 2, x} : Set Burnside25)
        have hy2L : y ^ 2 ∈ L := Subgroup.subset_closure (by simp)
        have hxL : x ∈ L := Subgroup.subset_closure (by simp)
        exact Set.pair_subset_iff.mpr ⟨hxL, L.inv_mem (hy_of_y2 L hy2L)⟩
    rw [hcl_ey, hcl_y2x.symm]
    exact hadj
  have step3 : Finite ↥(Subgroup.closure ({x, y⁻¹} : Set Burnside25)) ↔
      Finite ↥(Subgroup.closure ({z' * y, y⁻¹} : Set Burnside25)) := by
    have hx_pal : ((z' * y) * ((y⁻¹)⁻¹ * (z' * y) * y⁻¹)) ^ 2 * (z' * y) = x := by
      dsimp [x, b25ShearX, z', y]; simp only [sq]; group
    rw [← hx_pal]
    exact exponent_five_palindrome_s17_finite_iff h5 (z' * y) y⁻¹
  have step4 : Finite ↥(Subgroup.closure ({z' * y, y⁻¹} : Set Burnside25)) ↔
      Finite ↥(Subgroup.closure ({b25_b0, b25_b1} : Set Burnside25)) := by
    have hcl_zy : Subgroup.closure ({z' * y, y⁻¹} : Set Burnside25) =
        Subgroup.closure ({y, z} : Set Burnside25) := by
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        let R := Subgroup.closure ({y, z} : Set Burnside25)
        have hyR : y ∈ R := Subgroup.subset_closure (by simp)
        have hzR : z ∈ R := Subgroup.subset_closure (by simp)
        have hz'R : z' ∈ R :=
          R.mul_mem (R.mul_mem (R.pow_mem hyR 2) hzR) (R.inv_mem (R.pow_mem hyR 2))
        exact Set.pair_subset_iff.mpr ⟨R.mul_mem hz'R hyR, R.inv_mem hyR⟩
      · apply (Subgroup.closure_le _).mpr
        let L := Subgroup.closure ({z' * y, y⁻¹} : Set Burnside25)
        have hzyL : z' * y ∈ L := Subgroup.subset_closure (by simp)
        have hyiL : y⁻¹ ∈ L := Subgroup.subset_closure (by simp)
        have hyL : y ∈ L := by simpa using L.inv_mem hyiL
        have hz'L : z' ∈ L := by simpa only [mul_inv_cancel_right] using L.mul_mem hzyL hyiL
        have hz_eq : z = (y ^ 2)⁻¹ * z' * y ^ 2 := by
          dsimp [z', b25ShearZ', z, y]; simp only [sq]; group
        have hzL : z ∈ L := by
          rw [hz_eq]
          exact L.mul_mem (L.mul_mem (L.inv_mem (L.pow_mem hyL 2)) hz'L) (L.pow_mem hyL 2)
        exact Set.pair_subset_iff.mpr ⟨hyL, hzL⟩
    rw [hcl_zy]
    let φ := MulAut.conj b25A⁻¹
    have hmap : (Subgroup.closure ({b25_b0, b25_b1} : Set Burnside25)).map φ.toMonoidHom =
        Subgroup.closure ({y, z} : Set Burnside25) := by
      rw [MonoidHom.map_closure, Set.image_pair]
      have h0 : φ.toMonoidHom b25_b0 = y := by
        dsimp [φ, y, b25ShearY, b25_b1, b25_b0]; rfl
      have h1 : φ.toMonoidHom b25_b1 = z := by
        change b25A⁻¹ * (b25A⁻¹ * b25B * b25A) * (b25A⁻¹)⁻¹ = (b25A ^ 2)⁻¹ * b25B * b25A ^ 2
        rw [sq]; group
      rw [h0, h1]
    rw [← hmap]
    let e_sub : ↥(Subgroup.closure ({b25_b0, b25_b1} : Set Burnside25)) ≃*
        ↥((Subgroup.closure ({b25_b0, b25_b1} : Set Burnside25)).map φ.toMonoidHom) :=
      φ.subgroupMap _
    exact ⟨fun _ ↦ Finite.of_equiv _ e_sub.toEquiv.symm,
      fun _ ↦ Finite.of_equiv _ e_sub.toEquiv⟩
  rw [burnside25_infinite_iff_b0_b1_infinite, ← not_finite_iff_infinite,
    ← not_finite_iff_infinite]
  exact not_congr (step1.trans (step2.trans (step3.trans step4))).symm

/-- **Single-Commutator Finiteness Criterion (`ShearRows.md` §1)**: if `e` and `f = e^{y⁻¹}`
commute (`W_{0,1} = [e, f] = 1`), then `B(2,5)` is finite. -/
theorem burnside25_finite_of_shear_ef_commute
    (hcomm : Commute b25ShearE b25ShearF) : Finite Burnside25 := by
  have hf_eq : (b25ShearY⁻¹)⁻¹ * b25ShearE * b25ShearY⁻¹ = b25ShearF := by
    dsimp [b25ShearF]; rw [inv_inv]
  have hfin_ey : Finite ↥(Subgroup.closure ({b25ShearE, b25ShearY⁻¹} : Set Burnside25)) :=
    exponent_five_commute_adjacent_finite burnside25_exponent_five (hf_eq.symm ▸ hcomm)
  have hle : Subgroup.closure ({b25ShearE, b25ShearF} : Set Burnside25) ≤
      Subgroup.closure ({b25ShearE, b25ShearY⁻¹} : Set Burnside25) := by
    apply (Subgroup.closure_le _).mpr
    let R := Subgroup.closure ({b25ShearE, b25ShearY⁻¹} : Set Burnside25)
    have he : b25ShearE ∈ R := Subgroup.subset_closure (by simp)
    have hyi : b25ShearY⁻¹ ∈ R := Subgroup.subset_closure (by simp)
    refine Set.pair_subset_iff.mpr ⟨he, ?_⟩
    rw [← hf_eq]
    exact R.mul_mem (R.mul_mem (R.inv_mem hyi) he) hyi
  have hfin_ef : Finite ↥(Subgroup.closure ({b25ShearE, b25ShearF} : Set Burnside25)) :=
    Finite.of_injective _ (Subgroup.inclusion_injective hle)
  by_contra hinf
  exact not_finite_iff_infinite.mpr
    (burnside25_infinite_iff_shear_ef_infinite.mp (burnside25Infinite_iff_not_finite.mpr hinf))
    hfin_ef

/-- Finite residual `K_G = ⋂ {N ◁ G | [G : N] < ∞}` of a group `G`. -/
def finiteResidual (G : Type*) [Group G] : Subgroup G :=
  sInf {N : Subgroup G | N.Normal ∧ N.FiniteIndex}

instance finiteResidual_normal (G : Type*) [Group G] : (finiteResidual G).Normal :=
  ⟨fun n hn g ↦ Subgroup.mem_sInf.mpr fun N hN ↦
    hN.1.conj_mem n (Subgroup.mem_sInf.mp hn N hN) g⟩

/-- **External Centralizer Lemma** (`FourTower.md` §1 eq. (1)): in any ambient group `M` of
exponent dividing `5`, any element `z : M` centralizing an adjacent pair `a` and `b⁻¹ a b` inside
`D = ⟨a, b⟩` centralizes the finite residual `finiteResidual ↥D`. -/
theorem exponent_five_centralizer_adjacent_le_centralizer_residual
    {M : Type*} [Group M] (h5 : IsExponentFive M) (a b z : M)
    (za : Commute z a) (zb : Commute z (b⁻¹ * a * b)) :
    ∀ k ∈ finiteResidual ↥(Subgroup.closure ({a, b} : Set M)), Commute z k.1 := by
  let D := Subgroup.closure ({a, b} : Set M)
  let f := burnside25Lift h5 a b
  let g := burnside25Lift h5 a (b * z)
  have hrange : f.range = D := by
    rw [← Subgroup.map_top, ← burnside25_closure_ab, MonoidHom.map_closure, Set.image_pair,
      burnside25Lift_a, burnside25Lift_b]
  let fD : Burnside25 →* ↥D :=
    { toFun := fun w ↦ ⟨f w, hrange ▸ MonoidHom.mem_range.mpr ⟨w, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun u v ↦ Subtype.ext (map_mul f u v) }
  have hsur : Function.Surjective fD := by
    rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := MonoidHom.mem_range.mp (hrange.symm ▸ hy)
    exact ⟨w, rfl⟩
  let F0 : Subgroup Burnside25 :=
    Subgroup.closure ({(b25B⁻¹)⁻¹ * b25A * b25B⁻¹, b25A, b25B⁻¹ * b25A * b25B} : Set Burnside25)
  have hF0_fi : F0.FiniteIndex := by
    have hbase : Subgroup.closure ({(b25B⁻¹)⁻¹ * b25A * b25B⁻¹, b25B} : Set Burnside25) = ⊤ := by
      apply top_unique
      rw [← burnside25_closure_ab]
      apply (Subgroup.closure_le _).mpr
      let L := Subgroup.closure ({(b25B⁻¹)⁻¹ * b25A * b25B⁻¹, b25B} : Set Burnside25)
      have my : b25B ∈ L := Subgroup.subset_closure (by simp)
      have mb : (b25B⁻¹)⁻¹ * b25A * b25B⁻¹ ∈ L := Subgroup.subset_closure (by simp)
      refine Set.pair_subset_iff.mpr ⟨?_, my⟩
      change b25A ∈ L
      have ha_eq : b25B⁻¹ * ((b25B⁻¹)⁻¹ * b25A * b25B⁻¹) * b25B = b25A := by group
      rw [← ha_eq]
      exact L.mul_mem (L.mul_mem (L.inv_mem my) mb) my
    have hidx := exponent_five_triple_finiteIndex burnside25_exponent_five hbase
    have heq : Subgroup.closure
        ({(b25B⁻¹)⁻¹ * b25A * b25B⁻¹,
          b25B⁻¹ * ((b25B⁻¹)⁻¹ * b25A * b25B⁻¹) * b25B,
          (b25B ^ 2)⁻¹ * ((b25B⁻¹)⁻¹ * b25A * b25B⁻¹) * b25B ^ 2} : Set Burnside25) = F0 := by
      have f1 : b25B⁻¹ * ((b25B⁻¹)⁻¹ * b25A * b25B⁻¹) * b25B = b25A := by group
      have f2 : (b25B ^ 2)⁻¹ * ((b25B⁻¹)⁻¹ * b25A * b25B⁻¹) * b25B ^ 2 =
          b25B⁻¹ * b25A * b25B := by rw [sq]; group
      rw [f1, f2]
    rwa [heq] at hidx
  have agree : Set.EqOn g f (F0 : Set Burnside25) := by
    apply MonoidHom.eqOn_closure
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · have e : ((b * z)⁻¹)⁻¹ * a * (b * z)⁻¹ = (b⁻¹)⁻¹ * a * b⁻¹ := by
        rw [inv_inv, inv_inv, mul_inv_rev, mul_assoc b z a, za.eq]
        group
      simpa only [g, f, map_mul, map_inv, burnside25Lift_a, burnside25Lift_b] using e
    · simp [g, f]
    · have e : (b * z)⁻¹ * a * (b * z) = b⁻¹ * a * b := by
        calc (b * z)⁻¹ * a * (b * z) = z⁻¹ * (b⁻¹ * a * b) * z := by group
          _ = z⁻¹ * (z * (b⁻¹ * a * b)) := by rw [mul_assoc, zb.symm.eq]
          _ = b⁻¹ * a * b := inv_mul_cancel_left z _
      simpa only [g, f, map_mul, map_inv, burnside25Lift_a, burnside25Lift_b] using e
  let U := F0.normalCore
  have _ : F0.FiniteIndex := hF0_fi
  have nU : U.Normal := inferInstanceAs F0.normalCore.Normal
  have _ : U.FiniteIndex := inferInstanceAs F0.normalCore.FiniteIndex
  let L : Subgroup ↥D := U.map fD
  have hL_norm : L.Normal := nU.map fD hsur
  have hL_fi : L.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective U hsur
  have hK_le_L : finiteResidual ↥D ≤ L := sInf_le ⟨hL_norm, hL_fi⟩
  intro k hk
  obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp (hK_le_L hk)
  change Commute z (f v)
  have sh := agree (Subgroup.normalCore_le F0 (nU.conj_mem' _ hv b25B⁻¹))
  have gv := agree (Subgroup.normalCore_le F0 hv)
  have hconj : (b25B⁻¹)⁻¹ * v * b25B⁻¹ = b25B * v * b25B⁻¹ := by rw [inv_inv]
  change g ((b25B⁻¹)⁻¹ * v * b25B⁻¹) = f ((b25B⁻¹)⁻¹ * v * b25B⁻¹) at sh
  rw [hconj] at sh
  simp only [map_mul, map_inv, gv] at sh
  rw [show g b25B = b * z from burnside25Lift_b _ _ _,
    show f b25B = b from burnside25Lift_b _ _ _,
    mul_inv_rev] at sh
  have t := congrArg (fun p ↦ b⁻¹ * p * b) sh
  have e : z * f v * z⁻¹ = f v := by
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using t
  exact mul_inv_eq_iff_eq_mul.mp e

/-- **Four-Hit Row Centralizer Lemma** (`ShearRows.md` §2 eq. (144), `JSix7`): for arbitrary
`c, d, e, f` in a group `M` of exponent dividing `5` and row `m : ℕ`, if at least `4` residues
`n : Fin 5` satisfy `Commute (c ^ m * e ^ n.1) (d ^ m * f ^ n.1)`, then
`((d ^ m)⁻¹ * e * d ^ m) * f` centralizes `finiteResidual ↥(Subgroup.closure ({e, f} : Set M))`. -/
theorem exponent_five_four_row_hits_centralize_residual
    {M : Type*} [Group M] (h5 : IsExponentFive M) (c d e f : M) (m : ℕ)
    [DecidablePred fun n : Fin 5 ↦ Commute (c ^ m * e ^ n.1) (d ^ m * f ^ n.1)]
    (hcard :
      4 ≤ (Finset.univ.filter fun n : Fin 5 ↦ Commute (c ^ m * e ^ n.1) (d ^ m * f ^ n.1)).card) :
    ∀ k ∈ finiteResidual ↥(Subgroup.closure ({e, f} : Set M)),
      Commute (((d ^ m)⁻¹ * e * d ^ m) * f) k.1 := by
  let S := Finset.univ.filter fun n : Fin 5 ↦ Commute (c ^ m * e ^ n.1) (d ^ m * f ^ n.1)
  have hex_run : ∃ r : Fin 5, r ∈ S ∧ r + 1 ∈ S ∧ r + 2 ∈ S ∧ r + 3 ∈ S := by
    have hfin : ∀ T : Finset (Fin 5), 4 ≤ T.card →
        ∃ r : Fin 5, r ∈ T ∧ r + 1 ∈ T ∧ r + 2 ∈ T ∧ r + 3 ∈ T := by decide
    exact hfin S hcard
  obtain ⟨r, hr0, hr1, hr2, hr3⟩ := hex_run
  let X := (d ^ m)⁻¹ * e * d ^ m
  let Y := (c ^ m)⁻¹ * f * c ^ m
  let h := (c ^ m * d ^ m)⁻¹ * (d ^ m * c ^ m)
  let δ := f * e⁻¹
  let ν := X⁻¹ * h * Y * h⁻¹
  have pow_step : ∀ (u : M) (n : Fin 5), u ^ ((n + 1 : Fin 5).1) = u ^ n.1 * u := by
    intro u n
    fin_cases n
    · change u ^ 1 = u ^ 0 * u; simp
    · change u ^ 2 = u ^ 1 * u; rw [sq, pow_one]
    · change u ^ 3 = u ^ 2 * u; rw [pow_succ]
    · change u ^ 4 = u ^ 3 * u; rw [pow_succ]
    · change u ^ 0 = u ^ 4 * u; rw [pow_zero, ← pow_succ, h5 u]
  have hit_eq : ∀ n : Fin 5, n ∈ S →
      f ^ n.1 * (e ^ n.1)⁻¹ = (X ^ n.1)⁻¹ * h * Y ^ n.1 := by
    intro n hn
    have hcomm : (c ^ m * e ^ n.1) * (d ^ m * f ^ n.1) =
        (d ^ m * f ^ n.1) * (c ^ m * e ^ n.1) := (Finset.mem_filter.mp hn).2.eq
    have hX_pow : ∀ k : ℕ, e ^ k * d ^ m = d ^ m * X ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc e ^ (k + 1) * d ^ m = e ^ k * (e * d ^ m) := by rw [pow_succ, mul_assoc]
          _ = (e ^ k * d ^ m) * X := by
            dsimp [X]; simp only [mul_assoc, mul_inv_cancel_left]
          _ = d ^ m * X ^ (k + 1) := by rw [ih, pow_succ, mul_assoc]
    have hY_pow : ∀ k : ℕ, f ^ k * c ^ m = c ^ m * Y ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc f ^ (k + 1) * c ^ m = f ^ k * (f * c ^ m) := by rw [pow_succ, mul_assoc]
          _ = (f ^ k * c ^ m) * Y := by
            dsimp [Y]; simp only [mul_assoc, mul_inv_cancel_left]
          _ = c ^ m * Y ^ (k + 1) := by rw [ih, pow_succ, mul_assoc]
    have hlhs : (c ^ m * e ^ n.1) * (d ^ m * f ^ n.1) = c ^ m * d ^ m * X ^ n.1 * f ^ n.1 := by
      calc (c ^ m * e ^ n.1) * (d ^ m * f ^ n.1)
          = c ^ m * (e ^ n.1 * d ^ m) * f ^ n.1 := by group
        _ = c ^ m * d ^ m * X ^ n.1 * f ^ n.1 := by rw [hX_pow n.1]; group
    have hrhs : (d ^ m * f ^ n.1) * (c ^ m * e ^ n.1) = d ^ m * c ^ m * Y ^ n.1 * e ^ n.1 := by
      calc (d ^ m * f ^ n.1) * (c ^ m * e ^ n.1)
          = d ^ m * (f ^ n.1 * c ^ m) * e ^ n.1 := by group
        _ = d ^ m * c ^ m * Y ^ n.1 * e ^ n.1 := by rw [hY_pow n.1]; group
    rw [hlhs, hrhs] at hcomm
    have t := congrArg (fun p ↦ (X ^ n.1)⁻¹ * (c ^ m * d ^ m)⁻¹ * p * (e ^ n.1)⁻¹) hcomm
    dsimp [h]
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using t
  have step_diff : ∀ n : Fin 5, n ∈ S → n + 1 ∈ S →
      f ^ n.1 * δ * (f ^ n.1)⁻¹ = (X ^ n.1)⁻¹ * ν * X ^ n.1 := by
    intro n hn hn1
    have e0 := hit_eq n hn
    have e1 := hit_eq (n + 1) hn1
    rw [pow_step f n, pow_step e n, pow_step X n, pow_step Y n] at e1
    have hprod := congrArg₂ (· * ·) e1 (congrArg Inv.inv e0)
    have hl : ((f ^ n.1 * f) * (e ^ n.1 * e)⁻¹) * (f ^ n.1 * (e ^ n.1)⁻¹)⁻¹ =
        f ^ n.1 * δ * (f ^ n.1)⁻¹ := by
      dsimp [δ]; group
    have hY_comm : Y ^ n.1 * Y * (Y ^ n.1)⁻¹ = Y := by
      rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
    have hr : ((X ^ n.1 * X)⁻¹ * h * (Y ^ n.1 * Y)) * ((X ^ n.1)⁻¹ * h * Y ^ n.1)⁻¹ =
        (X ^ n.1)⁻¹ * ν * X ^ n.1 := by
      calc ((X ^ n.1 * X)⁻¹ * h * (Y ^ n.1 * Y)) * ((X ^ n.1)⁻¹ * h * Y ^ n.1)⁻¹
          = (X ^ n.1)⁻¹ * X⁻¹ * h * (Y ^ n.1 * Y * (Y ^ n.1)⁻¹) * h⁻¹ * X ^ n.1 := by group
        _ = (X ^ n.1)⁻¹ * ν * X ^ n.1 := by rw [hY_comm]; dsimp [ν]; group
    rwa [hl, hr] at hprod
  have comm_at : ∀ n : Fin 5, n ∈ S → n + 1 ∈ S → n + 2 ∈ S →
      Commute (X * f) (f ^ n.1 * δ * (f ^ n.1)⁻¹) := by
    intro n hn0 hn1 hn2
    have d0 := step_diff n hn0 hn1
    have d1 := step_diff (n + 1) hn1 (by rwa [add_assoc])
    rw [pow_step f n, pow_step X n] at d1
    have hf_shift : (f ^ n.1 * f) * δ * (f ^ n.1 * f)⁻¹ =
        f * (f ^ n.1 * δ * (f ^ n.1)⁻¹) * f⁻¹ := by
      have hfc : f ^ n.1 * f = f * f ^ n.1 := by rw [← pow_succ, pow_succ']
      rw [hfc]; group
    have hX_shift : (X ^ n.1 * X)⁻¹ * ν * (X ^ n.1 * X) =
        X⁻¹ * ((X ^ n.1)⁻¹ * ν * X ^ n.1) * X := by group
    rw [hf_shift, hX_shift, ← d0] at d1
    change (X * f) * (f ^ n.1 * δ * (f ^ n.1)⁻¹) = (f ^ n.1 * δ * (f ^ n.1)⁻¹) * (X * f)
    have t := congrArg (fun p ↦ X * p * f) d1
    simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, inv_mul_cancel,
      mul_inv_cancel, mul_one] using t
  let a := f ^ r.1 * δ * (f ^ r.1)⁻¹
  have hca : Commute (X * f) a := comm_at r hr0 hr1 hr2
  have hcb : Commute (X * f) ((f⁻¹)⁻¹ * a * f⁻¹) := by
    have hc1 := comm_at (r + 1) hr1 (by rwa [add_assoc]) (by rwa [add_assoc])
    have hsh : f ^ ((r + 1 : Fin 5).1) * δ * (f ^ ((r + 1 : Fin 5).1))⁻¹ =
        (f⁻¹)⁻¹ * a * f⁻¹ := by
      rw [pow_step f r]
      have hfc : f ^ r.1 * f = f * f ^ r.1 := by rw [← pow_succ, pow_succ']
      dsimp [a]; rw [hfc]; group
    rwa [← hsh]
  have hcl : Subgroup.closure ({a, f⁻¹} : Set M) = Subgroup.closure ({e, f} : Set M) := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      let R := Subgroup.closure ({e, f} : Set M)
      have heR : e ∈ R := Subgroup.subset_closure (by simp)
      have hfR : f ∈ R := Subgroup.subset_closure (by simp)
      have hδR : δ ∈ R := R.mul_mem hfR (R.inv_mem heR)
      have haR : a ∈ R :=
        R.mul_mem (R.mul_mem (R.pow_mem hfR r.1) hδR) (R.inv_mem (R.pow_mem hfR r.1))
      exact Set.pair_subset_iff.mpr ⟨haR, R.inv_mem hfR⟩
    · apply (Subgroup.closure_le _).mpr
      let L := Subgroup.closure ({a, f⁻¹} : Set M)
      have haL : a ∈ L := Subgroup.subset_closure (by simp)
      have hfiL : f⁻¹ ∈ L := Subgroup.subset_closure (by simp)
      have hfL : f ∈ L := by simpa using L.inv_mem hfiL
      have hδ_eq : δ = (f ^ r.1)⁻¹ * a * f ^ r.1 := by dsimp [a]; group
      have hδL : δ ∈ L := by
        rw [hδ_eq]
        exact L.mul_mem (L.mul_mem (L.inv_mem (L.pow_mem hfL r.1)) haL) (L.pow_mem hfL r.1)
      have he_eq : e = δ⁻¹ * f := by dsimp [δ]; group
      exact Set.pair_subset_iff.mpr ⟨he_eq ▸ L.mul_mem (L.inv_mem hδL) hfL, hfL⟩
  have hres := exponent_five_centralizer_adjacent_le_centralizer_residual h5 a f⁻¹ (X * f) hca hcb
  intro k hk
  let e_sub : ↥(Subgroup.closure ({e, f} : Set M)) ≃*
      ↥(Subgroup.closure ({a, f⁻¹} : Set M)) := MulEquiv.subgroupCongr hcl.symm
  have hk' : e_sub k ∈ finiteResidual ↥(Subgroup.closure ({a, f⁻¹} : Set M)) := by
    apply Subgroup.mem_sInf.mpr
    rintro N ⟨hN_norm, hN_fi⟩
    let N₀ : Subgroup ↥(Subgroup.closure ({e, f} : Set M)) := N.comap e_sub.toMonoidHom
    have hN₀_norm : N₀.Normal := hN_norm.comap e_sub.toMonoidHom
    have hN₀_fi : N₀.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective N e_sub.surjective]
      exact hN_fi.index_ne_zero
    exact Subgroup.mem_sInf.mp hk N₀ ⟨hN₀_norm, hN₀_fi⟩
  exact hres (e_sub k) hk'

/-- **Two-Row Four-Hit Action & Finite-Index Obstruction** (`ShearRows.md` §2, `JSix7`):
for arbitrary `c, d, e, f` in a group `M` of exponent dividing `5`, if two distinct nonzero rows
`i, j : Fin 5` (`i ≠ 0`, `j ≠ 0`, `i ≠ j`) each have at least `4` hits, then for
`D = ⟨e, f⟩`, `G_ed = ⟨e, d⟩`, `X_i = (d ^ i.1)⁻¹ e d ^ i.1`, `X_j = (d ^ j.1)⁻¹ e d ^ j.1`, and
`E = ⟨e, X_i, X_j⟩`:
1. `E` has finite index in `G_ed`;
2. `X_i` and `X_j` both act by conjugation on `K_D = finiteResidual ↥D` identically to `f⁻¹`
   (so `X_i X_j⁻¹` centralizes `K_D` and `V = ⟨X_i, X_j⟩` has cyclic order-`≤ 5` action on `K_D`);
3. whenever `K_D` has finite index in `D` and `E`'s centralizer of `K_D` has finite index in `E`
   (as forced by internal normal generation from `V`'s finite cyclic action), `D` is finite. -/
theorem exponent_five_two_rows_four_hits_obstruction
    {M : Type*} [Group M] (h5 : IsExponentFive M) (c d e f : M)
    {i j : Fin 5} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j)
    [DecidablePred fun n : Fin 5 ↦ Commute (c ^ i.1 * e ^ n.1) (d ^ i.1 * f ^ n.1)]
    [DecidablePred fun n : Fin 5 ↦ Commute (c ^ j.1 * e ^ n.1) (d ^ j.1 * f ^ n.1)]
    (hi_hits :
      4 ≤ (Finset.univ.filter fun n : Fin 5 ↦
        Commute (c ^ i.1 * e ^ n.1) (d ^ i.1 * f ^ n.1)).card)
    (hj_hits :
      4 ≤ (Finset.univ.filter fun n : Fin 5 ↦
        Commute (c ^ j.1 * e ^ n.1) (d ^ j.1 * f ^ n.1)).card) :
    let D := Subgroup.closure ({e, f} : Set M)
    let G_ed := Subgroup.closure ({e, d} : Set M)
    let X_i := (d ^ i.1)⁻¹ * e * d ^ i.1
    let X_j := (d ^ j.1)⁻¹ * e * d ^ j.1
    let E := Subgroup.closure ({e, X_i, X_j} : Set M)
    let K₀ := (finiteResidual ↥D).map D.subtype
    (E.subgroupOf G_ed).FiniteIndex ∧
      (∀ k ∈ K₀, X_i * k * X_i⁻¹ = f⁻¹ * k * f ∧ X_j * k * X_j⁻¹ = f⁻¹ * k * f) ∧
      ((finiteResidual ↥D).FiniteIndex →
        ((Subgroup.centralizer (K₀ : Set M)).subgroupOf E).FiniteIndex →
        Finite ↥D) := by
  intro D G_ed X_i X_j E K₀
  have hpow_mod : ∀ (u : M) (n : ℕ), u ^ (n % 5) = u ^ n := by
    intro u n
    have hdiv : n = n % 5 + 5 * (n / 5) := (Nat.mod_add_div n 5).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, h5 u, one_pow, mul_one]
  -- Part 1: `{0, i, j}` is a 3-term AP mod 5, so `E` has finite index in `G_ed`:
  have hE_fi : (E.subgroupOf G_ed).FiniteIndex := by
    have hex_ap : ∃ (a₀ s : Fin 5), s ≠ 0 ∧
        ({(0 : Fin 5), i, j} : Finset (Fin 5)) = {a₀, a₀ + s, a₀ + s + s} := by
      have hfin : ∀ u v : Fin 5, u ≠ 0 → v ≠ 0 → u ≠ v →
          ∃ a₀ s : Fin 5, s ≠ 0 ∧
            ({(0 : Fin 5), u, v} : Finset (Fin 5)) = {a₀, a₀ + s, a₀ + s + s} := by decide
      exact hfin i j hi0 hj0 hij
    obtain ⟨a₀, s, hs0, hap⟩ := hex_ap
    let eG : ↥G_ed := ⟨e, Subgroup.subset_closure (by simp)⟩
    let dG : ↥G_ed := ⟨d, Subgroup.subset_closure (by simp)⟩
    have h5G : IsExponentFive ↥G_ed := fun g ↦ Subtype.ext (h5 g.1)
    let x₀ : ↥G_ed := (dG ^ a₀.1)⁻¹ * eG * dG ^ a₀.1
    let y₀ : ↥G_ed := dG ^ s.1
    have hgenG : Subgroup.closure ({x₀, y₀} : Set ↥G_ed) = ⊤ := by
      have hs_inv : ∃ m : ℕ, (s.1 * m) % 5 = 1 := by
        fin_cases s
        · exact (hs0 rfl).elim
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨4, rfl⟩
      obtain ⟨m, hm⟩ := hs_inv
      have hd_pow : y₀ ^ m = dG := by
        apply Subtype.ext
        change (d ^ s.1) ^ m = d
        rw [← pow_mul, ← hpow_mod d (s.1 * m), hm, pow_one]
      apply Subgroup.map_subtype_inj.mp
      rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, Subgroup.range_subtype]
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        exact Set.pair_subset_iff.mpr ⟨x₀.2, y₀.2⟩
      · apply (Subgroup.closure_le _).mpr
        let L := Subgroup.closure ({x₀.1, y₀.1} : Set M)
        have hxL : x₀.1 ∈ L := Subgroup.subset_closure (by simp)
        have hyL : y₀.1 ∈ L := Subgroup.subset_closure (by simp)
        have hdL : d ∈ L := by
          have t := L.pow_mem hyL m
          rwa [show y₀.1 ^ m = (y₀ ^ m).1 from rfl, hd_pow] at t
        have he_eq : e = d ^ a₀.1 * x₀.1 * (d ^ a₀.1)⁻¹ := by
          change e = d ^ a₀.1 * ((d ^ a₀.1)⁻¹ * e * d ^ a₀.1) * (d ^ a₀.1)⁻¹
          group
        have heL : e ∈ L := by
          rw [he_eq]
          exact L.mul_mem (L.mul_mem (L.pow_mem hdL a₀.1) hxL) (L.inv_mem (L.pow_mem hdL a₀.1))
        exact Set.pair_subset_iff.mpr ⟨heL, hdL⟩
    have htri := exponent_five_triple_finiteIndex h5G hgenG
    have hle : Subgroup.closure ({x₀, y₀⁻¹ * x₀ * y₀, (y₀ ^ 2)⁻¹ * x₀ * y₀ ^ 2} : Set ↥G_ed) ≤
        E.subgroupOf G_ed := by
      apply (Subgroup.closure_le _).mpr
      have idx_mem : ∀ k : Fin 5, k ∈ ({a₀, a₀ + s, a₀ + s + s} : Finset (Fin 5)) →
          (d ^ k.1)⁻¹ * e * d ^ k.1 ∈ E := by
        intro k hk
        rw [← hap] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with hk0 | hki | hkj
        · rw [hk0]; simpa using (Subgroup.subset_closure (by simp) : e ∈ E)
        · rw [hki]; change X_i ∈ E; exact Subgroup.subset_closure (by simp)
        · rw [hkj]; change X_j ∈ E; exact Subgroup.subset_closure (by simp)
      have h0_val : x₀.1 = (d ^ a₀.1)⁻¹ * e * d ^ a₀.1 := rfl
      have h1_val : (y₀⁻¹ * x₀ * y₀).1 = (d ^ ((a₀ + s).1))⁻¹ * e * d ^ ((a₀ + s).1) := by
        have hadd : (a₀ + s).1 = (a₀.1 + s.1) % 5 := rfl
        rw [hadd, hpow_mod d (a₀.1 + s.1), pow_add]
        change (d ^ s.1)⁻¹ * ((d ^ a₀.1)⁻¹ * e * d ^ a₀.1) * d ^ s.1 = _
        group
      have h2_val : ((y₀ ^ 2)⁻¹ * x₀ * y₀ ^ 2).1 =
          (d ^ ((a₀ + s + s).1))⁻¹ * e * d ^ ((a₀ + s + s).1) := by
        have hmod : (a₀ + s + s).1 = (a₀.1 + s.1 * 2) % 5 := by
          fin_cases a₀ <;> fin_cases s <;> rfl
        rw [hmod, hpow_mod d (a₀.1 + s.1 * 2), pow_add, pow_mul]
        change ((d ^ s.1) ^ 2)⁻¹ * ((d ^ a₀.1)⁻¹ * e * d ^ a₀.1) * (d ^ s.1) ^ 2 = _
        group
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · change x₀.1 ∈ E; rw [h0_val]; exact idx_mem a₀ (by simp)
      · change (y₀⁻¹ * x₀ * y₀).1 ∈ E; rw [h1_val]; exact idx_mem (a₀ + s) (by simp)
      · change ((y₀ ^ 2)⁻¹ * x₀ * y₀ ^ 2).1 ∈ E
        rw [h2_val]; exact idx_mem (a₀ + s + s) (by simp)
    exact @Subgroup.finiteIndex_of_le _ _ _ _ htri hle
  -- Part 2: Both `X_i` and `X_j` act on `K₀` as `f⁻¹`:
  have hci := exponent_five_four_row_hits_centralize_residual h5 c d e f i.1 hi_hits
  have hcj := exponent_five_four_row_hits_centralize_residual h5 c d e f j.1 hj_hits
  have hfD : f ∈ D := Subgroup.subset_closure (by simp)
  have heD : e ∈ D := Subgroup.subset_closure (by simp)
  have hK_norm_f : ∀ k ∈ K₀, f⁻¹ * k * f ∈ K₀ ∧ f * k * f⁻¹ ∈ K₀ := by
    rintro _ ⟨k, hk, rfl⟩
    let f_sub : ↥D := ⟨f, hfD⟩
    have h1 : f_sub⁻¹ * k * f_sub ∈ finiteResidual ↥D :=
      (inferInstance : (finiteResidual ↥D).Normal).conj_mem' k hk f_sub
    have h2 : f_sub * k * f_sub⁻¹ ∈ finiteResidual ↥D :=
      (inferInstance : (finiteResidual ↥D).Normal).conj_mem k hk f_sub
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
  have hK_norm_e : ∀ k ∈ K₀, e * k * e⁻¹ ∈ K₀ ∧ e⁻¹ * k * e ∈ K₀ := by
    rintro _ ⟨k, hk, rfl⟩
    let e_sub : ↥D := ⟨e, heD⟩
    have h1 : e_sub * k * e_sub⁻¹ ∈ finiteResidual ↥D :=
      (inferInstance : (finiteResidual ↥D).Normal).conj_mem k hk e_sub
    have h2 : e_sub⁻¹ * k * e_sub ∈ finiteResidual ↥D :=
      (inferInstance : (finiteResidual ↥D).Normal).conj_mem' k hk e_sub
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
  have hact_X : ∀ k ∈ K₀, X_i * k * X_i⁻¹ = f⁻¹ * k * f ∧ X_j * k * X_j⁻¹ = f⁻¹ * k * f := by
    intro k hk
    obtain ⟨k_fk, hk_fk, hfk_eq⟩ := Subgroup.mem_map.mp (hK_norm_f k hk).1
    have eq_i := (hci k_fk hk_fk).eq
    have eq_j := (hcj k_fk hk_fk).eq
    change (X_i * f) * k_fk.1 = k_fk.1 * (X_i * f) at eq_i
    change (X_j * f) * k_fk.1 = k_fk.1 * (X_j * f) at eq_j
    change k_fk.1 = f⁻¹ * k * f at hfk_eq
    rw [hfk_eq] at eq_i eq_j
    constructor
    · calc X_i * k * X_i⁻¹ = ((X_i * f) * (f⁻¹ * k * f)) * f⁻¹ * X_i⁻¹ := by group
        _ = ((f⁻¹ * k * f) * (X_i * f)) * f⁻¹ * X_i⁻¹ := by rw [eq_i]
        _ = f⁻¹ * k * f := by group
    · calc X_j * k * X_j⁻¹ = ((X_j * f) * (f⁻¹ * k * f)) * f⁻¹ * X_j⁻¹ := by group
        _ = ((f⁻¹ * k * f) * (X_j * f)) * f⁻¹ * X_j⁻¹ := by rw [eq_j]
        _ = f⁻¹ * k * f := by group
  refine ⟨hE_fi, hact_X, fun hKD_fi hCE_fi ↦ ?_⟩
  -- Part 3: `E` and `D` induce the exact same conjugation action on `K₀`:
  have hXi_inv_act : ∀ k ∈ K₀, X_i⁻¹ * k * X_i = f * k * f⁻¹ := by
    intro k hk
    have h1 := (hact_X (f * k * f⁻¹) (hK_norm_f k hk).2).1
    have hsimp : f⁻¹ * (f * k * f⁻¹) * f = k := by group
    rw [hsimp] at h1
    calc X_i⁻¹ * k * X_i = X_i⁻¹ * (X_i * (f * k * f⁻¹) * X_i⁻¹) * X_i := by rw [h1]
      _ = f * k * f⁻¹ := by group
  have hE_norm_K₀ : ∀ u ∈ E, (∀ k ∈ K₀, u * k * u⁻¹ ∈ K₀) ∧ (∀ k ∈ K₀, u⁻¹ * k * u ∈ K₀) := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem w hw =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨fun k hk ↦ (hK_norm_e k hk).1, fun k hk ↦ (hK_norm_e k hk).2⟩
      · exact ⟨fun k hk ↦ (hact_X k hk).1 ▸ (hK_norm_f k hk).1,
          fun k hk ↦ hXi_inv_act k hk ▸ (hK_norm_f k hk).2⟩
      · have hXj_inv : ∀ k ∈ K₀, X_j⁻¹ * k * X_j = f * k * f⁻¹ := by
          intro k hk
          have h1 := (hact_X (f * k * f⁻¹) (hK_norm_f k hk).2).2
          rw [show f⁻¹ * (f * k * f⁻¹) * f = k by group] at h1
          calc X_j⁻¹ * k * X_j = X_j⁻¹ * (X_j * (f * k * f⁻¹) * X_j⁻¹) * X_j := by rw [h1]
            _ = f * k * f⁻¹ := by group
        exact ⟨fun k hk ↦ (hact_X k hk).2 ▸ (hK_norm_f k hk).1,
          fun k hk ↦ hXj_inv k hk ▸ (hK_norm_f k hk).2⟩
    | one => exact ⟨fun k hk ↦ by simpa using hk, fun k hk ↦ by simpa using hk⟩
    | mul a b _ _ iha ihb =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [show (a * b) * k * (a * b)⁻¹ = a * (b * k * b⁻¹) * a⁻¹ by group]
        exact iha.1 _ (ihb.1 k hk)
      · rw [show (a * b)⁻¹ * k * (a * b) = b⁻¹ * (a⁻¹ * k * a) * b by group]
        exact ihb.2 _ (iha.2 k hk)
    | inv a _ iha =>
      refine ⟨fun k hk ↦ by simpa only [inv_inv] using iha.2 k hk, fun k hk ↦ ?_⟩
      rw [inv_inv]; exact iha.1 k hk
  have hD_norm_K₀ : ∀ w ∈ D, (∀ k ∈ K₀, w * k * w⁻¹ ∈ K₀) ∧ (∀ k ∈ K₀, w⁻¹ * k * w ∈ K₀) := by
    rintro w hw
    let w_sub : ↥D := ⟨w, hw⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨w_sub * k * w_sub⁻¹,
        (inferInstance : (finiteResidual ↥D).Normal).conj_mem k hk w_sub, rfl⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨w_sub⁻¹ * k * w_sub,
        (inferInstance : (finiteResidual ↥D).Normal).conj_mem' k hk w_sub, rfl⟩
  let ψE : ↥E →* MulAut ↥K₀ :=
    { toFun := fun u ↦
        { toFun := fun k ↦ ⟨u.1 * k.1 * u.1⁻¹, (hE_norm_K₀ u.1 u.2).1 k.1 k.2⟩
          invFun := fun k ↦ ⟨u.1⁻¹ * k.1 * u.1, (hE_norm_K₀ u.1 u.2).2 k.1 k.2⟩
          left_inv := fun k ↦ Subtype.ext (by group)
          right_inv := fun k ↦ Subtype.ext (by group)
          map_mul' := fun k₁ k₂ ↦ Subtype.ext (by
            change u.1 * (k₁.1 * k₂.1) * u.1⁻¹ = (u.1 * k₁.1 * u.1⁻¹) * (u.1 * k₂.1 * u.1⁻¹)
            group) }
      map_one' := MulEquiv.ext fun k ↦ Subtype.ext (by simp)
      map_mul' := fun u₁ u₂ ↦ MulEquiv.ext fun k ↦ Subtype.ext (by dsimp; group) }
  let ψD : ↥D →* MulAut ↥K₀ :=
    { toFun := fun w ↦
        { toFun := fun k ↦ ⟨w.1 * k.1 * w.1⁻¹, (hD_norm_K₀ w.1 w.2).1 k.1 k.2⟩
          invFun := fun k ↦ ⟨w.1⁻¹ * k.1 * w.1, (hD_norm_K₀ w.1 w.2).2 k.1 k.2⟩
          left_inv := fun k ↦ Subtype.ext (by group)
          right_inv := fun k ↦ Subtype.ext (by group)
          map_mul' := fun k₁ k₂ ↦ Subtype.ext (by
            change w.1 * (k₁.1 * k₂.1) * w.1⁻¹ = (w.1 * k₁.1 * w.1⁻¹) * (w.1 * k₂.1 * w.1⁻¹)
            group) }
      map_one' := MulEquiv.ext fun k ↦ Subtype.ext (by simp)
      map_mul' := fun w₁ w₂ ↦ MulEquiv.ext fun k ↦ Subtype.ext (by dsimp; group) }
  have hψE_ker : ψE.ker = (Subgroup.centralizer (K₀ : Set M)).subgroupOf E := by
    ext u
    rw [MonoidHom.mem_ker]
    change ψE u = 1 ↔ u.1 ∈ Subgroup.centralizer (K₀ : Set M)
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h1 k hk
      have heq := congrArg Subtype.val (MulEquiv.congr_fun h1 ⟨k, hk⟩)
      change u.1 * k * u.1⁻¹ = k at heq
      exact (mul_inv_eq_iff_eq_mul.mp heq).symm
    · intro hcent
      ext ⟨k, hk⟩
      change u.1 * k * u.1⁻¹ = k
      exact mul_inv_eq_iff_eq_mul.mpr (hcent k hk).symm
  have _ : ψE.ker.FiniteIndex := hψE_ker.symm ▸ hCE_fi
  have hquotE : Finite (↥E ⧸ ψE.ker) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  have hrangeE_fin : Finite ↥ψE.range :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ψE).toEquiv
  have hrange_le : ψD.range ≤ ψE.range := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    have hex_u : ∃ u ∈ E, (∀ k ∈ K₀, w * k * w⁻¹ = u * k * u⁻¹) := by
      suffices hboth : ∃ u ∈ E, (∀ k ∈ K₀, w * k * w⁻¹ = u * k * u⁻¹) ∧
          (∀ k ∈ K₀, w⁻¹ * k * w = u⁻¹ * k * u) from ⟨hboth.choose, hboth.choose_spec.1,
        hboth.choose_spec.2.1⟩
      induction hw using Subgroup.closure_induction with
      | mem z hz =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hze | hzf
        · rw [hze]
          exact ⟨e, Subgroup.subset_closure (by simp), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
        · rw [hzf]
          refine ⟨X_i⁻¹, E.inv_mem (Subgroup.subset_closure (by simp)),
            fun k hk ↦ by rw [inv_inv]; exact (hXi_inv_act k hk).symm, fun k hk ↦ ?_⟩
          rw [inv_inv]
          exact ((hact_X k hk).1).symm
      | one => exact ⟨1, E.one_mem, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨u₁, hu₁, h₁, h₁'⟩ := iha
        obtain ⟨u₂, hu₂, h₂, h₂'⟩ := ihb
        refine ⟨u₁ * u₂, E.mul_mem hu₁ hu₂, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · calc (a * b) * k * (a * b)⁻¹ = a * (b * k * b⁻¹) * a⁻¹ := by group
            _ = u₁ * (b * k * b⁻¹) * u₁⁻¹ := h₁ _ ((hD_norm_K₀ b ‹_›).1 k hk)
            _ = u₁ * (u₂ * k * u₂⁻¹) * u₁⁻¹ := by rw [h₂ k hk]
            _ = (u₁ * u₂) * k * (u₁ * u₂)⁻¹ := by group
        · calc (a * b)⁻¹ * k * (a * b) = b⁻¹ * (a⁻¹ * k * a) * b := by group
            _ = u₂⁻¹ * (a⁻¹ * k * a) * u₂ := h₂' _ ((hD_norm_K₀ a ‹_›).2 k hk)
            _ = u₂⁻¹ * (u₁⁻¹ * k * u₁) * u₂ := by rw [h₁' k hk]
            _ = (u₁ * u₂)⁻¹ * k * (u₁ * u₂) := by group
      | inv a _ iha =>
        obtain ⟨u, hu, h₁, h₂⟩ := iha
        refine ⟨u⁻¹, E.inv_mem hu, fun k hk ↦ by simpa only [inv_inv] using h₂ k hk,
          fun k hk ↦ ?_⟩
        simpa only [inv_inv] using h₁ k hk
    obtain ⟨u, hu, hact_eq⟩ := hex_u
    refine ⟨⟨u, hu⟩, ?_⟩
    ext ⟨k, hk⟩
    exact (hact_eq k hk).symm
  have hrangeD_fin : Finite ↥ψD.range :=
    Finite.of_injective _ (Subgroup.inclusion_injective hrange_le)
  have hquotD_fin : Finite (↥D ⧸ ψD.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ψD).toEquiv.symm
  have _ : ψD.ker.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hquotD_fin
  have _ : (finiteResidual ↥D).FiniteIndex := hKD_fi
  let A : Subgroup ↥D := finiteResidual ↥D ⊓ ψD.ker
  have _ : A.FiniteIndex := inferInstance
  have _ : Group.FG ↥D := by
    refine Group.fg_iff.mpr ⟨({⟨e, heD⟩, ⟨f, hfD⟩} : Set ↥D), ?_, by simp⟩
    apply top_unique
    rintro ⟨w, hw⟩ htop
    clear htop
    dsimp [D] at hw
    induction hw using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hze | hzf
      · subst z; exact Subgroup.subset_closure (by simp)
      · subst z; exact Subgroup.subset_closure (by simp)
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ ih1 ih2 => exact Subgroup.mul_mem _ ih1 ih2
    | inv _ _ ih => exact Subgroup.inv_mem _ ih
  have hA_comm : IsMulCommutative ↥A := by
    refine isMulCommutative_iff.mpr fun a b ↦ Subtype.ext (Subtype.ext ?_)
    have hb_ker : ψD b.1 = 1 := MonoidHom.mem_ker.mp b.2.2
    have ha_K₀ : a.1.1 ∈ K₀ := ⟨a.1, a.2.1, rfl⟩
    have heq := congrArg Subtype.val (MulEquiv.congr_fun hb_ker ⟨a.1.1, ha_K₀⟩)
    change b.1.1 * a.1.1 * b.1.1⁻¹ = a.1.1 at heq
    exact (mul_inv_eq_iff_eq_mul.mp heq).symm
  let _ : CommGroup ↥A :=
    Group.commGroupOfCenterEqTop (Subgroup.center_eq_top_iff.mpr hA_comm)
  have hA_tors : IsMulTorsion ↥A := fun a ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, Subtype.ext (Subtype.ext (h5 a.1.1))⟩
  have _ : Finite ↥A := CommGroup.finite_of_fg_isMulTorsion ↥A hA_tors
  have hne := mul_ne_zero (Nat.card_pos (α := ↥A)).ne' A.index_ne_zero
  rw [Subgroup.card_mul_index] at hne
  exact Nat.finite_of_card_ne_zero hne

end ShearRowsAndResidual

end BurnsideFrontier

section AxiomAudit
#print axioms BurnsideFrontier.exponent_five_no_singleton_on_cycle
#print axioms BurnsideFrontier.exponent_five_asymmetric_cycle
#print axioms BurnsideFrontier.exponent_five_local_two_support
#print axioms BurnsideFrontier.exponent_five_disjoint_perfect_supports_impossible
#print axioms BurnsideFrontier.exponent_five_pointwise_stabilizer_commute
#print axioms BurnsideFrontier.exponent_five_pointwise_stabilizer_conj_preserves
#print axioms BurnsideFrontier.exponent_five_pointwise_stabilizer_normalClosure_locallyFinite
#print axioms BurnsideFrontier.exponent_five_triple_perfect_supports_commute
#print axioms BurnsideFrontier.exponent_five_fpf_aut_trivial_of_finite
#print axioms BurnsideFrontier.exponent_five_pentagon_stabilizer_fixes_mid
#print axioms BurnsideFrontier.exponent_five_pentagon_stabilizer_inter_normal
#print axioms BurnsideFrontier.exponent_five_second_crossing_factorization
#print axioms BurnsideFrontier.exponent_five_two_crossing_laws_give_weighted_translate
#print axioms BurnsideFrontier.exponent_five_palindrome_s17_finite_iff
#print axioms BurnsideFrontier.burnside25_infinite_iff_shear_ef_infinite
#print axioms BurnsideFrontier.burnside25_finite_of_shear_ef_commute
#print axioms BurnsideFrontier.exponent_five_centralizer_adjacent_le_centralizer_residual
#print axioms BurnsideFrontier.exponent_five_four_row_hits_centralize_residual
#print axioms BurnsideFrontier.exponent_five_two_rows_four_hits_obstruction
end AxiomAudit
