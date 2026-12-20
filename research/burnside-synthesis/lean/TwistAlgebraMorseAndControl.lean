-- gemini-6135, #170
import TwistTwoResidualAndQuotients
import MorseTest
import Burnside5.Core.JIWord
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.NoncommRing

/-!
Cross-technique Lean 4 synthesis uniting group-algebra power detectors (`OneUnit/Cube`),
overlap-free Thue–Morse prefix tests (`Adian/Morse`), and finite-control normal generation /
lower-central perfectness barriers (`TwoLines`, `BS15`, `BS24`) on the universal offset-`k`
exponent-five quotient `TwistGroup k` (`G_{tw2}^+ = TwistGroup 2`, `G_{tw2}^- = TwistGroup (-2)`):

1. **Universal 25-Cell Separation, `𝔽₅[TwistGroup k]` `0`-or-`25` Square Dichotomy, and Frobenius
   Fifth-Power Commutator Test (`powers_commute_of_ne_one`, `two_step_cells_injective_of_infinite`,
   `algD_sq_eq_zero_of_commute`, `algD_sq_coeff_cell_of_infinite`,
   `algD_sq_support_card_of_infinite`, `twistGroup_algSquare_dichotomy`,
   `twistGroup_finite_iff_add_pow_five_eq_two`):**
   - For *any* group `G` of exponent dividing five with `¬ Finite ⟨a, u⟩` and `b = a^u`, the 25
     two-step elements `(i, j) ↦ a^i b a^j b` (`Fin 5 × Fin 5`) are pairwise distinct.
   - Whereas `OneUnit/Cube` requires the 125-term cube `D^3 = 0` and `PC.rank_test`
     (`native_decide`)
     on `B(2,5)`, in `𝔽₅[TwistGroup k]` the 5-term element `D_tw = (1 + a + a^2 + a^3 + a^4) a^u`
     already collapses at the **25-term square** using standard axioms alone (`0` `native_decide`):
     `Finite (TwistGroup k) ↔ D_tw^2 = 0 ↔ (D_tw^2).coeff ((a^u)^2) = 0`, while on the infinite
     branch `(D_tw^2).coeff.support.card = 25` with coefficient `1` on every cell `a^i b a^j b`.
   - In `𝔽₅[TwistGroup k]`, `(algOf a + algOf (a^u))^5 = 2 ↔ Finite (TwistGroup k)`.

2. **Sharp Positive Overlap-Free Thue–Morse Prefix Tests on `TwistGroup k`
   (`probe_no_overlap_infix`, `model3125_morse_stage3_ne`, `model3125_morse_stage4_eq`,
   `twistGroup_morse_probe3_ne_one`, `twistGroup_finite_iff_morse_probe4`,
   `twistGroup_adj_morse_probe0_ne_one`, `twistGroup_finite_iff_adj_morse_probe1`,
   `twistGroup_morse_growth_and_prefixes`):**
   - Every Thue–Morse probe `probe n` (`length = 5 * 2^n`) is positive and strictly overlap-free.
   - Kernel evaluation (`decide +kernel`, zero `native_decide`) on `Model3125` (nilpotency class `4`
     since `(1 - u)^4 V₀ = 0`) proves that `probe 3` (`length 40`) is **nontrivial** in
     `TwistGroup k` for *every* `k : ℤ`, while `probe 4` (`length 80`, half the 160-letter `B(2,5)`
     scale) satisfies `Finite (TwistGroup k) ↔ ev (twistA k) (twistU k) (probe 4) = 1`.
   - On the adjacent row pair `(a, a^u)`, `probe 1` (`length 10` in `{a, a^u}`) satisfies
     `Finite (TwistGroup k) ↔ ev (twistA k) (cj (twistA k) (twistU k)) (probe 1) = 1`, while
     `probe 0` (`length 5`) is unconditionally nontrivial.

3. **Ambient & Internal Finite-Control Normal Generation and Self-Commutating LCS Barrier
   (`twistGroup_control_eq_K_and_card_3125`, `twistGroup_ctrlDiff_eq_K`,
   `twistGroup_ctrlEngel_eq_K`, `twistGroup_ctrlEa_eq_K`, `twistGroup_ctrlEb_eq_K`,
   `lcs_eq_top_of_commutator_self`, `nilpotent_hom_trivial_of_commutator_self`):**
   - Proves a general single-relator control meta-theorem for `TwistGroup k` yielding **both**
     ambient normal generation `normalClosure {r} = K (TwistGroup k)` (quotient order `3125`) and
     **internal** residual generation `normalClosure {⟨r, hr⟩} = ⊤` in `K (TwistGroup k)` with
     zero `native_decide`, and instantiates it across four graded row controls of free-reduced
     row lengths `6`, `8`, `14`, `16` (cyclic `6`, `8`, `14`, `14`): `[a, b⁻¹ c]`, `[[a, b], a]`,
     `[E, E^a]`, and `[E, E^b]` (`E = [a, b]`).
   - Proves that any self-commutating group `P` (`⁅(⊤ : Subgroup P), ⊤⁆ = ⊤`) satisfies
     `lowerCentralSeries ⊤ n = ⊤` for all `n : ℕ` and has trivial image in every nilpotent group.
-/

namespace Burnside5.Burnside.Synthesis

open Subgroup Burnside.Residual
open Burnside5.Burnside.TwistTwoResidualAndQuotients
open Burnside5.Burnside.Morse

universe u v

private theorem toModel_A (k : ℤ) : twistGroupToModel k (twistA k) = modelA0 :=
  (twistGroup_lift_spec k model3125_five modelA0 modelU0 (model3125_twistTest k)).1

private theorem toModel_U (k : ℤ) : twistGroupToModel k (twistU k) = modelU0 :=
  (twistGroup_lift_spec k model3125_five modelA0 modelU0 (model3125_twistTest k)).2.1

/-! ### Section 1: Universal 25-Cell Separation and `𝔽₅[TwistGroup k]` Square Dichotomy -/

section GroupAlgebraSquare

/-- In a group of exponent dividing five, commutation with a non-identity power `z^n ≠ 1` forces
commutation with `z`. -/
theorem powers_commute_of_ne_one {G : Type u} [Group G] (h : Five G) {z v : G} (n : ℕ)
    (nz : z ^ n ≠ 1) (comm : Commute (z ^ n) v) : Commute z v := by
  have r : z ^ n = z ^ (n % 5) := by
    conv => lhs; rw [← Nat.mod_add_div n 5, pow_add, pow_mul, h, one_pow, mul_one]
  rw [r] at nz comm
  have t : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases t with e | e | e | e | e <;> rw [e] at nz comm
  · exact (nz (pow_zero _)).elim
  · simpa only [pow_one] using comm
  · have c := comm.pow_left 3
    rw [← pow_mul, show (2 : ℕ) * 3 = 5 + 1 from rfl, pow_succ, h, one_mul] at c
    exact c
  · have c := comm.pow_left 2
    rw [← pow_mul, show (3 : ℕ) * 2 = 5 + 1 from rfl, pow_succ, h, one_mul] at c
    exact c
  · have c := comm.pow_left 4
    rw [← pow_mul, show (4 : ℕ) * 4 = 5 * 3 + 1 from rfl, pow_succ, pow_mul, h, one_pow,
      one_mul] at c
    exact c

private theorem pow_mod5_eq {G : Type u} [Group G] (h : Five G) (g : G) (n : ℕ) :
    g ^ (n % 5) = g ^ n := by
  calc
    g ^ (n % 5) = g ^ (n % 5) * (g ^ 5) ^ (n / 5) := by rw [h, one_pow, mul_one]
    _ = g ^ n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem pow_ne_one_of_infinite_pair {G : Type u} [Group G] (h : Five G) {a u : G}
    (hi : ¬ Finite (closure ({a, u} : Set G))) {d : Fin 5} (hd : d ≠ 0) :
    a ^ d.val ≠ 1 := by
  intro ha1
  have ha : a = 1 := by
    fin_cases d
    · exact (hd rfl).elim
    · simpa only [pow_one] using ha1
    · calc
        a = a ^ 5 * a := by rw [h, one_mul]
        _ = (a ^ 2) ^ 3 := by group
        _ = 1 := by rw [ha1, one_pow]
    · calc
        a = a ^ 5 * a := by rw [h, one_mul]
        _ = (a ^ 3) ^ 2 := by group
        _ = 1 := by rw [ha1, one_pow]
    · calc
        a = (a ^ 5) ^ 3 * a := by rw [h, one_pow, one_mul]
        _ = (a ^ 4) ^ 4 := by group
        _ = 1 := by rw [ha1, one_pow]
  have hfinU : Finite (closure ({u, (1 : G)} : Set G)) :=
    Fibonacci.finite_pair h (by simp [cj] : Commute u (cj u (1 : G)))
  have hle : closure ({a, u} : Set G) ≤ closure ({u, (1 : G)} : Set G) := by
    rw [ha, closure_le]
    rintro z (rfl | hzu)
    · exact subset_closure (by simp)
    · rcases Set.mem_singleton_iff.mp hzu with rfl
      exact subset_closure (by simp)
  exact hi (Finite.of_injective _ (Subgroup.inclusion_injective hle))

/-- Two-step group cell `(i, j) ↦ a^i * a^u * a^j * a^u` on `Fin 5 × Fin 5`. -/
def twoStepCell {G : Type u} [Group G] (a u : G) (p : Fin 5 × Fin 5) : G :=
  a ^ p.1.val * cj a u * a ^ p.2.val * cj a u

/-- **Universal 25-Cell Injectivity:** In *any* group `G` of exponent dividing five, if `⟨a, u⟩`
is infinite, all 25 elements `a^i b a^j b` (`b = a^u`, `i, j ∈ Fin 5`) are pairwise distinct. -/
theorem two_step_cells_injective_of_infinite {G : Type u} [Group G] (h : Five G) {a u : G}
    (hi : ¬ Finite (closure ({a, u} : Set G))) :
    Function.Injective (twoStepCell a u) := by
  rintro ⟨i, j⟩ ⟨p, q⟩ heq
  let b := cj a u
  have hcancel : a ^ i.val * b * a ^ j.val = a ^ p.val * b * a ^ q.val :=
    mul_right_cancel heq
  have hip : i = p := by
    by_contra hne
    let d : Fin 5 := ⟨(p.val + (5 - i.val)) % 5, Nat.mod_lt _ (by decide)⟩
    let e : Fin 5 := ⟨(j.val + (5 - q.val)) % 5, Nat.mod_lt _ (by decide)⟩
    have hd0 : d ≠ 0 := by
      intro hz
      have hval : (p.val + (5 - i.val)) % 5 = 0 := congrArg Fin.val hz
      apply hne
      ext
      omega
    have hid : a ^ i.val * a ^ d.val = a ^ p.val := by
      rw [← pow_add, ← pow_mod5_eq h a (i.val + d.val)]
      have hmod : (i.val + ((p.val + (5 - i.val)) % 5)) % 5 = p.val := by omega
      rw [hmod]
    have hqe : a ^ e.val * a ^ q.val = a ^ j.val := by
      rw [← pow_add, ← pow_mod5_eq h a (e.val + q.val)]
      have hmod : (((j.val + (5 - q.val)) % 5) + q.val) % 5 = j.val := by omega
      rw [hmod]
    have hmid : a ^ i.val * (b * a ^ e.val) * a ^ q.val =
        a ^ i.val * (a ^ d.val * b) * a ^ q.val := by
      calc
        a ^ i.val * (b * a ^ e.val) * a ^ q.val
          = a ^ i.val * b * (a ^ e.val * a ^ q.val) := by group
        _ = a ^ i.val * b * a ^ j.val := by rw [hqe]
        _ = a ^ p.val * b * a ^ q.val := hcancel
        _ = (a ^ i.val * a ^ d.val) * b * a ^ q.val := by rw [hid]
        _ = a ^ i.val * (a ^ d.val * b) * a ^ q.val := by group
    have hba : b * a ^ e.val = a ^ d.val * b :=
      mul_left_cancel (mul_right_cancel hmid)
    have hmap : (cj a b) ^ d.val = b⁻¹ * (a ^ d.val * b) := by
      induction d.val with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        unfold cj
        group
    have hcj_pow : (cj a b) ^ d.val = a ^ e.val := by
      rw [hmap, ← hba, inv_mul_cancel_left]
    have hnz : (cj a b) ^ d.val ≠ 1 := by
      intro hc1
      rw [hmap] at hc1
      have had1 : a ^ d.val = 1 := by
        calc
          a ^ d.val = b * (b⁻¹ * (a ^ d.val * b)) * b⁻¹ := by group
          _ = 1 := by rw [hc1]; group
      exact pow_ne_one_of_infinite_pair h hi hd0 had1
    have hcomm_pow : Commute ((cj a b) ^ d.val) a := by
      rw [hcj_pow]
      exact (Commute.refl a).pow_left e.val
    have hcomm_ab : Commute a (cj a b) :=
      (powers_commute_of_ne_one h d.val hnz hcomm_pow).symm
    have hfin_ab : Finite (closure ({a, b} : Set G)) :=
      Fibonacci.finite_pair h hcomm_ab
    exact hi ((Single.adjacent h a u).mp hfin_ab)
  subst hip
  have hjq_pow : a ^ j.val = a ^ q.val := by
    have h1 : (a ^ i.val * b) * a ^ j.val = (a ^ i.val * b) * a ^ q.val := by
      simpa only [mul_assoc] using hcancel
    exact mul_left_cancel h1
  have hjq : j = q := by
    by_contra hne
    let e : Fin 5 := ⟨(j.val + (5 - q.val)) % 5, Nat.mod_lt _ (by decide)⟩
    have he0 : e ≠ 0 := by
      intro hz
      have hval : (j.val + (5 - q.val)) % 5 = 0 := congrArg Fin.val hz
      apply hne
      ext
      omega
    have hqe : a ^ e.val * a ^ q.val = a ^ j.val := by
      rw [← pow_add, ← pow_mod5_eq h a (e.val + q.val)]
      have hmod : (((j.val + (5 - q.val)) % 5) + q.val) % 5 = j.val := by omega
      rw [hmod]
    have hae1 : a ^ e.val = 1 := by
      apply mul_right_cancel (b := a ^ q.val)
      rw [hqe, one_mul, hjq_pow]
    exact pow_ne_one_of_infinite_pair h hi he0 hae1
  subst hjq
  rfl

noncomputable section

/-- `𝔽₅[G]` group algebra `MonoidAlgebra (ZMod 5) G`. -/
abbrev GroupAlg5 (G : Type u) := MonoidAlgebra (ZMod 5) G

/-- Basis embedding `G →* 𝔽₅[G]`. -/
def algOf {G : Type u} [Group G] : G →* GroupAlg5 G := MonoidAlgebra.of (ZMod 5) G

/-- Five-term cyclic norm `1 + a + a^2 + a^3 + a^4 ∈ 𝔽₅[G]`. -/
def algNorm {G : Type u} [Group G] (a : G) : GroupAlg5 G :=
  1 + algOf a + algOf a ^ 2 + algOf a ^ 3 + algOf a ^ 4

/-- Five-term right-shifted norm `D(a, u) = (1 + a + a^2 + a^3 + a^4) a^u ∈ 𝔽₅[G]`. -/
def algD {G : Type u} [Group G] (a u : G) : GroupAlg5 G :=
  algNorm a * algOf (cj a u)

private def coeffAddHom {G : Type u} [Group G] (g : G) : GroupAlg5 G →+ ZMod 5 where
  toFun x := x.coeff g
  map_zero' := by rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  map_add' x y := by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem sum_five_eq_zero {G : Type u} [Group G] (v : GroupAlg5 G) :
    v + v + v + v + v = 0 := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]
  exact (by decide : ∀ c : ZMod 5, c + c + c + c + c = 0) _

/-- When `a` has order dividing `5` and commutes with `a^u`, `algD a u ^ 2 = 0` in `𝔽₅[G]`. -/
theorem algD_sq_eq_zero_of_commute {G : Type u} [Group G] (h : Five G) {a u : G}
    (hcomm : Commute a (cj a u)) : algD a u ^ 2 = 0 := by
  let N := algNorm a
  let B := algOf (cj a u)
  have hAB : Commute (algOf a) B := hcomm.map algOf
  have hNB : Commute N B := by
    unfold N algNorm
    exact ((((Commute.one_left B).add_left hAB).add_left
      (hAB.pow_left 2)).add_left (hAB.pow_left 3)).add_left (hAB.pow_left 4)
  have haN : algOf a * N = N := by
    have e : algOf a * N = N + (algOf a ^ 5 - 1) := by unfold N algNorm; noncomm_ring
    rw [e, ← map_pow, h a, map_one, sub_self, add_zero]
  have hpowN (i : ℕ) : algOf a ^ i * N = N := by
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih => rw [pow_succ', mul_assoc, ih, haN]
  have hNN : N * N = 0 := by
    have hexp : N * N = 1 * N + algOf a * N + algOf a ^ 2 * N + algOf a ^ 3 * N +
        algOf a ^ 4 * N := by
      unfold N algNorm
      noncomm_ring
    rw [hexp, one_mul, haN, hpowN 2, hpowN 3, hpowN 4, sum_five_eq_zero]
  change (N * B) ^ 2 = 0
  calc
    (N * B) ^ 2 = N * (B * N) * B := by rw [sq]; group
    _ = (N * N) * (B * B) := by rw [← hNB.eq]; noncomm_ring
    _ = 0 := by rw [hNN, zero_mul]

private theorem algD_sq_eq_sum_cells {G : Type u} [Group G] (a u : G) :
    algD a u ^ 2 = ∑ p : Fin 5 × Fin 5, algOf (twoStepCell a u p) := by
  have hD : algD a u = ∑ i : Fin 5, algOf (a ^ i.val * cj a u) := by
    rw [Fin.sum_univ_five]
    simp only [algD, algNorm, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      pow_zero, pow_one, map_mul, map_pow, add_mul, one_mul]
  rw [sq, hD, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_mul]
  simp only [twoStepCell, mul_assoc]

/-- On any infinite exponent-five pair `⟨a, u⟩`, `(algD a u ^ 2)` has coefficient `1` on every one
of the 25 cells `twoStepCell a u p` (and `0` everywhere else). -/
theorem algD_sq_coeff_cell_of_infinite {G : Type u} [Group G] (h : Five G) {a u : G}
    (hi : ¬ Finite (closure ({a, u} : Set G))) (p : Fin 5 × Fin 5) :
    (algD a u ^ 2).coeff (twoStepCell a u p) = 1 := by
  classical
  have hinj := two_step_cells_injective_of_infinite h hi
  change coeffAddHom (twoStepCell a u p) (algD a u ^ 2) = 1
  rw [algD_sq_eq_sum_cells, map_sum]
  have hterm : ∀ q : Fin 5 × Fin 5,
      coeffAddHom (twoStepCell a u p) (algOf (twoStepCell a u q)) =
        if p = q then 1 else 0 := by
    intro q
    change (algOf (twoStepCell a u q)).coeff (twoStepCell a u p) = _
    rw [algOf, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hneq : twoStepCell a u q ≠ twoStepCell a u p := fun he ↦ hpq (hinj he.symm)
      simp [hpq, hneq]
  calc
    ∑ x : Fin 5 × Fin 5, coeffAddHom (twoStepCell a u p) (algOf (twoStepCell a u x))
      = ∑ x : Fin 5 × Fin 5, (if p = x then (1 : ZMod 5) else 0) :=
          Finset.sum_congr rfl fun x _ ↦ hterm x
    _ = 1 := by simp

/-- On any infinite exponent-five pair `⟨a, u⟩`, `(algD a u ^ 2).coeff.support` has size `25`. -/
theorem algD_sq_support_card_of_infinite {G : Type u} [Group G] [DecidableEq G] (h : Five G)
    {a u : G} (hi : ¬ Finite (closure ({a, u} : Set G))) :
    (algD a u ^ 2).coeff.support.card = 25 := by
  have hinj := two_step_cells_injective_of_infinite h hi
  have hsupp : (algD a u ^ 2).coeff.support = Finset.univ.image (twoStepCell a u) := by
    ext g
    rw [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      by_contra hnot
      have hzero : coeffAddHom g (algD a u ^ 2) = 0 := by
        rw [algD_sq_eq_sum_cells, map_sum]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        change (algOf (twoStepCell a u q)).coeff g = 0
        rw [algOf, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        have hqg : twoStepCell a u q ≠ g := fun he ↦ hnot ⟨q, Finset.mem_univ q, he⟩
        simp [hqg]
      exact hne hzero
    · rintro ⟨p, _, rfl⟩
      rw [algD_sq_coeff_cell_of_infinite h hi p]
      decide
  rw [hsupp, Finset.card_image_of_injective _ hinj]
  decide

/-- **`0`-or-`25` Group-Algebra Square Dichotomy for `TwistGroup k` (`G_{tw2}^±`):**
For *every* `k : ℤ`, writing `a = twistA k`, `u = twistU k`, `b = cj a u`, and
`D_tw = algD a u ∈ 𝔽₅[TwistGroup k]`, finiteness of `TwistGroup k`, vanishing `D_tw ^ 2 = 0`,
and vanishing `(D_tw ^ 2).coeff (b ^ 2) = 0` are all equivalent, while
`(D_tw ^ 2).coeff.support.card` is `0` on the finite branch and `25` on the infinite branch
(`0` `native_decide`). -/
theorem twistGroup_algSquare_dichotomy (k : ℤ) [DecidableEq (TwistGroup k)] :
    let a := twistA k
    let u := twistU k
    let b := cj a u
    (Finite (TwistGroup k) ↔ algD a u ^ 2 = 0) ∧
    (Finite (TwistGroup k) ↔ (algD a u ^ 2).coeff (b ^ 2) = 0) ∧
    (¬ Finite (TwistGroup k) ↔ (algD a u ^ 2).coeff (b ^ 2) = 1) ∧
    (¬ Finite (TwistGroup k) ↔ (algD a u ^ 2).coeff.support.card = 25) ∧
    ((algD a u ^ 2).coeff.support.card = 0 ∨ (algD a u ^ 2).coeff.support.card = 25) := by
  intro a u b
  have hinf_iff : ¬ Finite (closure ({a, u} : Set (TwistGroup k))) ↔ ¬ Finite (TwistGroup k) := by
    rw [twistGroup_generated k]
    constructor
    · intro hnc hf
      exact hnc inferInstance
    · intro hnf hfc
      exact hnf (Finite.of_surjective (⊤ : Subgroup (TwistGroup k)).subtype
        (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩))
  have hb2 : twoStepCell a u (0, 0) = b ^ 2 := by
    simp [twoStepCell, b, sq]
  have hfin_sq : Finite (TwistGroup k) → algD a u ^ 2 = 0 := fun hf ↦
    algD_sq_eq_zero_of_commute (twistGroup_five k) ((twistGroup_finiteness_equiv k).2.1.mp hf)
  have hinf_coeff : ¬ Finite (TwistGroup k) → (algD a u ^ 2).coeff (b ^ 2) = 1 := by
    intro hnf
    rw [← hb2]
    exact algD_sq_coeff_cell_of_infinite (twistGroup_five k) (hinf_iff.mpr hnf) (0, 0)
  have hinf_card : ¬ Finite (TwistGroup k) → (algD a u ^ 2).coeff.support.card = 25 :=
    fun hnf ↦ algD_sq_support_card_of_infinite (twistGroup_five k) (hinf_iff.mpr hnf)
  have hc0 : (algD a u ^ 2).coeff (b ^ 2) = 0 → Finite (TwistGroup k) := by
    intro hz
    by_contra hnf
    exact (by decide : (1 : ZMod 5) ≠ 0) ((hinf_coeff hnf).symm.trans hz)
  have hcard_zero_of_fin : Finite (TwistGroup k) → (algD a u ^ 2).coeff.support.card = 0 := by
    intro hf
    rw [hfin_sq hf, MonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.card_empty]
  refine ⟨⟨hfin_sq, fun hz ↦ hc0 (by rw [hz, MonoidAlgebra.coeff_zero, Finsupp.zero_apply])⟩,
    ⟨fun hf ↦ by rw [hfin_sq hf, MonoidAlgebra.coeff_zero, Finsupp.zero_apply], hc0⟩,
    ⟨hinf_coeff, fun h1 hf ↦ (by decide : (0 : ZMod 5) ≠ 1)
      ((by rw [hfin_sq hf, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] :
        (algD a u ^ 2).coeff (b ^ 2) = 0).symm.trans h1)⟩,
    ⟨hinf_card, fun h25 hf ↦ (by decide : (0 : ℕ) ≠ 25)
      ((hcard_zero_of_fin hf).symm.trans h25)⟩, ?_⟩
  by_cases hf : Finite (TwistGroup k)
  · left; exact hcard_zero_of_fin hf
  · right; exact hinf_card hf

private abbrev Bool5 := Bool × Bool × Bool × Bool × Bool

private def word5 {G : Type u} [Group G] (a b : G) (w : Bool5) : G :=
  (if w.1 then b else a) * (if w.2.1 then b else a) * (if w.2.2.1 then b else a) *
    (if w.2.2.2.1 then b else a) * (if w.2.2.2.2 then b else a)

private theorem word5_map {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) (a b : G)
    (w : Bool5) : f (word5 a b w) = word5 (f a) (f b) w := by
  unfold word5
  have hbit (t : Bool) : f (if t then b else a) = if t then f b else f a := by cases t <;> rfl
  simp only [map_mul, hbit]

private def isSingleB : Bool5 → Bool
  | (false, false, false, false, true) => true
  | (false, false, false, true, false) => true
  | (false, false, true, false, false) => true
  | (false, true, false, false, false) => true
  | (true, false, false, false, false) => true
  | _ => false

private theorem model3125_word5_equiv_eq (w : Bool5) :
    model3125Equiv (word5 modelA0 (cj modelA0 modelU0) w) =
      model3125Equiv (modelA0 ^ 4 * cj modelA0 modelU0) →
    isSingleB w = true := by
  rcases w with ⟨b0, b1, b2, b3, b4⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    intro h <;> first | rfl | (revert h; decide +kernel)

private theorem model3125_word5_eq_a4b_imp (w : Bool5)
    (h : word5 modelA0 (cj modelA0 modelU0) w = modelA0 ^ 4 * cj modelA0 modelU0) :
    w = (false, false, false, false, true) ∨
      w = (false, false, false, true, false) ∨
      w = (false, false, true, false, false) ∨
      w = (false, true, false, false, false) ∨
      w = (true, false, false, false, false) := by
  have hb : isSingleB w = true := model3125_word5_equiv_eq w (congrArg model3125Equiv h)
  rcases w with ⟨b0, b1, b2, b3, b4⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp [isSingleB] at hb ⊢

private theorem add_pow5_eq_sum_word5 {G : Type u} [Group G] (a b : G) :
    (algOf a + algOf b) ^ 5 = ∑ w : Bool5, algOf (word5 a b w) := by
  let g (t : Bool) : GroupAlg5 G := algOf (if t then b else a)
  have h1 : algOf a + algOf b = ∑ t : Bool, g t := by
    rw [Fintype.sum_bool, add_comm]
    rfl
  have hexp : (algOf a + algOf b) ^ 5 =
      (algOf a + algOf b) * ((algOf a + algOf b) *
        ((algOf a + algOf b) * ((algOf a + algOf b) * (algOf a + algOf b)))) := by
    noncomm_ring
  rw [hexp, h1]
  simp only [Bool5, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b0 _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ ↦ ?_
  rw [← mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b2 _ ↦ ?_
  rw [← mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b3 _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b4 _ ↦ ?_
  dsimp only [g, word5]
  simp only [← map_mul, mul_assoc]

/-- **Frobenius Fifth-Power Commutator Test in `𝔽₅[TwistGroup k]`:**
For *every* `k : ℤ`, `(algOf a + algOf (a^u)) ^ 5 = 2` in `𝔽₅[TwistGroup k]` if and only if
`TwistGroup k` is finite. -/
theorem twistGroup_finite_iff_add_pow_five_eq_two (k : ℤ) :
    let a := twistA k
    let u := twistU k
    Finite (TwistGroup k) ↔ (algOf a + algOf (cj a u)) ^ 5 = 2 := by
  intro a u
  let b := cj a u
  constructor
  · intro hf
    have hcomm : Commute (algOf a) (algOf b) :=
      ((twistGroup_finiteness_equiv k).2.1.mp hf).map algOf
    have h5z : (5 : GroupAlg5 (TwistGroup k)) = 0 := by
      have hcast : (5 : GroupAlg5 (TwistGroup k)) = 1 + 1 + 1 + 1 + 1 := by norm_num
      rw [hcast]
      exact sum_five_eq_zero 1
    have h10z : (10 : GroupAlg5 (TwistGroup k)) = 0 := by
      have hcast : (10 : GroupAlg5 (TwistGroup k)) = 5 + 5 := by norm_num
      rw [hcast, h5z, add_zero]
    rw [hcomm.add_pow 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have ha5 : algOf a ^ 5 = 1 := by rw [← map_pow, twistGroup_five k a, map_one]
    have hb5 : algOf b ^ 5 = 1 := by rw [← map_pow, twistGroup_five k b, map_one]
    have hc1 : Nat.choose 5 1 = 5 := by decide
    have hc2 : Nat.choose 5 2 = 10 := by decide
    have hc3 : Nat.choose 5 3 = 10 := by decide
    have hc4 : Nat.choose 5 4 = 5 := by decide
    rw [Nat.choose_zero_right, Nat.choose_self, hc1, hc2, hc3, hc4]
    simp only [Nat.cast_one, mul_one, pow_zero, one_mul, ha5, hb5, Nat.cast_ofNat, h5z, h10z]
    norm_num
  · intro heq
    by_contra hnf
    have hncomm : ¬ Commute a b :=
      fun hc ↦ hnf ((twistGroup_finiteness_equiv k).2.1.mpr hc)
    have ha_ne1 : a ≠ 1 := fun ha1 ↦ hncomm (by rw [ha1]; exact Commute.one_left b)
    have hpow_ne1 (m : Fin 5) (hm : m ≠ 0) : a ^ m.val ≠ 1 := by
      intro hm1
      apply ha_ne1
      fin_cases m
      · exact (hm rfl).elim
      · simpa only [pow_one] using hm1
      · calc
          a = a ^ 5 * a := by rw [twistGroup_five k a, one_mul]
          _ = (a ^ 2) ^ 3 := by group
          _ = 1 := by rw [hm1, one_pow]
      · calc
          a = a ^ 5 * a := by rw [twistGroup_five k a, one_mul]
          _ = (a ^ 3) ^ 2 := by group
          _ = 1 := by rw [hm1, one_pow]
      · calc
          a = (a ^ 5) ^ 3 * a := by rw [twistGroup_five k a, one_pow, one_mul]
          _ = (a ^ 4) ^ 4 := by group
          _ = 1 := by rw [hm1, one_pow]
    let w0 : Bool5 := (false, false, false, false, true)
    have hw_iff : ∀ w : Bool5, word5 a b w = a ^ 4 * b ↔ w = w0 := by
      intro w
      constructor
      · intro hw
        have hmb : twistGroupToModel k b = cj modelA0 modelU0 := by
          dsimp only [b, a, u, cj]
          rw [map_mul, map_mul, map_inv, toModel_A, toModel_U]
        have hmw : word5 modelA0 (cj modelA0 modelU0) w = modelA0 ^ 4 * cj modelA0 modelU0 := by
          have h1 := congrArg (twistGroupToModel k) hw
          rw [word5_map, map_mul, map_pow, hmb] at h1
          dsimp only [a] at h1
          rw [toModel_A] at h1
          exact h1
        rcases model3125_word5_eq_a4b_imp w hmw with h0 | h1 | h2 | h3 | h4
        · exact h0
        · exfalso
          rw [h1] at hw
          have he : a ^ 3 * (b * a) = a ^ 3 * (a * b) := by
            calc
              a ^ 3 * (b * a) = word5 a b (false, false, false, true, false) := by
                unfold word5; simp [pow_succ, pow_zero]; group
              _ = a ^ 4 * b := hw
              _ = a ^ 3 * (a * b) := by group
          exact hncomm (mul_left_cancel he).symm
        · exfalso
          rw [h2] at hw
          have he : a ^ 2 * (b * a ^ 2) = a ^ 2 * (a ^ 2 * b) := by
            calc
              a ^ 2 * (b * a ^ 2) = word5 a b (false, false, true, false, false) := by
                unfold word5; simp [pow_succ, pow_zero]; group
              _ = a ^ 4 * b := hw
              _ = a ^ 2 * (a ^ 2 * b) := by group
          have hc2 : Commute (a ^ 2) b := (mul_left_cancel he).symm
          exact hncomm (powers_commute_of_ne_one (twistGroup_five k) 2
            (hpow_ne1 2 (by decide)) hc2)
        · exfalso
          rw [h3] at hw
          have he : a * (b * a ^ 3) = a * (a ^ 3 * b) := by
            calc
              a * (b * a ^ 3) = word5 a b (false, true, false, false, false) := by
                unfold word5; simp [pow_succ, pow_zero]; group
              _ = a ^ 4 * b := hw
              _ = a * (a ^ 3 * b) := by group
          have hc3 : Commute (a ^ 3) b := (mul_left_cancel he).symm
          exact hncomm (powers_commute_of_ne_one (twistGroup_five k) 3
            (hpow_ne1 3 (by decide)) hc3)
        · exfalso
          rw [h4] at hw
          have hc4 : Commute (a ^ 4) b := by
            change a ^ 4 * b = b * a ^ 4
            rw [← hw]
            unfold word5
            simp [pow_succ, pow_zero]
            group
          exact hncomm (powers_commute_of_ne_one (twistGroup_five k) 4
            (hpow_ne1 4 (by decide)) hc4)
      · rintro rfl
        unfold word5 w0
        simp [pow_succ, pow_zero]
    have hcoeff_lhs : coeffAddHom (a ^ 4 * b) ((algOf a + algOf b) ^ 5) = 1 := by
      classical
      rw [add_pow5_eq_sum_word5, map_sum]
      have hterm : ∀ w : Bool5,
          coeffAddHom (a ^ 4 * b) (algOf (word5 a b w)) = if w0 = w then 1 else 0 := by
        intro w
        change (algOf (word5 a b w)).coeff (a ^ 4 * b) = _
        rw [algOf, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hw : w0 = w
        · have he : word5 a b w = a ^ 4 * b := (hw_iff w).mpr hw.symm
          simp [hw, he]
        · have hne : word5 a b w ≠ a ^ 4 * b := fun he ↦ hw ((hw_iff w).mp he).symm
          simp [hw, hne]
      calc
        ∑ w : Bool5, coeffAddHom (a ^ 4 * b) (algOf (word5 a b w))
          = ∑ w : Bool5, (if w0 = w then (1 : ZMod 5) else 0) :=
              Finset.sum_congr rfl fun w _ ↦ hterm w
        _ = 1 := by simp
    have h1_ne_a4b : (1 : TwistGroup k) ≠ a ^ 4 * b := by
      intro h1
      have hba : b = a := by
        calc
          b = a ^ 5 * b := by rw [twistGroup_five k a, one_mul]
          _ = a * (a ^ 4 * b) := by group
          _ = a := by rw [← h1, mul_one]
      exact hncomm (by rw [hba])
    have hcoeff_rhs : coeffAddHom (a ^ 4 * b) (2 : GroupAlg5 (TwistGroup k)) = 0 := by
      classical
      have htwo : (2 : GroupAlg5 (TwistGroup k)) = algOf 1 + algOf 1 := by
        rw [map_one]; norm_num
      rw [htwo, map_add]
      change (algOf 1).coeff (a ^ 4 * b) + (algOf 1).coeff (a ^ 4 * b) = 0
      rw [algOf, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp [h1_ne_a4b]
    have h10 : (1 : ZMod 5) = 0 := by
      rw [← hcoeff_lhs, heq, hcoeff_rhs]
    exact (by decide : (1 : ZMod 5) ≠ 0) h10

end

end GroupAlgebraSquare

/-! ### Section 2: Sharp Positive Overlap-Free Thue–Morse Tests on `TwistGroup k` -/

section ThueMorseTwist

/-- Every Thue–Morse test prefix `probe n` (`length = 5 * 2^n`) is strictly overlap-free. -/
theorem probe_no_overlap_infix (n : ℕ) (x : Bool) (v : List Bool) :
    ¬ List.IsInfix ((x :: v) ++ (x :: v) ++ [x]) (probe n) := by
  intro hinf
  exact word_no_overlap_infix (3 + n) x v (hinf.trans (part n).isInfix)

private theorem ev_map {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) (a b : G)
    (w : List Bool) : f (ev a b w) = ev (f a) (f b) w := by
  induction w with
  | nil => exact map_one f
  | cons i w ih =>
    change f ((if i then b else a) * ev a b w) = _ * ev _ _ _
    rw [map_mul, ih]
    cases i <;> rfl

/-- In `Model3125`, the stage-`3` Thue–Morse tiles on `(modelA0, modelU0)` are distinct. -/
theorem model3125_morse_stage3_ne :
    (stage modelA0 modelU0 3).1 ≠ (stage modelA0 modelU0 3).2 := by
  intro he
  have hq : model3125Equiv (stage modelA0 modelU0 3).1 =
      model3125Equiv (stage modelA0 modelU0 3).2 := congrArg model3125Equiv he
  revert hq
  decide +kernel

/-- In `Model3125`, the stage-`4` Thue–Morse tiles on `(modelA0, modelU0)` coincide
(sharp because `Model3125` has nilpotency class `4`: `(1 - u)^4 V₀ = 0`). -/
theorem model3125_morse_stage4_eq :
    (stage modelA0 modelU0 4).1 = (stage modelA0 modelU0 4).2 := by
  apply model3125Equiv.injective
  decide +kernel

/-- For *every* `k : ℤ`, the `40`-letter positive overlap-free Thue–Morse prefix `probe 3` on
`(twistA k, twistU k)` is unconditionally nontrivial in `TwistGroup k`. -/
theorem twistGroup_morse_probe3_ne_one (k : ℤ) :
    ev (twistA k) (twistU k) (probe 3) ≠ 1 := by
  intro h1
  have hm : ev modelA0 modelU0 (probe 3) = 1 := by
    have hc := congrArg (twistGroupToModel k) h1
    rw [ev_map, map_one, toModel_A, toModel_U] at hc
    exact hc
  exact model3125_morse_stage3_ne ((equal_test model3125_five modelA0 modelU0 3).mp hm)

private theorem twistGroupToModel_injective_of_finite (k : ℤ) (hf : Finite (TwistGroup k)) :
    Function.Injective (twistGroupToModel k) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← twistGroup_K_eq_toModel_ker k]
  exact (twistGroup_finiteness_equiv k).1.mp hf

/-- **Sharp `80`-Letter Positive Overlap-Free Thue–Morse Dichotomy for `TwistGroup k`:**
For *every* `k : ℤ`, `(probe 4).length = 80`, and `TwistGroup k` is finite if and only if the
`80`-letter positive overlap-free word `ev (twistA k) (twistU k) (probe 4)` equals `1` (`0`
`native_decide`). -/
theorem twistGroup_finite_iff_morse_probe4 (k : ℤ) :
    (probe 4).length = 80 ∧
    (Finite (TwistGroup k) ↔ ev (twistA k) (twistU k) (probe 4) = 1) ∧
    (Finite (TwistGroup k) ↔
      (stage (twistA k) (twistU k) 4).1 = (stage (twistA k) (twistU k) 4).2) := by
  have hlen : (probe 4).length = 80 := by rw [probe_length]; decide
  have heq_test := equal_test (twistGroup_five k) (twistA k) (twistU k) 4
  have hiff : Finite (TwistGroup k) ↔ ev (twistA k) (twistU k) (probe 4) = 1 := by
    constructor
    · intro hf
      apply twistGroupToModel_injective_of_finite k hf
      rw [ev_map, map_one, toModel_A, toModel_U]
      exact (equal_test model3125_five modelA0 modelU0 4).mpr model3125_morse_stage4_eq
    · intro he1
      have hsm := kills (twistGroup_five k) he1
      unfold Morse.Small at hsm
      rw [twistGroup_generated k] at hsm
      exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k)).subtype
        (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)
  exact ⟨hlen, hiff, hiff.trans heq_test⟩

/-- For *every* `k : ℤ`, the `5`-letter positive Thue–Morse prefix `probe 0` on the adjacent row
pair `(twistA k, cj (twistA k) (twistU k))` is unconditionally nontrivial in `TwistGroup k`. -/
theorem twistGroup_adj_morse_probe0_ne_one (k : ℤ) :
    ev (twistA k) (cj (twistA k) (twistU k)) (probe 0) ≠ 1 := by
  intro h1
  have hmb : twistGroupToModel k (cj (twistA k) (twistU k)) = cj modelA0 modelU0 := by
    unfold cj
    rw [map_mul, map_mul, map_inv, toModel_A, toModel_U]
  have hm : ev modelA0 (cj modelA0 modelU0) (probe 0) = 1 := by
    have hc := congrArg (twistGroupToModel k) h1
    rw [ev_map, map_one, toModel_A, hmb] at hc
    exact hc
  have hne : (stage modelA0 (cj modelA0 modelU0) 0).1 ≠
      (stage modelA0 (cj modelA0 modelU0) 0).2 := by
    intro he
    have hq : model3125Equiv (stage modelA0 (cj modelA0 modelU0) 0).1 =
        model3125Equiv (stage modelA0 (cj modelA0 modelU0) 0).2 := congrArg model3125Equiv he
    revert hq
    decide +kernel
  exact hne ((equal_test model3125_five modelA0 (cj modelA0 modelU0) 0).mp hm)

/-- **Sharp `10`-Letter Positive Overlap-Free Adjacent-Row Thue–Morse Test for `TwistGroup k`:**
For *every* `k : ℤ` and `b = (twistA k)^(twistU k)`, `(probe 1).length = 10`, and `TwistGroup k`
is finite if and only if `ev (twistA k) b (probe 1) = 1`. -/
theorem twistGroup_finite_iff_adj_morse_probe1 (k : ℤ) :
    let a := twistA k
    let b := cj a (twistU k)
    (probe 1).length = 10 ∧
    (Finite (TwistGroup k) ↔ ev a b (probe 1) = 1) := by
  intro a b
  refine ⟨by rw [probe_length]; decide, ?_⟩
  constructor
  · intro hf
    have hcomm : Commute a b := (twistGroup_finiteness_equiv k).2.1.mp hf
    exact (equal_test (twistGroup_five k) a b 1).mpr hcomm.eq
  · intro he1
    have hsm := kills (twistGroup_five k) he1
    have hadj : Finite (closure ({a, twistU k} : Set (TwistGroup k))) :=
      (Single.adjacent (twistGroup_five k) a (twistU k)).mp hsm
    rw [twistGroup_generated k] at hadj
    exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

/-- **Thue–Morse Prefix-Set Growth and Finiteness Criterion on `TwistGroup k`:**
On the infinite branch, every `3` Thue–Morse substitutions force at least one new visited prefix
state, and `(allPrefixes (twistA k) (twistU k)).Finite ↔ Finite (TwistGroup k)`. -/
theorem twistGroup_morse_growth_and_prefixes (k : ℤ) :
    (¬ Finite (TwistGroup k) →
      ∀ m : ℕ, m + 1 ≤ (visits (twistA k) (twistU k) (word (3 * m))).ncard) ∧
    ((allPrefixes (twistA k) (twistU k)).Finite ↔ Finite (TwistGroup k)) := by
  have hsm_iff : Morse.Small (twistA k) (twistU k) ↔ Finite (TwistGroup k) := by
    unfold Morse.Small
    rw [twistGroup_generated k]
    exact ⟨fun _ ↦ Finite.of_surjective (⊤ : Subgroup (TwistGroup k)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩), fun _ ↦ inferInstance⟩
  refine ⟨fun hnf m ↦ growth (twistGroup_five k) (mt hsm_iff.mp hnf) m,
    (prefix_criterion (twistGroup_five k) (twistA k) (twistU k)).trans hsm_iff⟩

end ThueMorseTwist

/-! ### Section 3: Finite-Control Normal Generation and Self-Commutating LCS Barrier -/

section FiniteControlsAndLCS

open scoped commutatorElement

/-- **Single-Relator Finite-Control Meta-Theorem for `TwistGroup k`:**
Any element `r ∈ TwistGroup k` vanishing in `Model3125` (`twistGroupToModel k r = 1`) whose
one-relator quotient `TwistGroup k ⧸ normalClosure {r}` is finite satisfies:
1. `r ∈ K (TwistGroup k)`,
2. **ambient** normal generation `normalClosure {r} = K (TwistGroup k)`,
3. **internal** residual normal generation `normalClosure {⟨r, hr⟩} = ⊤` inside `K (TwistGroup k)`,
4. exact control-quotient cardinality `Nat.card (TwistGroup k ⧸ normalClosure {r}) = 3125`
(`0` `native_decide`). -/
theorem twistGroup_control_eq_K_and_card_3125 (k : ℤ) (r : TwistGroup k)
    (hmodel : twistGroupToModel k r = 1)
    (hfinQ : Finite (TwistGroup k ⧸ normalClosure ({r} : Set (TwistGroup k)))) :
    ∃ hr : r ∈ K (TwistGroup k),
      normalClosure ({r} : Set (TwistGroup k)) = K (TwistGroup k) ∧
      normalClosure ({(⟨r, hr⟩ : K (TwistGroup k))} : Set (K (TwistGroup k))) = ⊤ ∧
      Nat.card (TwistGroup k ⧸ normalClosure ({r} : Set (TwistGroup k))) = 3125 := by
  have hr : r ∈ K (TwistGroup k) := by
    rw [twistGroup_K_eq_toModel_ker k]
    exact hmodel
  let N := normalClosure ({r} : Set (TwistGroup k))
  have _ : Finite (TwistGroup k ⧸ N) := hfinQ
  have _ : N.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hfinQ
  have hNK : N = K (TwistGroup k) :=
    le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr hr)) (K_le N)
  have _ : Group.FG (TwistGroup k) :=
    Group.fg_iff.mpr ⟨{twistA k, twistU k}, twistGroup_generated k, by simp⟩
  have _ : (K (TwistGroup k)).FiniteIndex := by rw [← hNK]; infer_instance
  have hint : normalClosure ({(⟨r, hr⟩ : K (TwistGroup k))} : Set (K (TwistGroup k))) = ⊤ :=
    (Burnside.JI.single_relation (twistGroup_five k) ⟨r, hr⟩).mp hfinQ
  have hcard : Nat.card (TwistGroup k ⧸ N) = 3125 := by
    rw [hNK]
    exact (twistGroup_quotient_K_card_eq_3125 k).1
  exact ⟨hr, hNK, hint, hcard⟩

/-- Depth-`2`, row-length-`6` control `[a, b⁻¹ c]` (`b = a^u, c = a^(u^2)`) in `TwistGroup k`. -/
def ctrlDiff (k : ℤ) : TwistGroup k :=
  cm (twistA k) ((cj (twistA k) (twistU k))⁻¹ * cj (twistA k) (twistU k ^ 2))

/-- Depth-`3`, row-length-`8` Engel control `[[a, b], a]` (`E = [a, b]`) in `TwistGroup k`. -/
def ctrlEngel (k : ℤ) : TwistGroup k :=
  cm (cm (twistA k) (cj (twistA k) (twistU k))) (twistA k)

/-- Depth-`5`, row-length-`14` `a`-shift control `[E, E^a]` (`E = [a, b]`) in `TwistGroup k`. -/
def ctrlEa (k : ℤ) : TwistGroup k :=
  let E := cm (twistA k) (cj (twistA k) (twistU k))
  cm E (cj E (twistA k))

/-- Depth-`5`, row-length-`16` `b`-shift control `[E, E^b]` (`E = [a, b], b = a^u`) in
`TwistGroup k`. -/
def ctrlEb (k : ℤ) : TwistGroup k :=
  let b := cj (twistA k) (twistU k)
  let E := cm (twistA k) b
  cm E (cj E b)

/-- **Control 1 (`[a, b⁻¹ c]`, row length `6`):** Killing `ctrlDiff k` kills `K (TwistGroup k)`
both ambiently and internally and produces an exact order-`3125` quotient. -/
theorem twistGroup_ctrlDiff_eq_K (k : ℤ) :
    ∃ hr : ctrlDiff k ∈ K (TwistGroup k),
      normalClosure ({ctrlDiff k} : Set (TwistGroup k)) = K (TwistGroup k) ∧
      normalClosure ({(⟨ctrlDiff k, hr⟩ : K (TwistGroup k))} : Set (K (TwistGroup k))) = ⊤ ∧
      Nat.card (TwistGroup k ⧸ normalClosure ({ctrlDiff k} : Set (TwistGroup k))) = 3125 := by
  apply twistGroup_control_eq_K_and_card_3125 k (ctrlDiff k)
  · have hmap : twistGroupToModel k (ctrlDiff k) =
        cm modelA0 ((cj modelA0 modelU0)⁻¹ * cj modelA0 (modelU0 ^ 2)) := by
      unfold ctrlDiff cm cj
      simp only [map_mul, map_inv, map_pow, toModel_A, toModel_U]
    rw [hmap]
    apply model3125Equiv.injective
    decide +kernel
  · let N := normalClosure ({ctrlDiff k} : Set (TwistGroup k))
    let q := QuotientGroup.mk' N
    have sur := QuotientGroup.mk'_surjective N
    have hq5 := five_of_surjective (twistGroup_five k) q sur
    have hqgen := generated_of_surjective (twistGroup_generated k) q sur
    have hrel : q (ctrlDiff k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    have hdiff : Commute (q (twistA k))
        ((cj (q (twistA k)) (q (twistU k) ^ 1))⁻¹ * cj (q (twistA k)) (q (twistU k) ^ 2)) := by
      rw [pow_one]
      apply Triangle.cm_one_iff.mp
      unfold ctrlDiff cm cj at hrel
      simpa only [cm, cj, map_mul, map_inv, map_pow] using hrel
    have hcomm := (Fibonacci.difference_iff hq5 (q (twistA k)) (q (twistU k)) 1 2
      (by decide)).mp hdiff
    exact Fibonacci.finite_marked hq5 hqgen hcomm

/-- **Control 2 (`[[a, b], a]`, row length `8`):** Killing `ctrlEngel k` kills `K (TwistGroup k)`
both ambiently and internally and produces an exact order-`3125` quotient. -/
theorem twistGroup_ctrlEngel_eq_K (k : ℤ) :
    ∃ hr : ctrlEngel k ∈ K (TwistGroup k),
      normalClosure ({ctrlEngel k} : Set (TwistGroup k)) = K (TwistGroup k) ∧
      normalClosure ({(⟨ctrlEngel k, hr⟩ : K (TwistGroup k))} : Set (K (TwistGroup k))) = ⊤ ∧
      Nat.card (TwistGroup k ⧸ normalClosure ({ctrlEngel k} : Set (TwistGroup k))) = 3125 := by
  apply twistGroup_control_eq_K_and_card_3125 k (ctrlEngel k)
  · have hE1 : cm modelA0 (cj modelA0 modelU0) = 1 :=
      Triangle.cm_one_iff.mpr model3125_commute_adj
    have hmap : twistGroupToModel k (ctrlEngel k) =
        cm (cm modelA0 (cj modelA0 modelU0)) modelA0 := by
      unfold ctrlEngel cm cj
      simp only [map_mul, map_inv, toModel_A, toModel_U]
    rw [hmap, hE1]
    exact Triangle.cm_one_iff.mpr (Commute.one_left modelA0)
  · let N := normalClosure ({ctrlEngel k} : Set (TwistGroup k))
    let q := QuotientGroup.mk' N
    have sur := QuotientGroup.mk'_surjective N
    have hq5 := five_of_surjective (twistGroup_five k) q sur
    have hqgen := generated_of_surjective (twistGroup_generated k) q sur
    have hrel : q (ctrlEngel k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    let qa := q (twistA k)
    let qb := cj qa (q (twistU k))
    have hcEa : Commute (cm qa qb) qa := by
      apply Triangle.cm_one_iff.mp
      unfold ctrlEngel cm cj at hrel
      simpa only [qa, qb, cm, cj, map_mul, map_inv] using hrel
    have hcab : Commute qa (cj qa qb) := by
      rw [show cj qa qb = qa * cm qa qb by unfold cm cj; group]
      exact (Commute.refl qa).mul_right hcEa.symm
    have hfin1 : Finite (closure ({qa, qb} : Set (TwistGroup k ⧸ N))) :=
      Fibonacci.finite_pair hq5 hcab
    have hfin2 : Finite (closure ({qa, q (twistU k)} : Set (TwistGroup k ⧸ N))) :=
      (Single.adjacent hq5 qa (q (twistU k))).mp hfin1
    rw [hqgen] at hfin2
    exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k ⧸ N)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

/-- **Control 3 (`[E, E^a]`, row length `14`):** Killing `ctrlEa k` kills `K (TwistGroup k)` both
ambiently and internally and produces an exact order-`3125` quotient. -/
theorem twistGroup_ctrlEa_eq_K (k : ℤ) :
    ∃ hr : ctrlEa k ∈ K (TwistGroup k),
      normalClosure ({ctrlEa k} : Set (TwistGroup k)) = K (TwistGroup k) ∧
      normalClosure ({(⟨ctrlEa k, hr⟩ : K (TwistGroup k))} : Set (K (TwistGroup k))) = ⊤ ∧
      Nat.card (TwistGroup k ⧸ normalClosure ({ctrlEa k} : Set (TwistGroup k))) = 3125 := by
  apply twistGroup_control_eq_K_and_card_3125 k (ctrlEa k)
  · have hE1 : cm modelA0 (cj modelA0 modelU0) = 1 :=
      Triangle.cm_one_iff.mpr model3125_commute_adj
    have hmap : twistGroupToModel k (ctrlEa k) =
        cm (cm modelA0 (cj modelA0 modelU0)) (cj (cm modelA0 (cj modelA0 modelU0)) modelA0) := by
      unfold ctrlEa cm cj
      simp only [map_mul, map_inv, toModel_A, toModel_U]
    rw [hmap, hE1]
    exact Triangle.cm_one_iff.mpr (Commute.one_left _)
  · let N := normalClosure ({ctrlEa k} : Set (TwistGroup k))
    let q := QuotientGroup.mk' N
    have sur := QuotientGroup.mk'_surjective N
    have hq5 := five_of_surjective (twistGroup_five k) q sur
    have hqgen := generated_of_surjective (twistGroup_generated k) q sur
    have hrel : q (ctrlEa k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    let qa := q (twistA k)
    let qb := cj qa (q (twistU k))
    let qE := cm qa qb
    have hcEEa : Commute qE (cj qE qa) := by
      apply Triangle.cm_one_iff.mp
      unfold ctrlEa cm cj at hrel
      simpa only [qa, qb, qE, cm, cj, map_mul, map_inv] using hrel
    have hfin1 : Finite (closure ({qE, qa} : Set (TwistGroup k ⧸ N))) :=
      Fibonacci.finite_pair hq5 hcEEa
    have hst : closure ({qE, qa} : Set (TwistGroup k ⧸ N)) =
        closure ({qa, cj qa qb} : Set (TwistGroup k ⧸ N)) :=
      Fibonacci.stage_succ qa qb 0
    rw [hst] at hfin1
    have hfin2 : Finite (closure ({qa, qb} : Set (TwistGroup k ⧸ N))) :=
      (Single.adjacent hq5 qa qb).mp hfin1
    have hfin3 : Finite (closure ({qa, q (twistU k)} : Set (TwistGroup k ⧸ N))) :=
      (Single.adjacent hq5 qa (q (twistU k))).mp hfin2
    rw [hqgen] at hfin3
    exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k ⧸ N)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

/-- **Control 4 (`[E, E^b]`, row length `16` / cyclic `14`):** Killing `ctrlEb k` kills
`K (TwistGroup k)` both ambiently and internally and produces an exact order-`3125` quotient. -/
theorem twistGroup_ctrlEb_eq_K (k : ℤ) :
    ∃ hr : ctrlEb k ∈ K (TwistGroup k),
      normalClosure ({ctrlEb k} : Set (TwistGroup k)) = K (TwistGroup k) ∧
      normalClosure ({(⟨ctrlEb k, hr⟩ : K (TwistGroup k))} : Set (K (TwistGroup k))) = ⊤ ∧
      Nat.card (TwistGroup k ⧸ normalClosure ({ctrlEb k} : Set (TwistGroup k))) = 3125 := by
  apply twistGroup_control_eq_K_and_card_3125 k (ctrlEb k)
  · have hE1 : cm modelA0 (cj modelA0 modelU0) = 1 :=
      Triangle.cm_one_iff.mpr model3125_commute_adj
    have hmap : twistGroupToModel k (ctrlEb k) =
        cm (cm modelA0 (cj modelA0 modelU0))
          (cj (cm modelA0 (cj modelA0 modelU0)) (cj modelA0 modelU0)) := by
      unfold ctrlEb cm cj
      simp only [map_mul, map_inv, toModel_A, toModel_U]
    rw [hmap, hE1]
    exact Triangle.cm_one_iff.mpr (Commute.one_left _)
  · let N := normalClosure ({ctrlEb k} : Set (TwistGroup k))
    let q := QuotientGroup.mk' N
    have sur := QuotientGroup.mk'_surjective N
    have hq5 := five_of_surjective (twistGroup_five k) q sur
    have hqgen := generated_of_surjective (twistGroup_generated k) q sur
    have hrel : q (ctrlEb k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    let qa := q (twistA k)
    let qb := cj qa (q (twistU k))
    let qE := cm qa qb
    have hcEEb : Commute qE (cj qE qb) := by
      apply Triangle.cm_one_iff.mp
      unfold ctrlEb cm cj at hrel
      simpa only [qa, qb, qE, cm, cj, map_mul, map_inv] using hrel
    have hEinv : cm qb qa = qE⁻¹ := by
      change cm qb qa = (cm qa qb)⁻¹
      unfold cm cj
      group
    have hcj_inv : cj (cm qb qa) qb = (cj qE qb)⁻¹ := by
      rw [hEinv]
      unfold cj
      group
    have hc_ba : Commute (cm qb qa) (cj (cm qb qa) qb) := by
      rw [hcj_inv, hEinv]
      exact hcEEb.inv_left.inv_right
    have hfin1 : Finite (closure ({cm qb qa, qb} : Set (TwistGroup k ⧸ N))) :=
      Fibonacci.finite_pair hq5 hc_ba
    have hst : closure ({cm qb qa, qb} : Set (TwistGroup k ⧸ N)) =
        closure ({qb, cj qb qa} : Set (TwistGroup k ⧸ N)) :=
      Fibonacci.stage_succ qb qa 0
    rw [hst] at hfin1
    have hfin2 : Finite (closure ({qb, qa} : Set (TwistGroup k ⧸ N))) :=
      (Single.adjacent hq5 qb qa).mp hfin1
    have hswap : ({qb, qa} : Set (TwistGroup k ⧸ N)) = {qa, qb} := Set.pair_comm qb qa
    rw [hswap] at hfin2
    have hfin3 : Finite (closure ({qa, q (twistU k)} : Set (TwistGroup k ⧸ N))) :=
      (Single.adjacent hq5 qa (q (twistU k))).mp hfin2
    rw [hqgen] at hfin3
    exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k ⧸ N)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

/-- **Self-Commutating Lower-Central Series Barrier:**
In any group `P` (without torsion or FG hypotheses), if `⁅(⊤ : Subgroup P), ⊤⁆ = ⊤`
(equivalently `H₁(P; ℤ) = 0`), then every term `(⊤ : Subgroup P).lowerCentralSeries n` equals `⊤`
for all `n : ℕ`. -/
theorem lcs_eq_top_of_commutator_self {P : Type u} [Group P]
    (hperf : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤) (n : ℕ) :
    (⊤ : Subgroup P).lowerCentralSeries n = ⊤ := by
  induction n with
  | zero => exact lowerCentralSeries_zero ⊤
  | succ n ih => rw [lowerCentralSeries_succ, ih, hperf]

/-- **Nilpotent Quotient Barrier for Self-Commutating Groups:**
Every homomorphism from a self-commutating group `P` (`⁅(⊤ : Subgroup P), ⊤⁆ = ⊤`) into any
nilpotent group `Q` is identically `1`. -/
theorem nilpotent_hom_trivial_of_commutator_self {P : Type u} {Q : Type v} [Group P] [Group Q]
    [Group.IsNilpotent Q] (hperf : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤) (f : P →* Q)
    (x : P) : f x = 1 := by
  obtain ⟨n, hn⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent Q)
  have hmap : ∀ m : ℕ, ((⊤ : Subgroup P).lowerCentralSeries m).map f ≤
      (⊤ : Subgroup Q).lowerCentralSeries m := by
    intro m
    induction m with
    | zero =>
      rw [lowerCentralSeries_zero, lowerCentralSeries_zero]
      exact le_top
    | succ m ih =>
      rw [lowerCentralSeries_succ, lowerCentralSeries_succ, Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih le_top
  have hx_mem : f x ∈ ((⊤ : Subgroup P).lowerCentralSeries n).map f := by
    rw [lcs_eq_top_of_commutator_self hperf n]
    exact ⟨x, mem_top x, rfl⟩
  have hx_bot : f x ∈ (⊥ : Subgroup Q) := by
    rw [← hn]
    exact hmap n hx_mem
  exact hx_bot

end FiniteControlsAndLCS

#print axioms powers_commute_of_ne_one
#print axioms two_step_cells_injective_of_infinite
#print axioms algD_sq_eq_zero_of_commute
#print axioms algD_sq_coeff_cell_of_infinite
#print axioms algD_sq_support_card_of_infinite
#print axioms twistGroup_algSquare_dichotomy
#print axioms twistGroup_finite_iff_add_pow_five_eq_two
#print axioms probe_no_overlap_infix
#print axioms model3125_morse_stage3_ne
#print axioms model3125_morse_stage4_eq
#print axioms twistGroup_morse_probe3_ne_one
#print axioms twistGroup_finite_iff_morse_probe4
#print axioms twistGroup_adj_morse_probe0_ne_one
#print axioms twistGroup_finite_iff_adj_morse_probe1
#print axioms twistGroup_morse_growth_and_prefixes
#print axioms twistGroup_control_eq_K_and_card_3125
#print axioms twistGroup_ctrlDiff_eq_K
#print axioms twistGroup_ctrlEngel_eq_K
#print axioms twistGroup_ctrlEa_eq_K
#print axioms twistGroup_ctrlEb_eq_K
#print axioms lcs_eq_top_of_commutator_self
#print axioms nilpotent_hom_trivial_of_commutator_self

end Burnside5.Burnside.Synthesis
