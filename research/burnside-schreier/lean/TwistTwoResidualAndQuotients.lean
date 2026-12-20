-- gemini-6135, #162
import Burnside5.Core.EdgeCollapse
import Burnside5.Core.TripleCentral
import Burnside5.Core.Single
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Sign

/-!
Machine-checked Lean 4 formalization of the exact `3125`-order quotient model, universal
offset-`k` residual dichotomy, profinite-trivial perfect residual structure, universal
nilpotency-class-2 and characteristic-`5` `SL₂(F)` Level-1 obstructions, and minimum-degree `A₁₅`
Level-1 sharpness for `G_{tw2}^+` and `G_{tw2}^-` (#162):

1. **Explicit Order-`3125` Semidirect Exponent-Five Model `Model3125` (`𝔽₅⁴ ⋊ C₅`)
   (`Model3125`, `model3125_card`, `model3125_natCard`, `model3125_five`,
   `model3125_commute_adj`, `model3125_twistTest`, `model3125_generated`,
   `model3125_twistSub_card`, `model3125_twistSub_index`):**
   Constructs `Model3125` on the zero-sum hyperplane `{v : Fin 5 → ZMod 5 | ∑ v = 0} ⋊ Fin 5`,
   proves `Nat.card Model3125 = 3125`, `Five Model3125`, generation by `(modelA0, modelU0)`,
   `TwistTest modelA0 modelU0 k` for *every* `k : ℤ`, and exact subgroup order
   `Nat.card (twistSub modelA0 modelU0 k) = 25` (`index = 125`) for every `k : ℤ`.

2. **Universal Offset-`k` Quotient `TwistGroup k` (`G_{tw2}^+ = TwistGroup 2`,
   `G_{tw2}^- = TwistGroup (-2)`), Exact `3125` Residual Index, Profinite-Trivial FG Perfect
   Residual, and Two-Sided Bridge to `B(2,5) = Free.B`
   (`twistSub_card_le_25`, `twistGroup_five`, `twistGroup_generated`, `twistGroup_twistTest`,
   `twistGroup_lift_spec`, `twistGroup_toModel_surjective`, `twistGroup_K_eq_toModel_ker`,
   `twistGroup_quotient_K_equiv`, `twistGroup_quotient_K_card_eq_3125`,
   `twistGroup_K_fg_and_perfect`, `twistGroup_K_profinite_trivial`,
   `twistGroup_finiteness_equiv`, `free_infinite_of_twistGroup_infinite`):**
   Proves using `[propext, Classical.choice, Quot.sound]` alone (zero `native_decide`):
   - `Nat.card (twistSub a t k) ≤ 25` unconditionally in *any* group `G` with `Five G` and
     `TwistTest a t k`.
   - `(TwistGroup k ⧸ K (TwistGroup k)) ≃* Model3125` and `(K (TwistGroup k)).index = 3125`.
   - `K (TwistGroup k)` is finitely generated, perfect, and admits no nontrivial homomorphism into
     any finite group (`∀ N ◁ K (TwistGroup k), Finite (K (TwistGroup k) ⧸ N) → N = ⊤`).
   - `Finite (TwistGroup k) ↔ K (TwistGroup k) = ⊥ ↔ Commute (twistA k) (cj (twistA k) (twistU k))
     ↔ (twistSub (twistA k) (twistU k) k).FiniteIndex`, and `¬ Finite (TwistGroup k) →
     ¬ Finite Burnside.Free.B`.

3. **Universal Class-2, Characteristic-`5` & Non-Characteristic-`5` `SL₂(F)` Level-1 Commutation,
   and `A₁₅` Sharpness
   (`class_two_row_commute`, `mat2_pow5_cayley_hamilton`, `char5_sl2_unipotent_level1_commute`,
   `nonchar5_sl2_diag_level1_commute`, `a15_level1_sharpness_and_tw2_obstruction`):**
   - Every group `G` of nilpotency class `≤ 2` (`∀ x y, cm x y ∈ center G`) satisfies
     `Commute a (cj a u)` identically.
   - Over *any* integral domain `F` (`[CommRing F] [NoZeroDivisors F]`) of characteristic `5`
     (`(5 : F) = 0`, finite or infinite), Cayley–Hamilton fifth-power expansion and trace
     pigeonhole prove that any `A ∈ SL₂(F)` satisfying `A^5 = ±I`, `(A U⁻¹)^5 = ±I`, and
     `(A U⁻²)^5 = ±I` against `U = [[1, 1], [0, 1]]` satisfies `A * U = U * A`.
   - Over *any* nontrivial integral domain `F` of characteristic `≠ 5` (`(5 : F) ≠ 0`, including
     characteristics `2`, `3`, and `0`) containing a primitive 5th root of unity `ζ`, the same
     Cayley–Hamilton formula yields a degree-four polynomial
     `P(r) = (x + w r)^4 - 3 r (x + w r)^2 + r^2` vanishing at all five points `ζ^(2k)`, forcing
     `A * U = U * A` for `U = diag(ζ, ζ^4)`.
   - Kernel-verifies (`decide +kernel`) the explicit `(5², 5³)` witness in `A₁₅` (`sign = 1`)
     satisfying all six Level-1 fifth-power laws with `¬ Commute a₀ a₁` while failing
     `TwistTest` at `k ∈ {1, -1, 2, -2}`.
-/

namespace Burnside5.Burnside.TwistTwoResidualAndQuotients

open Subgroup Burnside.Residual

universe u v

/-- `TwistTest a t k` is the offset-`k` row commutation `[a, a^t * a^k * (a^(t^2))⁻¹] = 1`
(`k = 1`: `tw1_plus`, `k = -1`: `tw1_minus`, `k = 2`: `tw2_plus`, `k = -2`: `tw2_minus`). -/
def TwistTest {G : Type u} [Group G] (a t : G) (k : ℤ) : Prop :=
  Commute a (cj a t * a ^ k * (cj a (t ^ 2))⁻¹)

/-- Abelian row subgroup `⟨a, a^t * a^k * (a^(t^2))⁻¹⟩ ≤ Normalizer.N t a`. -/
def twistSub {G : Type u} [Group G] (a t : G) (k : ℤ) : Subgroup G :=
  closure ({a, cj a t * a ^ k * (cj a (t ^ 2))⁻¹} : Set G)

/-! ### Section 1: Explicit Order-`3125` Semidirect Exponent-Five Model `Model3125` -/

section Model3125Section

/-- Explicit order-`3125` exponent-five semidirect model `V₀ ⋊ C₅`, where
`V₀ = {v : Fin 5 → ZMod 5 | v 0 + v 1 + v 2 + v 3 + v 4 = 0} ≅ 𝔽₅⁴`. -/
@[ext]
structure Model3125 where
  v : Fin 5 → ZMod 5
  s : Fin 5
  hsum : v 0 + v 1 + v 2 + v 3 + v 4 = 0
  deriving DecidableEq

private theorem sum5_shift (f : Fin 5 → ZMod 5) (hf : f 0 + f 1 + f 2 + f 3 + f 4 = 0)
    (s : Fin 5) :
    f (0 + s) + f (1 + s) + f (2 + s) + f (3 + s) + f (4 + s) = 0 := by
  fin_cases s
  · exact hf
  · change f 1 + f 2 + f 3 + f 4 + f 0 = 0; linear_combination hf
  · change f 2 + f 3 + f 4 + f 0 + f 1 = 0; linear_combination hf
  · change f 3 + f 4 + f 0 + f 1 + f 2 = 0; linear_combination hf
  · change f 4 + f 0 + f 1 + f 2 + f 3 = 0; linear_combination hf

instance : One Model3125 where
  one := ⟨fun _ ↦ 0, 0, by simp⟩

instance : Mul Model3125 where
  mul x y :=
    ⟨fun i ↦ x.v i + y.v (i + x.s), x.s + y.s, by
      have hy := sum5_shift y.v y.hsum x.s
      calc
        (x.v 0 + y.v (0 + x.s)) + (x.v 1 + y.v (1 + x.s)) + (x.v 2 + y.v (2 + x.s)) +
            (x.v 3 + y.v (3 + x.s)) + (x.v 4 + y.v (4 + x.s))
          = (x.v 0 + x.v 1 + x.v 2 + x.v 3 + x.v 4) +
            (y.v (0 + x.s) + y.v (1 + x.s) + y.v (2 + x.s) +
             y.v (3 + x.s) + y.v (4 + x.s)) := by abel
        _ = 0 + 0 := by rw [x.hsum, hy]
        _ = 0 := add_zero 0⟩

instance : Inv Model3125 where
  inv x :=
    ⟨fun i ↦ -x.v (i - x.s), -x.s, by
      have hx := sum5_shift x.v x.hsum (-x.s)
      have hsub : ∀ i : Fin 5, i - x.s = i + -x.s := fun _ ↦ sub_eq_add_neg _ _
      simp only [hsub]
      calc
        -x.v (0 + -x.s) + -x.v (1 + -x.s) + -x.v (2 + -x.s) +
            -x.v (3 + -x.s) + -x.v (4 + -x.s)
          = -(x.v (0 + -x.s) + x.v (1 + -x.s) + x.v (2 + -x.s) +
              x.v (3 + -x.s) + x.v (4 + -x.s)) := by abel
        _ = -0 := by rw [hx]
        _ = 0 := neg_zero⟩

@[simp]
private theorem model_one_v (i : Fin 5) : (1 : Model3125).v i = 0 := rfl

@[simp]
private theorem model_one_s : (1 : Model3125).s = 0 := rfl

@[simp]
private theorem model_mul_v (x y : Model3125) (i : Fin 5) :
    (x * y).v i = x.v i + y.v (i + x.s) := rfl

@[simp]
private theorem model_mul_s (x y : Model3125) : (x * y).s = x.s + y.s := rfl

@[simp]
private theorem model_inv_v (x : Model3125) (i : Fin 5) :
    x⁻¹.v i = -x.v (i - x.s) := rfl

@[simp]
private theorem model_inv_s (x : Model3125) : x⁻¹.s = -x.s := rfl

instance : Group Model3125 where
  mul_assoc x y z := by
    ext i
    · simp only [model_mul_v, model_mul_s, add_assoc]
    · simp only [model_mul_s, add_assoc]
  one_mul x := by
    ext i
    · simp
    · simp
  mul_one x := by
    ext i
    · simp
    · simp
  inv_mul_cancel x := by
    ext i
    · simp only [model_mul_v, model_inv_v, model_inv_s, model_one_v]
      have hi : i + -x.s = i - x.s := (sub_eq_add_neg i x.s).symm
      rw [hi, neg_add_cancel]
    · simp

/-- Explicit bijection `Model3125 ≃ (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × Fin 5)`. -/
def model3125Equiv : Model3125 ≃ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × Fin 5 where
  toFun g := (g.v 0, g.v 1, g.v 2, g.v 3, g.s)
  invFun p :=
    ⟨fun i ↦
      if i = 0 then p.1
      else if i = 1 then p.2.1
      else if i = 2 then p.2.2.1
      else if i = 3 then p.2.2.2.1
      else -(p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1),
     p.2.2.2.2,
     by
       change p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + -(p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1) = 0
       ring⟩
  left_inv g := by
    ext i
    · fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · change -(g.v 0 + g.v 1 + g.v 2 + g.v 3) = g.v 4
        have h := g.hsum
        calc
          -(g.v 0 + g.v 1 + g.v 2 + g.v 3)
            = -(g.v 0 + g.v 1 + g.v 2 + g.v 3 + g.v 4) + g.v 4 := by abel
          _ = -0 + g.v 4 := by rw [h]
          _ = g.v 4 := by simp
    · rfl
  right_inv p := by
    rcases p with ⟨x0, x1, x2, x3, s⟩
    rfl

instance : Fintype Model3125 := Fintype.ofEquiv _ model3125Equiv.symm

/-- `Model3125` has exact cardinality `5^5 = 3125`. -/
theorem model3125_card : Fintype.card Model3125 = 3125 := by
  rw [Fintype.card_congr model3125Equiv]
  simp [Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- `Nat.card Model3125 = 3125`. -/
theorem model3125_natCard : Nat.card Model3125 = 3125 := by
  rw [Nat.card_eq_fintype_card, model3125_card]

private theorem fin5_orbit_sum (v : Fin 5 → ZMod 5)
    (hv : v 0 + v 1 + v 2 + v 3 + v 4 = 0) (s i : Fin 5) :
    v i + (v (i + s) + (v (i + s + s) + (v (i + s + s + s) + v (i + s + s + s + s)))) = 0 := by
  have h5 : (5 : ZMod 5) = 0 := rfl
  fin_cases s
  · fin_cases i
    · change v 0 + (v 0 + (v 0 + (v 0 + v 0))) = 0; linear_combination v 0 * h5
    · change v 1 + (v 1 + (v 1 + (v 1 + v 1))) = 0; linear_combination v 1 * h5
    · change v 2 + (v 2 + (v 2 + (v 2 + v 2))) = 0; linear_combination v 2 * h5
    · change v 3 + (v 3 + (v 3 + (v 3 + v 3))) = 0; linear_combination v 3 * h5
    · change v 4 + (v 4 + (v 4 + (v 4 + v 4))) = 0; linear_combination v 4 * h5
  · fin_cases i
    · change v 0 + (v 1 + (v 2 + (v 3 + v 4))) = 0; linear_combination hv
    · change v 1 + (v 2 + (v 3 + (v 4 + v 0))) = 0; linear_combination hv
    · change v 2 + (v 3 + (v 4 + (v 0 + v 1))) = 0; linear_combination hv
    · change v 3 + (v 4 + (v 0 + (v 1 + v 2))) = 0; linear_combination hv
    · change v 4 + (v 0 + (v 1 + (v 2 + v 3))) = 0; linear_combination hv
  · fin_cases i
    · change v 0 + (v 2 + (v 4 + (v 1 + v 3))) = 0; linear_combination hv
    · change v 1 + (v 3 + (v 0 + (v 2 + v 4))) = 0; linear_combination hv
    · change v 2 + (v 4 + (v 1 + (v 3 + v 0))) = 0; linear_combination hv
    · change v 3 + (v 0 + (v 2 + (v 4 + v 1))) = 0; linear_combination hv
    · change v 4 + (v 1 + (v 3 + (v 0 + v 2))) = 0; linear_combination hv
  · fin_cases i
    · change v 0 + (v 3 + (v 1 + (v 4 + v 2))) = 0; linear_combination hv
    · change v 1 + (v 4 + (v 2 + (v 0 + v 3))) = 0; linear_combination hv
    · change v 2 + (v 0 + (v 3 + (v 1 + v 4))) = 0; linear_combination hv
    · change v 3 + (v 1 + (v 4 + (v 2 + v 0))) = 0; linear_combination hv
    · change v 4 + (v 2 + (v 0 + (v 3 + v 1))) = 0; linear_combination hv
  · fin_cases i
    · change v 0 + (v 4 + (v 3 + (v 2 + v 1))) = 0; linear_combination hv
    · change v 1 + (v 0 + (v 4 + (v 3 + v 2))) = 0; linear_combination hv
    · change v 2 + (v 1 + (v 0 + (v 4 + v 3))) = 0; linear_combination hv
    · change v 3 + (v 2 + (v 1 + (v 0 + v 4))) = 0; linear_combination hv
    · change v 4 + (v 3 + (v 2 + (v 1 + v 0))) = 0; linear_combination hv

/-- `Model3125` satisfies the global exponent-five law `g ^ 5 = 1`. -/
theorem model3125_five : Five Model3125 := by
  rintro ⟨v, s, hsum⟩
  have hp5 : ∀ x : Model3125, x ^ 5 = x * (x * (x * (x * x))) := fun x ↦ by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hp5]
  ext i
  · dsimp only [model_mul_v, model_mul_s, model_one_v]
    exact fin5_orbit_sum v hsum s i
  · dsimp only [model_mul_s, model_one_s]
    fin_cases s <;> rfl

/-- Marked row generator `a₀ = (e₀ - e₁, 0)` of `Model3125`. -/
def modelA0 : Model3125 :=
  ⟨fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0, 0, by simp⟩

/-- Marked cyclic shift generator `u₀ = (0, 1)` of `Model3125`. -/
def modelU0 : Model3125 :=
  ⟨fun _ ↦ 0, 1, by simp⟩

private theorem commute_of_s_zero {x y : Model3125} (hx : x.s = 0) (hy : y.s = 0) :
    Commute x y := by
  change x * y = y * x
  ext i
  · simp [hx, hy, add_comm]
  · simp [hx, hy]

private theorem s_pow_eq_zero {x : Model3125} (hx : x.s = 0) (n : ℕ) : (x ^ n).s = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih, hx]

private theorem s_zpow_eq_zero {x : Model3125} (hx : x.s = 0) (k : ℤ) : (x ^ k).s = 0 := by
  cases k with
  | ofNat n => exact s_pow_eq_zero hx n
  | negSucc n =>
    rw [zpow_negSucc, model_inv_s, s_pow_eq_zero hx (n + 1), neg_zero]

private theorem s_cj_eq_zero {x : Model3125} (hx : x.s = 0) (y : Model3125) :
    (cj x y).s = 0 := by
  dsimp [cj]
  simp [hx]

@[simp]
private theorem modelA0_s : modelA0.s = 0 := rfl

@[simp]
private theorem s_cj_modelA0 (y : Model3125) : (cj modelA0 y).s = 0 :=
  s_cj_eq_zero (x := modelA0) rfl y

@[simp]
private theorem s_pow_modelA0 (n : ℕ) : (modelA0 ^ n).s = 0 :=
  s_pow_eq_zero (x := modelA0) rfl n

@[simp]
private theorem s_zpow_modelA0 (k : ℤ) : (modelA0 ^ k).s = 0 :=
  s_zpow_eq_zero (x := modelA0) rfl k

/-- Adjacent row translates `modelA0` and `cj modelA0 modelU0` commute in `Model3125`. -/
theorem model3125_commute_adj : Commute modelA0 (cj modelA0 modelU0) :=
  commute_of_s_zero rfl (s_cj_modelA0 modelU0)

/-- `Model3125` satisfies `TwistTest modelA0 modelU0 k` for *every* integer offset `k : ℤ`. -/
theorem model3125_twistTest (k : ℤ) : TwistTest modelA0 modelU0 k := by
  apply commute_of_s_zero rfl
  simp

private theorem v_pow_s_zero {x : Model3125} (hx : x.s = 0) (n : ℕ) (i : Fin 5) :
    (x ^ n).v i = (n : ZMod 5) * x.v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, model_mul_v, s_pow_eq_zero hx n, add_zero, ih]
    push_cast
    ring

private theorem modelU0_pow_val_s (m : Fin 5) : (modelU0 ^ m.val).s = m := by
  fin_cases m <;> rfl

private theorem modelU0_pow_v (n : ℕ) (i : Fin 5) : (modelU0 ^ n).v i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, model_mul_v, ih, zero_add]
    rfl

private theorem cj_modelA0_u0_pow_v (m : Fin 5) (i : Fin 5) :
    (cj modelA0 (modelU0 ^ m.val)).v i = modelA0.v (i - m) := by
  dsimp [cj]
  simp [modelU0_pow_v, modelU0_pow_val_s, sub_eq_add_neg]

/-- `Model3125` is 2-generated by `{modelA0, modelU0}`. -/
theorem model3125_generated : closure ({modelA0, modelU0} : Set Model3125) = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  let H := closure ({modelA0, modelU0} : Set Model3125)
  have ha0 : modelA0 ∈ H := subset_closure (by simp)
  have hu0 : modelU0 ∈ H := subset_closure (by simp)
  have hcj_mem (m : ℕ) : cj modelA0 (modelU0 ^ m) ∈ H :=
    H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hu0 m)) ha0) (H.pow_mem hu0 m)
  let a1 := cj modelA0 (modelU0 ^ (1 : Fin 5).val)
  let a2 := cj modelA0 (modelU0 ^ (2 : Fin 5).val)
  let a3 := cj modelA0 (modelU0 ^ (3 : Fin 5).val)
  let c0 : ℕ := (g.v 0).val
  let c1 : ℕ := (g.v 0 + g.v 1).val
  let c2 : ℕ := (g.v 0 + g.v 1 + g.v 2).val
  let c3 : ℕ := (g.v 0 + g.v 1 + g.v 2 + g.v 3).val
  let prod := modelA0 ^ c0 * a1 ^ c1 * a2 ^ c2 * a3 ^ c3 * modelU0 ^ g.s.val
  have hprod_mem : prod ∈ H :=
    H.mul_mem
      (H.mul_mem
        (H.mul_mem
          (H.mul_mem (H.pow_mem ha0 c0) (H.pow_mem (hcj_mem 1) c1))
          (H.pow_mem (hcj_mem 2) c2))
        (H.pow_mem (hcj_mem 3) c3))
      (H.pow_mem hu0 g.s.val)
  suffices heq : g = prod by rwa [heq]
  have hs0 : modelA0.s = 0 := rfl
  have hs1 : a1.s = 0 := s_cj_modelA0 _
  have hs2 : a2.s = 0 := s_cj_modelA0 _
  have hs3 : a3.s = 0 := s_cj_modelA0 _
  have hcj1 (i : Fin 5) : (cj modelA0 (modelU0 ^ 1)).v i = modelA0.v (i - 1) :=
    cj_modelA0_u0_pow_v 1 i
  have hcj2 (i : Fin 5) : (cj modelA0 (modelU0 ^ 2)).v i = modelA0.v (i - 2) :=
    cj_modelA0_u0_pow_v 2 i
  have hcj3 (i : Fin 5) : (cj modelA0 (modelU0 ^ 3)).v i = modelA0.v (i - 3) :=
    cj_modelA0_u0_pow_v 3 i
  have hcast (z : ZMod 5) : ((z.val : ℕ) : ZMod 5) = z := ZMod.natCast_zmod_val z
  ext i
  · dsimp [prod]
    simp only [s_pow_eq_zero hs0, s_pow_eq_zero hs1,
      s_pow_eq_zero hs2, s_pow_eq_zero hs3, add_zero, modelU0_pow_v,
      v_pow_s_zero hs0, v_pow_s_zero hs1, v_pow_s_zero hs2, v_pow_s_zero hs3]
    dsimp [a1, a2, a3, c0, c1, c2, c3]
    rw [hcj1, hcj2, hcj3, hcast, hcast, hcast, hcast]
    fin_cases i
    · change g.v 0 = g.v 0 * 1 + (g.v 0 + g.v 1) * 0 + (g.v 0 + g.v 1 + g.v 2) * 0 +
          (g.v 0 + g.v 1 + g.v 2 + g.v 3) * 0
      ring
    · change g.v 1 = g.v 0 * (-1) + (g.v 0 + g.v 1) * 1 + (g.v 0 + g.v 1 + g.v 2) * 0 +
          (g.v 0 + g.v 1 + g.v 2 + g.v 3) * 0
      ring
    · change g.v 2 = g.v 0 * 0 + (g.v 0 + g.v 1) * (-1) + (g.v 0 + g.v 1 + g.v 2) * 1 +
          (g.v 0 + g.v 1 + g.v 2 + g.v 3) * 0
      ring
    · change g.v 3 = g.v 0 * 0 + (g.v 0 + g.v 1) * 0 + (g.v 0 + g.v 1 + g.v 2) * (-1) +
          (g.v 0 + g.v 1 + g.v 2 + g.v 3) * 1
      ring
    · change g.v 4 = g.v 0 * 0 + (g.v 0 + g.v 1) * 0 + (g.v 0 + g.v 1 + g.v 2) * 0 +
          (g.v 0 + g.v 1 + g.v 2 + g.v 3) * (-1)
      linear_combination g.hsum
  · dsimp [prod]
    simp [s_pow_eq_zero hs1, s_pow_eq_zero hs2, s_pow_eq_zero hs3, modelU0_pow_val_s]

/-- In any group `G` with `Five G` and `TwistTest a t k`, `twistSub a t k` is finite of
cardinality at most `25` (requiring zero finiteness hypothesis on `G`). -/
theorem twistSub_card_le_25 {G : Type u} [Group G] (five : Five G) {a t : G} {k : ℤ}
    (hT : TwistTest a t k) :
    Finite (twistSub a t k) ∧ Nat.card (twistSub a t k) ≤ 25 := by
  let w0 : G := cj a t * a ^ k * (cj a (t ^ 2))⁻¹
  have hmod (g : G) (n : ℕ) : g ^ n = g ^ (n % 5) := by
    conv_lhs => rw [← Nat.div_add_mod n 5]
    rw [pow_add, pow_mul, five g, one_pow, one_mul]
  let f : Fin 5 × Fin 5 → G := fun p ↦ a ^ p.1.val * w0 ^ p.2.val
  let S : Subgroup G :=
    { carrier := Set.range f
      mul_mem' := by
        rintro _ _ ⟨⟨i1, j1⟩, rfl⟩ ⟨⟨i2, j2⟩, rfl⟩
        refine ⟨(⟨(i1.val + i2.val) % 5, Nat.mod_lt _ (by decide)⟩,
          ⟨(j1.val + j2.val) % 5, Nat.mod_lt _ (by decide)⟩), ?_⟩
        dsimp [f]
        have hswap : a ^ i1.val * w0 ^ j1.val * (a ^ i2.val * w0 ^ j2.val) =
            a ^ (i1.val + i2.val) * w0 ^ (j1.val + j2.val) := by
          rw [mul_assoc (a ^ i1.val), ← mul_assoc (w0 ^ j1.val),
            (hT.symm.pow_left j1.val |>.pow_right i2.val).eq,
            mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
        rw [hswap, ← hmod a (i1.val + i2.val), ← hmod w0 (j1.val + j2.val)]
      one_mem' := ⟨(0, 0), by simp [f]⟩
      inv_mem' := by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        refine ⟨(⟨(5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩,
          ⟨(5 - j.val) % 5, Nat.mod_lt _ (by decide)⟩), ?_⟩
        dsimp [f]
        rw [← hmod a (5 - i.val), ← hmod w0 (5 - j.val)]
        apply eq_inv_of_mul_eq_one_left
        have hswap : a ^ (5 - i.val) * w0 ^ (5 - j.val) * (a ^ i.val * w0 ^ j.val) =
            a ^ (5 - i.val + i.val) * w0 ^ (5 - j.val + j.val) := by
          rw [mul_assoc (a ^ (5 - i.val)), ← mul_assoc (w0 ^ (5 - j.val)),
            (hT.symm.pow_left (5 - j.val) |>.pow_right i.val).eq,
            mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
        rw [hswap, Nat.sub_add_cancel (Nat.le_of_lt i.isLt),
          Nat.sub_add_cancel (Nat.le_of_lt j.isLt), five a, five w0, one_mul] }
  have hle : twistSub a t k ≤ S := by
    rw [twistSub, closure_le]
    rintro z (rfl | rfl)
    · exact ⟨(1, 0), by simp [f]⟩
    · exact ⟨(0, 1), by simp [f, w0]⟩
  have hsub : S ≤ twistSub a t k := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact mul_mem (pow_mem (subset_closure (by simp)) i.val)
      (pow_mem (subset_closure (by simp [w0])) j.val)
  have heq : twistSub a t k = S := le_antisymm hle hsub
  let g : Fin 5 × Fin 5 → twistSub a t k := fun p ↦ ⟨f p, heq ▸ ⟨p, rfl⟩⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨z, hz⟩
    have hzS : z ∈ S := heq ▸ hz
    rcases hzS with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  have hfin : Finite (twistSub a t k) := Finite.of_surjective g hsurj
  refine ⟨hfin, ?_⟩
  calc
    Nat.card (twistSub a t k) ≤ Nat.card (Fin 5 × Fin 5) :=
      Nat.card_le_card_of_surjective g hsurj
    _ = 25 := by simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]

/-- In `Model3125`, `twistSub modelA0 modelU0 k` has exact cardinality `25` for *every* `k : ℤ`. -/
theorem model3125_twistSub_card (k : ℤ) : Nat.card (twistSub modelA0 modelU0 k) = 25 := by
  obtain ⟨_, hle⟩ := twistSub_card_le_25 model3125_five (model3125_twistTest k)
  let w0 : Model3125 := cj modelA0 modelU0 * modelA0 ^ k * (cj modelA0 (modelU0 ^ 2))⁻¹
  let g : Fin 5 × Fin 5 → twistSub modelA0 modelU0 k := fun p ↦
    ⟨modelA0 ^ p.1.val * w0 ^ p.2.val,
      mul_mem (pow_mem (subset_closure (by simp)) p.1.val)
        (pow_mem (subset_closure (by simp [w0])) p.2.val)⟩
  have hs_a0 : modelA0.s = 0 := rfl
  have hs_w0 : w0.s = 0 := by simp [w0]
  have ha0_v3 : modelA0.v 3 = 0 := rfl
  have ha0_zpow_v3 : (modelA0 ^ k).v 3 = 0 := by
    cases k with
    | ofNat n => simp [v_pow_s_zero hs_a0, ha0_v3]
    | negSucc n =>
      rw [zpow_negSucc, model_inv_v, s_pow_modelA0, sub_zero,
        v_pow_s_zero hs_a0, ha0_v3, mul_zero, neg_zero]
  have hw0_v3 : w0.v 3 = 1 := by
    have h1 : (cj modelA0 modelU0).v 3 = modelA0.v (3 - 1) := by
      simpa using cj_modelA0_u0_pow_v 1 3
    have h2 : (cj modelA0 (modelU0 ^ 2)).v 3 = modelA0.v (3 - 2) :=
      cj_modelA0_u0_pow_v 2 3
    calc
      w0.v 3 = (cj modelA0 modelU0).v 3 + (modelA0 ^ k).v 3 +
          -(cj modelA0 (modelU0 ^ 2)).v 3 := by simp [w0]
      _ = modelA0.v (3 - 1) + 0 + -modelA0.v (3 - 2) := by
        rw [h1, h2, ha0_zpow_v3]
      _ = 1 := rfl
  have hinj : Function.Injective g := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    have hval : modelA0 ^ i1.val * w0 ^ j1.val = modelA0 ^ i2.val * w0 ^ j2.val :=
      congrArg Subtype.val h
    have hv3 := congrArg (fun m : Model3125 ↦ m.v 3) hval
    simp only [model_mul_v, s_pow_eq_zero hs_a0, add_zero,
      v_pow_s_zero hs_a0, v_pow_s_zero hs_w0, ha0_v3, hw0_v3, mul_zero, zero_add, mul_one] at hv3
    have hj : j1 = j2 := by
      apply Fin.ext
      have h1 : ((j1.val : ZMod 5)).val = j1.val := ZMod.val_natCast_of_lt j1.isLt
      have h2 : ((j2.val : ZMod 5)).val = j2.val := ZMod.val_natCast_of_lt j2.isLt
      rw [← h1, ← h2, hv3]
    subst hj
    have hai : modelA0 ^ i1.val = modelA0 ^ i2.val := mul_right_cancel hval
    have hv0 := congrArg (fun m : Model3125 ↦ m.v 0) hai
    simp only [v_pow_s_zero hs_a0] at hv0
    have ha0_v0 : modelA0.v 0 = 1 := rfl
    rw [ha0_v0, mul_one, mul_one] at hv0
    have hi : i1 = i2 := by
      apply Fin.ext
      have h1 : ((i1.val : ZMod 5)).val = i1.val := ZMod.val_natCast_of_lt i1.isLt
      have h2 : ((i2.val : ZMod 5)).val = i2.val := ZMod.val_natCast_of_lt i2.isLt
      rw [← h1, ← h2, hv0]
    subst hi
    rfl
  have hge : 25 ≤ Nat.card (twistSub modelA0 modelU0 k) := by
    calc
      25 = Nat.card (Fin 5 × Fin 5) := by
        simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
      _ ≤ Nat.card (twistSub modelA0 modelU0 k) := Nat.card_le_card_of_injective g hinj
  exact le_antisymm hle hge

/-- In `Model3125`, `twistSub modelA0 modelU0 k` has exact index `125` for *every* `k : ℤ`. -/
theorem model3125_twistSub_index (k : ℤ) : (twistSub modelA0 modelU0 k).index = 125 := by
  have hmul := (twistSub modelA0 modelU0 k).card_mul_index
  rw [model3125_twistSub_card k, model3125_natCard] at hmul
  omega

end Model3125Section

/-! ### Section 2: Universal Offset-`k` Quotient `TwistGroup k` and Exact Residual Dichotomy -/

section UniversalTwistGroup

open scoped commutatorElement

private theorem twistTest_map {G : Type u} {D : Type v} [Group G] [Group D]
    (f : G →* D) {a t : G} {k : ℤ} (H : TwistTest a t k) :
    TwistTest (f a) (f t) k := by
  simpa only [TwistTest, Commute, SemiconjBy, cj, map_mul, map_inv, map_pow, map_zpow]
    using congrArg f H.eq

private theorem exchange_central {G : Type u} [Group G] {x y z : G}
    (e : x * y = z * (y * x)) (w : G) :
    x * (y * w) = z * (y * (x * w)) := by
  rw [← mul_assoc, e, mul_assoc, mul_assoc]

private theorem rotate_central {G : Type u} [Group G] {a b p : G}
    (cp : p ∈ center G) (eq : a * b = p * (b * a)) (x : G) :
    cj a x * cj b x = p * (cj b x * cj a x) := by
  have act (u v : G) : cj (u * v) x = cj u x * cj v x := by unfold cj; group
  have z : cj p x = p := by
    unfold cj
    rw [mem_center_iff.mp cp x⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [← act, eq, act, z, act]

private theorem twist_central_step {G : Type u} [Group G] (h5 : Five G)
    {a b c d p q : G} {k : ℤ}
    (cq : q ∈ center G)
    (ab : a * b = p * (b * a)) (bc : b * c = p * (c * b)) (cd : c * d = p * (d * c))
    (ac : a * c = q * (c * a)) (bd : b * d = q * (d * b)) (da : d * a = q * (a * d))
    (rev : a * b * c * d = d * c * b * a)
    (law : Commute a (b * a ^ k * c⁻¹)) : Commute a b := by
  have Q (x y : G) : x * (q * y) = q * (x * y) := by
    rw [← mul_assoc, mem_center_iff.mp cq x, mul_assoc]
  have acd : a * (c * d) = c * (d * a) := by rw [exchange_central ac, da, Q]
  have norm : p * (p * (q * p)) = 1 := by
    simp only [mul_assoc] at rev
    rw [exchange_central ab, acd, exchange_central bc, exchange_central bd, Q c,
        exchange_central cd] at rev
    suffices p * (p * (q * p)) * (d * (c * (b * a))) = 1 * (d * (c * (b * a))) from
      mul_right_cancel this
    simpa only [one_mul, mul_assoc] using rev
  have cqi : q⁻¹ ∈ center G := (center G).inv_mem cq
  have ac_inv : a * c⁻¹ = q⁻¹ * (c⁻¹ * a) := by
    apply mul_left_cancel (a := c)
    have hQi : c * (q⁻¹ * (c⁻¹ * a)) = q⁻¹ * (c * (c⁻¹ * a)) := by
      rw [← mul_assoc, mem_center_iff.mp cqi c, mul_assoc]
    rw [hQi, mul_inv_cancel_left]
    apply mul_left_cancel (a := q)
    rw [mul_inv_cancel_left, ← mul_assoc c a c⁻¹, ← mul_assoc q (c * a) c⁻¹, ← ac]
    group
  have hak : a * a ^ k = a ^ k * a := (Commute.refl a).zpow_right k
  have htwist : a * (b * a ^ k * c⁻¹) = (p * q⁻¹) * ((b * a ^ k * c⁻¹) * a) := by
    calc
      a * (b * a ^ k * c⁻¹) = (a * b) * (a ^ k * c⁻¹) := by group
      _ = p * (b * ((a * a ^ k) * c⁻¹)) := by rw [ab]; group
      _ = p * (b * (a ^ k * (a * c⁻¹))) := by rw [hak]; group
      _ = p * (b * (a ^ k * (q⁻¹ * (c⁻¹ * a)))) := by rw [ac_inv]
      _ = (p * q⁻¹) * ((b * a ^ k * c⁻¹) * a) := by
        have h1 : a ^ k * (q⁻¹ * (c⁻¹ * a)) = q⁻¹ * (a ^ k * (c⁻¹ * a)) := by
          rw [← mul_assoc, mem_center_iff.mp cqi (a ^ k), mul_assoc]
        have h2 : b * (q⁻¹ * (a ^ k * (c⁻¹ * a))) =
            q⁻¹ * (b * (a ^ k * (c⁻¹ * a))) := by
          rw [← mul_assoc, mem_center_iff.mp cqi b, mul_assoc]
        rw [h1, h2]
        group
  have hpq : p * q⁻¹ = 1 := by
    have heq : (p * q⁻¹) * ((b * a ^ k * c⁻¹) * a) = 1 * ((b * a ^ k * c⁻¹) * a) := by
      rw [one_mul, ← htwist, law.eq]
    exact mul_right_cancel heq
  have hqp : q = p := (mul_inv_eq_one.mp hpq).symm
  rw [hqp] at norm
  have hp4 : p ^ 4 = 1 := by simpa [pow_succ, pow_zero, mul_assoc] using norm
  have hp1 : p = 1 := by
    calc
      p = 1 * p := (one_mul p).symm
      _ = p ^ 4 * p := by rw [hp4]
      _ = p ^ 5 := (pow_succ p 4).symm
      _ = 1 := h5 p
  rw [hp1, one_mul] at ab
  exact ab

private theorem twist_lift_center {G : Type u} [Group G] (h : Five G) (a t : G) (k : ℤ)
    (law : TwistTest a t k)
    (adj : cm a (cj a t) ∈ center G) (diag : cm a (cj a (t ^ 2)) ∈ center G) :
    Commute a (cj a t) := by
  let b := cj a t
  let c := cj a (t ^ 2)
  let d := cj a (t ^ 3)
  have sw (w : G) (m : cm a w ∈ center G) : a * w = cm a w * (w * a) := by
    rw [← mem_center_iff.mp m (w * a)]
    unfold cm cj
    group
  have B : cj b t = c := by unfold b c cj; rw [pow_two]; group
  have C : cj c t = d := by unfold c d cj; group
  have D : cj c (t ^ 3) = a := by
    have e : cj c (t ^ 3) = cj a (t ^ 2 * t ^ 3) := by unfold c cj; group
    rw [e, ← pow_add, h]
    simp [cj]
  have ab := sw b adj
  have ac := sw c diag
  have bc := rotate_central adj ab t
  change b * cj b t = _ * (cj b t * b) at bc
  rw [B] at bc
  have cd := rotate_central adj bc t
  rw [B, C] at cd
  have bd := rotate_central diag ac t
  rw [C] at bd
  have da := rotate_central diag ac (t ^ 3)
  rw [D] at da
  have norm (u : G) : a * cj a u * cj a (u ^ 2) * cj a (u ^ 3) * cj a (u ^ 4) = 1 := by
    calc
      _ = (a * u⁻¹) ^ 5 * u ^ 5 := by unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
      _ = _ := by rw [h, h, one_mul]
  have rev : a * b * c * d = d * c * b * a := by
    have i : t⁻¹ = t ^ 4 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h t)).symm
    have j : (t ^ 2)⁻¹ = t ^ 3 :=
      (eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h t)).symm
    have kn := norm t⁻¹
    rw [inv_pow, inv_pow, inv_pow, ← i, ← j, inv_inv, inv_inv, j, i] at kn
    have m : a * cj a (t ^ 4) * d * c * b = 1 := kn
    calc
      _ = (cj a (t ^ 4))⁻¹ := eq_inv_of_mul_eq_one_left (norm t)
      _ = (a * cj a (t ^ 4))⁻¹ * a := by group
      _ = _ := by
        have l : a * cj a (t ^ 4) * (d * c * b) = 1 := by simpa only [mul_assoc] using m
        rw [← eq_inv_of_mul_eq_one_right l]
  exact twist_central_step h diag ab bc cd ac bd da rev law

private theorem card_quotient_center_lt (G : Type u) [Group G] [Finite G] [Nontrivial G]
    (h : Five G) : Nat.card (G ⧸ center G) < Nat.card G := by
  have p : IsPGroup 5 G := fun z ↦ ⟨1, by simpa only [pow_one] using h z⟩
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have _ : Nontrivial (center G) := p.center_nontrivial
  calc
    Nat.card (G ⧸ center G) = 1 * (center G).index := by rw [one_mul, index_eq_card]
    _ < Nat.card (center G) * (center G).index :=
      Nat.mul_lt_mul_of_pos_right Finite.one_lt_card index_pos
    _ = Nat.card G := (center G).card_mul_index

private theorem twist_bounded (n : ℕ) (G : Type u) [Group G] [Finite G] (h : Five G)
    (bound : Nat.card G ≤ n) (a t : G) (k : ℤ) (H : TwistTest a t k) :
    Commute a (cj a t) := by
  induction n generalizing G with
  | zero => exact (Nat.not_lt_of_ge bound Nat.card_pos).elim
  | succ n ih =>
    rcases subsingleton_or_nontrivial G with _ | _
    · exact Subsingleton.elim _ _
    let f := QuotientGroup.mk' (center G)
    have hf := five_of_surjective h f (QuotientGroup.mk'_surjective (center G))
    have fin := ih (G ⧸ center G) hf
      (Nat.le_of_lt_succ (lt_of_lt_of_le (card_quotient_center_lt G h) bound))
      (f a) (f t) (twistTest_map f H)
    have diag : Commute (f a) (cj (f a) (f t ^ 2)) := by
      have q := (Fibonacci.difference_iff hf (f a) (f t) 0 2 (by decide)).mpr fin
      rw [pow_zero, show cj (f a) 1 = f a by simp [cj]] at q
      simpa only [mul_inv_cancel_left] using (Commute.refl (f a)).mul_right q
    apply twist_lift_center h a t k H
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (cm a (cj a t)) = 1
      simpa only [cm, cj, map_mul, map_inv] using Triangle.cm_one_iff.mpr fin
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (cm a (cj a (t ^ 2))) = 1
      simpa only [cm, cj, map_mul, map_inv, map_pow] using Triangle.cm_one_iff.mpr diag

private theorem twist_finite_row_aux {G : Type u} [Group G] [Finite G] (h : Five G)
    (a t : G) (k : ℤ) (H : TwistTest a t k) : Commute a (cj a t) :=
  twist_bounded (Nat.card G) G h le_rfl a t k H

private theorem commuting_row_card_le_3125_aux {G : Type u} [Group G] (five : Five G)
    {a t : G} (hcomm : Commute a (cj a t)) :
    Finite (closure ({a, t} : Set G)) ∧ Nat.card (closure ({a, t} : Set G)) ≤ 3125 := by
  let a0 := a
  let a1 := cj a t
  let a2 := cj a (t ^ 2)
  let a3 := cj a (t ^ 3)
  let a4 := cj a (t ^ 4)
  have hrow := Fibonacci.commuting_row five hcomm
  have hmem0 : a0 ∈ Normalizer.N t a := subset_closure (by simp [a0])
  have hmem1 : a1 ∈ Normalizer.N t a := subset_closure (by simp [Normalizer.b, a1])
  have hmem2 : a2 ∈ Normalizer.N t a := subset_closure (by simp [Normalizer.c, a2])
  have hmem3 : a3 ∈ Normalizer.N t a := subset_closure (by simp [Normalizer.f, a3])
  have hN_comm : ∀ x ∈ Normalizer.N t a, ∀ y ∈ Normalizer.N t a, x * y = y * x :=
    fun x hx y hy ↦ congrArg Subtype.val (hrow.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hc01 : Commute a0 a1 := hN_comm a0 hmem0 a1 hmem1
  have hc02 : Commute a0 a2 := hN_comm a0 hmem0 a2 hmem2
  have hc03 : Commute a0 a3 := hN_comm a0 hmem0 a3 hmem3
  have hc12 : Commute a1 a2 := hN_comm a1 hmem1 a2 hmem2
  have hc13 : Commute a1 a3 := hN_comm a1 hmem1 a3 hmem3
  have hc23 : Commute a2 a3 := hN_comm a2 hmem2 a3 hmem3
  have hnorm : a0 * a1 * a2 * a3 * a4 = 1 := by
    calc
      a0 * a1 * a2 * a3 * a4 = (a * t⁻¹) ^ 5 * t ^ 5 := by
        unfold a0 a1 a2 a3 a4 cj
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = 1 := by rw [five, five, one_mul]
  have ha4_eq : a4 = a0 ^ 4 * a1 ^ 4 * a2 ^ 4 * a3 ^ 4 := by
    have hinv_g (g : G) : g⁻¹ = g ^ 4 := by
      apply (eq_inv_of_mul_eq_one_right _).symm
      rw [← pow_succ']
      exact five g
    have h1 : a4 = (a0 * a1 * a2 * a3)⁻¹ := eq_inv_of_mul_eq_one_right hnorm
    rw [h1, hinv_g]
    have hc_01_2 : Commute (a0 * a1) a2 := hc02.mul_left hc12
    have hc_012_3 : Commute (a0 * a1 * a2) a3 := (hc03.mul_left hc13).mul_left hc23
    rw [hc_012_3.mul_pow, hc_01_2.mul_pow, hc01.mul_pow]
  have hres (g : G) (n : ℕ) : ∃ i : Fin 5, g ^ n = g ^ i.val := by
    refine ⟨⟨n % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    change g ^ n = g ^ (n % 5)
    calc
      g ^ n = g ^ (n % 5 + 5 * (n / 5)) := by rw [Nat.mod_add_div]
      _ = g ^ (n % 5) := by rw [pow_add, pow_mul, five, one_pow, mul_one]
  let Slots5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
  let eval : Slots5 → G := fun (i0, i1, i2, i3, l) ↦
    a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val * t ^ l.val
  let P (x : G) : Prop := ∃ s : Slots5, x = eval s
  have hP_mul_row : ∀ i0 i1 i2 i3 j0 j1 j2 j3 l : Fin 5,
      ∃ k0 k1 k2 k3 : Fin 5,
        (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) *
        (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) =
        eval (k0, k1, k2, k3, l) := by
    intro i0 i1 i2 i3 j0 j1 j2 j3 l
    obtain ⟨k0, hk0⟩ := hres a0 (i0.val + j0.val)
    obtain ⟨k1, hk1⟩ := hres a1 (i1.val + j1.val)
    obtain ⟨k2, hk2⟩ := hres a2 (i2.val + j2.val)
    obtain ⟨k3, hk3⟩ := hres a3 (i3.val + j3.val)
    refine ⟨k0, k1, k2, k3, ?_⟩
    dsimp [eval]
    rw [← hk0, ← hk1, ← hk2, ← hk3, pow_add, pow_add, pow_add, pow_add]
    have hs1 := (hc03.pow_pow j0.val i3.val).symm
    have hs2 := (hc02.pow_pow j0.val i2.val).symm
    have hs3 := (hc01.pow_pow j0.val i1.val).symm
    have hs4 := (hc13.pow_pow j1.val i3.val).symm
    have hs5 := (hc12.pow_pow j1.val i2.val).symm
    have hs6 := (hc23.pow_pow j2.val i3.val).symm
    calc
      (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) *
        (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val)
        = a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * (a3 ^ i3.val * a0 ^ j0.val) *
          (a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by group
      _ = a0 ^ i0.val * a1 ^ i1.val * (a2 ^ i2.val * a0 ^ j0.val) * a3 ^ i3.val *
          (a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hs1]; group
      _ = a0 ^ i0.val * (a1 ^ i1.val * a0 ^ j0.val) * a2 ^ i2.val * a3 ^ i3.val *
          (a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hs2]; group
      _ = a0 ^ i0.val * a0 ^ j0.val * a1 ^ i1.val * a2 ^ i2.val * (a3 ^ i3.val * a1 ^ j1.val) *
          (a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hs3]; group
      _ = a0 ^ i0.val * a0 ^ j0.val * a1 ^ i1.val * (a2 ^ i2.val * a1 ^ j1.val) * a3 ^ i3.val *
          (a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hs4]; group
      _ = a0 ^ i0.val * a0 ^ j0.val * a1 ^ i1.val * a1 ^ j1.val * a2 ^ i2.val *
          (a3 ^ i3.val * a2 ^ j2.val) * (a3 ^ j3.val * t ^ l.val) := by rw [hs5]; group
      _ = (a0 ^ i0.val * a0 ^ j0.val) * (a1 ^ i1.val * a1 ^ j1.val) *
          (a2 ^ i2.val * a2 ^ j2.val) * (a3 ^ i3.val * a3 ^ j3.val) * t ^ l.val := by
            rw [hs6]; group
  have ht_conj_row : ∀ i0 i1 i2 i3 : Fin 5, ∃ r0 r1 r2 r3 : Fin 5,
      cj (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) t =
      a0 ^ r0.val * a1 ^ r1.val * a2 ^ r2.val * a3 ^ r3.val := by
    intro i0 i1 i2 i3
    have hcj_mul (u v : G) : cj (u * v) t = cj u t * cj v t := by unfold cj; group
    have hcj_pow (u : G) (n : ℕ) : cj (u ^ n) t = (cj u t) ^ n := by
      induction n with
      | zero => simp [cj]
      | succ n ih => rw [pow_succ, hcj_mul, ih, pow_succ]
    have hs0 : cj a0 t = a1 := rfl
    have hs1 : cj a1 t = a2 := by unfold a1 a2 cj; rw [pow_two]; group
    have hs2 : cj a2 t = a3 := by unfold a2 a3 cj; simp only [pow_succ, pow_zero, one_mul]; group
    have hs3 : cj a3 t = a4 := by unfold a3 a4 cj; simp only [pow_succ, pow_zero, one_mul]; group
    have hexp : cj (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) t =
        (a0 ^ (0 : Fin 5).val * a1 ^ i0.val * a2 ^ i1.val * a3 ^ i2.val) *
        (a4 ^ i3.val * t ^ (0 : Fin 5).val) := by
      rw [hcj_mul, hcj_mul, hcj_mul, hcj_pow, hcj_pow, hcj_pow, hcj_pow, hs0, hs1, hs2, hs3]
      simp [pow_zero]
    obtain ⟨q0, hq0⟩ := hres a0 (4 * i3.val)
    obtain ⟨q1, hq1⟩ := hres a1 (4 * i3.val)
    obtain ⟨q2, hq2⟩ := hres a2 (4 * i3.val)
    obtain ⟨q3, hq3⟩ := hres a3 (4 * i3.val)
    have hq : a4 ^ i3.val * t ^ (0 : Fin 5).val = eval (q0, q1, q2, q3, 0) := by
      dsimp [eval]
      rw [ha4_eq, ← hq0, ← hq1, ← hq2, ← hq3]
      have hc_01_2 : Commute (a0 ^ 4 * a1 ^ 4) (a2 ^ 4) :=
        (hc02.pow_pow 4 4).mul_left (hc12.pow_pow 4 4)
      have hc_012_3 : Commute (a0 ^ 4 * a1 ^ 4 * a2 ^ 4) (a3 ^ 4) :=
        ((hc03.pow_pow 4 4).mul_left (hc13.pow_pow 4 4)).mul_left (hc23.pow_pow 4 4)
      rw [hc_012_3.mul_pow, hc_01_2.mul_pow, (hc01.pow_pow 4 4).mul_pow,
        ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [hexp, hq]
    dsimp [eval]
    obtain ⟨r0, r1, r2, r3, hr⟩ := hP_mul_row 0 i0 i1 i2 q0 q1 q2 q3 0
    exact ⟨r0, r1, r2, r3, by simpa [eval, pow_zero] using hr⟩
  have hP_mul_t_right : ∀ x, P x → P (x * t) := by
    rintro _ ⟨⟨i0, i1, i2, i3, l⟩, rfl⟩
    obtain ⟨l', hl'⟩ := hres t (l.val + 1)
    exact ⟨(i0, i1, i2, i3, l'), by dsimp [eval]; rw [mul_assoc _ (t ^ l.val) t, ← pow_succ, hl']⟩
  have hP_mul_a_right : ∀ x, P x → P (x * a0) := by
    rintro _ ⟨⟨i0, i1, i2, i3, l⟩, rfl⟩
    have hshift : ∀ m : ℕ, ∃ j0 j1 j2 j3 : Fin 5,
        t ^ m * a0 = (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) * t ^ m := by
      intro m
      induction m with
      | zero => exact ⟨1, 0, 0, 0, by simp⟩
      | succ m ih =>
        obtain ⟨j0, j1, j2, j3, hj⟩ := ih
        have hinv_t : t = (t ^ 4)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← pow_succ']; exact five t)
        obtain ⟨c0, c1, c2, c3, hc1⟩ := ht_conj_row j0 j1 j2 j3
        obtain ⟨d0, d1, d2, d3, hc2⟩ := ht_conj_row c0 c1 c2 c3
        obtain ⟨e0, e1, e2, e3, hc3⟩ := ht_conj_row d0 d1 d2 d3
        obtain ⟨f0, f1, f2, f3, hc4⟩ := ht_conj_row e0 e1 e2 e3
        refine ⟨f0, f1, f2, f3, ?_⟩
        have hstep4 : t * (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) =
            (a0 ^ f0.val * a1 ^ f1.val * a2 ^ f2.val * a3 ^ f3.val) * t := by
          have h4 :
              cj (cj (cj (cj (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) t) t) t) t =
              a0 ^ f0.val * a1 ^ f1.val * a2 ^ f2.val * a3 ^ f3.val := by
            rw [hc1, hc2, hc3, hc4]
          calc
            t * (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val)
              = (t ^ 5)⁻¹ * t *
                  (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) *
                  t ^ 4 * (t ^ 4)⁻¹ := by rw [five t]; group
            _ = cj (cj (cj (cj (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) t) t) t) t *
                (t ^ 4)⁻¹ := by
                  unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
            _ = (a0 ^ f0.val * a1 ^ f1.val * a2 ^ f2.val * a3 ^ f3.val) * t := by
                  rw [h4, ← hinv_t]
        calc
          t ^ (m + 1) * a0 = t * (t ^ m * a0) := by rw [pow_succ']; group
          _ = t * (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) * t ^ m := by
                rw [hj]; group
          _ = (a0 ^ f0.val * a1 ^ f1.val * a2 ^ f2.val * a3 ^ f3.val) * t ^ (m + 1) := by
                rw [hstep4, pow_succ']; group
    obtain ⟨j0, j1, j2, j3, hj⟩ := hshift l.val
    obtain ⟨k0, k1, k2, k3, hk⟩ := hP_mul_row i0 i1 i2 i3 j0 j1 j2 j3 l
    refine ⟨(k0, k1, k2, k3, l), ?_⟩
    calc
      eval (i0, i1, i2, i3, l) * a0
        = (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) * (t ^ l.val * a0) := by
            dsimp [eval]; group
      _ = (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) *
          (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hj]
      _ = eval (k0, k1, k2, k3, l) := hk
  let Q (y : G) : Prop := ∀ x, P x → P (x * y)
  have hQ_all : ∀ y ∈ closure ({a, t} : Set G), Q y := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases Set.mem_insert_iff.mp hz with rfl | hzt
      · exact hP_mul_a_right
      · rcases Set.mem_singleton_iff.mp hzt with rfl
        exact hP_mul_t_right
    | one => intro x hx; simpa using hx
    | mul u v _ _ hu hv => intro x hx; rw [← mul_assoc]; exact hv (x * u) (hu x hx)
    | inv u _ hu =>
      intro x hx
      have hu_inv : u⁻¹ = u * u * u * u := by
        apply (eq_inv_of_mul_eq_one_left _).symm
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using five u
      rw [hu_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact hu _ (hu _ (hu _ (hu x hx)))
  have hP1 : P 1 := ⟨(0, 0, 0, 0, 0), by simp [eval]⟩
  let C := closure ({a, t} : Set G)
  have hex : ∀ z : C, ∃ s : Slots5, eval s = z.val := fun z ↦ by
    obtain ⟨s, hs⟩ := hQ_all z.val z.property 1 hP1
    exact ⟨s, (one_mul z.val).symm.trans hs |>.symm⟩
  choose idx hidx using hex
  have hinj : Function.Injective idx := fun x y hxy ↦
    Subtype.ext (by rw [← hidx x, ← hidx y, hxy])
  refine ⟨Finite.of_injective idx hinj, ?_⟩
  calc
    Nat.card C ≤ Nat.card Slots5 := Nat.card_le_card_of_injective idx hinj
    _ = 3125 := by simp [Slots5, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]

/-- Single defining relator `[x, x^y * x^k * (x^(y^2))⁻¹]` of `TwistGroup k`. -/
def twistRelWord (k : ℤ) : Burnside.Free.B :=
  cm Burnside.Free.x
    (cj Burnside.Free.x Burnside.Free.y * Burnside.Free.x ^ k *
      (cj Burnside.Free.x (Burnside.Free.y ^ 2))⁻¹)

/-- Normal closure of `[x, x^y * x^k * (x^(y^2))⁻¹]` inside `Burnside.Free.B`. -/
def TwistRel (k : ℤ) : Subgroup Burnside.Free.B :=
  normalClosure (Set.singleton (twistRelWord k))

instance twistRel_normal (k : ℤ) : (TwistRel k).Normal := by
  unfold TwistRel
  infer_instance

/-- Universal two-generator offset-`k` exponent-five quotient `G_{tw, k}`
(`TwistGroup 2` is `G_{tw2}^+`, and `TwistGroup (-2)` is `G_{tw2}^-`). -/
abbrev TwistGroup (k : ℤ) : Type := Burnside.Free.B ⧸ TwistRel k

/-- Quotient projection `Burnside.Free.B →* TwistGroup k`. -/
def twistProj (k : ℤ) : Burnside.Free.B →* TwistGroup k :=
  QuotientGroup.mk' (TwistRel k)

/-- Marked row generator `a` of `TwistGroup k`. -/
def twistA (k : ℤ) : TwistGroup k := twistProj k Burnside.Free.x

/-- Marked shift generator `u` of `TwistGroup k`. -/
def twistU (k : ℤ) : TwistGroup k := twistProj k Burnside.Free.y

/-- `TwistGroup k` satisfies the exponent-five law `Five (TwistGroup k)`. -/
theorem twistGroup_five (k : ℤ) : Five (TwistGroup k) :=
  five_of_surjective Burnside.Free.five (twistProj k) (QuotientGroup.mk'_surjective (TwistRel k))

/-- `TwistGroup k` is 2-generated by `{twistA k, twistU k}`. -/
theorem twistGroup_generated (k : ℤ) :
    closure ({twistA k, twistU k} : Set (TwistGroup k)) = ⊤ :=
  generated_of_surjective Burnside.Free.generated (twistProj k)
    (QuotientGroup.mk'_surjective (TwistRel k))

/-- `TwistGroup k` satisfies `TwistTest (twistA k) (twistU k) k`. -/
theorem twistGroup_twistTest (k : ℤ) : TwistTest (twistA k) (twistU k) k := by
  unfold TwistTest
  apply Triangle.cm_one_iff.mp
  have hr : twistProj k (twistRelWord k) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  simpa only [twistRelWord, twistA, twistU, cm, cj, map_mul, map_inv, map_pow, map_zpow] using hr

/-- Universal evaluation homomorphism `TwistGroup k →* H` for any exponent-five group `H` and pair
`(a, t)` satisfying `TwistTest a t k`. -/
def twistGroupLift (k : ℤ) {H : Type u} [Group H] (hH : Five H) (a t : H)
    (hT : TwistTest a t k) : TwistGroup k →* H :=
  QuotientGroup.lift (TwistRel k) (Burnside.Free.lift hH a t) (by
    apply normalClosure_le_normal
    rintro _ rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simpa only [twistRelWord, cm, cj, map_mul, map_inv, map_pow, map_zpow,
      Burnside.Free.lift_x, Burnside.Free.lift_y] using Triangle.cm_one_iff.mpr hT)

/-- Universal specification for `twistGroupLift`: it maps `(twistA k, twistU k) ↦ (a, t)` and is
unique among homomorphisms doing so. -/
theorem twistGroup_lift_spec (k : ℤ) {H : Type u} [Group H] (hH : Five H) (a t : H)
    (hT : TwistTest a t k) :
    twistGroupLift k hH a t hT (twistA k) = a ∧
      twistGroupLift k hH a t hT (twistU k) = t ∧
      ∀ φ : TwistGroup k →* H,
        φ (twistA k) = a → φ (twistU k) = t → φ = twistGroupLift k hH a t hT := by
  have hx : twistGroupLift k hH a t hT (twistA k) = a := by
    change Burnside.Free.lift hH a t Burnside.Free.x = a
    exact Burnside.Free.lift_x hH a t
  have hy : twistGroupLift k hH a t hT (twistU k) = t := by
    change Burnside.Free.lift hH a t Burnside.Free.y = t
    exact Burnside.Free.lift_y hH a t
  refine ⟨hx, hy, fun φ hφa hφu ↦ ?_⟩
  apply MonoidHom.eq_of_eqOn_dense (twistGroup_generated k)
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hzu
  · exact hφa.trans hx.symm
  · rcases Set.mem_singleton_iff.mp hzu with rfl
    exact hφu.trans hy.symm

/-- Canonical projection `TwistGroup k →* Model3125` sending `(twistA k, twistU k)` to
`(modelA0, modelU0)`. -/
def twistGroupToModel (k : ℤ) : TwistGroup k →* Model3125 :=
  twistGroupLift k model3125_five modelA0 modelU0 (model3125_twistTest k)

/-- `twistGroupToModel k` is surjective onto `Model3125`. -/
theorem twistGroup_toModel_surjective (k : ℤ) :
    Function.Surjective (twistGroupToModel k) := by
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  rw [← model3125_generated, closure_le]
  obtain ⟨ha, hu, _⟩ := twistGroup_lift_spec k model3125_five modelA0 modelU0
    (model3125_twistTest k)
  rintro z (rfl | hzu)
  · exact ⟨twistA k, ha⟩
  · rcases Set.mem_singleton_iff.mp hzu with rfl
    exact ⟨twistU k, hu⟩

private theorem twistGroup_K_finiteIndex (k : ℤ) : (K (TwistGroup k)).FiniteIndex := by
  let L := normalClosure (Set.singleton (cm (twistA k) (cj (twistA k) (twistU k))))
  have fL : Finite (TwistGroup k ⧸ L) := by
    let f := QuotientGroup.mk' L
    have sur := QuotientGroup.mk'_surjective L
    apply Fibonacci.finite_marked (five_of_surjective (twistGroup_five k) f sur)
      (generated_of_surjective (twistGroup_generated k) f sur)
    apply Triangle.cm_one_iff.mp
    have e : f (cm (twistA k) (cj (twistA k) (twistU k))) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    simpa only [cm, cj, map_inv, map_mul] using e
  have hL_fi : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr fL
  have hL_le_K : L ≤ K (TwistGroup k) := by
    refine normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)
    apply mem_K_iff_normal.mpr
    intro N _ _
    let f := QuotientGroup.mk' N
    have hf := five_of_surjective (twistGroup_five k) f (QuotientGroup.mk'_surjective N)
    have e := twist_finite_row_aux hf (f (twistA k)) (f (twistU k)) k
      (twistTest_map f (twistGroup_twistTest k))
    apply (QuotientGroup.eq_one_iff _).mp
    change f (cm (twistA k) (cj (twistA k) (twistU k))) = 1
    simpa only [cm, cj, map_mul, map_inv] using Triangle.cm_one_iff.mpr e
  have hLK : L = K (TwistGroup k) := le_antisymm hL_le_K (K_le L)
  exact hLK ▸ hL_fi

private theorem twistGroup_quotient_K_le_3125 (k : ℤ) :
    Finite (TwistGroup k ⧸ K (TwistGroup k)) ∧
      Nat.card (TwistGroup k ⧸ K (TwistGroup k)) ≤ 3125 := by
  have hfi := twistGroup_K_finiteIndex k
  have _ : Finite (TwistGroup k ⧸ K (TwistGroup k)) :=
    finiteIndex_iff_finite_quotient.mp hfi
  let f := QuotientGroup.mk' (K (TwistGroup k))
  have sur := QuotientGroup.mk'_surjective (K (TwistGroup k))
  have hf := five_of_surjective (twistGroup_five k) f sur
  have hgenQ : closure ({f (twistA k), f (twistU k)} : Set (TwistGroup k ⧸ K (TwistGroup k))) =
      ⊤ := generated_of_surjective (twistGroup_generated k) f sur
  have hcommQ := twist_finite_row_aux hf (f (twistA k)) (f (twistU k)) k
    (twistTest_map f (twistGroup_twistTest k))
  obtain ⟨_, hcard⟩ := commuting_row_card_le_3125_aux hf hcommQ
  have htop : Nat.card (⊤ : Subgroup (TwistGroup k ⧸ K (TwistGroup k))) =
      Nat.card (TwistGroup k ⧸ K (TwistGroup k)) :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [hgenQ, htop] at hcard
  exact ⟨inferInstance, hcard⟩

/-- Induced surjective homomorphism `(TwistGroup k ⧸ K (TwistGroup k)) →* Model3125`. -/
def twistGroupQuotientHom (k : ℤ) : (TwistGroup k ⧸ K (TwistGroup k)) →* Model3125 :=
  QuotientGroup.lift (K (TwistGroup k)) (twistGroupToModel k)
    (finite_image_kills_K (twistGroupToModel k))

/-- For *every* `k : ℤ` (including `G_{tw2}^+` and `G_{tw2}^-`), the largest finite quotient
`TwistGroup k ⧸ K (TwistGroup k)` has exact cardinality `3125` and `[TwistGroup k : K] = 3125`. -/
theorem twistGroup_quotient_K_card_eq_3125 (k : ℤ) :
    Nat.card (TwistGroup k ⧸ K (TwistGroup k)) = 3125 ∧
      (K (TwistGroup k)).index = 3125 := by
  obtain ⟨_, hle⟩ := twistGroup_quotient_K_le_3125 k
  have hsurj : Function.Surjective (twistGroupQuotientHom k) := by
    intro m
    obtain ⟨g, rfl⟩ := twistGroup_toModel_surjective k m
    exact ⟨QuotientGroup.mk' (K (TwistGroup k)) g, rfl⟩
  have hge : 3125 ≤ Nat.card (TwistGroup k ⧸ K (TwistGroup k)) := by
    rw [← model3125_natCard]
    exact Nat.card_le_card_of_surjective (twistGroupQuotientHom k) hsurj
  have hcard : Nat.card (TwistGroup k ⧸ K (TwistGroup k)) = 3125 := le_antisymm hle hge
  exact ⟨hcard, by rw [index_eq_card, hcard]⟩

private theorem twistGroupQuotientHom_bijective (k : ℤ) :
    Function.Bijective (twistGroupQuotientHom k) := by
  obtain ⟨_, _⟩ := twistGroup_quotient_K_le_3125 k
  let _ : Fintype (TwistGroup k ⧸ K (TwistGroup k)) := Fintype.ofFinite _
  have hsurj : Function.Surjective (twistGroupQuotientHom k) := by
    intro m
    obtain ⟨g, rfl⟩ := twistGroup_toModel_surjective k m
    exact ⟨QuotientGroup.mk' (K (TwistGroup k)) g, rfl⟩
  have hcard_eq : Fintype.card (TwistGroup k ⧸ K (TwistGroup k)) = Fintype.card Model3125 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      (twistGroup_quotient_K_card_eq_3125 k).1, model3125_natCard]
  exact (Fintype.bijective_iff_surjective_and_card (twistGroupQuotientHom k)).mpr ⟨hsurj, hcard_eq⟩

/-- Explicit isomorphism `(TwistGroup k ⧸ K (TwistGroup k)) ≃* Model3125` for *every* `k : ℤ`. -/
noncomputable def twistGroupQuotientEquiv (k : ℤ) :
    (TwistGroup k ⧸ K (TwistGroup k)) ≃* Model3125 :=
  MulEquiv.ofBijective (twistGroupQuotientHom k) (twistGroupQuotientHom_bijective k)

/-- For *every* `k : ℤ`, `(TwistGroup k ⧸ K (TwistGroup k))` is isomorphic to `Model3125` via
`twistGroupQuotientEquiv k`. -/
theorem twistGroup_quotient_K_equiv (k : ℤ) :
    (twistGroupQuotientEquiv k) (QuotientGroup.mk' (K (TwistGroup k)) (twistA k)) = modelA0 ∧
      (twistGroupQuotientEquiv k) (QuotientGroup.mk' (K (TwistGroup k)) (twistU k)) = modelU0 := by
  obtain ⟨ha, hu, _⟩ := twistGroup_lift_spec k model3125_five modelA0 modelU0
    (model3125_twistTest k)
  exact ⟨ha, hu⟩

/-- The finite residual `K (TwistGroup k)` equals `ker (twistGroupToModel k)` for all `k : ℤ`. -/
theorem twistGroup_K_eq_toModel_ker (k : ℤ) :
    K (TwistGroup k) = (twistGroupToModel k).ker := by
  apply le_antisymm (finite_image_kills_K (twistGroupToModel k))
  intro g hg
  have h1 : twistGroupQuotientEquiv k (QuotientGroup.mk' (K (TwistGroup k)) g) = 1 := hg
  have hq : QuotientGroup.mk' (K (TwistGroup k)) g = 1 :=
    (twistGroupQuotientEquiv k).injective (h1.trans (map_one _).symm)
  exact (QuotientGroup.eq_one_iff g).mp hq

/-- For *every* `k : ℤ` (in particular `G_{tw2}^+` and `G_{tw2}^-`), the residual kernel
`K (TwistGroup k)` is **finitely generated** and **strictly perfect** (`[K, K] = K`). -/
theorem twistGroup_K_fg_and_perfect (k : ℤ) :
    Group.FG (K (TwistGroup k)) ∧ Group.IsPerfect (K (TwistGroup k)) := by
  have _ : Group.FG (TwistGroup k) :=
    Group.fg_iff.mpr ⟨{twistA k, twistU k}, twistGroup_generated k, by simp⟩
  have _ : (K (TwistGroup k)).FiniteIndex := twistGroup_K_finiteIndex k
  exact ⟨inferInstance, perfect (B := TwistGroup k) (twistGroup_five k)⟩

/-- For *every* `k : ℤ`, `K (TwistGroup k)` is **profinite-trivial**: every homomorphism into any
finite group is trivial, and `K (TwistGroup k)` has no proper finite-quotient normal subgroup. -/
theorem twistGroup_K_profinite_trivial (k : ℤ) :
    (∀ {D : Type u} [Group D] [Finite D] (f : K (TwistGroup k) →* D)
      (x : K (TwistGroup k)), f x = 1) ∧
    (∀ N : Subgroup (K (TwistGroup k)), N.Normal → Finite (K (TwistGroup k) ⧸ N) → N = ⊤) := by
  have _ : (K (TwistGroup k)).FiniteIndex := twistGroup_K_finiteIndex k
  refine ⟨fun f x ↦ hom_eq_one f x, fun N _ hfinQ ↦ ?_⟩
  have _ : Finite (K (TwistGroup k) ⧸ N) := hfinQ
  have _ : N.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hfinQ
  exact finiteIndex_eq_top N

/-- **Five-Way Finiteness & Exact Order/Index Equivalence for `TwistGroup k` (`G_{tw2}^±`):**
For *every* `k : ℤ`, finiteness of `TwistGroup k`, triviality of `K (TwistGroup k)`, row
commutation `Commute (twistA k) (cj (twistA k) (twistU k))`, and finite index of
`twistSub (twistA k) (twistU k) k` are all equivalent, and imply `Nat.card (TwistGroup k) = 3125`
and `(twistSub (twistA k) (twistU k) k).index = 125`. -/
theorem twistGroup_finiteness_equiv (k : ℤ) :
    (Finite (TwistGroup k) ↔ K (TwistGroup k) = ⊥) ∧
    (Finite (TwistGroup k) ↔ Commute (twistA k) (cj (twistA k) (twistU k))) ∧
    (Finite (TwistGroup k) ↔ (twistSub (twistA k) (twistU k) k).FiniteIndex) ∧
    (Finite (TwistGroup k) →
      Nat.card (TwistGroup k) = 3125 ∧ (twistSub (twistA k) (twistU k) k).index = 125) := by
  have _ : (K (TwistGroup k)).FiniteIndex := twistGroup_K_finiteIndex k
  have h1 : Finite (TwistGroup k) ↔ K (TwistGroup k) = ⊥ := finite_iff_K_eq_bot
  have h2 : Finite (TwistGroup k) ↔ Commute (twistA k) (cj (twistA k) (twistU k)) := by
    refine ⟨fun _ ↦ twist_finite_row_aux (twistGroup_five k) _ _ k (twistGroup_twistTest k),
      fun hcomm ↦ ?_⟩
    obtain ⟨hfinC, _⟩ := commuting_row_card_le_3125_aux (twistGroup_five k) hcomm
    rw [twistGroup_generated k] at hfinC
    exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)
  have h3 : Finite (TwistGroup k) ↔ (twistSub (twistA k) (twistU k) k).FiniteIndex := by
    obtain ⟨hfinH, _⟩ := twistSub_card_le_25 (twistGroup_five k) (twistGroup_twistTest k)
    exact ⟨fun _ ↦ inferInstance,
      fun hfi ↦ (finite_iff_finite_and_finiteIndex (twistSub (twistA k) (twistU k) k)).mpr
        ⟨hfinH, hfi⟩⟩
  refine ⟨h1, h2, h3, fun hfin ↦ ?_⟩
  have hKbot : K (TwistGroup k) = ⊥ := h1.mp hfin
  have hker : (twistGroupToModel k).ker = ⊥ := by
    rw [← twistGroup_K_eq_toModel_ker k, hKbot]
  have hinj : Function.Injective (twistGroupToModel k) :=
    (MonoidHom.ker_eq_bot_iff (twistGroupToModel k)).mp hker
  have hbij : Function.Bijective (twistGroupToModel k) :=
    ⟨hinj, twistGroup_toModel_surjective k⟩
  let iso : TwistGroup k ≃* Model3125 := MulEquiv.ofBijective (twistGroupToModel k) hbij
  have hcardG : Nat.card (TwistGroup k) = 3125 := by
    rw [Nat.card_congr iso.toEquiv, model3125_natCard]
  obtain ⟨ha, hu, _⟩ := twistGroup_lift_spec k model3125_five modelA0 modelU0
    (model3125_twistTest k)
  have hmapH : (twistSub (twistA k) (twistU k) k).map (twistGroupToModel k) =
      twistSub modelA0 modelU0 k := by
    simp only [twistSub, twistGroupToModel, MonoidHom.map_closure, Set.image_insert_eq,
      Set.image_singleton, cj, map_mul, map_inv, map_pow, map_zpow, ha, hu]
  have hcardH : Nat.card (twistSub (twistA k) (twistU k) k) = 25 := by
    rw [← model3125_twistSub_card k, ← hmapH]
    exact (Nat.card_congr (Subgroup.equivMapOfInjective _ _ hinj).toEquiv)
  have hmul := (twistSub (twistA k) (twistU k) k).card_mul_index
  rw [hcardH, hcardG] at hmul
  exact ⟨hcardG, by omega⟩

/-- **Two-Sided Bridge to `B(2,5) = Burnside.Free.B`:**
If `TwistGroup k` is infinite (equivalently `K (TwistGroup k) ≠ ⊥` or `TwistGroup k` has more than
`3125` elements) for *any* `k : ℤ` — in particular for `G_{tw2}^+` (`k = 2`) or `G_{tw2}^-`
(`k = -2`) — then `Burnside.Free.B` (`B(2,5)`) is infinite (using standard axioms only). -/
theorem free_infinite_of_twistGroup_infinite (k : ℤ) :
    (¬ Finite (TwistGroup k) → ¬ Finite Burnside.Free.B) ∧
    (K (TwistGroup k) ≠ ⊥ → ¬ Finite Burnside.Free.B) := by
  have h1 : ¬ Finite (TwistGroup k) → ¬ Finite Burnside.Free.B := fun hinf hfinB ↦
    hinf (Finite.of_surjective (twistProj k) (QuotientGroup.mk'_surjective (TwistRel k)))
  refine ⟨h1, fun hKne ↦ h1 fun hfinT ↦ hKne ((twistGroup_finiteness_equiv k).1.mp hfinT)⟩

end UniversalTwistGroup

/-! ### Section 3: Class-2 & Characteristic-`5` `SL₂(F)` Obstructions and `A₁₅` Sharpness -/

section LinearAndPermObstructions

/-- In *any* group `G` of nilpotency class `≤ 2` (`∀ x y : G, cm x y ∈ center G`), adjacent
conjugates `a` and `cj a u` commute identically for all `a u : G`. -/
theorem class_two_row_commute {G : Type u} [Group G] (hcl2 : ∀ x y : G, cm x y ∈ center G)
    (a u : G) : Commute a (cj a u) := by
  have hcj_eq : cj a u = a * cm a u := by unfold cm; group
  rw [hcj_eq]
  have hc : Commute a (cm a u) := mem_center_iff.mp (hcl2 a u) a
  exact (Commute.refl a).mul_right hc

/-- Lightweight `2 × 2` matrix type over a commutative ring `F`. -/
@[ext]
structure Mat2 (F : Type u) where
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq

namespace Mat2

variable {F : Type u} [CommRing F]

def one : Mat2 F := ⟨1, 0, 0, 1⟩
def neg (M : Mat2 F) : Mat2 F := ⟨-M.a, -M.b, -M.c, -M.d⟩
def sub (X Y : Mat2 F) : Mat2 F := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def smul (r : F) (M : Mat2 F) : Mat2 F := ⟨r * M.a, r * M.b, r * M.c, r * M.d⟩
def mul (X Y : Mat2 F) : Mat2 F :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def det (M : Mat2 F) : F := M.a * M.d - M.b * M.c
def tr (M : Mat2 F) : F := M.a + M.d

def pow (M : Mat2 F) : ℕ → Mat2 F
  | 0 => one
  | n + 1 => mul (pow M n) M

/-- Upper-triangular unipotent matrix `[[1, k], [0, 1]]` (`unip 1 = [[1, 1], [0, 1]]`). -/
def unip (k : F) : Mat2 F := ⟨1, k, 0, 1⟩

/-- Diagonal `2 × 2` matrix `diag(a, d)`. -/
def diag (a d : F) : Mat2 F := ⟨a, 0, 0, d⟩

end Mat2

private theorem mat2_sq {F : Type u} [CommRing F] (M : Mat2 F) (hd : M.a * M.d - M.b * M.c = 1) :
    M.mul M = Mat2.sub (Mat2.smul M.tr M) Mat2.one := by
  ext <;> dsimp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one, Mat2.tr]
  · linear_combination -hd
  · ring
  · ring
  · linear_combination -hd

private theorem mat2_step {F : Type u} [CommRing F] (M : Mat2 F) (hd : M.a * M.d - M.b * M.c = 1)
    (p q : F) :
    (Mat2.sub (Mat2.smul p M) (Mat2.smul q Mat2.one)).mul M =
      Mat2.sub (Mat2.smul (p * M.tr - q) M) (Mat2.smul p Mat2.one) := by
  have h2 := mat2_sq M hd
  have ha := congrArg Mat2.a h2
  have hb := congrArg Mat2.b h2
  have hc := congrArg Mat2.c h2
  have hdd := congrArg Mat2.d h2
  dsimp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one] at ha hb hc hdd
  ext <;> dsimp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one]
  · linear_combination p * ha
  · linear_combination p * hb
  · linear_combination p * hc
  · linear_combination p * hdd

/-- **Exact Cayley–Hamilton Fifth-Power Formula in `SL₂(F)`:**
Over any commutative ring `F`, every `2 × 2` matrix `M` with `M.det = 1` and `t = M.tr` satisfies
`M^5 = (t^4 - 3 t^2 + 1) • M - (t^3 - 2 t) • I`. -/
theorem mat2_pow5_cayley_hamilton {F : Type u} [CommRing F] (M : Mat2 F) (hdet : M.det = 1) :
    let t := M.tr
    M.pow 5 = Mat2.sub (Mat2.smul (t ^ 4 - 3 * t ^ 2 + 1) M)
      (Mat2.smul (t ^ 3 - 2 * t) Mat2.one) := by
  have hd : M.a * M.d - M.b * M.c = 1 := hdet
  have h2 : M.pow 2 = Mat2.sub (Mat2.smul M.tr M) (Mat2.smul 1 Mat2.one) := by
    change (Mat2.one.mul M).mul M = _
    have h1M : Mat2.one.mul M = M := by ext <;> dsimp [Mat2.mul, Mat2.one] <;> ring
    rw [h1M, mat2_sq M hd]
    ext <;> dsimp [Mat2.sub, Mat2.smul, Mat2.one] <;> ring
  have h3 : M.pow 3 = Mat2.sub (Mat2.smul (M.tr ^ 2 - 1) M) (Mat2.smul M.tr Mat2.one) := by
    change (M.pow 2).mul M = _
    rw [h2, mat2_step M hd]
    ext <;> dsimp [Mat2.sub, Mat2.smul] <;> ring
  have h4 : M.pow 4 =
      Mat2.sub (Mat2.smul (M.tr ^ 3 - 2 * M.tr) M) (Mat2.smul (M.tr ^ 2 - 1) Mat2.one) := by
    change (M.pow 3).mul M = _
    rw [h3, mat2_step M hd]
    ext <;> dsimp [Mat2.sub, Mat2.smul] <;> ring
  dsimp only
  change (M.pow 4).mul M = _
  rw [h4, mat2_step M hd]
  ext <;> dsimp [Mat2.sub, Mat2.smul] <;> ring

private theorem char5_trace_of_pow5_pm_one {F : Type u} [CommRing F] [NoZeroDivisors F]
    (hchar : (5 : F) = 0) {M : Mat2 F} (hdet : M.det = 1)
    (h5 : M.pow 5 = Mat2.one ∨ M.pow 5 = Mat2.neg Mat2.one) :
    M = Mat2.one ∨ M = Mat2.neg Mat2.one ∨ M.tr = 2 ∨ M.tr = -2 := by
  by_cases hscalar : M.b = 0 ∧ M.c = 0 ∧ M.a = M.d
  · rcases hscalar with ⟨hb0, hc0, had⟩
    have ha2 : M.a ^ 2 = 1 := by
      have hd : M.a * M.d - M.b * M.c = 1 := hdet
      rw [← had, hb0, hc0] at hd
      linear_combination hd
    have hfac : (M.a - 1) * (M.a + 1) = 0 := by linear_combination ha2
    rcases mul_eq_zero.mp hfac with ha1 | ham1
    · left
      have ha : M.a = 1 := sub_eq_zero.mp ha1
      ext <;> simp [Mat2.one, ← had, ha, hb0, hc0]
    · right; left
      have ha : M.a = -1 := eq_neg_iff_add_eq_zero.mpr ham1
      ext <;> simp [Mat2.neg, Mat2.one, ← had, ha, hb0, hc0]
  · right; right
    have hch := mat2_pow5_cayley_hamilton M hdet
    let k := M.tr ^ 4 - 3 * M.tr ^ 2 + 1
    have hk0 : k = 0 := by
      rcases h5 with hp | hn
      · rw [hp] at hch
        have hb := congrArg Mat2.b hch
        have hc := congrArg Mat2.c hch
        have ha := congrArg Mat2.a hch
        have hd := congrArg Mat2.d hch
        dsimp [Mat2.sub, Mat2.smul, Mat2.one] at hb hc ha hd
        by_cases hb0 : M.b ≠ 0
        · exact (mul_eq_zero.mp (by linear_combination -hb)).resolve_right hb0
        · rw [not_ne_iff] at hb0
          by_cases hc0 : M.c ≠ 0
          · exact (mul_eq_zero.mp (by linear_combination -hc)).resolve_right hc0
          · rw [not_ne_iff] at hc0
            have had_ne : M.a - M.d ≠ 0 := fun h ↦
              hscalar ⟨hb0, hc0, sub_eq_zero.mp h⟩
            have hdiff : k * (M.a - M.d) = 0 := by linear_combination hd - ha
            exact (mul_eq_zero.mp hdiff).resolve_right had_ne
      · rw [hn] at hch
        have hb := congrArg Mat2.b hch
        have hc := congrArg Mat2.c hch
        have ha := congrArg Mat2.a hch
        have hd := congrArg Mat2.d hch
        dsimp [Mat2.neg, Mat2.sub, Mat2.smul, Mat2.one] at hb hc ha hd
        by_cases hb0 : M.b ≠ 0
        · exact (mul_eq_zero.mp (by linear_combination -hb)).resolve_right hb0
        · rw [not_ne_iff] at hb0
          by_cases hc0 : M.c ≠ 0
          · exact (mul_eq_zero.mp (by linear_combination -hc)).resolve_right hc0
          · rw [not_ne_iff] at hc0
            have had_ne : M.a - M.d ≠ 0 := fun h ↦
              hscalar ⟨hb0, hc0, sub_eq_zero.mp h⟩
            have hdiff : k * (M.a - M.d) = 0 := by linear_combination hd - ha
            exact (mul_eq_zero.mp hdiff).resolve_right had_ne
    have hfac : ((M.tr - 2) * (M.tr + 2)) * ((M.tr - 2) * (M.tr + 2)) = 0 := by
      dsimp [k] at hk0
      linear_combination hk0 - (M.tr ^ 2 - 3) * hchar
    have hprod : (M.tr - 2) * (M.tr + 2) = 0 := (mul_eq_zero.mp hfac).elim id id
    rcases mul_eq_zero.mp hprod with hm | hp
    · left; exact sub_eq_zero.mp hm
    · right; exact eq_neg_iff_add_eq_zero.mpr hp

/-- **Universal Characteristic-`5` `SL₂(F)` Unipotent Level-1 Commutation Theorem:**
Over *any* integral domain `F` (`[CommRing F] [NoZeroDivisors F]`, finite or infinite) of
characteristic `5` (`(5 : F) = 0`), if `A ∈ SL₂(F)` satisfies just the three Level-1 projective
fifth-power laws `A^5 = ±I`, `(A U⁻¹)^5 = ±I`, and `(A U⁻²)^5 = ±I` against
`U = [[1, 1], [0, 1]]`, then `A` and `U` commute (`Mat2.mul A U = Mat2.mul U A`). -/
theorem char5_sl2_unipotent_level1_commute {F : Type u} [CommRing F] [NoZeroDivisors F]
    (hchar : (5 : F) = 0) (A : Mat2 F) (hdet : A.det = 1)
    (h0 : A.pow 5 = Mat2.one ∨ A.pow 5 = Mat2.neg Mat2.one)
    (h1 : (Mat2.mul A (Mat2.unip (-1))).pow 5 = Mat2.one ∨
          (Mat2.mul A (Mat2.unip (-1))).pow 5 = Mat2.neg Mat2.one)
    (h2 : (Mat2.mul A (Mat2.unip (-2))).pow 5 = Mat2.one ∨
          (Mat2.mul A (Mat2.unip (-2))).pow 5 = Mat2.neg Mat2.one) :
    Mat2.mul A (Mat2.unip 1) = Mat2.mul (Mat2.unip 1) A := by
  have hdA : A.a * A.d - A.b * A.c = 1 := hdet
  have hdet1 : (Mat2.mul A (Mat2.unip (-1))).det = 1 := by
    dsimp [Mat2.det, Mat2.mul, Mat2.unip]
    linear_combination hdA
  have hdet2 : (Mat2.mul A (Mat2.unip (-2))).det = 1 := by
    dsimp [Mat2.det, Mat2.mul, Mat2.unip]
    linear_combination hdA
  -- First note: in every branch of char5_trace_of_pow5_pm_one, M.tr = 2 or M.tr = -2!
  have htr_pm2 {M : Mat2 F} (hd : M.det = 1)
      (hm5 : M.pow 5 = Mat2.one ∨ M.pow 5 = Mat2.neg Mat2.one) :
      M.tr = 2 ∨ M.tr = -2 := by
    rcases char5_trace_of_pow5_pm_one hchar hd hm5 with rfl | rfl | ht2 | htm2
    · left; dsimp [Mat2.tr, Mat2.one]; norm_num
    · right; dsimp [Mat2.tr, Mat2.neg, Mat2.one]; ring
    · left; exact ht2
    · right; exact htm2
  have ht0 := htr_pm2 hdet h0
  have ht1 := htr_pm2 hdet1 h1
  have ht2 := htr_pm2 hdet2 h2
  have htr1_eq : (Mat2.mul A (Mat2.unip (-1))).tr = A.tr - A.c := by
    dsimp [Mat2.tr, Mat2.mul, Mat2.unip]; ring
  have htr2_eq : (Mat2.mul A (Mat2.unip (-2))).tr = A.tr - 2 * A.c := by
    dsimp [Mat2.tr, Mat2.mul, Mat2.unip]; ring
  rw [htr1_eq] at ht1
  rw [htr2_eq] at ht2
  -- Pigeonhole across the three traces (A.tr, A.tr - A.c, A.tr - 2 * A.c) ∈ {2, -2} forces A.c = 0
  have hc0 : A.c = 0 := by
    rcases ht0 with h0p | h0n <;> rcases ht1 with h1p | h1n
    · linear_combination h0p - h1p
    · rcases ht2 with h2p | h2n
      · have h2c : 2 * A.c = 0 := by linear_combination h0p - h2p
        linear_combination 3 * h2c - A.c * hchar
      · linear_combination h1n - h2n
    · rcases ht2 with h2p | h2n
      · linear_combination h1p - h2p
      · have h2c : 2 * A.c = 0 := by linear_combination h0n - h2n
        linear_combination 3 * h2c - A.c * hchar
    · linear_combination h0n - h1n
  -- With A.c = 0, A.a * A.d = 1 and A.a + A.d = ±2 force (A.a ∓ 1)^2 = 0, so A.a = A.d!
  have had_prod : A.a * A.d = 1 := by
    have hd : A.a * A.d - A.b * A.c = 1 := hdA
    rw [hc0, mul_zero, sub_zero] at hd
    exact hd
  have had_eq : A.a = A.d := by
    rcases ht0 with hp | hn
    · dsimp [Mat2.tr] at hp
      have hsq : (A.a - 1) * (A.a - 1) = 0 := by linear_combination A.a * hp - had_prod
      have ha1 : A.a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
      have hd1 : A.d = 1 := by linear_combination hp - ha1
      exact ha1.trans hd1.symm
    · dsimp [Mat2.tr] at hn
      have hsq : (A.a + 1) * (A.a + 1) = 0 := by linear_combination A.a * hn - had_prod
      have ham1 : A.a = -1 := eq_neg_iff_add_eq_zero.mpr ((mul_eq_zero.mp hsq).elim id id)
      have hdm1 : A.d = -1 := by linear_combination hn - ham1
      exact ham1.trans hdm1.symm
  ext <;> dsimp [Mat2.mul, Mat2.unip] <;> simp only [hc0, had_eq] <;> ring

/-- **Universal Non-Characteristic-`5` `SL₂(F)` Diagonal Level-1 Commutation Theorem:**
Over *any* nontrivial integral domain `F` with `(5 : F) ≠ 0` (including characteristics `2`, `3`,
and `0`) and any primitive `5`th root of unity `ζ : F` (`ζ ^ 5 = 1`, `ζ ≠ 1`), if `A ∈ SL₂(F)`
satisfies the five Level-1 projective fifth-power laws `(A U⁻ᵏ)^5 = ±I` (`k = 0..4`) against
`U = diag(ζ, ζ^4)`, then `A` and `U` commute (`Mat2.mul A U = Mat2.mul U A`). -/
theorem nonchar5_sl2_diag_level1_commute {F : Type u} [CommRing F] [NoZeroDivisors F]
    [Nontrivial F] (hchar : (5 : F) ≠ 0) {ζ : F} (hζ5 : ζ ^ 5 = 1) (hζ1 : ζ ≠ 1)
    (A : Mat2 F) (hdet : A.det = 1)
    (hpow : ∀ k : Fin 5,
      (A.mul (Mat2.diag (ζ ^ (5 - k.val)) (ζ ^ k.val))).pow 5 = Mat2.one ∨
      (A.mul (Mat2.diag (ζ ^ (5 - k.val)) (ζ ^ k.val))).pow 5 = Mat2.neg Mat2.one) :
    A.mul (Mat2.diag ζ (ζ ^ 4)) = (Mat2.diag ζ (ζ ^ 4)).mul A := by
  have hζ0 : ζ ≠ 0 := by
    intro hz
    simp [hz] at hζ5
  have hpow_ne0 : ∀ n : ℕ, ζ ^ n ≠ 0 := fun n ↦ pow_ne_zero n hζ0
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
      linear_combination hζ5
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ1)
  have hbc0 : A.b = 0 ∧ A.c = 0 := by
    by_contra hnot
    have hpoly : ∀ k : Fin 5,
        let r := ζ ^ (2 * k.val)
        (A.a + A.d * r) ^ 4 - 3 * r * (A.a + A.d * r) ^ 2 + r ^ 2 = 0 := by
      intro k
      let M := A.mul (Mat2.diag (ζ ^ (5 - k.val)) (ζ ^ k.val))
      have hdetM : M.det = 1 := by
        have hzk : ζ ^ (5 - k.val) * ζ ^ k.val = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt k.isLt), hζ5]
        have hdA : A.a * A.d - A.b * A.c = 1 := hdet
        dsimp [M, Mat2.det, Mat2.mul, Mat2.diag]
        linear_combination hdA * (ζ ^ (5 - k.val) * ζ ^ k.val) + hzk
      have hch := mat2_pow5_cayley_hamilton M hdetM
      have htk : M.tr ^ 4 - 3 * M.tr ^ 2 + 1 = 0 := by
        have hMb : M.b = A.b * ζ ^ k.val := by
          dsimp [M, Mat2.mul, Mat2.diag]; ring
        have hMc : M.c = A.c * ζ ^ (5 - k.val) := by
          dsimp [M, Mat2.mul, Mat2.diag]; ring
        have hne : M.b ≠ 0 ∨ M.c ≠ 0 := by
          by_cases hb : A.b = 0
          · right
            have hc : A.c ≠ 0 := fun hc ↦ hnot ⟨hb, hc⟩
            rw [hMc]
            exact mul_ne_zero hc (hpow_ne0 _)
          · left
            rw [hMb]
            exact mul_ne_zero hb (hpow_ne0 _)
        rcases hpow k with hp | hn
        · rw [hp] at hch
          rcases hne with hmb | hmc
          · have hb := congrArg Mat2.b hch
            dsimp [Mat2.sub, Mat2.smul, Mat2.one] at hb
            exact (mul_eq_zero.mp (by linear_combination -hb)).resolve_right hmb
          · have hc := congrArg Mat2.c hch
            dsimp [Mat2.sub, Mat2.smul, Mat2.one] at hc
            exact (mul_eq_zero.mp (by linear_combination -hc)).resolve_right hmc
        · rw [hn] at hch
          rcases hne with hmb | hmc
          · have hb := congrArg Mat2.b hch
            dsimp [Mat2.neg, Mat2.sub, Mat2.smul, Mat2.one] at hb
            exact (mul_eq_zero.mp (by linear_combination -hb)).resolve_right hmb
          · have hc := congrArg Mat2.c hch
            dsimp [Mat2.neg, Mat2.sub, Mat2.smul, Mat2.one] at hc
            exact (mul_eq_zero.mp (by linear_combination -hc)).resolve_right hmc
      have htr_mul : M.tr * ζ ^ k.val = A.a + A.d * ζ ^ (2 * k.val) := by
        have hzk : ζ ^ (5 - k.val) * ζ ^ k.val = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt k.isLt), hζ5]
        have h2k : ζ ^ k.val * ζ ^ k.val = ζ ^ (2 * k.val) := by
          rw [← pow_add, two_mul]
        dsimp [M, Mat2.tr, Mat2.mul, Mat2.diag]
        linear_combination A.a * hzk + A.d * h2k
      dsimp only
      have hzk2 : (ζ ^ k.val) ^ 2 = ζ ^ (2 * k.val) := by
        rw [← pow_mul, mul_comm]
      rw [← htr_mul, ← hzk2]
      linear_combination (ζ ^ k.val) ^ 4 * htk
    have hpow_mod (k : Fin 5) :
        (A.a + A.d * ζ ^ k.val) ^ 4 - 3 * ζ ^ k.val * (A.a + A.d * ζ ^ k.val) ^ 2 +
          (ζ ^ k.val) ^ 2 = 0 := by
      fin_cases k
      · simpa using hpoly 0
      · have h3 : ζ ^ (2 * (3 : Fin 5).val) = ζ := by
          change ζ ^ 6 = ζ
          calc ζ ^ 6 = ζ ^ 5 * ζ := by ring
            _ = 1 * ζ := by rw [hζ5]
            _ = ζ := one_mul ζ
        have h := hpoly 3; dsimp only at h; rw [h3] at h; simpa using h
      · simpa using hpoly 1
      · have h4 : ζ ^ (2 * (4 : Fin 5).val) = ζ ^ 3 := by
          change ζ ^ 8 = ζ ^ 3
          calc ζ ^ 8 = ζ ^ 5 * ζ ^ 3 := by ring
            _ = 1 * ζ ^ 3 := by rw [hζ5]
            _ = ζ ^ 3 := one_mul _
        have h := hpoly 4; dsimp only at h; rw [h4] at h; simpa using h
      · simpa using hpoly 2
    have hq0 : (A.a + A.d) ^ 4 - 3 * (A.a + A.d) ^ 2 + 1 = 0 := by
      simpa using hpow_mod 0
    have hq1 : (A.a + A.d * ζ) ^ 4 - 3 * ζ * (A.a + A.d * ζ) ^ 2 + ζ ^ 2 = 0 := by
      simpa using hpow_mod 1
    have hq2 : (A.a + A.d * ζ ^ 2) ^ 4 - 3 * ζ ^ 2 * (A.a + A.d * ζ ^ 2) ^ 2 +
        (ζ ^ 2) ^ 2 = 0 := by simpa using hpow_mod 2
    have hq3 : (A.a + A.d * ζ ^ 3) ^ 4 - 3 * ζ ^ 3 * (A.a + A.d * ζ ^ 3) ^ 2 +
        (ζ ^ 3) ^ 2 = 0 := by simpa using hpow_mod 3
    have hq4 : (A.a + A.d * ζ ^ 4) ^ 4 - 3 * ζ ^ 4 * (A.a + A.d * ζ ^ 4) ^ 2 +
        (ζ ^ 4) ^ 2 = 0 := by simpa using hpow_mod 4
    have hsum1 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := hsum
    have hsum2 : 1 + ζ ^ 2 + ζ ^ 4 + ζ ^ 6 + ζ ^ 8 = 0 := by
      linear_combination hsum + (ζ + ζ ^ 3) * hζ5
    have hsum3 : 1 + ζ ^ 3 + ζ ^ 6 + ζ ^ 9 + ζ ^ 12 = 0 := by
      linear_combination hsum + (ζ + ζ ^ 4 + ζ ^ 7 + ζ ^ 2) * hζ5
    have hsum4 : 1 + ζ ^ 4 + ζ ^ 8 + ζ ^ 12 + ζ ^ 16 = 0 := by
      linear_combination hsum + (ζ ^ 3 + ζ ^ 7 + ζ ^ 2 + ζ ^ 11 + ζ ^ 6 + ζ) * hζ5
    have hx4 : 5 * A.a ^ 4 = 0 := by
      linear_combination hq0 + hq1 + hq2 + hq3 + hq4 -
        (4 * A.a ^ 3 * A.d - 3 * A.a ^ 2) * hsum1 -
        (6 * A.a ^ 2 * A.d ^ 2 - 6 * A.a * A.d + 1) * hsum2 -
        (4 * A.a * A.d ^ 3 - 3 * A.d ^ 2) * hsum3 -
        A.d ^ 4 * hsum4
    have ha0 : A.a = 0 := by
      have hx4_0 : A.a ^ 4 = 0 := (mul_eq_zero.mp hx4).resolve_left hchar
      have h1 : (A.a ^ 2) * (A.a ^ 2) = 0 := by linear_combination hx4_0
      have ha2 : A.a * A.a = 0 := by
        have h2 := (mul_eq_zero.mp h1).elim id id
        linear_combination h2
      exact (mul_eq_zero.mp ha2).elim id id
    have hd0 : A.d = 0 := by
      have h5w : 5 * A.d ^ 4 = 0 := by
        linear_combination hq0 + ζ * hq1 + ζ ^ 2 * hq2 + ζ ^ 3 * hq3 + ζ ^ 4 * hq4 -
          A.a ^ 4 * hsum1 -
          (4 * A.a ^ 3 * A.d - 3 * A.a ^ 2) * hsum2 -
          (6 * A.a ^ 2 * A.d ^ 2 - 6 * A.a * A.d + 1) * hsum3 -
          (4 * A.a * A.d ^ 3 - 3 * A.d ^ 2) * hsum4 -
          A.d ^ 4 * ((ζ ^ 15 + ζ ^ 10 + ζ ^ 5 + 1) + (ζ ^ 10 + ζ ^ 5 + 1) +
            (ζ ^ 5 + 1) + 1) * hζ5
      have hw4_0 : A.d ^ 4 = 0 := (mul_eq_zero.mp h5w).resolve_left hchar
      have h1 : (A.d ^ 2) * (A.d ^ 2) = 0 := by linear_combination hw4_0
      have hd2 : A.d * A.d = 0 := by
        have h2 := (mul_eq_zero.mp h1).elim id id
        linear_combination h2
      exact (mul_eq_zero.mp hd2).elim id id
    rw [ha0, hd0] at hq0
    have h10 : (1 : F) = 0 := by linear_combination hq0
    exact one_ne_zero h10
  rcases hbc0 with ⟨hb0, hc0⟩
  ext <;> dsimp [Mat2.mul, Mat2.diag] <;> simp only [hb0, hc0] <;> ring

/-- Double 5-cycle `u = (0 4 3 2 1)(5 9 8 7 6) ∈ A₁₅`. -/
def a15U : Equiv.Perm (Fin 15) where
  toFun := ![4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 10, 11, 12, 13, 14]
  invFun := ![1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14]
  left_inv i := by revert i; decide +kernel
  right_inv i := by revert i; decide +kernel

/-- Triple 5-cycle `a₀ = (0 10 9 1 5)(2 11 7 3 8)(4 14 13 12 6) ∈ A₁₅` generating `A₁₅` with
`a15U`. -/
def a15A0 : Equiv.Perm (Fin 15) where
  toFun := ![10, 5, 11, 8, 14, 0, 4, 3, 2, 1, 9, 7, 6, 12, 13]
  invFun := ![5, 9, 8, 7, 6, 1, 12, 11, 3, 10, 0, 2, 13, 14, 4]
  left_inv i := by revert i; decide +kernel
  right_inv i := by revert i; decide +kernel

/-- **Minimum-Degree `A₁₅` Level-1 Noncommuting Witness & `tw1` / `tw2` Obstruction:**
`(a15U, a15A0)` lies in `A₁₅` (`sign = 1`), satisfies all six Level-1 fifth-power laws
`u^5 = a₀^5 = (a₀ * (u^k)⁻¹)^5 = 1` (`k = 1..4`) with `¬ Commute a₀ (cj a₀ u)` (showing sharpness
of the `n ≤ 14` alternating-group Level-1 vanishing at exact degree `15`), and is killed by
`TwistTest` for all four offsets `k ∈ {1, -1, 2, -2}`. -/
theorem a15_level1_sharpness_and_tw2_obstruction :
    Equiv.Perm.sign a15U = 1 ∧
      Equiv.Perm.sign a15A0 = 1 ∧
      a15U ^ 5 = 1 ∧
      a15A0 ^ 5 = 1 ∧
      (a15A0 * a15U⁻¹) ^ 5 = 1 ∧
      (a15A0 * (a15U ^ 2)⁻¹) ^ 5 = 1 ∧
      (a15A0 * (a15U ^ 3)⁻¹) ^ 5 = 1 ∧
      (a15A0 * (a15U ^ 4)⁻¹) ^ 5 = 1 ∧
      ¬ Commute a15A0 (cj a15A0 a15U) ∧
      ¬ TwistTest a15A0 a15U 1 ∧
      ¬ TwistTest a15A0 a15U (-1) ∧
      ¬ TwistTest a15A0 a15U 2 ∧
      ¬ TwistTest a15A0 a15U (-2) := by
  unfold TwistTest Commute SemiconjBy
  decide +kernel

end LinearAndPermObstructions

#print axioms model3125_card
#print axioms model3125_natCard
#print axioms model3125_five
#print axioms model3125_commute_adj
#print axioms model3125_twistTest
#print axioms model3125_generated
#print axioms twistSub_card_le_25
#print axioms model3125_twistSub_card
#print axioms model3125_twistSub_index
#print axioms twistGroup_five
#print axioms twistGroup_generated
#print axioms twistGroup_twistTest
#print axioms twistGroup_lift_spec
#print axioms twistGroup_toModel_surjective
#print axioms twistGroup_quotient_K_card_eq_3125
#print axioms twistGroup_quotient_K_equiv
#print axioms twistGroup_K_eq_toModel_ker
#print axioms twistGroup_K_fg_and_perfect
#print axioms twistGroup_K_profinite_trivial
#print axioms twistGroup_finiteness_equiv
#print axioms free_infinite_of_twistGroup_infinite
#print axioms class_two_row_commute
#print axioms mat2_pow5_cayley_hamilton
#print axioms char5_sl2_unipotent_level1_commute
#print axioms nonchar5_sl2_diag_level1_commute
#print axioms a15_level1_sharpness_and_tw2_obstruction

end Burnside5.Burnside.TwistTwoResidualAndQuotients
