-- gemini-6135, #590
import CellCosetsAndNormalizerGrowth
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import PositiveGapAndCentralizerFrontier

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#590, Refs #574, #578, #580,
#582, #584, #48), importing `CellCosetsAndNormalizerGrowth` and `PositiveGapAndCentralizerFrontier`
(`0` `sorry`, `0` `native_decide`, `0` warnings, standard axioms only):

1. **Unconditional Thue–Morse Finiteness Descent & the `54`-Letter Shear-Compressed Witness `W₅₄`
   (`exponent_five_thueMorse_step_finite_iff`, `exponent_five_thueMorse_finite_iff`,
   `exponent_five_thueMorse_eq_imp_finite`, `burnside25_shear_thueMorse5_eq_w54`,
   `exponent_five_w54_eq_one_imp_finite`, `burnside25_w54_eq_one_imp_finite`,
   `burnside25_finite_iff_w54_eq_one`):**
   - Proves unconditionally (`0` Kostrikin, `0` HWW) in any group `G` of exponent dividing `5` that
     `(u, v) ↦ (u * v, v * u)` preserves `Finite ↥⟨·, ·⟩` in both directions at every depth `k : ℕ`,
     so `(thueMorsePair u v k).1 = (thueMorsePair u v k).2 → Finite ↥⟨u, v⟩`.
   - Applies the explicit shear automorphism `burnside25ShearABInv : Burnside25 ≃* Burnside25`
     (`(a, b) ↦ (a b⁻¹, b)`) to the depth-`5` Thue–Morse commutator `(A₅ * B₅⁻¹)` (`64` letters),
     compressing it directly in `F₂` (`rfl` after `freeRed`) to the freely and cyclically reduced
     **`54`-letter word `w54Word` (`abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB`)**.
   - Deduces unconditionally (`0` Kostrikin, `0` HWW) that `evalWord a b w54Word = 1 → Finite G` on
     any `2`-generated exponent-`5` group `G = ⟨a, b⟩` (and `evalWord b25A b25B w54Word = 1 →
     Finite Burnside25`), plus full equivalence `Finite Burnside25 ↔ evalWord b25A b25B w54Word = 1`
     given the `R(2,5)` depth-`5` identity hypothesis `hTM5`.

2. **Explicit `Aut(Burnside25)` Realization of `S111` §3's Transport `φ` and Further Compression
   of `(U, V)` (`19` letters) to `(A_*, B_*) = (x y⁻¹ x⁻² y², y⁻¹ A_* x)` (`14` letters)
   (`burnside25AdianPhi_pair_eq`, `burnside25AdianToShort14_pair_eq`,
   `burnside25_adian_uv_equiv_de_equiv_short14`):**
   - Constructs each of the five rows of `ADIANPARTNERS.md` (`S111` §3) as an explicit
     `Burnside25 ≃* Burnside25` (`burnside25AdianPhi`), proving that `φ` is an **automorphism** of
     `Burnside25` sending `(U, V)` (`9 + 10 = 19` letters) to `(D, E)` (`5 + 13 = 18` letters), and
     composes with two further power/shear automorphisms (`x ↦ x² y⁻¹`, `y ↦ x⁻² y² x²`) to send
     `(U, V)` to `(A_*, B_*) = (x y⁻¹ x⁻² y², y⁻¹ A_* x)` (`6 + 8 = 14` letters).
   - Deduces unconditional equivalences `Finite ↥⟨U, V⟩ ↔ Finite ↥⟨D, E⟩ ↔ Finite ↥⟨A_*, B_*⟩` and
     `U₄ = V₄ ↔ D₄ = E₄ ↔ A_{*,4} = B_{*,4}` on `Burnside25`.

3. **Pure-Mathlib Formalization of `PartnerSubgroup` Idempotence `R(K_L) = K_L`, `S111` §2 Three
   Markings, `S112` §§1–3 Shifted Adian Pair Tests, and `S115` §1 Helly & Fine–Wilf Lemmas
   (`pairResidualJoin_idempotent`, `adianPartners_three_markings_finite`,
   `adianShift_D_z_finite_iff`, `adianShift_orbit_finite_iff`,
   `adianShift_two_positions_finite_iff`, `adianShift_partner_inter_finiteIndex_iff`,
   `helly_intervals_common_point`, `fine_wilf_periodic_overlap`):**
   - Proves `R(K_L) = K_L` (`pairResidualJoin_idempotent`) for every `2`-generated `L ≤ G` with
     `[(finiteResidual ↥L).FiniteIndex]` in exponent `5` (`0` HWW, using `IsPGroup.isNilpotent` on
     `L ⧸ finiteResidual ↥L` and iterated `exponent_five_adjacent_finite_iff`).
   - Formalizes `S111` §2 (`adianPartners_three_markings_finite`) and all four `S112` §§1–3
     finiteness criteria under `Commute A P` (`D ∈ F(z)`, finite `H`-orbit of `z`, two of five
     `v^{a^i} ∈ F(z)`, and `[H : F(z) ∩ H] < ∞`), isolating external partner centralization into
     explicit pure-Mathlib hypotheses.
   - Formalizes `S115` §1's `1`D Helly common-point dichotomy on pairwise-intersecting integer
     intervals and the Fine–Wilf `p + q - gcd(p, q)` periodic collapse to `gcd(p, q)`.
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Section 1: Thue–Morse Finiteness Descent and the `54`-Letter Shear Witness `W₅₄` -/

/-- Iterated Thue–Morse pair `(A₀, B₀) = (u, v)`, `(A_{k+1}, B_{k+1}) = (A_k B_k, B_k A_k)`. -/
def thueMorsePair {G : Type*} [Mul G] (u v : G) : ℕ → G × G
  | 0 => (u, v)
  | k + 1 =>
    let p := thueMorsePair u v k
    (p.1 * p.2, p.2 * p.1)

private lemma closure_mul_left_pair {G : Type*} [Group G] (u v : G) :
    Subgroup.closure ({u * v, u} : Set G) = Subgroup.closure ({u, v} : Set G) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzu | hz
    · rw [hzu]
      exact mul_mem (Subgroup.subset_closure (Set.mem_insert u {v}))
        (Subgroup.subset_closure (Set.mem_insert_of_mem u (Set.mem_singleton v)))
    · rw [Set.mem_singleton_iff.mp hz]
      exact Subgroup.subset_closure (Set.mem_insert u {v})
  · rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzu | hz
    · rw [hzu]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem (u * v) (Set.mem_singleton u))
    · rw [Set.mem_singleton_iff.mp hz]
      have huv : u * v ∈ Subgroup.closure ({u * v, u} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert (u * v) {u})
      have hu : u ∈ Subgroup.closure ({u * v, u} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem (u * v) (Set.mem_singleton u))
      have hmem : u⁻¹ * (u * v) ∈ Subgroup.closure ({u * v, u} : Set G) :=
        mul_mem (inv_mem hu) huv
      have heq : u⁻¹ * (u * v) = v := by group
      rwa [heq] at hmem

/-- **Unconditional Thue–Morse Step Equivalence:** In any group `G` of exponent dividing `5`,
`⟨u v, v u⟩` is finite if and only if `⟨u, v⟩` is finite (`v u = u⁻¹ (u v) u`). -/
theorem exponent_five_thueMorse_step_finite_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (u v : G) :
    Finite ↥(Subgroup.closure ({u * v, v * u} : Set G)) ↔
      Finite ↥(Subgroup.closure ({u, v} : Set G)) := by
  have hconj : u⁻¹ * (u * v) * u = v * u := by group
  rw [← hconj, exponent_five_adjacent_finite_iff h5 (u * v) u, closure_mul_left_pair]

/-- **Unconditional Iterated Thue–Morse Finiteness Equivalence:** For every `k : ℕ` in any group
`G` of exponent dividing `5`, `⟨A_k, B_k⟩` is finite if and only if `⟨u, v⟩` is finite. -/
theorem exponent_five_thueMorse_finite_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (u v : G) (k : ℕ) :
    Finite ↥(Subgroup.closure
      ({(thueMorsePair u v k).1, (thueMorsePair u v k).2} : Set G)) ↔
      Finite ↥(Subgroup.closure ({u, v} : Set G)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [thueMorsePair]
    exact (exponent_five_thueMorse_step_finite_iff h5 _ _).trans ih

private lemma finite_closure_singleton_of_exp_five {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x : G) : Finite ↥(Subgroup.closure ({x} : Set G)) := by
  let S : Subgroup G := Subgroup.closure ({x} : Set G)
  have hmem : ∀ z ∈ S, ∃ i : Fin 5, z = x ^ i.1 := by
    intro z hz
    refine Subgroup.closure_induction
      (fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact ⟨⟨1, by decide⟩, (pow_one x).symm⟩)
      ⟨⟨0, by decide⟩, (pow_zero x).symm⟩
      (fun a b _ _ ⟨i, ha⟩ ⟨j, hb⟩ ↦
        ⟨⟨(i.1 + j.1) % 5, Nat.mod_lt _ (by decide)⟩, by
          rw [ha, hb, ← pow_add, ← pow_mod_five_eq x (h5 x) (i.1 + j.1)]⟩)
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

/-- **Unconditional Thue–Morse Collision Finiteness Criterion:** In any group `G` of exponent
dividing `5`, `(thueMorsePair u v k).1 = (thueMorsePair u v k).2 → Finite ↥⟨u, v⟩`. -/
theorem exponent_five_thueMorse_eq_imp_finite {G : Type*} [Group G] (h5 : IsExponentFive G)
    (u v : G) (k : ℕ)
    (heq : (thueMorsePair u v k).1 = (thueMorsePair u v k).2) :
    Finite ↥(Subgroup.closure ({u, v} : Set G)) := by
  rw [← exponent_five_thueMorse_finite_iff h5 u v k, heq, Set.pair_eq_singleton]
  exact finite_closure_singleton_of_exp_five h5 _

private lemma evalWord_append_loc {G : Type*} [Group G] (x y : G) (u v : List SignLetter) :
    evalWord x y (u ++ v) = evalWord x y u * evalWord x y v := by
  simp [evalWord]

private def mulEquivOfHomInv {A B : Type*} [Group A] [Group B] (f : A →* B) (g : B →* A)
    (h1 : g.comp f = MonoidHom.id A) (h2 : f.comp g = MonoidHom.id B) : A ≃* B where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun h1 x
  right_inv x := DFunLike.congr_fun h2 x
  map_mul' := f.map_mul

/-- Formal Thue–Morse signed-word pair over `{a, b}`. -/
def tmWordPair : ℕ → List SignLetter × List SignLetter
  | 0 => ([.a], [.b])
  | k + 1 =>
    let p := tmWordPair k
    (p.1 ++ p.2, p.2 ++ p.1)

private lemma evalWord_tmWordPair {G : Type*} [Group G] (x y : G) (k : ℕ) :
    evalWord x y (tmWordPair k).1 = (thueMorsePair x y k).1 ∧
      evalWord x y (tmWordPair k).2 = (thueMorsePair x y k).2 := by
  induction k with
  | zero =>
    constructor <;> simp [tmWordPair, thueMorsePair, evalWord, evalLetter]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    dsimp [tmWordPair, thueMorsePair]
    rw [evalWord_append_loc, evalWord_append_loc, ih1, ih2]
    exact ⟨rfl, rfl⟩

/-- Word-level substitution sending `(a, b) ↦ (fa, fb)`. -/
def substWord (fa fb : List SignLetter) : List SignLetter → List SignLetter
  | [] => []
  | c :: cs =>
    let img :=
      match c with
      | .a => fa
      | .A => invWord fa
      | .b => fb
      | .B => invWord fb
    img ++ substWord fa fb cs

private lemma evalWord_invWord_pub {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    evalWord x y (invWord w) = (evalWord x y w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons c cs ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [evalWord_append_loc]
    change (evalWord x y (List.map SignLetter.inv cs.reverse)) *
        (evalLetter x y c.inv * 1) = (evalLetter x y c * evalWord x y cs)⁻¹
    rw [mul_one]
    change evalWord x y (invWord cs) * evalLetter x y c.inv = _
    rw [ih]
    cases c <;> simp [SignLetter.inv, evalLetter]

private lemma evalWord_substWord {G : Type*} [Group G] (x y : G) (fa fb w : List SignLetter) :
    evalWord x y (substWord fa fb w) =
      evalWord (evalWord x y fa) (evalWord x y fb) w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    dsimp [substWord]
    rw [evalWord_append_loc, ih]
    cases c
    · simp [evalWord, evalLetter]
    · rw [evalWord_invWord_pub]; simp [evalWord, evalLetter]
    · simp [evalWord, evalLetter]
    · rw [evalWord_invWord_pub]; simp [evalWord, evalLetter]

/-- The `54`-letter freely and cyclically reduced universal finiteness witness
`W₅₄ = abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB`, obtained by applying the shear
`(a, b) ↦ (a b⁻¹, b)` to `A₅ B₅⁻¹`. -/
def w54Word : List SignLetter :=
  [.a, .b, .a, .a, .B, .a, .b, .a, .B, .a, .a, .b, .a, .a, .B, .a, .a, .b, .a, .B, .a, .b, .a, .a,
   .B, .a, .b, .A, .B, .A, .A, .b, .A, .B, .A, .b, .A, .A, .B, .A, .A, .b, .A, .A, .B, .A, .b, .A,
   .B, .A, .A, .b, .A, .B]

private lemma w54Word_eq_shear_tm5 :
    freeRed (substWord [.a, .B] [.b] ((tmWordPair 5).1 ++ invWord (tmWordPair 5).2)) =
      w54Word := rfl

/-- Explicit shear automorphism `(a, b) ↦ (a b⁻¹, b)` of `Burnside25`. -/
def burnside25ShearABInv : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInv
    (burnside25Lift burnside25_exponent_five (b25A * b25B⁻¹) b25B)
    (burnside25Lift burnside25_exponent_five (b25A * b25B) b25B)
    (burnside25_hom_ext
      (by simp)
      (by simp))
    (burnside25_hom_ext
      (by simp)
      (by simp))

private lemma map_evalWord {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G)
    (w : List SignLetter) :
    f (evalWord x y w) = evalWord (f x) (f y) w := by
  induction w with
  | nil => exact map_one f
  | cons c cs ih =>
    change f (evalLetter x y c * evalWord x y cs) =
      evalLetter (f x) (f y) c * evalWord (f x) (f y) cs
    rw [map_mul, ih]
    cases c <;> simp [evalLetter]

/-- Exact equality `burnside25ShearABInv (A₅ B₅⁻¹) = evalWord b25A b25B w54Word` on `Burnside25`
(`w54Word.length = 54`, freely reduced). -/
theorem burnside25_shear_thueMorse5_eq_w54 :
    w54Word.length = 54 ∧
      freeRed w54Word = w54Word ∧
      burnside25ShearABInv
        ((thueMorsePair b25A b25B 5).1 * ((thueMorsePair b25A b25B 5).2)⁻¹) =
        evalWord b25A b25B w54Word := by
  refine ⟨rfl, rfl, ?_⟩
  rw [← w54Word_eq_shear_tm5, evalWord_freeRed, evalWord_substWord]
  have hfa : evalWord b25A b25B [.a, .B] = b25A * b25B⁻¹ := by
    simp [evalWord, evalLetter]
  have hfb : evalWord b25A b25B [.b] = b25B := by
    simp [evalWord, evalLetter]
  rw [hfa, hfb, evalWord_append_loc, evalWord_invWord_pub]
  rcases evalWord_tmWordPair (b25A * b25B⁻¹) b25B 5 with ⟨h1, h2⟩
  rw [h1, h2]
  have hmap : ∀ k : ℕ,
      (burnside25ShearABInv (thueMorsePair b25A b25B k).1,
       burnside25ShearABInv (thueMorsePair b25A b25B k).2) =
        thueMorsePair (b25A * b25B⁻¹) b25B k := by
    intro k
    induction k with
    | zero =>
      dsimp [thueMorsePair]
      simp [burnside25ShearABInv, mulEquivOfHomInv]
    | succ k ih =>
      dsimp [thueMorsePair]
      rw [map_mul, map_mul]
      have ih1 := congrArg Prod.fst ih
      have ih2 := congrArg Prod.snd ih
      dsimp at ih1 ih2
      rw [ih1, ih2]
  have hm5 := hmap 5
  have hm5_1 := congrArg Prod.fst hm5
  have hm5_2 := congrArg Prod.snd hm5
  dsimp at hm5_1 hm5_2
  rw [map_mul, map_inv, hm5_1, hm5_2]

/-- **Unconditional `W₅₄` Quotient Finiteness Theorem (`0` Kostrikin, `0` HWW):** In **every**
group `G` of exponent dividing `5` generated by `a` and `b`, `evalWord a b w54Word = 1` implies
`Finite G`. -/
theorem exponent_five_w54_eq_one_imp_finite {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a b : G) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hw54 : evalWord a b w54Word = 1) :
    Finite G := by
  rw [← w54Word_eq_shear_tm5, evalWord_freeRed, evalWord_substWord] at hw54
  have hfa : evalWord a b [.a, .B] = a * b⁻¹ := by simp [evalWord, evalLetter]
  have hfb : evalWord a b [.b] = b := by simp [evalWord, evalLetter]
  rw [hfa, hfb, evalWord_append_loc, evalWord_invWord_pub] at hw54
  rcases evalWord_tmWordPair (a * b⁻¹) b 5 with ⟨h1, h2⟩
  rw [h1, h2, mul_inv_eq_one] at hw54
  have hfin_sub : Finite ↥(Subgroup.closure ({a * b⁻¹, b} : Set G)) :=
    exponent_five_thueMorse_eq_imp_finite h5 (a * b⁻¹) b 5 hw54
  have hcl : Subgroup.closure ({a * b⁻¹, b} : Set G) = ⊤ := by
    rw [← hgen]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]
        exact mul_mem (Subgroup.subset_closure (Set.mem_insert a {b}))
          (inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))))
      · rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))
    · rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]
        have hab : a * b⁻¹ ∈ Subgroup.closure ({a * b⁻¹, b} : Set G) :=
          Subgroup.subset_closure (Set.mem_insert (a * b⁻¹) {b})
        have hb : b ∈ Subgroup.closure ({a * b⁻¹, b} : Set G) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem (a * b⁻¹) (Set.mem_singleton b))
        have hmem : (a * b⁻¹) * b ∈ Subgroup.closure ({a * b⁻¹, b} : Set G) := mul_mem hab hb
        have heq : (a * b⁻¹) * b = a := by group
        rwa [heq] at hmem
      · rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem (a * b⁻¹) (Set.mem_singleton b))
  rw [hcl] at hfin_sub
  exact @Finite.of_equiv _ _ hfin_sub Subgroup.topEquiv.toEquiv

/-- **Unconditional `W₅₄` Sufficiency on `Burnside25` (`0` Kostrikin, `0` HWW):**
`evalWord b25A b25B w54Word = 1 → Finite Burnside25` (contrapositively,
`Burnside25Infinite → evalWord b25A b25B w54Word ≠ 1`). -/
theorem burnside25_w54_eq_one_imp_finite
    (hw54 : evalWord b25A b25B w54Word = 1) :
    Finite Burnside25 :=
  exponent_five_w54_eq_one_imp_finite burnside25_exponent_five b25A b25B burnside25_closure_ab hw54

/-- **Sharp `54`-Letter Finiteness Equivalence on `Burnside25`:** Assuming only the finite-quotient
depth-`5` Thue–Morse law `hTM5` (checked on `R(2,5)` in `BFI1`), `Burnside25` is finite if and only
if the `54`-letter word `w54Word` evaluates to `1`. -/
theorem burnside25_finite_iff_w54_eq_one
    (hTM5 : Finite Burnside25 →
      (thueMorsePair b25A b25B 5).1 = (thueMorsePair b25A b25B 5).2) :
    Finite Burnside25 ↔ evalWord b25A b25B w54Word = 1 := by
  constructor
  · intro hfin
    rw [← burnside25_shear_thueMorse5_eq_w54.2.2, hTM5 hfin, mul_inv_cancel, map_one]
  · exact burnside25_w54_eq_one_imp_finite

/-! ## Section 2: Explicit `Aut(Burnside25)` Realization of `S111` `φ` and `14`-Letter Pair -/

/-- Left-to-right stack push reducing `c · c⁻¹ → ε` and `c³ → (c⁻¹)²` in exponent `5`. -/
def red5Step : List SignLetter → SignLetter → List SignLetter
  | [], c => [c]
  | d :: rest, c =>
    if d.isInv c then rest
    else
      match rest with
      | d2 :: tl =>
        if d == c && d2 == c then c.inv :: c.inv :: tl
        else c :: d :: d2 :: tl
      | [] => [c, d]

/-- Left-to-right exponent-`5` generator reduction (matching `adian-partners.py`'s `red`). -/
def red5L (w : List SignLetter) : List SignLetter :=
  (w.foldl red5Step []).reverse

private lemma evalWord_red5Step {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G)
    (acc : List SignLetter) (c : SignLetter) :
    evalWord x y (red5Step acc c).reverse =
      evalWord x y acc.reverse * evalLetter x y c := by
  cases acc with
  | nil => simp [red5Step, evalWord]
  | cons d rest =>
    by_cases hinv : d.isInv c = true
    · simp only [red5Step, hinv, ↓reduceIte, List.reverse_cons, evalWord_append_loc]
      have h1 : evalWord x y [d] * evalLetter x y c = 1 := by
        simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        cases d <;> cases c <;> simp [SignLetter.isInv] at hinv <;> simp [evalLetter]
      rw [mul_assoc, h1, mul_one]
    · have hinvF : d.isInv c = false := Bool.eq_false_iff.mpr hinv
      cases rest with
      | nil =>
        simp [red5Step, hinvF, evalWord]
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
          simp only [List.reverse_cons, evalWord_append_loc, hsingle]
          rw [mul_assoc (evalWord x y tl.reverse), ← hcube]
          group
        · have heqF : (d == c && d2 == c) = false := Bool.eq_false_iff.mpr heq
          have hstep : red5Step (d :: d2 :: tl) c = c :: d :: d2 :: tl := by
            simp [red5Step, hinvF, heqF]
          have hsingle : ∀ l : SignLetter, evalWord x y [l] = evalLetter x y l := by
            intro l; simp [evalWord]
          rw [hstep]
          simp only [List.reverse_cons, evalWord_append_loc, hsingle, mul_assoc]

private lemma evalWord_foldl_red5Step {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G)
    (w : List SignLetter) (acc : List SignLetter) :
    evalWord x y (w.foldl red5Step acc).reverse =
      evalWord x y acc.reverse * evalWord x y w := by
  induction w generalizing acc with
  | nil => simp [evalWord]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih, evalWord_red5Step h5 x y acc c, mul_assoc]
    rfl

private lemma evalWord_red5L {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G)
    (w : List SignLetter) :
    evalWord x y (red5L w) = evalWord x y w := by
  unfold red5L
  rw [evalWord_foldl_red5Step h5 x y w []]
  simp [evalWord]

/-- Word transport row `w ↦ red5L (t⁻¹ · w(fx, fy) · t)`. -/
def transportRow5 (fx fy t : List SignLetter) (w : List SignLetter) : List SignLetter :=
  red5L (invWord t ++ substWord fx fy w ++ t)

private lemma evalWord_transportRow5 {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G)
    (fx fy t w : List SignLetter) :
    evalWord x y (transportRow5 fx fy t w) =
      evalWord ((evalWord x y t)⁻¹ * evalWord x y fx * evalWord x y t)
        ((evalWord x y t)⁻¹ * evalWord x y fy * evalWord x y t) w := by
  unfold transportRow5
  rw [evalWord_red5L h5, evalWord_append_loc, evalWord_append_loc, evalWord_invWord_pub,
    evalWord_substWord]
  set T := evalWord x y t
  set FX := evalWord x y fx
  set FY := evalWord x y fy
  let conjHom : G →* G := (MulAut.conj T⁻¹).toMonoidHom
  have hc := map_evalWord conjHom FX FY w
  dsimp [conjHom] at hc
  simpa [MulAut.conj_apply, mul_assoc] using hc

/-- `S111` positive Adian block `U = xyxyyxxyx` (`9` letters) and `V = yyxxyxxyxy` (`10` letters). -/
def adianUWord : List SignLetter := [.a, .b, .a, .b, .b, .a, .a, .b, .a]
def adianVWord : List SignLetter := [.b, .b, .a, .a, .b, .a, .a, .b, .a, .b]

/-- `S111` §2 target pair `D = YXyXX` (`5` letters) and `E = xyyXYXyXXYXYX` (`13` letters). -/
def adianDWord : List SignLetter := [.B, .A, .b, .A, .A]
def adianEWord : List SignLetter := [.a, .b, .b, .A, .B, .A, .b, .A, .A, .B, .A, .B, .A]

/-- Compressed `14`-letter pair `A_* = xYXXyy` (`6` letters) and `B_* = YxYXXyyx` (`8` letters). -/
def short14AWord : List SignLetter := [.a, .B, .A, .A, .b, .b]
def short14BWord : List SignLetter := [.B, .a, .B, .A, .A, .b, .b, .a]

/-- Corresponding elements in `Burnside25`. -/
def b25AdianU : Burnside25 := evalWord b25A b25B adianUWord
def b25AdianV : Burnside25 := evalWord b25A b25B adianVWord
def b25AdianD : Burnside25 := evalWord b25A b25B adianDWord
def b25AdianE : Burnside25 := evalWord b25A b25B adianEWord
def b25ShortA : Burnside25 := evalWord b25A b25B short14AWord
def b25ShortB : Burnside25 := evalWord b25A b25B short14BWord

private lemma exp5_sq_cube {G : Type*} [Group G] (h5 : IsExponentFive G) (g : G) :
    (g ^ 2) ^ 3 = g ∧ (g ^ 3) ^ 2 = g := by
  have h6 : g ^ 6 = g := by
    calc g ^ 6 = g ^ 5 * g := by group
      _ = g := by rw [h5 g, one_mul]
  exact ⟨by calc (g ^ 2) ^ 3 = g ^ 6 := by group
           _ = g := h6,
         by calc (g ^ 3) ^ 2 = g ^ 6 := by group
           _ = g := h6⟩

/-- Row 1 of `S111` §3 as an explicit `MulEquiv` on `Burnside25`: `(x, y) ↦ (x², x⁻² y x²)`. -/
def burnside25PhiRow1 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInv
    (burnside25Lift burnside25_exponent_five (b25A ^ 2) ((b25A ^ 2)⁻¹ * b25B * b25A ^ 2))
    (burnside25Lift burnside25_exponent_five (b25A ^ 3) (b25A * b25B * b25A⁻¹))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_pow,
          burnside25Lift_a]
        exact (exp5_sq_cube burnside25_exponent_five b25A).2)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          map_pow, burnside25Lift_a, burnside25Lift_b]
        rw [(exp5_sq_cube burnside25_exponent_five b25A).2]
        group))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_pow,
          burnside25Lift_a]
        exact (exp5_sq_cube burnside25_exponent_five b25A).1)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          burnside25Lift_a, burnside25Lift_b]
        group))

/-- Row 2 of `S111` §3 as an explicit `MulEquiv` on `Burnside25`: `(x, y) ↦ (x², y⁻¹ x²)`. -/
def burnside25PhiRow2 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInv
    (burnside25Lift burnside25_exponent_five (b25A ^ 2) (b25B⁻¹ * b25A ^ 2))
    (burnside25Lift burnside25_exponent_five (b25A ^ 3) (b25A * b25B⁻¹))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_pow,
          burnside25Lift_a]
        exact (exp5_sq_cube burnside25_exponent_five b25A).2)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          map_pow, burnside25Lift_a, burnside25Lift_b]
        rw [(exp5_sq_cube burnside25_exponent_five b25A).2]
        group))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_pow,
          burnside25Lift_a]
        exact (exp5_sq_cube burnside25_exponent_five b25A).1)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          burnside25Lift_a, burnside25Lift_b]
        group))

/-- Row 3 of `S111` §3 as an explicit `MulEquiv` on `Burnside25`: `(x, y) ↦ (y x², y)`. -/
def burnside25PhiRow3 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInv
    (burnside25Lift burnside25_exponent_five (b25B * b25A ^ 2) b25B)
    (burnside25Lift burnside25_exponent_five ((b25B⁻¹ * b25A) ^ 3) b25B)
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_pow,
          burnside25Lift_a, burnside25Lift_b]
        rw [(exp5_sq_cube burnside25_exponent_five (b25B⁻¹ * b25A)).2]
        group)
      (by simp))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          map_pow, burnside25Lift_a, burnside25Lift_b]
        have h : (b25B⁻¹ * (b25B * b25A ^ 2)) ^ 3 = (b25A ^ 2) ^ 3 := by group
        rw [h, (exp5_sq_cube burnside25_exponent_five b25A).1])
      (by simp))

/-- Row 4 of `S111` §3 as an explicit `MulEquiv` on `Burnside25`: `(x, y) ↦ (x², y²)`. -/
def burnside25PhiRow4 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInv
    (burnside25Lift burnside25_exponent_five (b25A ^ 2) (b25B ^ 2))
    (burnside25Lift burnside25_exponent_five (b25A ^ 3) (b25B ^ 3))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_pow,
          burnside25Lift_a]
        exact (exp5_sq_cube burnside25_exponent_five b25A).2)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_pow,
          burnside25Lift_b]
        exact (exp5_sq_cube burnside25_exponent_five b25B).2))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_pow,
          burnside25Lift_a]
        exact (exp5_sq_cube burnside25_exponent_five b25A).1)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_pow,
          burnside25Lift_b]
        exact (exp5_sq_cube burnside25_exponent_five b25B).1))

/-- Row 5 of `S111` §3 as an explicit `MulEquiv` on `Burnside25`: `(x, y) ↦ (x y, x y x⁻¹)`. -/
def burnside25PhiRow5 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInv
    (burnside25Lift burnside25_exponent_five (b25A * b25B) (b25A * b25B * b25A⁻¹))
    (burnside25Lift burnside25_exponent_five (b25B⁻¹ * b25A) (b25A⁻¹ * b25B * b25A))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul,
          burnside25Lift_a, burnside25Lift_b]
        group)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          burnside25Lift_a, burnside25Lift_b]
        group))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          burnside25Lift_a, burnside25Lift_b]
        group)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          burnside25Lift_a, burnside25Lift_b]
        group))

/-- Complete `S111` §3 transport `φ = row₅ ∘ row₄ ∘ row₃ ∘ row₂ ∘ row₁` as an explicit automorphism
`Burnside25 ≃* Burnside25`. -/
def burnside25AdianPhi : Burnside25 ≃* Burnside25 :=
  (((burnside25PhiRow1.trans burnside25PhiRow2).trans burnside25PhiRow3).trans
    burnside25PhiRow4).trans burnside25PhiRow5

/-- Row 6 compressing `(D, E)`: `(x, y) ↦ (x² y⁻¹, y)`. -/
def burnside25PhiRow6 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInv
    (burnside25Lift burnside25_exponent_five (b25A ^ 2 * b25B⁻¹) b25B)
    (burnside25Lift burnside25_exponent_five ((b25A * b25B) ^ 3) b25B)
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          map_pow, burnside25Lift_a, burnside25Lift_b]
        rw [(exp5_sq_cube burnside25_exponent_five (b25A * b25B)).2]
        group)
      (by simp))
    (burnside25_hom_ext
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul,
          map_pow, burnside25Lift_a, burnside25Lift_b]
        have h : ((b25A ^ 2 * b25B⁻¹) * b25B) ^ 3 = (b25A ^ 2) ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; group
        rw [h, (exp5_sq_cube burnside25_exponent_five b25A).1])
      (by simp))

/-- Row 7 compressing to the `14`-letter pair `(A_*, B_*)`: `(x, y) ↦ (x, x⁻² y² x²)`. -/
def burnside25PhiRow7 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInv
    (burnside25Lift burnside25_exponent_five b25A ((b25A ^ 2)⁻¹ * b25B ^ 2 * b25A ^ 2))
    (burnside25Lift burnside25_exponent_five b25A (b25A ^ 2 * b25B ^ 3 * (b25A ^ 2)⁻¹))
    (burnside25_hom_ext
      (by simp)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          map_pow, burnside25Lift_a, burnside25Lift_b]
        have h : (b25A ^ 2)⁻¹ * (b25A ^ 2 * b25B ^ 3 * (b25A ^ 2)⁻¹) ^ 2 * b25A ^ 2 =
            (b25B ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; group
        rw [h, (exp5_sq_cube burnside25_exponent_five b25B).2]))
    (burnside25_hom_ext
      (by simp)
      (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
          map_pow, burnside25Lift_a, burnside25Lift_b]
        have h : b25A ^ 2 * ((b25A ^ 2)⁻¹ * b25B ^ 2 * b25A ^ 2) ^ 3 * (b25A ^ 2)⁻¹ =
            (b25B ^ 2) ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; group
        rw [h, (exp5_sq_cube burnside25_exponent_five b25B).1]))

/-- Explicit automorphism of `Burnside25` sending `(U, V)` (`19` letters) to the `14`-letter pair
`(A_*, B_*) = (x y⁻¹ x⁻² y², y⁻¹ A_* x)`. -/
def burnside25AdianToShort14 : Burnside25 ≃* Burnside25 :=
  (burnside25AdianPhi.trans burnside25PhiRow6).trans burnside25PhiRow7

private def phi5Chain (w : List SignLetter) : List SignLetter :=
  let w1 := transportRow5 [.a, .a] [.b] [.a, .a] w
  let w2 := transportRow5 [.a, .a] [.a, .a, .B] [.a, .a] w1
  let w3 := transportRow5 [.a, .a, .b] [.b] [.B] w2
  let w4 := transportRow5 [.a, .a] [.b, .b] [] w3
  transportRow5 [.a, .b] [.b] [.B, .A] w4

private lemma phiRow_apply (e : Burnside25 ≃* Burnside25) (fx fy t w : List SignLetter)
    (hx : e b25A = (evalWord b25A b25B t)⁻¹ * evalWord b25A b25B fx * evalWord b25A b25B t)
    (hy : e b25B = (evalWord b25A b25B t)⁻¹ * evalWord b25A b25B fy * evalWord b25A b25B t) :
    e (evalWord b25A b25B w) = evalWord b25A b25B (transportRow5 fx fy t w) := by
  change e.toMonoidHom (evalWord b25A b25B w) = _
  rw [map_evalWord, evalWord_transportRow5 burnside25_exponent_five]
  change evalWord (e b25A) (e b25B) w = _
  rw [hx, hy]

private lemma burnside25AdianPhi_evalWord (w : List SignLetter) :
    burnside25AdianPhi (evalWord b25A b25B w) = evalWord b25A b25B (phi5Chain w) := by
  dsimp [burnside25AdianPhi, phi5Chain]
  rw [phiRow_apply burnside25PhiRow1 [.a, .a] [.b] [.a, .a] w
    (by simp [burnside25PhiRow1, mulEquivOfHomInv, evalWord, evalLetter, pow_two])
    (by simp [burnside25PhiRow1, mulEquivOfHomInv, evalWord, evalLetter, pow_two])]
  rw [phiRow_apply burnside25PhiRow2 [.a, .a] [.a, .a, .B] [.a, .a] _
    (by simp [burnside25PhiRow2, mulEquivOfHomInv, evalWord, evalLetter, pow_two])
    (by simp [burnside25PhiRow2, mulEquivOfHomInv, evalWord, evalLetter, pow_two])]
  rw [phiRow_apply burnside25PhiRow3 [.a, .a, .b] [.b] [.B] _
    (by simp [burnside25PhiRow3, mulEquivOfHomInv, evalWord, evalLetter, pow_two]; group)
    (by simp [burnside25PhiRow3, mulEquivOfHomInv, evalWord, evalLetter])]
  rw [phiRow_apply burnside25PhiRow4 [.a, .a] [.b, .b] [] _
    (by simp [burnside25PhiRow4, mulEquivOfHomInv, evalWord, evalLetter, pow_two])
    (by simp [burnside25PhiRow4, mulEquivOfHomInv, evalWord, evalLetter, pow_two])]
  rw [phiRow_apply burnside25PhiRow5 [.a, .b] [.b] [.B, .A] _
    (by simp [burnside25PhiRow5, mulEquivOfHomInv, evalWord, evalLetter]; group)
    (by simp [burnside25PhiRow5, mulEquivOfHomInv, evalWord, evalLetter])]

/-- **Exact `Aut(Burnside25)` Transport of `S111` `(U, V)` to `(D, E)`:**
`burnside25AdianPhi` is a `MulEquiv` on `Burnside25` sending `(b25AdianU, b25AdianV)` to
`(b25AdianD, b25AdianE)`. -/
theorem burnside25AdianPhi_pair_eq :
    burnside25AdianPhi b25AdianU = b25AdianD ∧
      burnside25AdianPhi b25AdianV = b25AdianE := by
  unfold b25AdianU b25AdianV b25AdianD b25AdianE
  rw [burnside25AdianPhi_evalWord, burnside25AdianPhi_evalWord]
  have hU : phi5Chain adianUWord = adianDWord := rfl
  have hV : phi5Chain adianVWord = adianEWord := rfl
  rw [hU, hV]
  exact ⟨rfl, rfl⟩

/-- **Further `Aut(Burnside25)` Compression of `(U, V)` to the `14`-Letter Pair `(A_*, B_*)`:**
`burnside25AdianToShort14` maps `(b25AdianU, b25AdianV)` to `(b25ShortA, b25ShortB)` where
`b25ShortA = x y⁻¹ x⁻² y²` (`6` letters) and `b25ShortB = y⁻¹ b25ShortA x` (`8` letters). -/
theorem burnside25AdianToShort14_pair_eq :
    burnside25AdianToShort14 b25AdianU = b25ShortA ∧
      burnside25AdianToShort14 b25AdianV = b25ShortB ∧
      b25ShortB = b25B⁻¹ * b25ShortA * b25A := by
  have h1 := burnside25AdianPhi_pair_eq
  refine ⟨?_, ?_, ?_⟩
  · dsimp [burnside25AdianToShort14]
    rw [h1.1]
    unfold b25AdianD b25ShortA
    rw [phiRow_apply burnside25PhiRow6 [.a, .a, .B] [.b] [] adianDWord
      (by simp [burnside25PhiRow6, mulEquivOfHomInv, evalWord, evalLetter, pow_two, mul_assoc])
      (by simp [burnside25PhiRow6, mulEquivOfHomInv, evalWord, evalLetter])]
    rw [phiRow_apply burnside25PhiRow7 [.a] [.b, .b] [.a, .a] _
      (by simp [burnside25PhiRow7, mulEquivOfHomInv, evalWord, evalLetter])
      (by simp [burnside25PhiRow7, mulEquivOfHomInv, evalWord, evalLetter, pow_two, mul_assoc])]
    have hA : transportRow5 [.a] [.b, .b] [.a, .a]
        (transportRow5 [.a, .a, .B] [.b] [] adianDWord) = short14AWord := rfl
    rw [hA]
  · dsimp [burnside25AdianToShort14]
    rw [h1.2]
    unfold b25AdianE b25ShortB
    rw [phiRow_apply burnside25PhiRow6 [.a, .a, .B] [.b] [] adianEWord
      (by simp [burnside25PhiRow6, mulEquivOfHomInv, evalWord, evalLetter, pow_two, mul_assoc])
      (by simp [burnside25PhiRow6, mulEquivOfHomInv, evalWord, evalLetter])]
    rw [phiRow_apply burnside25PhiRow7 [.a] [.b, .b] [.a, .a] _
      (by simp [burnside25PhiRow7, mulEquivOfHomInv, evalWord, evalLetter])
      (by simp [burnside25PhiRow7, mulEquivOfHomInv, evalWord, evalLetter, pow_two, mul_assoc])]
    have hB : transportRow5 [.a] [.b, .b] [.a, .a]
        (transportRow5 [.a, .a, .B] [.b] [] adianEWord) = short14BWord := rfl
    rw [hB]
  · unfold b25ShortA b25ShortB short14AWord short14BWord
    simp [evalWord, evalLetter]
    group

private lemma mulEquiv_pair_finite_and_tm_iff {G : Type*} [Group G] (e : G ≃* G)
    (u v u' v' : G) (hu : e u = u') (hv : e v = v') (k : ℕ) :
    (Finite ↥(Subgroup.closure ({u, v} : Set G)) ↔
      Finite ↥(Subgroup.closure ({u', v'} : Set G))) ∧
    ((thueMorsePair u v k).1 = (thueMorsePair u v k).2 ↔
      (thueMorsePair u' v' k).1 = (thueMorsePair u' v' k).2) := by
  have hcl : (Subgroup.closure ({u, v} : Set G)).map e.toMonoidHom =
      Subgroup.closure ({u', v'} : Set G) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    change Subgroup.closure ({e u, e v} : Set G) = _
    rw [hu, hv]
  have hsubEquiv : ↥(Subgroup.closure ({u, v} : Set G)) ≃
      ↥(Subgroup.closure ({u', v'} : Set G)) :=
    ((Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr hcl)).toEquiv
  have htm : ∀ m : ℕ,
      (e (thueMorsePair u v m).1, e (thueMorsePair u v m).2) = thueMorsePair u' v' m := by
    intro m
    induction m with
    | zero =>
      dsimp [thueMorsePair]
      rw [hu, hv]
    | succ m ih =>
      dsimp [thueMorsePair]
      rw [map_mul, map_mul]
      have ih1 := congrArg Prod.fst ih
      have ih2 := congrArg Prod.snd ih
      dsimp at ih1 ih2
      rw [ih1, ih2]
  have hk := htm k
  have hk1 := congrArg Prod.fst hk
  have hk2 := congrArg Prod.snd hk
  dsimp at hk1 hk2
  refine ⟨⟨fun hf ↦ @Finite.of_equiv _ _ hf hsubEquiv,
           fun hf ↦ @Finite.of_equiv _ _ hf hsubEquiv.symm⟩, ?_⟩
  rw [← hk1, ← hk2]
  exact ⟨fun h ↦ congrArg e h, fun h ↦ e.injective h⟩

/-- **Unconditional Single-Marking Equivalences on `Burnside25`:** Because `φ` and the `14`-letter
compression belong to `Aut(Burnside25)`, finiteness of `⟨U, V⟩` and equality `U₄ = V₄` on
`Burnside25` are individually equivalent to those of `(D, E)` and `(A_*, B_*)`. -/
theorem burnside25_adian_uv_equiv_de_equiv_short14 :
    (Finite ↥(Subgroup.closure ({b25AdianU, b25AdianV} : Set Burnside25)) ↔
      Finite ↥(Subgroup.closure ({b25AdianD, b25AdianE} : Set Burnside25))) ∧
    (Finite ↥(Subgroup.closure ({b25AdianU, b25AdianV} : Set Burnside25)) ↔
      Finite ↥(Subgroup.closure ({b25ShortA, b25ShortB} : Set Burnside25))) ∧
    ((thueMorsePair b25AdianU b25AdianV 4).1 = (thueMorsePair b25AdianU b25AdianV 4).2 ↔
      (thueMorsePair b25AdianD b25AdianE 4).1 = (thueMorsePair b25AdianD b25AdianE 4).2) ∧
    ((thueMorsePair b25AdianU b25AdianV 4).1 = (thueMorsePair b25AdianU b25AdianV 4).2 ↔
      (thueMorsePair b25ShortA b25ShortB 4).1 = (thueMorsePair b25ShortA b25ShortB 4).2) := by
  rcases burnside25AdianPhi_pair_eq with ⟨hU1, hV1⟩
  rcases burnside25AdianToShort14_pair_eq with ⟨hU2, hV2, _⟩
  rcases mulEquiv_pair_finite_and_tm_iff burnside25AdianPhi
    b25AdianU b25AdianV b25AdianD b25AdianE hU1 hV1 4 with ⟨hf1, ht1⟩
  rcases mulEquiv_pair_finite_and_tm_iff burnside25AdianToShort14
    b25AdianU b25AdianV b25ShortA b25ShortB hU2 hV2 4 with ⟨hf2, ht2⟩
  exact ⟨hf1, hf2, ht1, ht2⟩

/-! ## Section 3: `PartnerSubgroup` Idempotence `R(K_L) = K_L`, `S111` §2, and `S112` §§1–3 -/

/-- Join `R(U) = ⨆_{x, y ∈ U} K_{⟨x, y⟩}` of the finite residuals of all `2`-generated subgroups
of `U ≤ G` (`PartnerSubgroup.md` §1). -/
def pairResidualJoin (G : Type*) [Group G] (U : Subgroup G) : Subgroup G :=
  ⨆ (x : ↥U) (y : ↥U),
    (finiteResidual ↥(Subgroup.closure ({(x : G), (y : G)} : Set G))).map
      (Subgroup.closure ({(x : G), (y : G)} : Set G)).subtype

private lemma map_finiteResidual_le {A B : Type*} [Group A] [Group B] (f : A →* B) :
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

private lemma pairResidualJoin_le_self {G : Type*} [Group G] (U : Subgroup G) :
    pairResidualJoin G U ≤ U := by
  unfold pairResidualJoin
  refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
  rintro _ ⟨k, _, rfl⟩
  have hcl : Subgroup.closure ({(x : G), (y : G)} : Set G) ≤ U := by
    rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact x.2
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact y.2
  exact hcl k.2

private lemma pairResidualJoin_characteristic {G : Type*} [Group G] (U : Subgroup G)
    (e : G ≃* G) (hU : U.map e.toMonoidHom = U) :
    (pairResidualJoin G U).map e.toMonoidHom = pairResidualJoin G U := by
  have hsub : ∀ (f : G ≃* G) (V : Subgroup G), V.map f.toMonoidHom ≤ V →
      (pairResidualJoin G V).map f.toMonoidHom ≤ pairResidualJoin G V := by
    intro f V hV
    unfold pairResidualJoin
    rw [Subgroup.map_iSup]
    refine iSup_le fun x ↦ ?_
    rw [Subgroup.map_iSup]
    refine iSup_le fun y ↦ ?_
    let x' : ↥V := ⟨f x.1, hV ⟨x.1, x.2, rfl⟩⟩
    let y' : ↥V := ⟨f y.1, hV ⟨y.1, y.2, rfl⟩⟩
    let L := Subgroup.closure ({(x : G), (y : G)} : Set G)
    let L' := Subgroup.closure ({(x' : G), (y' : G)} : Set G)
    have hL_le : L.map f.toMonoidHom ≤ L' := by
      rw [MonoidHom.map_closure, Set.image_pair]
      rfl
    let restrictHom : ↥L →* ↥L' :=
      (f.toMonoidHom.comp L.subtype).codRestrict L' (fun z ↦ hL_le ⟨z.1, z.2, rfl⟩)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have hk' : restrictHom k ∈ finiteResidual ↥L' :=
      map_finiteResidual_le restrictHom ⟨k, hk, rfl⟩
    refine Subgroup.mem_iSup_of_mem x' (Subgroup.mem_iSup_of_mem y' ?_)
    exact ⟨restrictHom k, hk', rfl⟩
  apply le_antisymm
  · exact hsub e U (le_of_eq hU)
  · have hU_inv : U.map e.symm.toMonoidHom = U := by
      calc U.map e.symm.toMonoidHom
          = (U.map e.toMonoidHom).map e.symm.toMonoidHom := by rw [hU]
        _ = U.map (e.symm.toMonoidHom.comp e.toMonoidHom) := Subgroup.map_map _ _ _
        _ = U.map (MonoidHom.id G) := by congr 1; ext z; exact e.symm_apply_apply z
        _ = U := Subgroup.map_id U
    have hinv_le := hsub e.symm U (le_of_eq hU_inv)
    rintro z hz
    obtain ⟨w, hw, hwz⟩ : z ∈ ((pairResidualJoin G U).map e.symm.toMonoidHom).map e.toMonoidHom := by
      rw [Subgroup.map_map]
      have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G := by
        ext t; exact e.apply_symm_apply t
      rw [hid, Subgroup.map_id]
      exact hz
    exact ⟨w, hinv_le hw, hwz⟩

private def adjCommIter {G : Type*} [Group G] : ℕ → G → G → G × G
  | 0, u, v => (u, v)
  | n + 1, u, v =>
    let p := adjCommIter n u v
    (p.2, p.2⁻¹ * (p.1⁻¹ * p.2 * p.1))

private lemma adjCommIter_finite_iff {Q : Type*} [Group Q] (h5 : IsExponentFive Q) :
    ∀ (n : ℕ) (u v : Q),
      Finite ↥(Subgroup.closure ({(adjCommIter n u v).1, (adjCommIter n u v).2} : Set Q)) ↔
        Finite ↥(Subgroup.closure ({u, v} : Set Q))
  | 0, _, _ => Iff.rfl
  | n + 1, u, v => by
    dsimp [adjCommIter]
    set a := (adjCommIter n u v).1
    set b := (adjCommIter n u v).2
    have hcl : Subgroup.closure ({b, b⁻¹ * (a⁻¹ * b * a)} : Set Q) =
        Subgroup.closure ({b, a⁻¹ * b * a} : Set Q) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Subgroup.subset_closure (Set.mem_insert b _)
        · obtain rfl := Set.mem_singleton_iff.mp hz
          exact mul_mem (inv_mem (Subgroup.subset_closure (Set.mem_insert b _)))
            (Subgroup.subset_closure (Set.mem_insert_of_mem b (Set.mem_singleton _)))
      · rw [Subgroup.closure_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Subgroup.subset_closure (Set.mem_insert b _)
        · obtain rfl := Set.mem_singleton_iff.mp hz
          have hb : b ∈ Subgroup.closure ({b, b⁻¹ * (a⁻¹ * b * a)} : Set Q) :=
            Subgroup.subset_closure (Set.mem_insert b _)
          have hc : b⁻¹ * (a⁻¹ * b * a) ∈ Subgroup.closure ({b, b⁻¹ * (a⁻¹ * b * a)} : Set Q) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem b (Set.mem_singleton _))
          have hmem : b * (b⁻¹ * (a⁻¹ * b * a)) ∈
              Subgroup.closure ({b, b⁻¹ * (a⁻¹ * b * a)} : Set Q) :=
            mul_mem hb hc
          have heq : b * (b⁻¹ * (a⁻¹ * b * a)) = a⁻¹ * b * a := by group
          rwa [heq] at hmem
    rw [hcl, exponent_five_adjacent_finite_iff h5 b a, Set.pair_comm b a]
    exact adjCommIter_finite_iff h5 n u v

private lemma adjCommIter_mem_lcs {Q : Type*} [Group Q] (u v : Q) :
    ∀ m : ℕ, (adjCommIter (2 * m) u v).1 ∈ (⊤ : Subgroup Q).lowerCentralSeries m ∧
      (adjCommIter (2 * m) u v).2 ∈ (⊤ : Subgroup Q).lowerCentralSeries m
  | 0 => by
    simp [adjCommIter, Subgroup.lowerCentralSeries_zero]
  | m + 1 => by
    rcases adjCommIter_mem_lcs u v m with ⟨h1, h2⟩
    have hstep1 : (adjCommIter (2 * m + 1) u v).1 ∈ (⊤ : Subgroup Q).lowerCentralSeries m ∧
        (adjCommIter (2 * m + 1) u v).2 ∈ (⊤ : Subgroup Q).lowerCentralSeries (m + 1) := by
      set a := (adjCommIter (2 * m) u v).1
      set b := (adjCommIter (2 * m) u v).2
      have hdef1 : adjCommIter (2 * m + 1) u v = (b, b⁻¹ * (a⁻¹ * b * a)) := rfl
      rw [hdef1]
      refine ⟨h2, ?_⟩
      have hcomm : ⁅b⁻¹, a⁻¹⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries (m + 1) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator (inv_mem h2) (Subgroup.mem_top a⁻¹)
      have heq : ⁅b⁻¹, a⁻¹⁆ = b⁻¹ * (a⁻¹ * b * a) := by
        change b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ * (a⁻¹)⁻¹ = _
        group
      rwa [← heq]
    set a' := (adjCommIter (2 * m + 1) u v).1
    set b' := (adjCommIter (2 * m + 1) u v).2
    have hdef2 : adjCommIter (2 * (m + 1)) u v = (b', b'⁻¹ * (a'⁻¹ * b' * a')) := by
      have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2m2]
      rfl
    rw [hdef2]
    refine ⟨hstep1.2, ?_⟩
    have hle : (⊤ : Subgroup Q).lowerCentralSeries (m + 2) ≤
        (⊤ : Subgroup Q).lowerCentralSeries (m + 1) :=
      Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ (m + 1))
    have hcomm : ⁅b'⁻¹, a'⁻¹⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries (m + 2) := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (inv_mem hstep1.2) (Subgroup.mem_top a'⁻¹)
    have heq : ⁅b'⁻¹, a'⁻¹⁆ = b'⁻¹ * (a'⁻¹ * b' * a') := by
      change b'⁻¹ * a'⁻¹ * (b'⁻¹)⁻¹ * (a'⁻¹)⁻¹ = _
      group
    exact hle (by rwa [← heq])

private lemma subtype_closure_pair_eq_top {G : Type*} [Group G] (x y : G) :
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

/-- **`PartnerSubgroup.md` §1 Idempotence Theorem (`R(K_L) = K_L`, `0` HWW):** In any group `G`
of exponent dividing `5` in which every `2`-generated subgroup has finite-index finite residual
(`hfi : ∀ a b : G, (finiteResidual ↥⟨a, b⟩).FiniteIndex`), the join of `2`-generator residuals
inside `K_L` equals `K_L` itself. -/
theorem pairResidualJoin_idempotent {G : Type*} [Group G] (h5 : IsExponentFive G)
    (hfi : ∀ a b : G, (finiteResidual ↥(Subgroup.closure ({a, b} : Set G))).FiniteIndex)
    (u v : G) :
    let L := Subgroup.closure ({u, v} : Set G)
    let KL := (finiteResidual ↥L).map L.subtype
    pairResidualJoin G KL = KL := by
  intro L KL
  have h5L : IsExponentFive ↥L := fun z ↦ Subtype.ext (h5 z.1)
  let K : Subgroup ↥L := finiteResidual ↥L
  have : K.Normal := inferInstance
  have : K.FiniteIndex := hfi u v
  let RK : Subgroup ↥L := (pairResidualJoin G KL).comap L.subtype
  have hRK_le_K : RK ≤ K := by
    intro z hz
    have hzKL : z.1 ∈ KL := pairResidualJoin_le_self KL hz
    rcases hzKL with ⟨k, hk, hkz⟩
    have heq : k = z := Subtype.ext hkz
    rw [← heq]
    exact hk
  have hRK_norm : RK.Normal := by
    refine ⟨fun r hr g ↦ ?_⟩
    have hKL_conj : KL.map (MulAut.conj g.1).toMonoidHom = KL := by
      ext w
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨g * k * g⁻¹, (finiteResidual_normal ↥L).conj_mem k hk g, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨(g⁻¹ * k * g : ↥L).1,
          ⟨g⁻¹ * k * g, by simpa using (finiteResidual_normal ↥L).conj_mem k hk g⁻¹, rfl⟩,
          by change g.1 * (g.1⁻¹ * k.1 * g.1) * g.1⁻¹ = k.1; group⟩
    have hPR_conj := pairResidualJoin_characteristic KL (MulAut.conj g.1) hKL_conj
    change g.1 * r.1 * g.1⁻¹ ∈ pairResidualJoin G KL
    rw [← hPR_conj]
    exact ⟨r.1, hr, rfl⟩
  have : RK.Normal := hRK_norm
  let Q1 := ↥L ⧸ K
  have : Finite Q1 := Subgroup.finiteIndex_iff_finite_quotient.mp (hfi u v)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP5 : IsPGroup 5 Q1 := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨1, by rw [pow_one, ← QuotientGroup.mk_pow, h5L z, QuotientGroup.mk_one]⟩
  obtain ⟨c, hc_bot⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := Q1)).mp hP5.isNilpotent
  let Q2 := ↥L ⧸ RK
  let π1 : ↥L →* Q1 := QuotientGroup.mk' K
  let π2 : ↥L →* Q2 := QuotientGroup.mk' RK
  have h5Q2 : IsExponentFive Q2 := by
    intro q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5L z, QuotientGroup.mk_one]
  let uL : ↥L := ⟨u, Subgroup.subset_closure (Set.mem_insert u {v})⟩
  let vL : ↥L := ⟨v, Subgroup.subset_closure (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have hiter_map : ∀ (f : ↥L →* Q1) (n : ℕ),
      (f (adjCommIter n uL vL).1, f (adjCommIter n uL vL).2) =
        adjCommIter n (f uL) (f vL) := by
    intro f n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp [adjCommIter]
      have ih1 := congrArg Prod.fst ih
      have ih2 := congrArg Prod.snd ih
      dsimp at ih1 ih2
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, ih1, ih2]
  have hiter_map2 : ∀ n : ℕ,
      (π2 (adjCommIter n uL vL).1, π2 (adjCommIter n uL vL).2) =
        adjCommIter n (π2 uL) (π2 vL) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp [adjCommIter]
      have ih1 := congrArg Prod.fst ih
      have ih2 := congrArg Prod.snd ih
      dsimp at ih1 ih2
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, ih1, ih2]
  set x_end := (adjCommIter (2 * c) uL vL).1
  set y_end := (adjCommIter (2 * c) uL vL).2
  have hx_in_K : x_end ∈ K := by
    have hm := (adjCommIter_mem_lcs (π1 uL) (π1 vL) c).1
    have heq := congrArg Prod.fst (hiter_map π1 (2 * c))
    dsimp at heq
    rw [← heq, hc_bot, Subgroup.mem_bot] at hm
    exact (QuotientGroup.eq_one_iff _).mp hm
  have hy_in_K : y_end ∈ K := by
    have hm := (adjCommIter_mem_lcs (π1 uL) (π1 vL) c).2
    have heq := congrArg Prod.snd (hiter_map π1 (2 * c))
    dsimp at heq
    rw [← heq, hc_bot, Subgroup.mem_bot] at hm
    exact (QuotientGroup.eq_one_iff _).mp hm
  have hpair_fin_Q2 : Finite ↥(Subgroup.closure ({π2 x_end, π2 y_end} : Set Q2)) := by
    let xKL : ↥KL := ⟨x_end.1, ⟨x_end, hx_in_K, rfl⟩⟩
    let yKL : ↥KL := ⟨y_end.1, ⟨y_end, hy_in_K, rfl⟩⟩
    let M := Subgroup.closure ({(xKL : G), (yKL : G)} : Set G)
    let M_L : Subgroup ↥L := Subgroup.closure ({x_end, y_end} : Set ↥L)
    have hML_map : M_L.map L.subtype = M := by
      rw [MonoidHom.map_closure, Set.image_pair]
      rfl
    let isoM : ↥M_L ≃* ↥M :=
      (Subgroup.equivMapOfInjective M_L L.subtype Subtype.val_injective).trans
        (MulEquiv.subgroupCongr hML_map)
    let toQ2 : ↥M →* ↥(Subgroup.closure ({π2 x_end, π2 y_end} : Set Q2)) :=
      ((π2.comp M_L.subtype).comp isoM.symm.toMonoidHom).codRestrict
        (Subgroup.closure ({π2 x_end, π2 y_end} : Set Q2))
        (fun m ↦ by
          have hm : (isoM.symm m : ↥L) ∈ M_L := (isoM.symm m).2
          have hmap : M_L.map π2 = Subgroup.closure ({π2 x_end, π2 y_end} : Set Q2) := by
            rw [MonoidHom.map_closure, Set.image_pair]
          rw [← hmap]
          exact ⟨(isoM.symm m : ↥L), hm, rfl⟩)
    have hsurj_toQ2 : Function.Surjective toQ2 := by
      rintro ⟨q, hq⟩
      have hmap : M_L.map π2 = Subgroup.closure ({π2 x_end, π2 y_end} : Set Q2) := by
        rw [MonoidHom.map_closure, Set.image_pair]
      rw [← hmap] at hq
      rcases hq with ⟨z, hz, rfl⟩
      refine ⟨isoM ⟨z, hz⟩, Subtype.ext ?_⟩
      change π2 (isoM.symm (isoM ⟨z, hz⟩) : ↥L) = π2 z
      rw [MulEquiv.symm_apply_apply]
    have hker_fr : finiteResidual ↥M ≤ toQ2.ker := by
      intro k hk
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      change π2 (isoM.symm k : ↥L) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      change (isoM.symm k : ↥L).1 ∈ pairResidualJoin G KL
      have hval : (isoM.symm k : ↥L).1 = k.1 :=
        congrArg Subtype.val (isoM.apply_symm_apply k)
      rw [hval]
      refine Subgroup.mem_iSup_of_mem xKL (Subgroup.mem_iSup_of_mem yKL ?_)
      exact ⟨k, hk, rfl⟩
    have : (finiteResidual ↥M).FiniteIndex := hfi (xKL : G) (yKL : G)
    let quotM := ↥M ⧸ finiteResidual ↥M
    have : Finite quotM := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
    let descHom : quotM →* ↥(Subgroup.closure ({π2 x_end, π2 y_end} : Set Q2)) :=
      QuotientGroup.lift (finiteResidual ↥M) toQ2 hker_fr
    have hsurj_desc : Function.Surjective descHom := by
      intro w
      obtain ⟨m, rfl⟩ := hsurj_toQ2 w
      exact ⟨QuotientGroup.mk m, rfl⟩
    exact Finite.of_surjective descHom hsurj_desc
  have hQ2_top_fin : Finite ↥(Subgroup.closure ({π2 uL, π2 vL} : Set Q2)) := by
    rw [← adjCommIter_finite_iff h5Q2 (2 * c) (π2 uL) (π2 vL)]
    have he1 := congrArg Prod.fst (hiter_map2 (2 * c))
    have he2 := congrArg Prod.snd (hiter_map2 (2 * c))
    dsimp at he1 he2
    rwa [← he1, ← he2]
  have hQ2_closure : Subgroup.closure ({π2 uL, π2 vL} : Set Q2) = ⊤ := by
    have hL_top : Subgroup.closure ({uL, vL} : Set ↥L) = ⊤ := subtype_closure_pair_eq_top u v
    rw [← Set.image_pair, ← MonoidHom.map_closure, hL_top, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective RK)
  rw [hQ2_closure] at hQ2_top_fin
  have hQ2_fin : Finite Q2 := @Finite.of_equiv _ _ hQ2_top_fin Subgroup.topEquiv.toEquiv
  have hRK_fi : RK.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hQ2_fin
  have hK_le_RK : K ≤ RK := fun z hz ↦ Subgroup.mem_sInf.mp hz RK ⟨hRK_norm, hRK_fi⟩
  apply le_antisymm (pairResidualJoin_le_self KL)
  rintro _ ⟨z, hz, rfl⟩
  exact hK_le_RK hz

private lemma finite_of_normal_quotient_finite {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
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

private lemma finite_two_gen_abelian_exp_five {Q : Type*} [Group Q] (h5 : IsExponentFive Q)
    (x y : Q) (hgen : Subgroup.closure ({x, y} : Set Q) = ⊤) (hcomm : Commute x y) :
    Finite Q := by
  have habel : ∀ q₁ q₂ : Q, Commute q₁ q₂ := by
    have h1 : ∀ z, Commute x z := by
      intro z
      have hz : z ∈ Subgroup.closure ({x, y} : Set Q) := by rw [hgen]; trivial
      refine Subgroup.closure_induction
        (fun w hw ↦ by
          rcases Set.mem_insert_iff.mp hw with hwx | hw
          · rw [hwx]
          · rw [Set.mem_singleton_iff.mp hw]; exact hcomm)
        (Commute.one_right x)
        (fun _ _ _ _ ha hb ↦ ha.mul_right hb)
        (fun _ _ ha ↦ ha.inv_right) hz
    have h2 : ∀ z, Commute y z := by
      intro z
      have hz : z ∈ Subgroup.closure ({x, y} : Set Q) := by rw [hgen]; trivial
      refine Subgroup.closure_induction
        (fun w hw ↦ by
          rcases Set.mem_insert_iff.mp hw with hwx | hw
          · rw [hwx]; exact hcomm.symm
          · rw [Set.mem_singleton_iff.mp hw])
        (Commute.one_right y)
        (fun _ _ _ _ ha hb ↦ ha.mul_right hb)
        (fun _ _ ha ↦ ha.inv_right) hz
    intro q₁ q₂
    have hq₁ : q₁ ∈ Subgroup.closure ({x, y} : Set Q) := by rw [hgen]; trivial
    refine Subgroup.closure_induction
      (fun w hw ↦ by
        rcases Set.mem_insert_iff.mp hw with hwx | hw
        · rw [hwx]; exact h1 q₂
        · rw [Set.mem_singleton_iff.mp hw]; exact h2 q₂)
      (Commute.one_left q₂)
      (fun _ _ _ _ ha hb ↦ ha.mul_left hb)
      (fun _ _ ha ↦ ha.inv_left) hq₁
  let S : Subgroup Q :=
    { carrier := {q : Q | ∃ i j : Fin 5, q = x ^ i.1 * y ^ j.1}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i1, j1, h1⟩ ⟨i2, j2, h2⟩
        rw [h1, h2]
        refine ⟨⟨(i1.1 + i2.1) % 5, Nat.mod_lt _ (by decide)⟩,
                ⟨(j1.1 + j2.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [← pow_mod_five_eq x (h5 x) (i1.1 + i2.1),
            ← pow_mod_five_eq y (h5 y) (j1.1 + j2.1), pow_add, pow_add]
        calc (x ^ i1.1 * y ^ j1.1) * (x ^ i2.1 * y ^ j2.1)
            = x ^ i1.1 * (y ^ j1.1 * x ^ i2.1) * y ^ j2.1 := by group
          _ = x ^ i1.1 * (x ^ i2.1 * y ^ j1.1) * y ^ j2.1 := by
              rw [(habel (y ^ j1.1) (x ^ i2.1)).eq]
          _ = (x ^ i1.1 * x ^ i2.1) * (y ^ j1.1 * y ^ j2.1) := by group
      inv_mem' := by
        rintro _ ⟨i, j, hij⟩
        rw [hij]
        refine ⟨⟨(4 * i.1) % 5, Nat.mod_lt _ (by decide)⟩,
                ⟨(4 * j.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [← pow_mod_five_eq x (h5 x) (4 * i.1), ← pow_mod_five_eq y (h5 y) (4 * j.1)]
        have hxi : (x ^ i.1)⁻¹ = x ^ (4 * i.1) := by
          apply mul_left_cancel (a := x ^ i.1)
          rw [mul_inv_cancel, ← pow_add, show i.1 + 4 * i.1 = 5 * i.1 from by omega,
            pow_mul, h5 x, one_pow]
        have hyj : (y ^ j.1)⁻¹ = y ^ (4 * j.1) := by
          apply mul_left_cancel (a := y ^ j.1)
          rw [mul_inv_cancel, ← pow_add, show j.1 + 4 * j.1 = 5 * j.1 from by omega,
            pow_mul, h5 y, one_pow]
        calc (x ^ i.1 * y ^ j.1)⁻¹ = (y ^ j.1)⁻¹ * (x ^ i.1)⁻¹ := by group
          _ = y ^ (4 * j.1) * x ^ (4 * i.1) := by rw [hxi, hyj]
          _ = x ^ (4 * i.1) * y ^ (4 * j.1) := (habel _ _).eq }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzx | hz
    · rw [hzx]; exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simp⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by simp⟩
  refine Finite.of_surjective (fun p : Fin 5 × Fin 5 ↦ x ^ p.1.1 * y ^ p.2.1) ?_
  intro q
  have hq : q ∈ S := by rw [hS_top]; trivial
  rcases hq with ⟨i, j, hij⟩
  exact ⟨(i, j), hij.symm⟩

/-- **`ADIANPARTNERS.md` §2 (`S111`) Three-Marking Finiteness Theorem:** In any `2`-generated group
`G = ⟨x, y⟩` of exponent dividing `5`, let `(D, E)` be the `S111` §2 pair (`a = x⁻¹`,
`q = y⁻¹ a y`, `D = q a²`, `v = a q a² q`, `P = y⁻² a`, `E = P⁻¹ v P`), `(D_ι, E_ι)` the
`x ↦ x⁻¹` word marking, and `(D_τ, E_τ)` the `y ↦ x y` word marking. Assuming the `MixedPartners`
position subgroup `T` (`g ∈ T ↔ Finite ⟨g⁻¹ E g, D⟩`, `T.FiniteIndex → T = ⊤`, and
`T = ⊤ → [G : ⟨D^G⟩] < ∞ → [G : C_G(E)] < ∞`) and finite index of `⟨a, y⁻¹ a y, y⁻² a y²⟩`
(`TriplePure`), finiteness of `⟨D, E⟩`, `⟨D_ι, E_ι⟩`, and `⟨D_τ, E_τ⟩` forces `Finite G`. -/
theorem adianPartners_three_markings_finite {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x y : G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hDE : Finite ↥(Subgroup.closure
      ({(y⁻¹ * x⁻¹ * y) * (x⁻¹) ^ 2,
        ((y ^ 2)⁻¹ * x⁻¹)⁻¹ * (x⁻¹ * (y⁻¹ * x⁻¹ * y) * (x⁻¹) ^ 2 * (y⁻¹ * x⁻¹ * y)) *
          ((y ^ 2)⁻¹ * x⁻¹)} : Set G)))
    (hDE_inv : Finite ↥(Subgroup.closure
      ({(y⁻¹ * x * y) * x ^ 2,
        ((y ^ 2)⁻¹ * x)⁻¹ * (x * (y⁻¹ * x * y) * x ^ 2 * (y⁻¹ * x * y)) *
          ((y ^ 2)⁻¹ * x)} : Set G)))
    (hDE_tau : Finite ↥(Subgroup.closure
      ({((x * y)⁻¹ * x⁻¹ * (x * y)) * (x⁻¹) ^ 2,
        (((x * y) ^ 2)⁻¹ * x⁻¹)⁻¹ *
          (x⁻¹ * ((x * y)⁻¹ * x⁻¹ * (x * y)) * (x⁻¹) ^ 2 * ((x * y)⁻¹ * x⁻¹ * (x * y))) *
          (((x * y) ^ 2)⁻¹ * x⁻¹)} : Set G)))
    (T : Subgroup G)
    (hT_mem : ∀ g : G, g ∈ T ↔ Finite ↥(Subgroup.closure
      ({g⁻¹ * (((y ^ 2)⁻¹ * x⁻¹)⁻¹ *
          (x⁻¹ * (y⁻¹ * x⁻¹ * y) * (x⁻¹) ^ 2 * (y⁻¹ * x⁻¹ * y)) * ((y ^ 2)⁻¹ * x⁻¹)) * g,
        (y⁻¹ * x⁻¹ * y) * (x⁻¹) ^ 2} : Set G)))
    (hT_no_proper_fi : T.FiniteIndex → T = ⊤)
    (hMixedFC : T = ⊤ →
      (Subgroup.normalClosure ({(y⁻¹ * x⁻¹ * y) * (x⁻¹) ^ 2} : Set G)).FiniteIndex →
      (Subgroup.centralizer
        ({((y ^ 2)⁻¹ * x⁻¹)⁻¹ * (x⁻¹ * (y⁻¹ * x⁻¹ * y) * (x⁻¹) ^ 2 * (y⁻¹ * x⁻¹ * y)) *
          ((y ^ 2)⁻¹ * x⁻¹)} : Set G)).FiniteIndex)
    (hTripleFI : (Subgroup.closure
      ({x⁻¹, y⁻¹ * x⁻¹ * y, (y ^ 2)⁻¹ * x⁻¹ * y ^ 2} : Set G)).FiniteIndex) :
    Finite G := by
  set a : G := x⁻¹
  set q : G := y⁻¹ * a * y
  set D : G := q * a ^ 2
  set v : G := a * q * a ^ 2 * q
  set P : G := (y ^ 2)⁻¹ * a
  set E : G := P⁻¹ * v * P
  set c : G := P⁻¹ * a * P
  have hED_mem : ∀ g : G, g ∈ T ↔ Finite ↥(Subgroup.closure ({g⁻¹ * E * g, D} : Set G)) := hT_mem
  have hD_in_T : D ∈ T := by
    rw [hED_mem D]
    have hcl : Subgroup.closure ({D⁻¹ * E * D, D} : Set G) =
        Subgroup.closure ({D, E} : Set G) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact mul_mem (mul_mem (inv_mem (Subgroup.subset_closure (Set.mem_insert D {E})))
            (Subgroup.subset_closure (Set.mem_insert_of_mem D (Set.mem_singleton E))))
            (Subgroup.subset_closure (Set.mem_insert D {E}))
        · obtain rfl := Set.mem_singleton_iff.mp hz
          exact Subgroup.subset_closure (Set.mem_insert D {E})
      · rw [Subgroup.closure_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton D))
        · obtain rfl := Set.mem_singleton_iff.mp hz
          have h1 : D⁻¹ * E * D ∈ Subgroup.closure ({D⁻¹ * E * D, D} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert _ _)
          have h2 : D ∈ Subgroup.closure ({D⁻¹ * E * D, D} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton D))
          have hmem : D * (D⁻¹ * E * D) * D⁻¹ ∈
              Subgroup.closure ({D⁻¹ * E * D, D} : Set G) :=
            mul_mem (mul_mem h2 h1) (inv_mem h2)
          have heq : D * (D⁻¹ * E * D) * D⁻¹ = E := by group
          rwa [heq] at hmem
    rw [hcl]
    exact hDE
  have hE_in_T : E ∈ T := by
    rw [hED_mem E]
    have h1 : E⁻¹ * E * E = E := by group
    rw [h1, Set.pair_comm]
    exact hDE
  -- Step 1: Inverted marking gives `c ∈ T`!
  set D_i : G := (y⁻¹ * x * y) * x ^ 2
  set E_i : G := ((y ^ 2)⁻¹ * x)⁻¹ * (x * (y⁻¹ * x * y) * x ^ 2 * (y⁻¹ * x * y)) * ((y ^ 2)⁻¹ * x)
  have hDi_conj : (a ^ 2)⁻¹ * D_i * a ^ 2 = D⁻¹ := by
    dsimp [D_i, D, q, a]; group
  have hEi_conj : (a ^ 2)⁻¹ * E_i * a ^ 2 = c⁻¹ * E⁻¹ * c := by
    dsimp [E_i, E, c, P, v, q, a]; group
  have hc_in_T : c ∈ T := by
    rw [hED_mem c]
    let iso : ↥(Subgroup.closure ({D_i, E_i} : Set G)) ≃*
        ↥((Subgroup.closure ({D_i, E_i} : Set G)).map (MulAut.conj (a ^ 2)⁻¹).toMonoidHom) :=
      Subgroup.equivMapOfInjective _ _ (MulAut.conj (a ^ 2)⁻¹).injective
    have hfin_map : Finite ↥((Subgroup.closure ({D_i, E_i} : Set G)).map
        (MulAut.conj (a ^ 2)⁻¹).toMonoidHom) :=
      @Finite.of_equiv _ _ hDE_inv iso.toEquiv
    have hcl_eq : (Subgroup.closure ({D_i, E_i} : Set G)).map
        (MulAut.conj (a ^ 2)⁻¹).toMonoidHom =
        Subgroup.closure ({c⁻¹ * E * c, D} : Set G) := by
      rw [MonoidHom.map_closure, Set.image_pair]
      change Subgroup.closure ({(a ^ 2)⁻¹ * D_i * (a ^ 2)⁻¹⁻¹,
        (a ^ 2)⁻¹ * E_i * (a ^ 2)⁻¹⁻¹} : Set G) = _
      rw [inv_inv, hDi_conj, hEi_conj]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton D)))
        · obtain rfl := Set.mem_singleton_iff.mp hz
          have h1 : (c⁻¹ * E * c)⁻¹ = c⁻¹ * E⁻¹ * c := by group
          rw [← h1]
          exact inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      · rw [Subgroup.closure_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · have h1 : (c⁻¹ * E⁻¹ * c)⁻¹ = c⁻¹ * E * c := by group
          rw [← h1]
          exact inv_mem (Subgroup.subset_closure
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · obtain rfl := Set.mem_singleton_iff.mp hz
          have hmem : (D⁻¹)⁻¹ ∈ Subgroup.closure ({D⁻¹, c⁻¹ * E⁻¹ * c} : Set G) :=
            inv_mem (Subgroup.subset_closure (Set.mem_insert (D⁻¹) {c⁻¹ * E⁻¹ * c}))
          rwa [inv_inv] at hmem
    rwa [hcl_eq] at hfin_map
  have hDP_sq : c⁻¹ * E * c ^ 2 = (P⁻¹ * D * P) ^ 2 := by
    dsimp [c, E, v, D, q, P, a]; simp only [pow_two]; group
  have hDP_in_T : P⁻¹ * D * P ∈ T := by
    have hsq_mem : (P⁻¹ * D * P) ^ 2 ∈ T := by
      rw [← hDP_sq]
      exact mul_mem (mul_mem (inv_mem hc_in_T) hE_in_T) (pow_mem hc_in_T 2)
    have hcube := (exp5_sq_cube h5 (P⁻¹ * D * P)).1
    rw [← hcube]
    exact pow_mem hsq_mem 3
  have hqP_in_T : P⁻¹ * q * P ∈ T := by
    have heq : (P⁻¹ * D * P) * (c ^ 2)⁻¹ = P⁻¹ * q * P := by
      dsimp [D, c]; simp only [pow_two]; group
    rw [← heq]
    exact mul_mem hDP_in_T (inv_mem (pow_mem hc_in_T 2))
  -- Step 2: Shear marking gives `P⁻¹ Q ∈ T`, hence `a, q, y⁻² a y² ∈ P T P⁻¹`!
  set Q : G := ((x * y) ^ 2)⁻¹ * a
  have hD_tau_eq : ((x * y)⁻¹ * x⁻¹ * (x * y)) * (x⁻¹) ^ 2 = D := by
    dsimp [D, q, a]; simp only [pow_two]; group
  have hE_tau_eq :
      (((x * y) ^ 2)⁻¹ * x⁻¹)⁻¹ *
        (x⁻¹ * ((x * y)⁻¹ * x⁻¹ * (x * y)) * (x⁻¹) ^ 2 * ((x * y)⁻¹ * x⁻¹ * (x * y))) *
        (((x * y) ^ 2)⁻¹ * x⁻¹) = (P⁻¹ * Q)⁻¹ * E * (P⁻¹ * Q) := by
    dsimp [Q, P, E, v, q, a]; simp only [pow_two]; group
  have hPQ_in_T : P⁻¹ * Q ∈ T := by
    rw [hED_mem (P⁻¹ * Q), Set.pair_comm]
    rw [hD_tau_eq, hE_tau_eq] at hDE_tau
    exact hDE_tau
  let S : Subgroup G := T.map (MulAut.conj P).toMonoidHom
  have hTriple_le_S :
      Subgroup.closure ({a, y⁻¹ * a * y, (y ^ 2)⁻¹ * a * y ^ 2} : Set G) ≤ S := by
    rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · refine ⟨c, hc_in_T, ?_⟩
      change P * (P⁻¹ * a * P) * P⁻¹ = a; group
    · rcases Set.mem_insert_iff.mp hz with rfl | hz
      · refine ⟨P⁻¹ * q * P, hqP_in_T, ?_⟩
        change P * (P⁻¹ * q * P) * P⁻¹ = q; group
      · obtain rfl := Set.mem_singleton_iff.mp hz
        have hQP_in_S : Q * P⁻¹ ∈ S := by
          refine ⟨P⁻¹ * Q, hPQ_in_T, ?_⟩
          change P * (P⁻¹ * Q) * P⁻¹ = Q * P⁻¹; group
        have hq_in_S : q ∈ S := ⟨P⁻¹ * q * P, hqP_in_T, by change P * _ * P⁻¹ = q; group⟩
        have hQP_eq : q⁻¹ * (Q * P⁻¹) = (y ^ 2)⁻¹ * a * y ^ 2 := by
          dsimp [Q, P, q, a]; rw [pow_two (x * y)]; group
        rw [← hQP_eq]
        exact mul_mem (inv_mem hq_in_S) hQP_in_S
  have hS_fi : S.FiniteIndex := Subgroup.finiteIndex_of_le hTriple_le_S
  have hT_fi : T.FiniteIndex := by
    have hQ_fin : Finite (G ⧸ S) := Subgroup.finiteIndex_iff_finite_quotient.mp hS_fi
    let eConj : G ⧸ S → G ⧸ T :=
      Quotient.lift (fun g : G ↦ QuotientGroup.mk (P⁻¹ * g * P)) (fun g1 g2 h12 ↦ by
        apply Quotient.sound
        refine QuotientGroup.leftRel_apply.mpr ?_
        have hm : g1⁻¹ * g2 ∈ S := QuotientGroup.leftRel_apply.mp h12
        rcases hm with ⟨t, ht, htg⟩
        change P * t * P⁻¹ = g1⁻¹ * g2 at htg
        change (P⁻¹ * g1 * P)⁻¹ * (P⁻¹ * g2 * P) ∈ T
        have heq : (P⁻¹ * g1 * P)⁻¹ * (P⁻¹ * g2 * P) = P⁻¹ * (g1⁻¹ * g2) * P := by group
        rw [heq, ← htg]
        have heq2 : P⁻¹ * (P * t * P⁻¹) * P = t := by group
        rwa [heq2])
    have hsurj : Function.Surjective eConj := by
      intro qt
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective qt
      refine ⟨QuotientGroup.mk (P * g * P⁻¹), ?_⟩
      change QuotientGroup.mk (P⁻¹ * (P * g * P⁻¹) * P) = QuotientGroup.mk g
      have heq : P⁻¹ * (P * g * P⁻¹) * P = g := by group
      rw [heq]
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective eConj hsurj)
  have hT_top : T = ⊤ := hT_no_proper_fi hT_fi
  -- Step 3: `D = 1 → a = 1` in any exponent-`5` quotient, so `normalClosure {D}` has finite index!
  let ND := Subgroup.normalClosure ({D} : Set G)
  have hND_fi : ND.FiniteIndex := by
    let QD := G ⧸ ND
    let πD : G →* QD := QuotientGroup.mk' ND
    have h5QD : IsExponentFive QD := by
      intro u; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ND u
      rw [← map_pow, h5 g, map_one]
    have hD_bar : πD D = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton D))
    set aB := πD a
    set yB := πD y
    have hconj_aB : yB⁻¹ * aB * yB = aB ^ 3 := by
      have h1 : (yB⁻¹ * aB * yB) * aB ^ 2 = 1 := by
        simpa [D, q, map_mul, map_inv, map_pow] using hD_bar
      calc yB⁻¹ * aB * yB = ((yB⁻¹ * aB * yB) * aB ^ 2) * aB ^ 3 := by
            have ha5 : aB ^ 2 * aB ^ 3 = 1 := by
              calc aB ^ 2 * aB ^ 3 = aB ^ 5 := by group
                _ = 1 := h5QD aB
            rw [mul_assoc _ (aB ^ 2) (aB ^ 3), ha5, mul_one]
        _ = aB ^ 3 := by rw [h1, one_mul]
    have hiter : ∀ k : ℕ, (yB ^ k)⁻¹ * aB * yB ^ k = aB ^ (3 ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (yB ^ (k + 1))⁻¹ * aB * yB ^ (k + 1)
            = yB⁻¹ * ((yB ^ k)⁻¹ * aB * yB ^ k) * yB := by rw [pow_succ]; group
          _ = yB⁻¹ * aB ^ (3 ^ k) * yB := by rw [ih]
          _ = (yB⁻¹ * aB * yB) ^ (3 ^ k) := by
              have hc := map_pow (MulAut.conj yB⁻¹).toMonoidHom aB (3 ^ k)
              simpa [MulAut.conj_apply, mul_assoc] using hc
          _ = (aB ^ 3) ^ (3 ^ k) := by rw [hconj_aB]
          _ = aB ^ (3 ^ (k + 1)) := by rw [← pow_mul, pow_succ']
    have haB_eq_cube : aB = aB ^ 3 := by
      have h5iter := hiter 5
      rw [h5QD yB, inv_one, one_mul, mul_one] at h5iter
      have hmod : aB ^ (3 ^ 5) = aB ^ 3 := by
        have hm := pow_mod_five_eq aB (h5QD aB) (3 ^ 5)
        have hval : (3 ^ 5) % 5 = 3 := by decide
        rw [hval] at hm
        exact hm
      exact h5iter.trans hmod
    have haB_one : aB = 1 := by
      have ha2 : aB ^ 2 = 1 := by
        apply mul_left_cancel (a := aB)
        calc aB * aB ^ 2 = aB ^ 3 := by group
          _ = aB := haB_eq_cube.symm
          _ = aB * 1 := (mul_one aB).symm
      calc aB = (aB ^ 2) ^ 3 := (exp5_sq_cube h5QD aB).1.symm
        _ = 1 := by rw [ha2, one_pow]
    have hxB_one : πD x = 1 := by
      have h : πD x = aB⁻¹ := by dsimp [aB, a]; rw [map_inv, inv_inv]
      rw [h, haB_one, inv_one]
    have hQD_cyc : Subgroup.closure ({yB} : Set QD) = ⊤ := by
      have htop : (Subgroup.closure ({x, y} : Set G)).map πD = ⊤ := by
        rw [hgen, Subgroup.map_top]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective ND)
      rw [MonoidHom.map_closure, Set.image_pair, hxB_one] at htop
      rw [eq_top_iff, ← htop, Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact one_mem _
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact Subgroup.subset_closure (Set.mem_singleton yB)
    have hQD_fin_sub : Finite ↥(Subgroup.closure ({yB} : Set QD)) :=
      finite_closure_singleton_of_exp_five h5QD yB
    rw [hQD_cyc] at hQD_fin_sub
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr
      (@Finite.of_equiv _ _ hQD_fin_sub Subgroup.topEquiv.toEquiv)
  -- Step 4: `MixedPartners` §4 + Dicman's lemma makes `normalClosure {E}` finite, and quotient is ≤ 25!
  have hCE_fi := hMixedFC hT_top hND_fi
  let NE := Subgroup.normalClosure ({E} : Set G)
  have hNE_fin : Finite ↥NE := fc_element_normalClosure_finite h5 E hCE_fi
  let QE := G ⧸ NE
  let πE : G →* QE := QuotientGroup.mk' NE
  have h5QE : IsExponentFive QE := by
    intro u; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective NE u
    rw [← map_pow, h5 g, map_one]
  have hE_bar : πE E = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton E))
  have hv_bar : πE v = 1 := by
    have hvE : v = P * E * P⁻¹ := by dsimp [E]; group
    rw [hvE, map_mul, map_mul, map_inv, hE_bar, mul_one, mul_inv_cancel]
  have hD2_bar : (πE D) ^ 2 = πE a := by
    have hid : a⁻¹ * v * a ^ 2 = D ^ 2 := by
      dsimp [v, D]; simp only [pow_succ, pow_zero, one_mul]; group
    have hm := congrArg πE hid
    rw [map_mul, map_mul, map_inv, map_pow, map_pow, hv_bar, mul_one] at hm
    calc (πE D) ^ 2 = (πE a)⁻¹ * (πE a) ^ 2 := hm.symm
      _ = πE a := by group
  have hD_bar_a3 : πE D = (πE a) ^ 3 := by
    calc πE D = ((πE D) ^ 2) ^ 3 := (exp5_sq_cube h5QE (πE D)).1.symm
      _ = (πE a) ^ 3 := by rw [hD2_bar]
  have hq_eq_a : πE q = πE a := by
    have hDdef : πE D = πE q * (πE a) ^ 2 := by simp [D]
    rw [hD_bar_a3] at hDdef
    apply mul_right_cancel (b := (πE a) ^ 2)
    calc πE q * (πE a) ^ 2 = (πE a) ^ 3 := hDdef.symm
      _ = πE a * (πE a) ^ 2 := by group
  have hcomm_xy_QE : Commute (πE x) (πE y) := by
    have hcomm_ay : (πE y)⁻¹ * πE a * πE y = πE a := by
      simpa [q, map_mul, map_inv] using hq_eq_a
    have hay : Commute (πE a) (πE y) := by
      change πE a * πE y = πE y * πE a
      calc πE a * πE y = πE y * ((πE y)⁻¹ * πE a * πE y) := by group
        _ = πE y * πE a := by rw [hcomm_ay]
    have hx_inv : πE x = (πE a)⁻¹ := by dsimp [a]; rw [map_inv, inv_inv]
    rw [hx_inv]
    exact hay.inv_left
  have hgen_QE : Subgroup.closure ({πE x, πE y} : Set QE) = ⊤ := by
    rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective NE)
  have hQE_fin : Finite QE := finite_two_gen_abelian_exp_five h5QE (πE x) (πE y) hgen_QE hcomm_xy_QE
  exact finite_of_normal_quotient_finite NE hNE_fin hQE_fin

/-! ### `S112` (`ADIANSHIFT.md` §§1–3): All Four Equivalences Under `[A, P] = 1` -/

section AdianShiftFormalization

private lemma adianShift_seed_closures {G : Type*} [Group G] (h5 : IsExponentFive G) (a b : G) :
    let t := b ^ 2
    let s := t⁻¹ * a
    let A := a⁻¹ * (t⁻¹ * a * t)
    let D := b * a ^ 2
    Subgroup.closure ({A, D} : Set G) = Subgroup.closure ({s, t⁻¹ * s * t} : Set G) ∧
      Subgroup.closure ({s, t} : Set G) = Subgroup.closure ({a, b} : Set G) := by
  intro t s A D
  have hA : A = s⁻¹ * (t⁻¹ * s * t) := by dsimp [A, s, t]; group
  have hD : D = (t⁻¹ * s * t) * s := by
    calc D = b ^ 5 * ((t⁻¹ * s * t) * s) := by
          dsimp [D, s, t]; simp only [pow_succ, pow_zero, one_mul]; group
      _ = (t⁻¹ * s * t) * s := by rw [h5 b, one_mul]
  have hs_extract : (D * A) ^ 3 * A⁻¹ = s := by
    rw [hD, hA]
    set w := t⁻¹ * s * t
    calc (w * s * (s⁻¹ * w)) ^ 3 * (s⁻¹ * w)⁻¹ = w ^ 5 * s := by
          simp only [pow_succ, pow_zero, one_mul]; group
      _ = s := by rw [h5 w, one_mul]
  constructor
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · rw [hA]
        exact mul_mem (inv_mem (Subgroup.subset_closure (Set.mem_insert s _)))
          (Subgroup.subset_closure (Set.mem_insert_of_mem s (Set.mem_singleton _)))
      · obtain rfl := Set.mem_singleton_iff.mp hz
        rw [hD]
        exact mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem s (Set.mem_singleton _)))
          (Subgroup.subset_closure (Set.mem_insert s _))
    · rw [Subgroup.closure_le]
      intro z hz
      have hAm : A ∈ Subgroup.closure ({A, D} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert A {D})
      have hDm : D ∈ Subgroup.closure ({A, D} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem A (Set.mem_singleton D))
      have hsm : s ∈ Subgroup.closure ({A, D} : Set G) := by
        rw [← hs_extract]
        exact mul_mem (pow_mem (mul_mem hDm hAm) 3) (inv_mem hAm)
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact hsm
      · obtain rfl := Set.mem_singleton_iff.mp hz
        have hw : s * A = t⁻¹ * s * t := by rw [hA]; group
        rw [← hw]
        exact mul_mem hsm hAm
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact mul_mem (inv_mem (pow_mem (Subgroup.subset_closure
          (Set.mem_insert_of_mem a (Set.mem_singleton b))) 2))
          (Subgroup.subset_closure (Set.mem_insert a {b}))
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))) 2
    · rw [Subgroup.closure_le]
      intro z hz
      have hsm : s ∈ Subgroup.closure ({s, t} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert s {t})
      have htm : t ∈ Subgroup.closure ({s, t} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem s (Set.mem_singleton t))
      rcases Set.mem_insert_iff.mp hz with hza | hz
      · rw [hza]
        have ha : t * s = a := by dsimp [s]; group
        rw [← ha]
        exact mul_mem htm hsm
      · rw [Set.mem_singleton_iff.mp hz]
        have hb : t ^ 3 = b := (exp5_sq_cube h5 b).1
        rw [← hb]
        exact pow_mem htm 3

private lemma adianShift_finite_of_AD_finite {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a y : G) (hgen : Subgroup.closure ({a, y} : Set G) = ⊤)
    (hAD : Finite ↥(Subgroup.closure
      ({a⁻¹ * (((y⁻¹ * a * y) ^ 2)⁻¹ * a * (y⁻¹ * a * y) ^ 2),
        (y⁻¹ * a * y) * a ^ 2} : Set G))) :
    Finite G := by
  set b := y⁻¹ * a * y
  rcases adianShift_seed_closures h5 a b with ⟨h1, h2⟩
  rw [h1, exponent_five_adjacent_finite_iff h5, h2] at hAD
  rw [ exponent_five_adjacent_finite_iff h5 a y ] at hAD
  rw [hgen] at hAD
  exact @Finite.of_equiv _ _ hAD Subgroup.topEquiv.toEquiv

/-- Pure-Mathlib axiomatization of the partner subgroup `F(w) = {g ∈ G : Finite ⟨w, g⟩}` and
external two-pair / adjacent centralization (`PartnerSubgroup.md`, `FinitePartners.md`), isolating
the finite-table layer calculation cleanly from the `S112` (`ADIANSHIFT.md`) deductions. -/
structure PartnerSystem (G : Type*) [Group G] where
  /-- Partner subgroup `F(w) = {g ∈ G : Finite ⟨w, g⟩}`. -/
  F : G → Subgroup G
  /-- Membership characterization of `F(w)`. -/
  mem_F : ∀ w g : G, g ∈ F w ↔ Finite ↥(Subgroup.closure ({w, g} : Set G))
  /-- Two-pair centralization: a common partner of `u` and `w` centralizes `K_{⟨u, w⟩}`. -/
  two_cent : ∀ p u w : G, u ∈ F p → w ∈ F p →
    ∀ k ∈ finiteResidual ↥(Subgroup.closure ({u, w} : Set G)), Commute p (k : G)
  /-- External adjacent centralization: a common partner of `u` and `t⁻¹ u t` centralizes `K_{⟨u, t⟩}`. -/
  adj_cent : ∀ p u t : G, u ∈ F p → t⁻¹ * u * t ∈ F p →
    ∀ k ∈ finiteResidual ↥(Subgroup.closure ({u, t} : Set G)), Commute p (k : G)

/-- **`ADIANSHIFT.md` §1 (`S112`) First Equivalence (`D ∈ F(z) ↔ Finite G`):** In any `2`-generated
group `G = ⟨a, y⟩` of exponent dividing `5` satisfying the forward equation `Commute A P`
(`b = y⁻¹ a y`, `P = y⁻² a`, `A = a⁻¹ (b⁻² a b²)`, `D = b a²`, `z = P D P⁻¹`) and equipped with a
`PartnerSystem G` and `[(finiteResidual ↥⟨a, b⟩).FiniteIndex]`, `⟨D, z⟩` is finite iff `G` is
finite. -/
theorem adianShift_D_z_finite_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G) (a y : G) (hgen : Subgroup.closure ({a, y} : Set G) = ⊤)
    (hcommAP : Commute (a⁻¹ * (((y⁻¹ * a * y) ^ 2)⁻¹ * a * (y⁻¹ * a * y) ^ 2))
      ((y ^ 2)⁻¹ * a))
    (hfiH : (finiteResidual ↥(Subgroup.closure ({a, y⁻¹ * a * y} : Set G))).FiniteIndex) :
    Finite ↥(Subgroup.closure
      ({(y⁻¹ * a * y) * a ^ 2,
        ((y ^ 2)⁻¹ * a) * ((y⁻¹ * a * y) * a ^ 2) * ((y ^ 2)⁻¹ * a)⁻¹} : Set G)) ↔
      Finite G := by
  set b := y⁻¹ * a * y
  set P := (y ^ 2)⁻¹ * a
  set A := a⁻¹ * ((b ^ 2)⁻¹ * a * b ^ 2)
  set D := b * a ^ 2
  set z := P * D * P⁻¹
  set H := Subgroup.closure ({a, b} : Set G)
  constructor
  · intro hDz
    have hz_eq : P⁻¹⁻¹ * D * P⁻¹ = z := by dsimp [z]; group
    rw [← hz_eq, exponent_five_adjacent_finite_iff h5 D P⁻¹] at hDz
    have hPD : Finite ↥(Subgroup.closure ({P, D} : Set G)) := by
      have hcl : Subgroup.closure ({P, D} : Set G) = Subgroup.closure ({D, P⁻¹} : Set G) := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · have hmem : (P⁻¹)⁻¹ ∈ Subgroup.closure ({D, P⁻¹} : Set G) :=
              inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem D (Set.mem_singleton P⁻¹)))
            rwa [inv_inv] at hmem
          · obtain rfl := Set.mem_singleton_iff.mp hx
            exact Subgroup.subset_closure (Set.mem_insert D {P⁻¹})
        · rw [Subgroup.closure_le]
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact Subgroup.subset_closure (Set.mem_insert_of_mem P (Set.mem_singleton D))
          · obtain rfl := Set.mem_singleton_iff.mp hx
            exact inv_mem (Subgroup.subset_closure (Set.mem_insert P {D}))
      rwa [hcl]
    have hPA : Finite ↥(Subgroup.closure ({P, A} : Set G)) :=
      finite_two_gen_abelian_exp_five (fun u : ↥(Subgroup.closure ({P, A} : Set G)) ↦
        Subtype.ext (h5 u.1))
        ⟨P, Subgroup.subset_closure (Set.mem_insert P {A})⟩
        ⟨A, Subgroup.subset_closure (Set.mem_insert_of_mem P (Set.mem_singleton A))⟩
        (subtype_closure_pair_eq_top P A)
        (Subtype.ext hcommAP.symm.eq)
    have hAD_le_FP : Subgroup.closure ({A, D} : Set G) ≤ ps.F P := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact (ps.mem_F P A).mpr hPA
      · obtain rfl := Set.mem_singleton_iff.mp hu
        exact (ps.mem_F P D).mpr hPD
    set t := b ^ 2
    set s := t⁻¹ * a
    rcases adianShift_seed_closures h5 a b with ⟨hAD_eq, hst_eq⟩
    rw [hAD_eq] at hAD_le_FP
    have hs_FP : s ∈ ps.F P := hAD_le_FP (Subgroup.subset_closure (Set.mem_insert s _))
    have hst_FP : t⁻¹ * s * t ∈ ps.F P :=
      hAD_le_FP (Subgroup.subset_closure (Set.mem_insert_of_mem s (Set.mem_singleton _)))
    let KH : Subgroup G := (finiteResidual ↥H).map H.subtype
    have hP_cent_KH : ∀ k ∈ KH, Commute P k := by
      rintro _ ⟨k, hk, rfl⟩
      let iso : ↥(Subgroup.closure ({s, t} : Set G)) ≃* ↥H := MulEquiv.subgroupCongr hst_eq
      have hk' : iso.symm k ∈ finiteResidual ↥(Subgroup.closure ({s, t} : Set G)) := by
        simpa using map_finiteResidual_le iso.symm.toMonoidHom ⟨k, hk, rfl⟩
      exact ps.adj_cent P s t hs_FP hst_FP (iso.symm k) hk'
    have hHP_top : H ⊔ Subgroup.closure ({P} : Set G) = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hua | hu
      · rw [hua]
        exact Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_insert a {b}))
      · rw [Set.mem_singleton_iff.mp hu]
        have ha_mem : a ∈ H ⊔ Subgroup.closure ({P} : Set G) :=
          Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_insert a {b}))
        have hP_mem : P ∈ H ⊔ Subgroup.closure ({P} : Set G) :=
          Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton P))
        have hy2_inv : P * a⁻¹ = (y ^ 2)⁻¹ := by dsimp [P]; group
        have hy_eq : ((P * a⁻¹)⁻¹) ^ 3 = y := by
          rw [hy2_inv, inv_inv]
          exact (exp5_sq_cube h5 y).1
        rw [← hy_eq]
        exact pow_mem (inv_mem (mul_mem hP_mem (inv_mem ha_mem))) 3
    have hKH_norm : KH.Normal := by
      refine ⟨fun k hk g ↦ ?_⟩
      have hg : g ∈ Subgroup.closure ((H : Set G) ∪ (Subgroup.closure ({P} : Set G) : Set G)) := by
        rw [← Subgroup.sup_eq_closure, hHP_top]; trivial
      revert k hk
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · intro w hw k hk
        rcases Set.mem_union (x := w) (H : Set G) (Subgroup.closure ({P} : Set G) : Set G) |>.mp hw
          with hwH | hwP
        · rcases hk with ⟨k0, hk0, rfl⟩
          exact ⟨⟨w, hwH⟩ * k0 * ⟨w, hwH⟩⁻¹,
            (finiteResidual_normal ↥H).conj_mem k0 hk0 ⟨w, hwH⟩, rfl⟩
        · have hcomm_w : ∀ k1 ∈ KH, Commute w k1 := by
            refine Subgroup.closure_induction
              (fun p hp k1 hk1 ↦ by
                obtain rfl := Set.mem_singleton_iff.mp hp
                exact hP_cent_KH k1 hk1)
              (fun k1 _ ↦ Commute.one_left k1)
              (fun _ _ _ _ ha hb k1 hk1 ↦ (ha k1 hk1).mul_left (hb k1 hk1))
              (fun _ _ ha k1 hk1 ↦ (ha k1 hk1).inv_left) hwP
          have hwk : w * k * w⁻¹ = k := by
            calc w * k * w⁻¹ = k * w * w⁻¹ := by rw [(hcomm_w k hk).eq]
              _ = k := by group
          rwa [hwk]
      · intro k hk; simpa using hk
      · intro g1 g2 _ _ ih1 ih2 k hk
        have h2 : g2 * k * g2⁻¹ ∈ KH := ih2 k hk
        have h1 : g1 * (g2 * k * g2⁻¹) * g1⁻¹ ∈ KH := ih1 _ h2
        have heq : (g1 * g2) * k * (g1 * g2)⁻¹ = g1 * (g2 * k * g2⁻¹) * g1⁻¹ := by group
        rwa [heq]
      · intro g1 _ ih1 k hk
        -- Since `g1 ^ 5 = 1`, `g1⁻¹ = g1 ^ 4`!
        have hg4 : g1 ^ 4 * k * (g1 ^ 4)⁻¹ ∈ KH := by
          have s1 := ih1 k hk
          have s2 := ih1 _ s1
          have s3 := ih1 _ s2
          have s4 := ih1 _ s3
          have heq : g1 ^ 4 * k * (g1 ^ 4)⁻¹ =
              g1 * (g1 * (g1 * (g1 * k * g1⁻¹) * g1⁻¹) * g1⁻¹) * g1⁻¹ := by
            simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
          rwa [heq]
        have hinv_eq : g1⁻¹ = g1 ^ 4 := by
          apply mul_left_cancel (a := g1)
          rw [mul_inv_cancel]
          calc (1 : G) = g1 ^ 5 := (h5 g1).symm
            _ = g1 * g1 ^ 4 := by group
        rwa [hinv_eq]
    have : KH.Normal := hKH_norm
    let Q := G ⧸ KH
    let π : G →* Q := QuotientGroup.mk' KH
    have h5Q : IsExponentFive Q := by
      intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective KH q
      rw [← map_pow, h5 g, map_one]
    have hHQ_fin : Finite ↥(Subgroup.closure ({π a, π b} : Set Q)) := by
      have : Finite (↥H ⧸ finiteResidual ↥H) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp hfiH
      let toHQ : ↥H →* ↥(Subgroup.closure ({π a, π b} : Set Q)) :=
        (π.comp H.subtype).codRestrict (Subgroup.closure ({π a, π b} : Set Q)) (fun h ↦ by
          have hmap : H.map π = Subgroup.closure ({π a, π b} : Set Q) := by
            rw [MonoidHom.map_closure, Set.image_pair]
          rw [← hmap]
          exact ⟨h.1, h.2, rfl⟩)
      have hker : finiteResidual ↥H ≤ toHQ.ker := by
        intro k hk
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        change π k.1 = 1
        exact (QuotientGroup.eq_one_iff _).mpr ⟨k, hk, rfl⟩
      let desc : ↥H ⧸ finiteResidual ↥H →* ↥(Subgroup.closure ({π a, π b} : Set Q)) :=
        QuotientGroup.lift (finiteResidual ↥H) toHQ hker
      have hsurj : Function.Surjective desc := by
        rintro ⟨q, hq⟩
        have hmap : H.map π = Subgroup.closure ({π a, π b} : Set Q) := by
          rw [MonoidHom.map_closure, Set.image_pair]
        rw [← hmap] at hq
        rcases hq with ⟨h, hh, rfl⟩
        exact ⟨QuotientGroup.mk ⟨h, hh⟩, rfl⟩
      exact Finite.of_surjective desc hsurj
    have hQ_fin : Finite Q := by
      have hb_eq : π b = (π y)⁻¹ * π a * π y := by simp [b]
      rw [hb_eq, exponent_five_adjacent_finite_iff h5Q (π a) (π y)] at hHQ_fin
      have htop : Subgroup.closure ({π a, π y} : Set Q) = ⊤ := by
        rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective KH)
      rw [htop] at hHQ_fin
      exact @Finite.of_equiv _ _ hHQ_fin Subgroup.topEquiv.toEquiv
    have hKH_fi : KH.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hQ_fin
    have hKH_le_CP : KH ≤ Subgroup.centralizer ({P} : Set G) := by
      intro k hk
      exact Subgroup.mem_centralizer_iff.mpr fun p hp ↦ by
        obtain rfl := Set.mem_singleton_iff.mp hp
        exact (hP_cent_KH k hk).eq
    have hCP_fi : (Subgroup.centralizer ({P} : Set G)).FiniteIndex :=
      Subgroup.finiteIndex_of_le hKH_le_CP
    let NP := Subgroup.normalClosure ({P} : Set G)
    have hNP_fin : Finite ↥NP := fc_element_normalClosure_finite h5 P hCP_fi
    let QP := G ⧸ NP
    let πP : G →* QP := QuotientGroup.mk' NP
    have h5QP : IsExponentFive QP := by
      intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective NP q
      rw [← map_pow, h5 g, map_one]
    have hP_bar : πP P = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton P))
    have hy_in_a : πP y = (πP a) ^ 3 := by
      have hy2 : (πP y) ^ 2 = πP a := by
        have h1 : ((πP y) ^ 2)⁻¹ * πP a = 1 := by simpa [P] using hP_bar
        calc (πP y) ^ 2 = ((πP y) ^ 2) * (((πP y) ^ 2)⁻¹ * πP a) := by rw [h1, mul_one]
          _ = πP a := by group
      calc πP y = ((πP y) ^ 2) ^ 3 := (exp5_sq_cube h5QP (πP y)).1.symm
        _ = (πP a) ^ 3 := by rw [hy2]
    have hQP_cyc : Subgroup.closure ({πP a} : Set QP) = ⊤ := by
      have htop : (Subgroup.closure ({a, y} : Set G)).map πP = ⊤ := by
        rw [hgen, Subgroup.map_top]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective NP)
      rw [MonoidHom.map_closure, Set.image_pair, hy_in_a] at htop
      rw [eq_top_iff, ← htop, Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact Subgroup.subset_closure (Set.mem_singleton (πP a))
      · obtain rfl := Set.mem_singleton_iff.mp hu
        exact pow_mem (Subgroup.subset_closure (Set.mem_singleton (πP a))) 3
    have hQP_fin_sub : Finite ↥(Subgroup.closure ({πP a} : Set QP)) :=
      finite_closure_singleton_of_exp_five h5QP (πP a)
    rw [hQP_cyc] at hQP_fin_sub
    have hQP_fin : Finite QP := @Finite.of_equiv _ _ hQP_fin_sub Subgroup.topEquiv.toEquiv
    exact finite_of_normal_quotient_finite NP hNP_fin hQP_fin
  · intro hfinG
    have : Finite G := hfinG
    exact Subtype.finite

private def commBracketIter {G : Type*} [Group G] (A : G) : ℕ → G → G
  | 0, w => w
  | i + 1, w =>
    let u := commBracketIter A i w
    u⁻¹ * (A⁻¹ * u * A)

private lemma commBracketIter_finite_descent {G : Type*} [Group G] (h5 : IsExponentFive G)
    (A : G) :
    ∀ (i : ℕ) (w : G),
      Finite ↥(Subgroup.closure ({commBracketIter A i w, A} : Set G)) →
        Finite ↥(Subgroup.closure ({w, A} : Set G)) := by
  intro i
  induction i with
  | zero =>
    intro _ h
    exact h
  | succ i ih =>
    intro w h
    set u := commBracketIter A i w
    have hstep : commBracketIter A (i + 1) w = u⁻¹ * (A⁻¹ * u * A) := rfl
    rw [hstep] at h
    have hcl : Subgroup.closure ({u⁻¹ * (A⁻¹ * u * A), A} : Set G) =
        Subgroup.closure ({A, u⁻¹ * A * u} : Set G) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · have hAm : A ∈ Subgroup.closure ({A, u⁻¹ * A * u} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert A _)
          have huAum : u⁻¹ * A * u ∈ Subgroup.closure ({A, u⁻¹ * A * u} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem A (Set.mem_singleton _))
          have hmem : (u⁻¹ * A * u)⁻¹ * A ∈ Subgroup.closure ({A, u⁻¹ * A * u} : Set G) :=
            mul_mem (inv_mem huAum) hAm
          have heq : (u⁻¹ * A * u)⁻¹ * A = u⁻¹ * (A⁻¹ * u * A) := by group
          rwa [heq] at hmem
        · rw [Set.mem_singleton_iff.mp hx]
          exact Subgroup.subset_closure (Set.mem_insert A _)
      · rw [Subgroup.closure_le]
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hxA | hx
        · rw [hxA]
          exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton A))
        · rw [Set.mem_singleton_iff.mp hx]
          have hbrm : u⁻¹ * (A⁻¹ * u * A) ∈
              Subgroup.closure ({u⁻¹ * (A⁻¹ * u * A), A} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert _ _)
          have hAm : A ∈ Subgroup.closure ({u⁻¹ * (A⁻¹ * u * A), A} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton A))
          have hmem : A * (u⁻¹ * (A⁻¹ * u * A))⁻¹ ∈
              Subgroup.closure ({u⁻¹ * (A⁻¹ * u * A), A} : Set G) :=
            mul_mem hAm (inv_mem hbrm)
          have heq : A * (u⁻¹ * (A⁻¹ * u * A))⁻¹ = u⁻¹ * A * u := by group
          rwa [heq] at hmem
    rw [hcl, exponent_five_adjacent_finite_iff h5 A u, Set.pair_comm A u] at h
    exact ih w h

private lemma commBracketIter_mem_lcs {Q : Type*} [Group Q] (A w : Q) :
    ∀ i : ℕ, commBracketIter A i w ∈ (⊤ : Subgroup Q).lowerCentralSeries i := by
  intro i
  induction i with
  | zero =>
    simp [commBracketIter, Subgroup.lowerCentralSeries_zero]
  | succ i ih =>
    set u := commBracketIter A i w
    have hstep : commBracketIter A (i + 1) w = u⁻¹ * (A⁻¹ * u * A) := rfl
    rw [hstep]
    have hcomm : ⁅u⁻¹, A⁻¹⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries (i + 1) := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (inv_mem ih) (Subgroup.mem_top A⁻¹)
    have heq : ⁅u⁻¹, A⁻¹⁆ = u⁻¹ * (A⁻¹ * u * A) := by
      change u⁻¹ * A⁻¹ * (u⁻¹)⁻¹ * (A⁻¹)⁻¹ = _; group
    rwa [← heq]

/-- **`ADIANSHIFT.md` §2 (`S112`) Second Equivalence (Finite `H`-Orbit of `z` `↔ Finite G`):**
In any `2`-generated group `G = ⟨a, y⟩` of exponent dividing `5` satisfying `Commute A P` and
`[(finiteResidual ↥⟨a, b⟩).FiniteIndex]`, the `H`-conjugacy orbit `{(h : G)⁻¹ * z * h | h : H}` of
`z = P D P⁻¹` (`H = ⟨a, b⟩`) is finite if and only if `G` is finite (**zero `PartnerSystem`
hypotheses needed!**). -/
theorem adianShift_orbit_finite_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a y : G) (hgen : Subgroup.closure ({a, y} : Set G) = ⊤)
    (hcommAP : Commute (a⁻¹ * (((y⁻¹ * a * y) ^ 2)⁻¹ * a * (y⁻¹ * a * y) ^ 2))
      ((y ^ 2)⁻¹ * a))
    (hfiH : (finiteResidual ↥(Subgroup.closure ({a, y⁻¹ * a * y} : Set G))).FiniteIndex) :
    (Set.range fun h : ↥(Subgroup.closure ({a, y⁻¹ * a * y} : Set G)) ↦
      (h : G)⁻¹ * (((y ^ 2)⁻¹ * a) * ((y⁻¹ * a * y) * a ^ 2) * ((y ^ 2)⁻¹ * a)⁻¹) * (h : G)).Finite ↔
      Finite G := by
  set b := y⁻¹ * a * y
  set P := (y ^ 2)⁻¹ * a
  set A := a⁻¹ * ((b ^ 2)⁻¹ * a * b ^ 2)
  set D := b * a ^ 2
  set z := P * D * P⁻¹
  set H := Subgroup.closure ({a, b} : Set G)
  constructor
  · intro horb
    -- Step 1: Finite `H`-orbit of `z` implies `[z, K_H] = 1`!
    let StabH : Subgroup ↥H :=
      { carrier := {h : ↥H | Commute z (h : G)}
        one_mem' := Commute.one_right z
        mul_mem' := fun ha hb ↦ ha.mul_right hb
        inv_mem' := fun ha ↦ ha.inv_right }
    let orbMap : ↥H ⧸ StabH →
        ↥(Set.range fun h : ↥H ↦ (h : G)⁻¹ * z * (h : G)) :=
      Quotient.lift (fun h : ↥H ↦ ⟨(h : G) * z * (h : G)⁻¹, ⟨h⁻¹, by simp⟩⟩) (fun h1 h2 h12 ↦ by
        apply Subtype.ext
        have hm : h1⁻¹ * h2 ∈ StabH := QuotientGroup.leftRel_apply.mp h12
        have hcz : z * (h1.1⁻¹ * h2.1) = (h1.1⁻¹ * h2.1) * z := hm.eq
        dsimp
        calc h1.1 * z * h1.1⁻¹
            = h1.1 * (z * (h1.1⁻¹ * h2.1) * (h1.1⁻¹ * h2.1)⁻¹) * h1.1⁻¹ := by group
          _ = h1.1 * (((h1.1⁻¹ * h2.1) * z) * (h1.1⁻¹ * h2.1)⁻¹) * h1.1⁻¹ := by rw [hcz]
          _ = h2.1 * z * h2.1⁻¹ := by group)
    have hinj_orb : Function.Injective orbMap := by
      intro q1 q2 hq
      obtain ⟨h1, rfl⟩ := QuotientGroup.mk_surjective q1
      obtain ⟨h2, rfl⟩ := QuotientGroup.mk_surjective q2
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ?_
      have hv : h1.1 * z * h1.1⁻¹ = h2.1 * z * h2.1⁻¹ := congrArg Subtype.val hq
      change z * (h1.1⁻¹ * h2.1) = (h1.1⁻¹ * h2.1) * z
      calc z * (h1.1⁻¹ * h2.1) = h1.1⁻¹ * (h1.1 * z * h1.1⁻¹) * h2.1 := by group
        _ = h1.1⁻¹ * (h2.1 * z * h2.1⁻¹) * h2.1 := by rw [hv]
        _ = (h1.1⁻¹ * h2.1) * z := by group
    have : Finite ↥(Set.range fun h : ↥H ↦ (h : G)⁻¹ * z * (h : G)) := horb.to_subtype
    have hStab_quot_fin : Finite (↥H ⧸ StabH) := Finite.of_injective orbMap hinj_orb
    have : StabH.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hStab_quot_fin
    have hCore_fi : StabH.normalCore.FiniteIndex := inferInstance
    have hKH_le_Stab : finiteResidual ↥H ≤ StabH := by
      intro k hk
      have h1 : k ∈ StabH.normalCore :=
        Subgroup.mem_sInf.mp hk StabH.normalCore ⟨inferInstance, hCore_fi⟩
      exact StabH.normalCore_le h1
    let KH : Subgroup G := (finiteResidual ↥H).map H.subtype
    let C : Subgroup G := Subgroup.centralizer (KH : Set G)
    have hz_in_C : z ∈ C := by
      refine Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      exact (hKH_le_Stab hk).symm.eq
    -- Step 2: `S112` §2 commuting-shift nilpotent descent on `J = P H P⁻¹` and `U = P K_H P⁻¹`!
    let J : Subgroup G := H.map (MulAut.conj P).toMonoidHom
    let U : Subgroup G := KH.map (MulAut.conj P).toMonoidHom
    have hD_in_H : D ∈ H :=
      mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b)))
        (pow_mem (Subgroup.subset_closure (Set.mem_insert a {b})) 2)
    have hz_in_J : z ∈ J := ⟨D, hD_in_H, rfl⟩
    have hA_in_H : A ∈ H :=
      mul_mem (inv_mem (Subgroup.subset_closure (Set.mem_insert a {b})))
        (mul_mem (mul_mem (inv_mem (pow_mem (Subgroup.subset_closure
          (Set.mem_insert_of_mem a (Set.mem_singleton b))) 2))
          (Subgroup.subset_closure (Set.mem_insert a {b})))
          (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))) 2))
    have hA_in_J : A ∈ J := by
      refine ⟨A, hA_in_H, ?_⟩
      change P * A * P⁻¹ = A
      calc P * A * P⁻¹ = A * P * P⁻¹ := by rw [hcommAP.symm.eq]
        _ = A := by group
    have hA_norm_KH : ∀ k ∈ KH, A⁻¹ * k * A ∈ KH := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨⟨A, hA_in_H⟩⁻¹ * k * ⟨A, hA_in_H⟩,
        by simpa using (finiteResidual_normal ↥H).conj_mem k hk ⟨A, hA_in_H⟩⁻¹, rfl⟩
    have hA_norm_KH_fwd : ∀ k ∈ KH, A * k * A⁻¹ ∈ KH := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨⟨A, hA_in_H⟩ * k * ⟨A, hA_in_H⟩⁻¹,
        (finiteResidual_normal ↥H).conj_mem k hk ⟨A, hA_in_H⟩, rfl⟩
    have hA_in_normC : ∀ g ∈ C, A⁻¹ * g * A ∈ C := by
      intro g hg
      refine Subgroup.mem_centralizer_iff.mpr fun k hk ↦ ?_
      have hk' : A * k * A⁻¹ ∈ KH := hA_norm_KH_fwd k hk
      have hcomm_gk : (A * k * A⁻¹) * g = g * (A * k * A⁻¹) :=
        Subgroup.mem_centralizer_iff.mp hg _ hk'
      calc k * (A⁻¹ * g * A) = A⁻¹ * ((A * k * A⁻¹) * g) * A := by group
        _ = A⁻¹ * (g * (A * k * A⁻¹)) * A := by rw [hcomm_gk]
        _ = (A⁻¹ * g * A) * k := by group
    -- `[C ⊓ U, P⁻¹ (C ⊓ U) P] = 1`, so `C ⊓ U` is 2-Engel -> class ≤ 2 -> solvable -> locally finite!
    have hCU_comm_shift : ∀ u1 ∈ C ⊓ U, ∀ u2 ∈ C ⊓ U, Commute u1 (P⁻¹ * u2 * P) := by
      rintro u1 ⟨hu1C, _⟩ u2 ⟨_, ⟨k2, hk2, rfl⟩⟩
      change u1 * (P⁻¹ * (P * k2 * P⁻¹) * P) = (P⁻¹ * (P * k2 * P⁻¹) * P) * u1
      have heq : P⁻¹ * (P * k2 * P⁻¹) * P = k2 := by group
      rw [heq]
      exact (Subgroup.mem_centralizer_iff.mp hu1C k2 hk2).symm
    have hCU_engel : ∀ x ∈ (⊤ : Subgroup ↥(C ⊓ U)), ∀ y ∈ (⊤ : Subgroup ↥(C ⊓ U)),
        Commute x ⁅x, y⁆ := by
      have heng := commuting_translate_two_engel h5 (C ⊓ U) P hCU_comm_shift
      intro x _ y _
      exact Subtype.ext (heng x.1 x.2 y.1 y.2)
    have h5CU : IsExponentFive ↥(C ⊓ U) := fun u ↦ Subtype.ext (h5 u.1)
    have hCU_class2 : ∀ x y w : ↥(C ⊓ U), ⁅⁅x, y⁆, w⁆ = 1 :=
      two_engel_class_two_of_exp_five h5CU (fun x y ↦ hCU_engel x trivial y trivial)
    have hCU_solv : derivedSeriesStep 2 (C ⊓ U) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      change g ∈ ⁅⁅C ⊓ U, C ⊓ U⁆, ⁅C ⊓ U, C ⊓ U⁆⁆ at hg
      have hcent_der : ⁅C ⊓ U, C ⊓ U⁆ ≤ Subgroup.centralizer (C ⊓ U : Set G) := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        refine Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_
        have h1 : ⁅x, y⁆ * w * ⁅x, y⁆⁻¹ * w⁻¹ = 1 :=
          congrArg Subtype.val (hCU_class2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨w, hw⟩)
        symm
        calc ⁅x, y⁆ * w = (⁅x, y⁆ * w * ⁅x, y⁆⁻¹ * w⁻¹) * (w * ⁅x, y⁆) := by group
          _ = w * ⁅x, y⁆ := by rw [h1, one_mul]
      have hsub : ⁅⁅C ⊓ U, C ⊓ U⁆, C ⊓ U⁆ = ⊥ := by
        rw [← le_bot_iff, Subgroup.commutator_le]
        intro c1 hc1 c2 hc2
        have hcm : c2 * c1 = c1 * c2 :=
          Subgroup.mem_centralizer_iff.mp (hcent_der hc1) c2 hc2
        rw [Subgroup.mem_bot]
        change c1 * c2 * c1⁻¹ * c2⁻¹ = 1
        calc c1 * c2 * c1⁻¹ * c2⁻¹ = (c1 * c2) * c1⁻¹ * c2⁻¹ := by group
          _ = (c2 * c1) * c1⁻¹ * c2⁻¹ := by rw [hcm]
          _ = 1 := by group
      have hmono : ⁅⁅C ⊓ U, C ⊓ U⁆, ⁅C ⊓ U, C ⊓ U⁆⁆ ≤ ⁅⁅C ⊓ U, C ⊓ U⁆, C ⊓ U⁆ :=
        Subgroup.commutator_mono le_rfl (Subgroup.commutator_le.mpr fun x hx y hy ↦
          mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy))
      have h0 := hmono hg
      rwa [hsub, Subgroup.mem_bot] at h0
    -- `J ≃* H` via `MulAut.conj P`, so `U = P K_H P⁻¹` is normal of finite index in `J`!
    let isoHJ : ↥H ≃* ↥J := Subgroup.equivMapOfInjective H _ (MulAut.conj P).injective
    let UJ : Subgroup ↥J := (finiteResidual ↥H).map isoHJ.toMonoidHom
    have hUJ_norm : UJ.Normal := by
      refine ⟨fun u hu j ↦ ?_⟩
      rcases hu with ⟨k, hk, rfl⟩
      refine ⟨isoHJ.symm j * k * (isoHJ.symm j)⁻¹,
        (finiteResidual_normal ↥H).conj_mem k hk (isoHJ.symm j), ?_⟩
      simp
    have : UJ.Normal := hUJ_norm
    have hUJ_val : ∀ j : ↥J, j ∈ UJ ↔ j.1 ∈ U := by
      intro j
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k.1, ⟨k, hk, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, hkj⟩
        refine ⟨k, hk, Subtype.ext hkj⟩
    let QJ := ↥J ⧸ UJ
    have hQJ_fin : Finite QJ := by
      have : Finite (↥H ⧸ finiteResidual ↥H) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp hfiH
      let fQ : ↥H ⧸ finiteResidual ↥H → QJ :=
        Quotient.lift (fun h ↦ QuotientGroup.mk (isoHJ h)) (fun h1 h2 h12 ↦ by
          apply Quotient.sound
          refine QuotientGroup.leftRel_apply.mpr ?_
          have hm : h1⁻¹ * h2 ∈ finiteResidual ↥H := QuotientGroup.leftRel_apply.mp h12
          change (isoHJ h1)⁻¹ * isoHJ h2 ∈ UJ
          rw [← map_inv, ← map_mul]
          exact ⟨h1⁻¹ * h2, hm, rfl⟩)
      have hsurj : Function.Surjective fQ := by
        intro q
        obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk (isoHJ.symm j), by simp [fQ]⟩
      exact Finite.of_surjective fQ hsurj
    have : Finite QJ := hQJ_fin
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5J : IsExponentFive ↥J := fun j ↦ Subtype.ext (h5 j.1)
    have hP5_QJ : IsPGroup 5 QJ := by
      intro q
      obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨1, by rw [pow_one, ← QuotientGroup.mk_pow, h5J j, QuotientGroup.mk_one]⟩
    obtain ⟨c, hc_bot⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := QJ)).mp hP5_QJ.isNilpotent
    have hw_in_CJ : ∀ i : ℕ, commBracketIter A i z ∈ C ⊓ J := by
      intro i
      induction i with
      | zero => exact ⟨hz_in_C, hz_in_J⟩
      | succ i ih =>
        dsimp [commBracketIter]
        rcases Subgroup.mem_inf.mp ih with ⟨ihC, ihJ⟩
        exact Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem ihC) (hA_in_normC _ ihC),
          mul_mem (inv_mem ihJ) (mul_mem (mul_mem (inv_mem hA_in_J) ihJ) hA_in_J)⟩
    let AJ : ↥J := ⟨A, hA_in_J⟩
    let zJ : ↥J := ⟨z, hz_in_J⟩
    let πJ : ↥J →* QJ := QuotientGroup.mk' UJ
    have hiter_J : ∀ i : ℕ,
        πJ ⟨commBracketIter A i z, (hw_in_CJ i).2⟩ = commBracketIter (πJ AJ) i (πJ zJ) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        dsimp [commBracketIter]
        set wi : ↥J := ⟨commBracketIter A i z, (hw_in_CJ i).2⟩
        have hsub : (⟨wi.1⁻¹ * (A⁻¹ * wi.1 * A), (hw_in_CJ (i + 1)).2⟩ : ↥J) =
            wi⁻¹ * (AJ⁻¹ * wi * AJ) := rfl
        rw [hsub, map_mul, map_inv, map_mul, map_mul, map_inv, ih]
    set wc := commBracketIter A c z
    have hwc_in_U : wc ∈ U := by
      have hm := commBracketIter_mem_lcs (πJ AJ) (πJ zJ) c
      rw [← hiter_J c, hc_bot, Subgroup.mem_bot] at hm
      have hmem_UJ : (⟨wc, (hw_in_CJ c).2⟩ : ↥J) ∈ UJ := (QuotientGroup.eq_one_iff _).mp hm
      exact (hUJ_val _).mp hmem_UJ
    have hwc_in_CU : wc ∈ C ⊓ U := ⟨(hw_in_CJ c).1, hwc_in_U⟩
    have hwcA_in_CU : A⁻¹ * wc * A ∈ C ⊓ U := by
      refine ⟨hA_in_normC wc (hw_in_CJ c).1, ?_⟩
      rcases hwc_in_U with ⟨k, hk, hkwc⟩
      rw [← hkwc]
      have hPA : P * A * P⁻¹ = A := by
        calc P * A * P⁻¹ = (A * P) * P⁻¹ := by rw [hcommAP.symm.eq]
          _ = A := by group
      refine ⟨A⁻¹ * k * A, hA_norm_KH k hk, ?_⟩
      change P * (A⁻¹ * k * A) * P⁻¹ = A⁻¹ * (P * k * P⁻¹) * A
      calc P * (A⁻¹ * k * A) * P⁻¹
          = (P * A * P⁻¹)⁻¹ * (P * k * P⁻¹) * (P * A * P⁻¹) := by group
        _ = A⁻¹ * (P * k * P⁻¹) * A := by rw [hPA]
    let pairCU := Subgroup.closure ({wc, A⁻¹ * wc * A} : Set G)
    have hpairCU_le : pairCU ≤ C ⊓ U := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hwc_in_CU
      · obtain rfl := Set.mem_singleton_iff.mp hx; exact hwcA_in_CU
    have hpairCU_fg : Group.FG ↥pairCU :=
      Group.fg_iff.mpr ⟨{⟨wc, Subgroup.subset_closure (Set.mem_insert _ _)⟩,
        ⟨A⁻¹ * wc * A, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩},
        subtype_closure_pair_eq_top wc (A⁻¹ * wc * A),
        by simp⟩
    have hpairCU_fin : Finite ↥pairCU :=
      exponent_five_derivedSeriesStep_bot_locallyFinite h5 2 (C ⊓ U) hCU_solv
        pairCU hpairCU_le hpairCU_fg
    rw [exponent_five_adjacent_finite_iff h5 wc A] at hpairCU_fin
    have hzA_fin : Finite ↥(Subgroup.closure ({z, A} : Set G)) :=
      commBracketIter_finite_descent h5 A c z hpairCU_fin
    -- Conjugating `⟨z, A⟩` by `P⁻¹` gives `⟨D, A⟩` (`P⁻¹ z P = D` and `P⁻¹ A P = A`)!
    let isoZA : ↥(Subgroup.closure ({z, A} : Set G)) ≃*
        ↥((Subgroup.closure ({z, A} : Set G)).map (MulAut.conj P⁻¹).toMonoidHom) :=
      Subgroup.equivMapOfInjective _ _ (MulAut.conj P⁻¹).injective
    have hmap_ZA : (Subgroup.closure ({z, A} : Set G)).map (MulAut.conj P⁻¹).toMonoidHom =
        Subgroup.closure ({A, D} : Set G) := by
      rw [MonoidHom.map_closure, Set.image_pair]
      change Subgroup.closure ({P⁻¹ * z * P⁻¹⁻¹, P⁻¹ * A * P⁻¹⁻¹} : Set G) = _
      have hzP : P⁻¹ * z * P⁻¹⁻¹ = D := by dsimp [z]; group
      have hAP : P⁻¹ * A * P⁻¹⁻¹ = A := by
        calc P⁻¹ * A * P⁻¹⁻¹ = P⁻¹ * (A * P) := by group
          _ = P⁻¹ * (P * A) := by rw [hcommAP.eq]
          _ = A := by group
      rw [hzP, hAP, Set.pair_comm]
    have hAD_fin : Finite ↥(Subgroup.closure ({A, D} : Set G)) := by
      have hf := @Finite.of_equiv _ _ hzA_fin isoZA.toEquiv
      rwa [hmap_ZA] at hf
    exact adianShift_finite_of_AD_finite h5 a y hgen hAD_fin
  · intro hfinG
    have : Finite G := hfinG
    exact Set.toFinite _

/-- **`ADIANSHIFT.md` §3 (`S112`) Third Equivalence (Two of Five `v^{a^i} ∈ F(z) ↔ Finite G`):**
Under `Commute A P`, a `PartnerSystem G`, and `[(finiteResidual ↥⟨a, b⟩).FiniteIndex]`, if two
distinct indices `i ≠ j : Fin 5` satisfy `Finite ↥⟨z, (a^i)⁻¹ v a^i⟩` (`v = a b a² b`), then `G`
is finite (and conversely). -/
theorem adianShift_two_positions_finite_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G) (a y : G) (hgen : Subgroup.closure ({a, y} : Set G) = ⊤)
    (hcommAP : Commute (a⁻¹ * (((y⁻¹ * a * y) ^ 2)⁻¹ * a * (y⁻¹ * a * y) ^ 2))
      ((y ^ 2)⁻¹ * a))
    (hfiH : (finiteResidual ↥(Subgroup.closure ({a, y⁻¹ * a * y} : Set G))).FiniteIndex) :
    (∃ i j : Fin 5, i ≠ j ∧
      Finite ↥(Subgroup.closure
        ({((y ^ 2)⁻¹ * a) * ((y⁻¹ * a * y) * a ^ 2) * ((y ^ 2)⁻¹ * a)⁻¹,
          (a ^ i.1)⁻¹ * (a * (y⁻¹ * a * y) * a ^ 2 * (y⁻¹ * a * y)) * a ^ i.1} : Set G)) ∧
      Finite ↥(Subgroup.closure
        ({((y ^ 2)⁻¹ * a) * ((y⁻¹ * a * y) * a ^ 2) * ((y ^ 2)⁻¹ * a)⁻¹,
          (a ^ j.1)⁻¹ * (a * (y⁻¹ * a * y) * a ^ 2 * (y⁻¹ * a * y)) * a ^ j.1} : Set G))) ↔
      Finite G := by
  set b := y⁻¹ * a * y
  set P := (y ^ 2)⁻¹ * a
  set D := b * a ^ 2
  set v := a * b * a ^ 2 * b
  set z := P * D * P⁻¹
  set H := Subgroup.closure ({a, b} : Set G)
  constructor
  · rintro ⟨i, j, hij, hfi_i, hfi_j⟩
    set u0 := (a ^ i.1)⁻¹ * v * a ^ i.1
    set uj := (a ^ j.1)⁻¹ * v * a ^ j.1
    set d : Fin 5 := j - i
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr ( hij.symm )
    set s0 := a ^ d.1
    have hs0_conj : s0⁻¹ * u0 * s0 = uj := by
      have hmod : (i.1 + d.1) % 5 = j.1 := by
        have hfin_add : i + d = j := add_sub_cancel i j
        have hval := congrArg Fin.val hfin_add
        exact hval
      calc s0⁻¹ * u0 * s0 = (a ^ (i.1 + d.1))⁻¹ * v * a ^ (i.1 + d.1) := by
            dsimp [s0, u0]; rw [pow_add]; group
        _ = (a ^ ((i.1 + d.1) % 5))⁻¹ * v * a ^ ((i.1 + d.1) % 5) := by
            rw [← pow_mod_five_eq a (h5 a) (i.1 + d.1)]
        _ = uj := by rw [hmod]
    have ha_in_s0 : a ∈ Subgroup.closure ({u0, s0} : Set G) := by
      have hs0_mem : s0 ∈ Subgroup.closure ({u0, s0} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem u0 (Set.mem_singleton s0))
      have ha_pow : ∃ m : ℕ, s0 ^ m = a := by
        have hd_pos : 1 ≤ d.1 := Nat.one_le_iff_ne_zero.mpr fun h ↦ hd_ne (Fin.ext h)
        have hd_le : d.1 ≤ 4 := Nat.le_sub_one_of_lt d.2
        have hs0_def : s0 = a ^ d.1 := rfl
        rw [hs0_def]
        generalize d.1 = r at hd_pos hd_le
        interval_cases r
        · exact ⟨1, by simp⟩
        · exact ⟨3, (exp5_sq_cube h5 a).1⟩
        · exact ⟨2, (exp5_sq_cube h5 a).2⟩
        · exact ⟨4, by
            calc (a ^ 4) ^ 4 = (a ^ 5) ^ 3 * a := by
                  simp only [pow_succ, pow_zero, one_mul]; group
              _ = a := by rw [h5 a, one_pow, one_mul]⟩
      rcases ha_pow with ⟨m, hm⟩
      rw [← hm]
      exact pow_mem hs0_mem m
    have hcl_H : Subgroup.closure ({u0, s0} : Set G) = H := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro x hx
        have haH : a ∈ H := Subgroup.subset_closure (Set.mem_insert a {b})
        have hbH : b ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))
        have hvH : v ∈ H := mul_mem (mul_mem (mul_mem haH hbH) (pow_mem haH 2)) hbH
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact mul_mem (mul_mem (inv_mem (pow_mem haH i.1)) hvH) (pow_mem haH i.1)
        · obtain rfl := Set.mem_singleton_iff.mp hx
          exact pow_mem haH d.1
      · rw [Subgroup.closure_le]
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hxa | hx
        · rw [hxa]; exact ha_in_s0
        · rw [Set.mem_singleton_iff.mp hx]
          have hu0_mem : u0 ∈ Subgroup.closure ({u0, s0} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert u0 {s0})
          have hv_eq : a ^ i.1 * u0 * (a ^ i.1)⁻¹ = v := by dsimp [u0]; group
          have hv_mem : v ∈ Subgroup.closure ({u0, s0} : Set G) := by
            rw [← hv_eq]
            exact mul_mem (mul_mem (pow_mem ha_in_s0 i.1) hu0_mem)
              (inv_mem (pow_mem ha_in_s0 i.1))
          have hb_rec : (a⁻¹ * v * a ^ 2) ^ 3 * (a ^ 2)⁻¹ = b := by
            calc (a⁻¹ * v * a ^ 2) ^ 3 * (a ^ 2)⁻¹ = (b * a ^ 2) ^ 5 * b := by
                  dsimp [v]; simp only [pow_succ, pow_zero, one_mul]; group
              _ = b := by rw [h5 (b * a ^ 2), one_mul]
          rw [← hb_rec]
          exact mul_mem
            (pow_mem (mul_mem (mul_mem (inv_mem ha_in_s0) hv_mem) (pow_mem ha_in_s0 2)) 3)
            (inv_mem (pow_mem ha_in_s0 2))
    have hu0_Fz : u0 ∈ ps.F z := (ps.mem_F z u0).mpr hfi_i
    have hs0u0_Fz : s0⁻¹ * u0 * s0 ∈ ps.F z := by rw [hs0_conj]; exact (ps.mem_F z uj).mpr hfi_j
    have hz_cent_KH : ∀ k ∈ finiteResidual ↥H, Commute z (k : G) := by
      intro k hk
      let iso : ↥(Subgroup.closure ({u0, s0} : Set G)) ≃* ↥H := MulEquiv.subgroupCongr hcl_H
      have hk' : iso.symm k ∈ finiteResidual ↥(Subgroup.closure ({u0, s0} : Set G)) := by
        simpa using map_finiteResidual_le iso.symm.toMonoidHom ⟨k, hk, rfl⟩
      exact ps.adj_cent z u0 s0 hu0_Fz hs0u0_Fz (iso.symm k) hk'
    -- Finite index of `finiteResidual ↥H` in `H` + `[z, K_H] = 1` implies finite `H`-orbit of `z`!
    have horb_fin : (Set.range fun h : ↥H ↦ (h : G)⁻¹ * z * (h : G)).Finite := by
      have : Finite (↥H ⧸ finiteResidual ↥H) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp hfiH
      let fOrb : ↥H ⧸ finiteResidual ↥H → ↥(Set.range fun h : ↥H ↦ (h : G)⁻¹ * z * (h : G)) :=
        Quotient.lift (fun h ↦ ⟨(h : G) * z * (h : G)⁻¹, ⟨h⁻¹, by simp⟩⟩) (fun h1 h2 h12 ↦ by
          apply Subtype.ext
          have hm : h1⁻¹ * h2 ∈ finiteResidual ↥H := QuotientGroup.leftRel_apply.mp h12
          have hcz : z * (h1.1⁻¹ * h2.1) = (h1.1⁻¹ * h2.1) * z := (hz_cent_KH _ hm).eq
          dsimp
          calc h1.1 * z * h1.1⁻¹
              = h1.1 * (z * (h1.1⁻¹ * h2.1) * (h1.1⁻¹ * h2.1)⁻¹) * h1.1⁻¹ := by group
            _ = h1.1 * (((h1.1⁻¹ * h2.1) * z) * (h1.1⁻¹ * h2.1)⁻¹) * h1.1⁻¹ := by rw [hcz]
            _ = h2.1 * z * h2.1⁻¹ := by group)
      have hsurj : Function.Surjective fOrb := by
        rintro ⟨_, h, rfl⟩
        refine ⟨QuotientGroup.mk h⁻¹, Subtype.ext ?_⟩
        dsimp [fOrb]
        simp
      have : Finite ↥(Set.range fun h : ↥H ↦ (h : G)⁻¹ * z * (h : G)) :=
        Finite.of_surjective fOrb hsurj
      exact Set.finite_coe_iff.mp inferInstance
    exact (adianShift_orbit_finite_iff h5 a y hgen hcommAP hfiH).mp horb_fin
  · intro hfinG
    have : Finite G := hfinG
    exact ⟨0, 1, by decide, Subtype.finite, Subtype.finite⟩

/-- **`ADIANSHIFT.md` §2 (`S112`) Fourth Equivalence (`[H : F(z) ∩ H] < ∞ ↔ Finite G`):**
Under `Commute A P`, a `PartnerSystem G`, and `hfi : ∀ u w : G, (finiteResidual ↥⟨u, w⟩).FiniteIndex`,
`F(z) ∩ H` has finite index in `H = ⟨a, b⟩` if and only if `G` is finite (using
`pairResidualJoin_idempotent` to deduce `[z, K_H] = 1`). -/
theorem adianShift_partner_inter_finiteIndex_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (ps : PartnerSystem G) (a y : G) (hgen : Subgroup.closure ({a, y} : Set G) = ⊤)
    (hcommAP : Commute (a⁻¹ * (((y⁻¹ * a * y) ^ 2)⁻¹ * a * (y⁻¹ * a * y) ^ 2))
      ((y ^ 2)⁻¹ * a))
    (hfi : ∀ u w : G, (finiteResidual ↥(Subgroup.closure ({u, w} : Set G))).FiniteIndex) :
    let z := ((y ^ 2)⁻¹ * a) * ((y⁻¹ * a * y) * a ^ 2) * ((y ^ 2)⁻¹ * a)⁻¹
    let H := Subgroup.closure ({a, y⁻¹ * a * y} : Set G)
    ((ps.F z).subgroupOf H).FiniteIndex ↔ Finite G := by
  intro z H
  constructor
  · intro hFz_fi
    have : ((ps.F z).subgroupOf H).FiniteIndex := hFz_fi
    let Ncore := ((ps.F z).subgroupOf H).normalCore
    have : Ncore.FiniteIndex := inferInstance
    have hKH_le_Fz : ∀ k ∈ finiteResidual ↥H, (k : G) ∈ ps.F z := by
      intro k hk
      have h1 : k ∈ Ncore := Subgroup.mem_sInf.mp hk Ncore ⟨inferInstance, inferInstance⟩
      exact ((ps.F z).subgroupOf H).normalCore_le h1
    let KH : Subgroup G := (finiteResidual ↥H).map H.subtype
    have hidemp : pairResidualJoin G KH = KH := pairResidualJoin_idempotent h5 hfi a (y⁻¹ * a * y)
    have hz_cent_PR : ∀ k ∈ pairResidualJoin G KH, Commute z k := by
      intro k hk
      have hsub : pairResidualJoin G KH ≤ Subgroup.centralizer ({z} : Set G) := by
        unfold pairResidualJoin
        refine iSup_le fun x ↦ iSup_le fun w ↦ ?_
        rintro _ ⟨r, hr, rfl⟩
        rcases x.2 with ⟨kx, hkx, hxeq⟩
        rcases w.2 with ⟨kw, hkw, hweq⟩
        have hxFz : (x : G) ∈ ps.F z := hxeq ▸ hKH_le_Fz kx hkx
        have hwFz : (w : G) ∈ ps.F z := hweq ▸ hKH_le_Fz kw hkw
        exact Subgroup.mem_centralizer_iff.mpr fun p hp ↦ by
          obtain rfl := Set.mem_singleton_iff.mp hp
          exact (ps.two_cent z (x : G) (w : G) hxFz hwFz r hr).eq
      exact Subgroup.mem_centralizer_iff.mp (hsub hk) z (Set.mem_singleton z)
    rw [hidemp] at hz_cent_PR
    have horb_fin : (Set.range fun h : ↥H ↦ (h : G)⁻¹ * z * (h : G)).Finite := by
      have : Finite (↥H ⧸ finiteResidual ↥H) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp (hfi a (y⁻¹ * a * y))
      let fOrb : ↥H ⧸ finiteResidual ↥H → ↥(Set.range fun h : ↥H ↦ (h : G)⁻¹ * z * (h : G)) :=
        Quotient.lift (fun h ↦ ⟨(h : G) * z * (h : G)⁻¹, ⟨h⁻¹, by simp⟩⟩) (fun h1 h2 h12 ↦ by
          apply Subtype.ext
          have hm : h1⁻¹ * h2 ∈ finiteResidual ↥H := QuotientGroup.leftRel_apply.mp h12
          have hcz : z * (h1.1⁻¹ * h2.1) = (h1.1⁻¹ * h2.1) * z :=
            (hz_cent_PR _ ⟨h1⁻¹ * h2, hm, rfl⟩).eq
          dsimp
          calc h1.1 * z * h1.1⁻¹
              = h1.1 * (z * (h1.1⁻¹ * h2.1) * (h1.1⁻¹ * h2.1)⁻¹) * h1.1⁻¹ := by group
            _ = h1.1 * (((h1.1⁻¹ * h2.1) * z) * (h1.1⁻¹ * h2.1)⁻¹) * h1.1⁻¹ := by rw [hcz]
            _ = h2.1 * z * h2.1⁻¹ := by group)
      have hsurj : Function.Surjective fOrb := by
        rintro ⟨_, h, rfl⟩
        refine ⟨QuotientGroup.mk h⁻¹, Subtype.ext ?_⟩
        dsimp [fOrb]
        simp
      have : Finite ↥(Set.range fun h : ↥H ↦ (h : G)⁻¹ * z * (h : G)) :=
        Finite.of_surjective fOrb hsurj
      exact Set.finite_coe_iff.mp inferInstance
    exact (adianShift_orbit_finite_iff h5 a y hgen hcommAP (hfi a (y⁻¹ * a * y))).mp horb_fin
  · intro hfinG
    have : Finite G := hfinG
    have : Finite (↥H ⧸ (ps.F z).subgroupOf H) := Finite.of_surjective (QuotientGroup.mk)
      QuotientGroup.mk_surjective
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr inferInstance

end AdianShiftFormalization

/-! ## Section 4: `S115` (`PEAKOVERLAP.md` §1) — `1`D Helly Common Point & Fine–Wilf Collapse -/

/-- **`PEAKOVERLAP.md` §1 (`S115`) `1`D Helly Common-Position Dichotomy:** Given a nonempty finite
family `B` and a finite family `W` of closed integer intervals `[I.1, I.2]` such that every `I ∈ B`
intersects every `J ∈ W`, all intervals of one of the two colors share a common integer position
`x₀ : ℤ`. -/
theorem helly_intervals_common_point (B W : Finset (ℤ × ℤ))
    (hB_ne : B.Nonempty)
    (hBW_meet : ∀ I ∈ B, ∀ J ∈ W, ∃ z : ℤ, (I.1 ≤ z ∧ z ≤ I.2) ∧ (J.1 ≤ z ∧ z ≤ J.2)) :
    (∃ x₀ : ℤ, ∀ I ∈ B, I.1 ≤ x₀ ∧ x₀ ≤ I.2) ∨
      (∃ x₀ : ℤ, ∀ J ∈ W, J.1 ≤ x₀ ∧ x₀ ≤ J.2) := by
  let Lmax : ℤ := (B.image Prod.fst).max' (hB_ne.image Prod.fst)
  let Rmin : ℤ := (B.image Prod.snd).min' (hB_ne.image Prod.snd)
  by_cases hle : Lmax ≤ Rmin
  · left
    refine ⟨Rmin, fun I hI ↦ ?_⟩
    have h1 : I.1 ≤ Lmax := Finset.le_max' (B.image Prod.fst) I.1 (Finset.mem_image_of_mem _ hI)
    have h2 : Rmin ≤ I.2 := Finset.min'_le (B.image Prod.snd) I.2 (Finset.mem_image_of_mem _ hI)
    exact ⟨le_trans h1 hle, h2⟩
  · right
    have hgt : Rmin < Lmax := lt_of_not_ge hle
    have hR_mem : Rmin ∈ B.image Prod.snd := Finset.min'_mem (B.image Prod.snd) _
    have hL_mem : Lmax ∈ B.image Prod.fst := Finset.max'_mem (B.image Prod.fst) _
    rcases Finset.mem_image.mp hR_mem with ⟨Imin, hImin, hImin_eq⟩
    rcases Finset.mem_image.mp hL_mem with ⟨Imax, hImax, hImax_eq⟩
    refine ⟨Rmin, fun J hJ ↦ ?_⟩
    rcases hBW_meet Imin hImin J hJ with ⟨z1, ⟨_, hz1_R⟩, ⟨hJ_z1, _⟩⟩
    rcases hBW_meet Imax hImax J hJ with ⟨z2, ⟨hz2_L, _⟩, ⟨_, hz2_J⟩⟩
    rw [hImin_eq] at hz1_R
    rw [hImax_eq] at hz2_L
    exact ⟨le_trans hJ_z1 hz1_R, le_of_lt (lt_of_lt_of_le hgt (le_trans hz2_L hz2_J))⟩

private lemma mod_period_eq {α : Type*} (f : ℕ → α) (p L : ℕ) (hp : 0 < p)
    (hfp : ∀ i : ℕ, i + p < L → f (i + p) = f i) :
    ∀ k : ℕ, k < L → f k = f (k % p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkL
    by_cases hkp : k < p
    · rw [Nat.mod_eq_of_lt hkp]
    · have hge : p ≤ k := Nat.le_of_not_lt hkp
      have hsub_lt : k - p < k := Nat.sub_lt (lt_of_lt_of_le hp hge) hp
      have hstep : f k = f (k - p) := by
        simpa [Nat.sub_add_cancel hge] using hfp (k - p) (by omega)
      rw [hstep, ih (k - p) hsub_lt (lt_trans hsub_lt hkL), Nat.mod_eq_sub_mod hge]

/-- **`PEAKOVERLAP.md` §1 (`S115`) Fine–Wilf Periodic Collapse:** If a sequence `f : ℕ → α` is
both `p`-periodic and `q`-periodic (`p, q > 0`) on `[0, L)` with `p + q - Nat.gcd p q ≤ L`, then
`f` is `Nat.gcd p q`-periodic across the entire interval `[0, L)`. -/
theorem fine_wilf_periodic_overlap {α : Type*} (f : ℕ → α) (p q L : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hL : p + q - Nat.gcd p q ≤ L)
    (hfp : ∀ i : ℕ, i + p < L → f (i + p) = f i)
    (hfq : ∀ i : ℕ, i + q < L → f (i + q) = f i) :
    ∀ i : ℕ, i + Nat.gcd p q < L → f (i + Nat.gcd p q) = f i := by
  have hmain : ∀ (s : ℕ) (p1 q1 L1 : ℕ), p1 + q1 = s →
      0 < p1 → 0 < q1 → p1 + q1 - Nat.gcd p1 q1 ≤ L1 →
      (∀ i, i + p1 < L1 → f (i + p1) = f i) →
      (∀ i, i + q1 < L1 → f (i + q1) = f i) →
      ∀ i, i + Nat.gcd p1 q1 < L1 → f (i + Nat.gcd p1 q1) = f i := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro p1 q1 L1 hs hp1 hq1 hL1 fp1 fq1
      have hstep_lt : ∀ (a b : ℕ), a + b = s → 0 < a → a < b → a + b - Nat.gcd a b ≤ L1 →
          (∀ i, i + a < L1 → f (i + a) = f i) →
          (∀ i, i + b < L1 → f (i + b) = f i) →
          ∀ i, i + Nat.gcd a b < L1 → f (i + Nat.gcd a b) = f i := by
        intro a b hab ha hab_lt hLab fa fb
        set d := Nat.gcd a b
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
        have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a b
        have hd_dvd_b : d ∣ b := Nat.gcd_dvd_right a b
        obtain ⟨ka, hka⟩ := hd_dvd_a
        obtain ⟨kb, hkb⟩ := hd_dvd_b
        have hka_lt_kb : ka < kb := by
          by_contra hnot
          have hle : kb ≤ ka := Nat.le_of_not_lt hnot
          have hble : b ≤ a := by rw [hka, hkb]; exact Nat.mul_le_mul_left d hle
          omega
        have h_a_add_d_le_b : a + d ≤ b := by
          rw [hka, hkb]
          calc d * ka + d = d * (ka + 1) := by ring
            _ ≤ d * kb := Nat.mul_le_mul_left d hka_lt_kb
        set b' := b - a
        have hb'_pos : 0 < b' := Nat.sub_pos_of_lt hab_lt
        have hgcd_eq : Nat.gcd a b' = d := by
          have hb_eq : b = b' + a := (Nat.sub_add_cancel (le_of_lt hab_lt)).symm
          dsimp [d]
          rw [hb_eq, Nat.gcd_add_self_right]
        set L' := L1 - a
        have ha_le_L' : a ≤ L' := by omega
        have hL'_bound : a + b' - Nat.gcd a b' ≤ L' := by
          rw [hgcd_eq]
          omega
        have fb' : ∀ i, i + b' < L' → f (i + b') = f i := by
          intro i hi
          have hi_b : i + b < L1 := by omega
          have hi_b'_a : (i + b') + a < L1 := by omega
          have heq_add : (i + b') + a = i + b := by omega
          calc f (i + b') = f ((i + b') + a) := (fa (i + b') hi_b'_a).symm
            _ = f (i + b) := by rw [heq_add]
            _ = f i := fb i hi_b
        have fa' : ∀ i, i + a < L' → f (i + a) = f i :=
          fun i hi ↦ fa i (by omega)
        have hsum_lt : a + b' < s := by omega
        have ih_d := ih (a + b') hsum_lt a b' L' rfl ha hb'_pos hL'_bound fa' fb'
        rw [hgcd_eq] at ih_d
        have hall_mod_d : ∀ k < L1, f k = f (k % d) := by
          intro k hk
          rw [mod_period_eq f a L1 ha fa k hk]
          have hmod_lt_L' : k % a < L' := lt_of_lt_of_le (Nat.mod_lt k ha) ha_le_L'
          rw [mod_period_eq f d L' hd_pos ih_d (k % a) hmod_lt_L',
              Nat.mod_mod_of_dvd k (Nat.gcd_dvd_left a b)]
        intro i hi
        rw [hall_mod_d (i + d) hi, hall_mod_d i (by omega), Nat.add_mod_right]
      rcases lt_trichotomy p1 q1 with hlt | rfl | hgt
      · exact hstep_lt p1 q1 hs hp1 hlt hL1 fp1 fq1
      · simpa [Nat.gcd_self] using fp1
      · rw [Nat.gcd_comm]
        exact hstep_lt q1 p1 (by omega) hq1 hgt (by rwa [Nat.add_comm q1 p1, Nat.gcd_comm]) fq1 fp1
  exact hmain (p + q) p q L rfl hp hq hL hfp hfq

#print axioms exponent_five_thueMorse_step_finite_iff
#print axioms exponent_five_thueMorse_finite_iff
#print axioms exponent_five_thueMorse_eq_imp_finite
#print axioms burnside25_shear_thueMorse5_eq_w54
#print axioms exponent_five_w54_eq_one_imp_finite
#print axioms burnside25_w54_eq_one_imp_finite
#print axioms burnside25_finite_iff_w54_eq_one
#print axioms burnside25AdianPhi_pair_eq
#print axioms burnside25AdianToShort14_pair_eq
#print axioms burnside25_adian_uv_equiv_de_equiv_short14
#print axioms pairResidualJoin_idempotent
#print axioms adianPartners_three_markings_finite
#print axioms adianShift_D_z_finite_iff
#print axioms adianShift_orbit_finite_iff
#print axioms adianShift_two_positions_finite_iff
#print axioms adianShift_partner_inter_finiteIndex_iff
#print axioms helly_intervals_common_point
#print axioms fine_wilf_periodic_overlap

end BurnsideFrontier

