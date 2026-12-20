-- gemini-6135, #166
import Burnside5.Core.EdgeCollapse
import Burnside5.Core.ShiftCentralizer
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Solvable

/-!
Machine-checked Lean 4 formalization of the Level-1 `w_k = 1` row-collapse theorem, five-way
just-infinite twist rigidity equivalence, residually-nilpotent self-reproduction and
solvable-kernel extension barriers, `α_k / β_k` finite-quotient generation asymmetry between
`G_{tw2}^+` (`k = 2`) and `G_{tw2}^-` (`k = -2`), and the unconditional finite pointed-action
characterization of infinitude (`TwistLocalWitness`) with `Fin 5 × Ω₀` wreath lifts (#166):

1. **Universal Level-1 `w_k = 1 → a = 1` Row Collapse and Five-Way Twist Rigidity Equivalence
   (`wk_neg1_eq_one_of_two_fifths`, `wk_pos1_eq_one_of_three_fifths`,
   `wk_pos2_eq_one_of_three_fifths`, `wk_neg2_eq_one_of_three_fifths`,
   `wk_eq_one_imp_eq_one_of_four_fifths`, `wk_eq_one_imp_eq_one`,
   `twist_commute_E_iff_commute_row`, `twist_mem_sub_iff_commute_row`,
   `twist_commute_shift_wk_iff`, `twist_five_way_finiteness_equiv`):**
   - Kernel-verified row-paste deductions (`[propext, Quot.sound]` only, zero `native_decide`)
     prove that in *any* group `G`, `a^u * a⁻¹ * (a^(u^2))⁻¹ = 1 → a = 1` from **two** fifth powers
     alone (`u^5 = 1`, `(a * u^2)^5 = 1`), and `a^u * a^k * (a^(u^2))⁻¹ = 1 → a = 1` for
     `k ∈ {1, 2, -2}` from **three** fifth powers alone (`u^5 = 1`, `a^5 = 1`, `(a * u)^5 = 1`);
     hence for *every* `k : ℤ` with `k % 5 ≠ 0`, four Level-1 fifth powers force `w_k = 1 → a = 1`.
   - Combining `wk_eq_one_imp_eq_one` with `Burnside.Triple.ji_central` and `Single.adjacent`
     proves that in *any* group `G` with `Five G` and `TwistTest a u k` (`k % 5 ≠ 0`),
     `Finite ⟨a, u⟩ ↔ Commute a (cj a u) ↔ Commute (cj a u) w_k ↔ Commute a [a, a^u] ↔
      [a, a^u] ∈ twistSub a u k`.

2. **Residually-Nilpotent Self-Reproduction, Solvable-Kernel Extension Rigidity, Binary-Tree
   Frontier Invariance, and `ShiftCentralizer` Bounds
   (`mem_lcs_of_conj_mul_conj`, `eq_one_of_conj_mul_conj_residuallyNilpotent`,
   `mem_K_of_conj_mul_conj_five`, `perfect_ker_kills_solvable_extension`,
   `twistTest_iff_self_reprod_int`, `binTreeProd_eq_of_conj_mul_conj`,
   `commute_siblings_finiteness`, `wk_shift_commute_finiteness`):**
   - Quotient-free commutator descent proves `x^r * x^s = x → ∀ n, x ∈ γ_{n+1}(G)` in *every*
     group `G`, forcing `x = 1` in every residually nilpotent group
     (`⨅ n, (⊤ : Subgroup G).lowerCentralSeries n = ⊥`) and `x ∈ K G` in every exponent-five group.
   - Any lift `φ : G →* E` of `f : G →* Q` across a solvable-kernel extension `π : E →* Q`
     (`[Group.IsSolvable π.ker]`) annihilates every self-commutating subgroup `P ≤ f.ker`
     (`⁅P, P⁆ = P`), ruling out all split or non-split solvable-kernel extensions over `Model3125`
     whenever `H₁(K_trunc; ℤ) = 0`.
   - Extends `TwistTest ↔ E^{α_k} * E^{β_k} = E` to all `k : ℤ` (with `k`-independent ratio
     `β_k * α_k⁻¹ = a⁻¹ * u⁻¹ * a⁻¹ * (u^2)⁻¹`), proves frontier product invariance over arbitrary
     binary trees `BinTree`, and derives `≤ 3125` cardinality bounds and `ShiftCentralizer.finite`
     consequences under sibling or `w_k`-shift commutation.

3. **Conjugator-Subgroup Generation Asymmetry Between `G_{tw2}^+` (`k = 2`), `G_{tw2}^-` (`k = -2`),
   and `⟨w_k, u⟩`
   (`alpha_beta_pos2_generates_finite_five`, `wk_u_generates_finite_five`,
   `twistGroup_neg2_alpha_beta_index_five`, `twistGroup_pos2_alpha_beta_quotient_K_top`):**
   - Nilpotent center-quotient induction proves that in *every* finite two-generated exponent-five
     group `P = ⟨a, u⟩` (including `R(2,5)` and `Model3125`), `{u^2 * a⁻¹, a⁻¹ * u⁻¹ * a⁻²}`
     (`k = 2`) and `{w_k, u}` (`k % 5 ≠ 0`) generate all of `P`, whereas in `TwistGroup (-2)`
     (`G_{tw2}^-`, `k = -2`) `{u^2 * a^3, a⁻¹ * u⁻¹ * a^2}` is trapped inside an explicit normal
     subgroup of index `5` excluding both `twistA (-2)` and `twistU (-2)`.

4. **Unconditional Finite Pointed-Action Characterization of Infinitude (`TwistLocalWitness`) and
   `Fin 5 × Ω₀` Wreath Lift
   (`twistGroup_global_finite_fixes_E`, `twistGroup_infinite_iff_localWitness`,
   `free_infinite_of_all_twistLocalWitness`, `wreathLift_gen_pow_five`,
   `wreathLift_moves_E_iff`):**
   - Proves using standard axioms only (zero `native_decide`) that for *every* `k : ℤ`,
     `¬ Finite (TwistGroup k) ↔ ∀ n : ℕ, TwistLocalWitness k n`, so survival at all radii for any
     `k : ℤ` implies `¬ Finite Burnside.Free.B`, while every global finite action of `TwistGroup k`
     fixes `E = [a, a^u]`; formalizes the `Fin 5 × Ω₀` wreath lift of 5-generator row actions into
     global `{u, a}` order-five actions.
-/

namespace Burnside5.Burnside.TwistPointedActionsAndRigidity

open Subgroup Burnside.Residual Burnside.Fibonacci
open scoped commutatorElement

universe u v

/-- Offset-`k` twist operand `w_k(a, t) = a^t * a^k * (a^(t^2))⁻¹`. -/
def wkWord {G : Type u} [Group G] (a t : G) (k : ℤ) : G :=
  cj a t * a ^ k * (cj a (t ^ 2))⁻¹

/-- Offset-`k` row commutation `[a, a^t * a^k * (a^(t^2))⁻¹] = 1`. -/
def TwistTest {G : Type u} [Group G] (a t : G) (k : ℤ) : Prop :=
  Commute a (wkWord a t k)

/-- Abelian row subgroup `⟨a, w_k(a, t)⟩`. -/
def twistSub {G : Type u} [Group G] (a t : G) (k : ℤ) : Subgroup G :=
  closure ({a, wkWord a t k} : Set G)

/-! ### Section 1: Universal Level-1 `w_k = 1 → a = 1` Collapse & Five-Way Twist Rigidity -/

section RowPasteAndRigidity

private inductive RowLetter where
  | a | b | c | d | e | A0 | B0 | C0 | D0 | E0
  deriving DecidableEq

open RowLetter

private def rStep : RowLetter → RowLetter
  | a => b | b => c | c => d | d => e | e => a
  | A0 => B0 | B0 => C0 | C0 => D0 | D0 => E0 | E0 => A0

private def rFlip : RowLetter → RowLetter
  | a => A0 | b => B0 | c => C0 | d => D0 | e => E0
  | A0 => a | B0 => b | C0 => c | D0 => d | E0 => e

private abbrev RWord := List RowLetter

private def rOpp (w : RWord) : RWord := w.reverse.map rFlip

private def rMove (n : ℕ) (w : RWord) : RWord := w.map (rStep^[n])

private def rOrient (m i k : ℕ) (w : RWord) : RWord :=
  let v := rMove m (if i = 0 then w else rOpp w)
  v.drop k ++ v.take k

private def rVal {G : Type u} [Group G] (f : RowLetter → G) (w : RWord) : G :=
  (w.map f).prod

private def rGood {G : Type u} [Group G] (f : RowLetter → G) (w : RWord) : Prop :=
  rVal f w = 1

private structure RRules {G : Type u} [Group G] (t : G) (f : RowLetter → G) : Prop where
  turn : ∀ s, f (rStep s) = cj (f s) t
  neg : ∀ s, f (rFlip s) = (f s)⁻¹

private theorem rJoin {G : Type u} [Group G] {f : RowLetter → G} (u v : RWord) :
    rVal f (u ++ v) = rVal f u * rVal f v := by
  simp [rVal]

private theorem rBackwards {G : Type u} [Group G] {t : G} {f : RowLetter → G}
    (r : RRules t f) (w : RWord) :
    rVal f (rOpp w) = (rVal f w)⁻¹ := by
  induction w with
  | nil => simp [rOpp, rVal]
  | cons s w ih =>
    rw [show rOpp (s :: w) = rOpp w ++ [rFlip s] by simp [rOpp], rJoin, ih]
    simp [rVal, r.neg]

private theorem rAdvance {G : Type u} [Group G] {t : G} {f : RowLetter → G}
    (r : RRules t f) (w : RWord) (n : ℕ) :
    rVal f (rMove n w) = cj (rVal f w) (t ^ n) := by
  have act (s : RowLetter) : f (rStep^[n] s) = cj (f s) (t ^ n) := by
    induction n with
    | zero => simp [cj]
    | succ n ih =>
      rw [Function.iterate_succ_apply', r.turn, ih, pow_succ]
      unfold cj
      group
  induction w with
  | nil => simp [rMove, rVal, cj]
  | cons s w ih =>
    change f (rStep^[n] s) * rVal f (rMove n w) = cj (f s * rVal f w) (t ^ n)
    rw [act, ih]
    unfold cj
    group

private theorem rTurn {G : Type u} [Group G] {t : G} {f : RowLetter → G}
    (r : RRules t f) (m i k : ℕ) {w : RWord} (h : rGood f w) :
    rGood f (rOrient m i k w) := by
  let v := rMove m (if i = 0 then w else rOpp w)
  have g : rVal f v = 1 := by
    unfold v
    rw [rAdvance r]
    unfold rGood at h
    split <;> simp [h, rBackwards r, cj]
  have z : rVal f (v.take k) * rVal f (v.drop k) = 1 := by
    rw [← rJoin, List.take_append_drop, g]
  change rVal f (v.drop k ++ v.take k) = 1
  rw [rJoin, eq_inv_of_mul_eq_one_left z, mul_inv_cancel]

private theorem rPaste {G : Type u} [Group G] {t : G} {f : RowLetter → G}
    (r : RRules t f) (k : ℕ) {u v : RWord} (h : rGood f u) (g : rGood f v)
    (same : u.take k = v.take k) :
    rGood f (u.drop k ++ rOpp (v.drop k)) := by
  have split (p : RWord) (hp : rGood f p) : rVal f (p.take k) * rVal f (p.drop k) = 1 := by
    rw [← rJoin, List.take_append_drop]
    exact hp
  have e := split u h
  rw [same] at e
  have m := mul_left_cancel (e.trans (split v g).symm)
  unfold rGood
  rw [rJoin, rBackwards r, m, mul_inv_cancel]

private theorem rSpelled {G : Type u} [Group G] {f : RowLetter → G} {u v : RWord}
    (h : rGood f u) (e : u = v) : rGood f v :=
  e ▸ h

private def rValues {G : Type u} [Group G] (x y : G) : RowLetter → G
  | a => x
  | b => cj x y
  | c => cj x (y ^ 2)
  | d => cj x (y ^ 3)
  | e => cj x (y ^ 4)
  | A0 => x⁻¹
  | B0 => (cj x y)⁻¹
  | C0 => (cj x (y ^ 2))⁻¹
  | D0 => (cj x (y ^ 3))⁻¹
  | E0 => (cj x (y ^ 4))⁻¹

private theorem rRules_of_pow5 {G : Type u} [Group G] {x y : G} (hy : y ^ 5 = 1) :
    RRules y (rValues x y) := by
  have act (j : ℕ) : cj (cj x (y ^ j)) y = cj x (y ^ (j + 1)) := by
    rw [pow_succ]
    unfold cj
    group
  have inv (z : G) : cj z⁻¹ y = (cj z y)⁻¹ := by unfold cj; group
  have l : cj (cj x y) y = cj x (y ^ 2) := by simpa only [pow_one] using act 1
  have m : cj (cj x (y ^ 4)) y = x := by rw [act 4, hy]; simp [cj]
  constructor
  · intro s
    cases s <;> simp only [rValues, rStep, inv, l, act 2, act 3, m]
  · intro s
    cases s <;> simp only [rValues, rFlip, inv_inv]

private theorem rNorm_a5 {G : Type u} [Group G] {x y : G} (hx : x ^ 5 = 1) :
    rGood (rValues x y) [a, a, a, a, a] := by
  unfold rGood rVal rValues
  simpa only [List.map, List.prod_cons, List.prod_nil, mul_one, pow_succ, pow_zero, one_mul,
    mul_assoc] using hx

private theorem rNorm_au1 {G : Type u} [Group G] {x y : G} (hy : y ^ 5 = 1)
    (hxy : (x * y) ^ 5 = 1) :
    rGood (rValues x y) [a, e, d, c, b] := by
  have hy4 : y ^ 4 = y⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← pow_succ']; exact hy)
  have hy3 : y ^ 3 = (y ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← pow_add]; exact hy)
  unfold rGood rVal rValues
  simp only [List.map, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  calc
    x * cj x (y ^ 4) * cj x (y ^ 3) * cj x (y ^ 2) * cj x y
      = x * (y * x * y⁻¹) * (y ^ 2 * x * (y ^ 2)⁻¹) *
          (y ^ 3 * x * (y ^ 3)⁻¹) * (y ^ 4 * x * (y ^ 4)⁻¹) := by
        unfold cj
        rw [hy4, hy3]
        simp only [inv_inv]
    _ = (x * y) ^ 5 * (y ^ 5)⁻¹ := by
        simp only [pow_succ, pow_zero, one_mul]
        group
    _ = 1 := by rw [hxy, hy, inv_one, mul_one]

private theorem rNorm_au2 {G : Type u} [Group G] {x y : G} (hy : y ^ 5 = 1)
    (hxy2 : (x * y ^ 2) ^ 5 = 1) :
    rGood (rValues x y) [a, d, b, e, c] := by
  have hy3 : (y ^ 3)⁻¹ = y ^ 2 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add y 3 2]; exact hy)).symm
  have hy1 : y⁻¹ = y ^ 4 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_succ' y 4]; exact hy)).symm
  have hy4 : (y ^ 4)⁻¹ = y :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_succ y 4]; exact hy)).symm
  have hy2 : (y ^ 2)⁻¹ = y ^ 3 :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_add y 2 3]; exact hy)).symm
  unfold rGood rVal rValues
  simp only [List.map, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  calc
    x * cj x (y ^ 3) * cj x y * cj x (y ^ 4) * cj x (y ^ 2)
      = x * (y ^ 2 * x * (y ^ 2)⁻¹) * (y ^ 4 * x * (y ^ 4)⁻¹) *
          (y * x * y⁻¹) * (y ^ 3 * x * (y ^ 3)⁻¹) := by
        unfold cj
        rw [hy3, hy1, hy4, hy2]
    _ = x * (y ^ 2 * x * (y ^ 2)⁻¹) * (y ^ 4 * x * (y ^ 4)⁻¹) *
          ((y ^ 5 * y) * x * (y ^ 5 * y)⁻¹) * ((y ^ 5 * y ^ 3) * x * (y ^ 5 * y ^ 3)⁻¹) := by
        rw [hy, one_mul, one_mul]
    _ = (x * y ^ 2) ^ 5 * (y ^ 5 * y ^ 5)⁻¹ := by
        have hp5 : (x * y ^ 2) ^ 5 =
            (x * y ^ 2) * (x * y ^ 2) * (x * y ^ 2) * (x * y ^ 2) * (x * y ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [hp5]
        group
    _ = 1 := by rw [hxy2, hy, one_mul, one_mul, inv_one]

/-- From **two** fifth powers alone (`u ^ 5 = 1` and `(a * u ^ 2) ^ 5 = 1`), the `k = -1` relation
`a^u * a⁻¹ * (a^(u^2))⁻¹ = 1` forces `a = 1` in any group `G` (`[propext, Quot.sound]` only). -/
theorem wk_neg1_eq_one_of_two_fifths {G : Type u} [Group G] {a0 u : G}
    (hu : u ^ 5 = 1) (hau2 : (a0 * u ^ 2) ^ 5 = 1)
    (hw : cj a0 u * a0⁻¹ * (cj a0 (u ^ 2))⁻¹ = 1) : a0 = 1 := by
  let r := rRules_of_pow5 (x := a0) hu
  have s0 : rGood (rValues a0 u) [b, A0, C0] := by
    unfold rGood rVal rValues
    simpa only [List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hw
  have s5 : rGood (rValues a0 u) [a, d, b, e, c] := rNorm_au2 hu hau2
  have p1 : rGood (rValues a0 u) [b, e, c, e] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 s5) (rTurn r 3 1 0 s0) (by decide +kernel))
      (by decide +kernel)
  have p2 : rGood (rValues a0 u) [c, e, a] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 p1) (rTurn r 4 1 0 s0) (by decide +kernel))
      (by decide +kernel)
  have p3 : rGood (rValues a0 u) [C0] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 2 p2) (rTurn r 3 0 2 p1) (by decide +kernel))
      (by decide +kernel)
  have p4 : rGood (rValues a0 u) [a] :=
    rSpelled (rTurn r 3 1 0 p3) (by decide +kernel)
  simpa [rGood, rVal, rValues] using p4

/-- From **three** fifth powers (`u ^ 5 = 1`, `a ^ 5 = 1`, `(a * u) ^ 5 = 1`), the `k = 1` relation
`a^u * a * (a^(u^2))⁻¹ = 1` forces `a = 1` in any group `G` (`[propext, Quot.sound]` only). -/
theorem wk_pos1_eq_one_of_three_fifths {G : Type u} [Group G] {a0 u : G}
    (hu : u ^ 5 = 1) (ha : a0 ^ 5 = 1) (hau1 : (a0 * u) ^ 5 = 1)
    (hw : cj a0 u * a0 * (cj a0 (u ^ 2))⁻¹ = 1) : a0 = 1 := by
  let r := rRules_of_pow5 (x := a0) hu
  have s0 : rGood (rValues a0 u) [b, a, C0] := by
    unfold rGood rVal rValues
    simpa only [List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hw
  have s2 : rGood (rValues a0 u) [a, a, a, a, a] := rNorm_a5 ha
  have s6 : rGood (rValues a0 u) [a, e, d, c, b] := rNorm_au1 hu hau1
  have p36 : rGood (rValues a0 u) [a, C0, a, e] :=
    rSpelled (rPaste r 1 (rTurn r 0 0 0 s0) (rTurn r 4 1 0 s0) (by decide +kernel))
      (by decide +kernel)
  have p38 : rGood (rValues a0 u) [C0, b, e, d] :=
    rSpelled (rPaste r 1 (rTurn r 0 0 1 s0) (rTurn r 3 1 0 s0) (by decide +kernel))
      (by decide +kernel)
  have p476 : rGood (rValues a0 u) [d, c, b, b] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 s6) (rTurn r 4 0 0 s0) (by decide +kernel))
      (by decide +kernel)
  have p513 : rGood (rValues a0 u) [b, b, a, D0] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 p476) (rTurn r 3 0 2 p36) (by decide +kernel))
      (by decide +kernel)
  have p521 : rGood (rValues a0 u) [b, b, A0, b] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 p476) (rTurn r 4 0 2 p38) (by decide +kernel))
      (by decide +kernel)
  have p989 : rGood (rValues a0 u) [A0, B0, B0] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 3 p521) (rTurn r 1 0 0 s2) (by decide +kernel))
      (by decide +kernel)
  have p1057 : rGood (rValues a0 u) [D0] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 0 p989) (rTurn r 0 1 1 p513) (by decide +kernel))
      (by decide +kernel)
  have pFinal : rGood (rValues a0 u) [a] :=
    rSpelled (rTurn r 2 1 0 p1057) (by decide +kernel)
  simpa [rGood, rVal, rValues] using pFinal

/-- From **three** fifth powers (`u ^ 5 = 1`, `a ^ 5 = 1`, `(a * u) ^ 5 = 1`), the `k = 2` relation
`a^u * a^2 * (a^(u^2))⁻¹ = 1` forces `a = 1` in any group `G` (`[propext, Quot.sound]` only). -/
theorem wk_pos2_eq_one_of_three_fifths {G : Type u} [Group G] {a0 u : G}
    (hu : u ^ 5 = 1) (ha : a0 ^ 5 = 1) (hau1 : (a0 * u) ^ 5 = 1)
    (hw : cj a0 u * a0 ^ 2 * (cj a0 (u ^ 2))⁻¹ = 1) : a0 = 1 := by
  let r := rRules_of_pow5 (x := a0) hu
  have s0 : rGood (rValues a0 u) [b, a, a, C0] := by
    unfold rGood rVal rValues
    simpa only [List.map, List.prod_cons, List.prod_nil, mul_one, pow_two, mul_assoc] using hw
  have s2 : rGood (rValues a0 u) [a, a, a, a, a] := rNorm_a5 ha
  have s6 : rGood (rValues a0 u) [a, e, d, c, b] := rNorm_au1 hu hau1
  have p210 : rGood (rValues a0 u) [a, a, a, B0, c] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 s2) (rTurn r 0 0 1 s0) (by decide +kernel))
      (by decide +kernel)
  have p266 : rGood (rValues a0 u) [d, c, b, b, E0] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 s6) (rTurn r 4 0 0 s0) (by decide +kernel))
      (by decide +kernel)
  have p363 : rGood (rValues a0 u) [E0, d, d] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 1 p266) (rTurn r 1 0 0 s0) (by decide +kernel))
      (by decide +kernel)
  have p456 : rGood (rValues a0 u) [D0, A0] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 1 p363) (rTurn r 3 0 1 p210) (by decide +kernel))
      (by decide +kernel)
  have p537 : rGood (rValues a0 u) [A0, b] :=
    rSpelled (rPaste r 1 (rTurn r 0 0 0 p456) (rTurn r 3 0 1 p456) (by decide +kernel))
      (by decide +kernel)
  have p580 : rGood (rValues a0 u) [a] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 p537) (rTurn r 2 1 1 p363) (by decide +kernel))
      (by decide +kernel)
  simpa [rGood, rVal, rValues] using p580

/-- From **three** fifth powers (`u ^ 5 = 1`, `a ^ 5 = 1`, `(a * u) ^ 5 = 1`), the `k = -2` relation
`a^u * (a^2)⁻¹ * (a^(u^2))⁻¹ = 1` forces `a = 1` in any group `G` (`[propext, Quot.sound]` only). -/
theorem wk_neg2_eq_one_of_three_fifths {G : Type u} [Group G] {a0 u : G}
    (hu : u ^ 5 = 1) (ha : a0 ^ 5 = 1) (hau1 : (a0 * u) ^ 5 = 1)
    (hw : cj a0 u * (a0 ^ 2)⁻¹ * (cj a0 (u ^ 2))⁻¹ = 1) : a0 = 1 := by
  let r := rRules_of_pow5 (x := a0) hu
  have s0 : rGood (rValues a0 u) [b, A0, A0, C0] := by
    unfold rGood rVal rValues
    have hinv2 : (a0 ^ 2)⁻¹ = a0⁻¹ * a0⁻¹ := by rw [pow_two, mul_inv_rev]
    rw [hinv2] at hw
    simpa only [List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hw
  have s2 : rGood (rValues a0 u) [a, a, a, a, a] := rNorm_a5 ha
  have s6 : rGood (rValues a0 u) [a, e, d, c, b] := rNorm_au1 hu hau1
  have p43 : rGood (rValues a0 u) [b, A0, a, B0] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 2 s0) (rTurn r 0 0 2 s0) (by decide +kernel))
      (by decide +kernel)
  have p93 : rGood (rValues a0 u) [B0, b, E0, e] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 1 p43) (rTurn r 4 0 3 p43) (by decide +kernel))
      (by decide +kernel)
  have p168 : rGood (rValues a0 u) [b, E0, e, C0, d, b] :=
    rSpelled (rPaste r 1 (rTurn r 0 0 0 p93) (rTurn r 1 0 1 s0) (by decide +kernel))
      (by decide +kernel)
  have p210 : rGood (rValues a0 u) [a, a, a, C0, b] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 s2) (rTurn r 0 1 1 s0) (by decide +kernel))
      (by decide +kernel)
  have p277 : rGood (rValues a0 u) [a, C0, b, C0, b] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 p210) (rTurn r 0 1 1 s0) (by decide +kernel))
      (by decide +kernel)
  have p338 : rGood (rValues a0 u) [a, a, C0, C0, D0, E0] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 4 p210) (rTurn r 0 0 4 s6) (by decide +kernel))
      (by decide +kernel)
  have p434 : rGood (rValues a0 u) [b, a, C0, B0, D0] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 2 p277) (rTurn r 1 1 2 s0) (by decide +kernel))
      (by decide +kernel)
  have p4197 : rGood (rValues a0 u) [E0, a, a, c, E0] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 2 p338) (rTurn r 2 1 3 p210) (by decide +kernel))
      (by decide +kernel)
  have p4264 : rGood (rValues a0 u) [a, C0, C0, A0, e] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 4 p338) (rTurn r 3 1 4 p277) (by decide +kernel))
      (by decide +kernel)
  have p4315 : rGood (rValues a0 u) [a, c, E0, D0, D0] :=
    rSpelled (rPaste r 2 (rTurn r 0 0 0 p4197) (rTurn r 3 1 3 s0) (by decide +kernel))
      (by decide +kernel)
  have p4500 : rGood (rValues a0 u) [A0, e, a, D0, e] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 0 p4264) (rTurn r 1 1 4 p168) (by decide +kernel))
      (by decide +kernel)
  have p4592 : rGood (rValues a0 u) [D0, a, D0, a] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 1 p4315) (rTurn r 2 0 1 p434) (by decide +kernel))
      (by decide +kernel)
  have p4795 : rGood (rValues a0 u) [e, A0, B0, e] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 1 p4500) (rTurn r 3 1 1 p434) (by decide +kernel))
      (by decide +kernel)
  have p5103 : rGood (rValues a0 u) [A0, d, A0] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 2 p4795) (rTurn r 1 1 4 p4315) (by decide +kernel))
      (by decide +kernel)
  have p9877 : rGood (rValues a0 u) [D0] :=
    rSpelled (rPaste r 3 (rTurn r 0 0 0 p5103) (rTurn r 0 1 0 p4592) (by decide +kernel))
      (by decide +kernel)
  have pFinal : rGood (rValues a0 u) [a] :=
    rSpelled (rTurn r 2 1 0 p9877) (by decide +kernel)
  simpa [rGood, rVal, rValues] using pFinal

/-- **Universal Four-Fifth-Power `w_k = 1 → a = 1` Theorem:** In *any* group `G`, if `u ^ 5 = 1`,
`a ^ 5 = 1`, `(a * u) ^ 5 = 1`, and `(a * u ^ 2) ^ 5 = 1`, then for *every* `k : ℤ` with
`k % 5 ≠ 0`, `wkWord a u k = 1 → a = 1` (`[propext, Quot.sound]` only). -/
theorem wk_eq_one_imp_eq_one_of_four_fifths {G : Type u} [Group G] {a0 u : G} {k : ℤ}
    (hk : k % 5 ≠ 0) (hu : u ^ 5 = 1) (ha : a0 ^ 5 = 1)
    (hau1 : (a0 * u) ^ 5 = 1) (hau2 : (a0 * u ^ 2) ^ 5 = 1)
    (hw : wkWord a0 u k = 1) : a0 = 1 := by
  have hz5 : a0 ^ (5 : ℤ) = 1 := by simpa using ha
  have hk_eq : k = 5 * (k / 5) + k % 5 := by omega
  have hmod : a0 ^ k = a0 ^ (k % 5) := by
    conv_lhs => rw [hk_eq]
    rw [zpow_add, zpow_mul, hz5, one_zpow, one_mul]
  unfold wkWord at hw
  rw [hmod] at hw
  have h0 : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
  have h5 : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
  have hcases : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · rw [h1, zpow_one] at hw
    exact wk_pos1_eq_one_of_three_fifths hu ha hau1 hw
  · rw [h2] at hw
    exact wk_pos2_eq_one_of_three_fifths hu ha hau1 (by simpa using hw)
  · rw [h3] at hw
    have ha3 : a0 ^ (3 : ℤ) = (a0 ^ 2)⁻¹ := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact ha)
    rw [ha3] at hw
    exact wk_neg2_eq_one_of_three_fifths hu ha hau1 hw
  · rw [h4] at hw
    have ha4 : a0 ^ (4 : ℤ) = a0⁻¹ := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ha)
    rw [ha4] at hw
    exact wk_neg1_eq_one_of_two_fifths hu hau2 hw

/-- Under `Five G`, for every `k : ℤ` with `k % 5 ≠ 0`, `wkWord a u k = 1 → a = 1`
(`[propext, Quot.sound]` only). -/
theorem wk_eq_one_imp_eq_one {G : Type u} [Group G] (h : Five G) {a0 u : G} {k : ℤ}
    (hk : k % 5 ≠ 0) (hw : wkWord a0 u k = 1) : a0 = 1 :=
  wk_eq_one_imp_eq_one_of_four_fifths hk (h u) (h a0) (h (a0 * u)) (h (a0 * u ^ 2)) hw

private theorem twistTest_map {G : Type u} {D : Type v} [Group G] [Group D]
    (f : G →* D) {a0 t : G} {k : ℤ} (H : TwistTest a0 t k) :
    TwistTest (f a0) (f t) k := by
  simpa only [TwistTest, wkWord, Commute, SemiconjBy, cj, map_mul, map_inv, map_pow, map_zpow]
    using congrArg f H.eq

private theorem exchange_central {G : Type u} [Group G] {x y z : G}
    (e : x * y = z * (y * x)) (w : G) :
    x * (y * w) = z * (y * (x * w)) := by
  rw [← mul_assoc, e, mul_assoc, mul_assoc]

private theorem rotate_central {G : Type u} [Group G] {a0 b0 p : G}
    (cp : p ∈ center G) (eq : a0 * b0 = p * (b0 * a0)) (x : G) :
    cj a0 x * cj b0 x = p * (cj b0 x * cj a0 x) := by
  have act (u v : G) : cj (u * v) x = cj u x * cj v x := by unfold cj; group
  have z : cj p x = p := by
    unfold cj
    rw [mem_center_iff.mp cp x⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [← act, eq, act, z, act]

private theorem twist_lift_center {G : Type u} [Group G] (h : Five G) (a0 t : G) (k : ℤ)
    (law : TwistTest a0 t k)
    (adj : cm a0 (cj a0 t) ∈ center G) (diag : cm a0 (cj a0 (t ^ 2)) ∈ center G) :
    Commute a0 (cj a0 t) := by
  let b0 := cj a0 t
  let c0 := cj a0 (t ^ 2)
  let d0 := cj a0 (t ^ 3)
  let p := cm a0 b0
  let q := cm a0 c0
  have cq : q ∈ center G := diag
  have sw (w : G) (m : cm a0 w ∈ center G) : a0 * w = cm a0 w * (w * a0) := by
    rw [← mem_center_iff.mp m (w * a0)]
    unfold cm cj
    group
  have B : cj b0 t = c0 := by unfold b0 c0 cj; rw [pow_two]; group
  have C : cj c0 t = d0 := by unfold c0 d0 cj; group
  have D : cj c0 (t ^ 3) = a0 := by
    have e : cj c0 (t ^ 3) = cj a0 (t ^ 2 * t ^ 3) := by unfold c0 cj; group
    rw [e, ← pow_add, h]
    simp [cj]
  have ab : a0 * b0 = p * (b0 * a0) := sw b0 adj
  have ac : a0 * c0 = q * (c0 * a0) := sw c0 diag
  have bc : b0 * c0 = p * (c0 * b0) := by
    have r := rotate_central adj ab t
    change b0 * cj b0 t = p * (cj b0 t * b0) at r
    rwa [B] at r
  have cd : c0 * d0 = p * (d0 * c0) := by
    have r := rotate_central adj bc t
    rwa [B, C] at r
  have bd : b0 * d0 = q * (d0 * b0) := by
    have r := rotate_central diag ac t
    rwa [C] at r
  have da : d0 * a0 = q * (a0 * d0) := by
    have r := rotate_central diag ac (t ^ 3)
    rwa [D] at r
  have norm (u : G) : a0 * cj a0 u * cj a0 (u ^ 2) * cj a0 (u ^ 3) * cj a0 (u ^ 4) = 1 := by
    calc
      _ = (a0 * u⁻¹) ^ 5 * u ^ 5 := by unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [h, h, one_mul]
  have rev : a0 * b0 * c0 * d0 = d0 * c0 * b0 * a0 := by
    have i : t⁻¹ = t ^ 4 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h t)).symm
    have j : (t ^ 2)⁻¹ = t ^ 3 :=
      (eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h t)).symm
    have kn := norm t⁻¹
    rw [inv_pow, inv_pow, inv_pow, ← i, ← j, inv_inv, inv_inv, j, i] at kn
    have m : a0 * cj a0 (t ^ 4) * d0 * c0 * b0 = 1 := kn
    calc
      _ = (cj a0 (t ^ 4))⁻¹ := eq_inv_of_mul_eq_one_left (norm t)
      _ = (a0 * cj a0 (t ^ 4))⁻¹ * a0 := by group
      _ = _ := by
        have l : a0 * cj a0 (t ^ 4) * (d0 * c0 * b0) = 1 := by simpa only [mul_assoc] using m
        rw [← eq_inv_of_mul_eq_one_right l]
  have Q (x y : G) : x * (q * y) = q * (x * y) := by
    rw [← mul_assoc, mem_center_iff.mp cq x, mul_assoc]
  have acd : a0 * (c0 * d0) = c0 * (d0 * a0) := by rw [exchange_central ac, da, Q]
  have hnorm_pq : p * (p * (q * p)) = 1 := by
    simp only [mul_assoc] at rev
    rw [exchange_central ab, acd, exchange_central bc, exchange_central bd, Q c0,
        exchange_central cd] at rev
    suffices p * (p * (q * p)) * (d0 * (c0 * (b0 * a0))) = 1 * (d0 * (c0 * (b0 * a0))) from
      mul_right_cancel this
    simpa only [one_mul, mul_assoc] using rev
  have cqi : q⁻¹ ∈ center G := (center G).inv_mem cq
  have ac_inv : a0 * c0⁻¹ = q⁻¹ * (c0⁻¹ * a0) := by
    apply mul_left_cancel (a := c0)
    have hQi : c0 * (q⁻¹ * (c0⁻¹ * a0)) = q⁻¹ * (c0 * (c0⁻¹ * a0)) := by
      rw [← mul_assoc, mem_center_iff.mp cqi c0, mul_assoc]
    rw [hQi, mul_inv_cancel_left]
    apply mul_left_cancel (a := q)
    rw [mul_inv_cancel_left, ← mul_assoc c0 a0 c0⁻¹, ← mul_assoc q (c0 * a0) c0⁻¹, ← ac]
    group
  have hak : a0 * a0 ^ k = a0 ^ k * a0 := (Commute.refl a0).zpow_right k
  have htwist : a0 * (b0 * a0 ^ k * c0⁻¹) = (p * q⁻¹) * ((b0 * a0 ^ k * c0⁻¹) * a0) := by
    calc
      a0 * (b0 * a0 ^ k * c0⁻¹) = (a0 * b0) * (a0 ^ k * c0⁻¹) := by group
      _ = p * (b0 * ((a0 * a0 ^ k) * c0⁻¹)) := by rw [ab]; group
      _ = p * (b0 * (a0 ^ k * (a0 * c0⁻¹))) := by rw [hak]; group
      _ = p * (b0 * (a0 ^ k * (q⁻¹ * (c0⁻¹ * a0)))) := by rw [ac_inv]
      _ = (p * q⁻¹) * ((b0 * a0 ^ k * c0⁻¹) * a0) := by
        have h1 : a0 ^ k * (q⁻¹ * (c0⁻¹ * a0)) = q⁻¹ * (a0 ^ k * (c0⁻¹ * a0)) := by
          rw [← mul_assoc, mem_center_iff.mp cqi (a0 ^ k), mul_assoc]
        have h2 : b0 * (q⁻¹ * (a0 ^ k * (c0⁻¹ * a0))) =
            q⁻¹ * (b0 * (a0 ^ k * (c0⁻¹ * a0))) := by
          rw [← mul_assoc, mem_center_iff.mp cqi b0, mul_assoc]
        rw [h1, h2]
        group
  have hpq : p * q⁻¹ = 1 := by
    have heq : (p * q⁻¹) * ((b0 * a0 ^ k * c0⁻¹) * a0) = 1 * ((b0 * a0 ^ k * c0⁻¹) * a0) := by
      rw [one_mul, ← htwist]
      exact law.eq
    exact mul_right_cancel heq
  have hqp : q = p := (mul_inv_eq_one.mp hpq).symm
  rw [hqp] at hnorm_pq
  have hp4 : p ^ 4 = 1 := by simpa [pow_succ, pow_zero, mul_assoc] using hnorm_pq
  have hp1 : p = 1 := by
    calc
      p = 1 * p := (one_mul p).symm
      _ = p ^ 4 * p := by rw [hp4]
      _ = p ^ 5 := (pow_succ p 4).symm
      _ = 1 := h p
  rw [hp1, one_mul] at ab
  exact ab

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

private theorem twist_bounded_aux (n : ℕ) (G : Type u) [Group G] [Finite G] (h : Five G)
    (bound : Nat.card G ≤ n) (a0 t : G) (k : ℤ) (H : TwistTest a0 t k) :
    Commute a0 (cj a0 t) := by
  induction n generalizing G with
  | zero => exact (Nat.not_lt_of_ge bound Nat.card_pos).elim
  | succ n ih =>
    rcases subsingleton_or_nontrivial G with _ | _
    · exact Subsingleton.elim _ _
    let f := QuotientGroup.mk' (center G)
    have hf := five_of_surjective h f (QuotientGroup.mk'_surjective (center G))
    have fin := ih (G ⧸ center G) hf
      (Nat.le_of_lt_succ (lt_of_lt_of_le (card_quotient_center_lt G h) bound))
      (f a0) (f t) (twistTest_map f H)
    have diag : Commute (f a0) (cj (f a0) (f t ^ 2)) := by
      have q := (Fibonacci.difference_iff hf (f a0) (f t) 0 2 (by decide)).mpr fin
      rw [pow_zero, show cj (f a0) 1 = f a0 by simp [cj]] at q
      simpa only [mul_inv_cancel_left] using (Commute.refl (f a0)).mul_right q
    apply twist_lift_center h a0 t k H
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (cm a0 (cj a0 t)) = 1
      simpa only [cm, cj, map_mul, map_inv] using Triangle.cm_one_iff.mpr fin
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (cm a0 (cj a0 (t ^ 2))) = 1
      simpa only [cm, cj, map_mul, map_inv, map_pow] using Triangle.cm_one_iff.mpr diag

private theorem twist_commute_of_finite_pair {G : Type u} [Group G] (h : Five G)
    {a0 t : G} {k : ℤ} (hT : TwistTest a0 t k)
    (hfin : Finite (closure ({a0, t} : Set G))) :
    Commute a0 (cj a0 t) := by
  let H := closure ({a0, t} : Set G)
  have haH : a0 ∈ H := subset_closure (by simp)
  have htH : t ∈ H := subset_closure (by simp)
  let aH : H := ⟨a0, haH⟩
  let tH : H := ⟨t, htH⟩
  have hfiveH : Five H := fun z ↦ Subtype.ext (h z.val)
  have hTH : TwistTest aH tH k := by
    unfold TwistTest Commute SemiconjBy
    apply Subtype.ext
    simpa [aH, tH, wkWord, cj] using hT.eq
  have hc := twist_bounded_aux (Nat.card H) H hfiveH le_rfl aH tH k hTH
  exact congrArg Subtype.val hc.eq

/-- Under `Five G` and `TwistTest a u k` (for *any* `k : ℤ`), `a` commutes with `E = [a, a^u]`
if and only if `a` commutes with `a^u`. -/
theorem twist_commute_E_iff_commute_row {G : Type u} [Group G] (h : Five G)
    {a0 u : G} {k : ℤ} (hT : TwistTest a0 u k) :
    Commute a0 (cm a0 (cj a0 u)) ↔ Commute a0 (cj a0 u) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hab : Commute a0 (cj a0 (cj a0 u)) := by
      have heq : a0 * (a0⁻¹ * cj a0 (cj a0 u)) = (a0⁻¹ * cj a0 (cj a0 u)) * a0 := hc.eq
      rw [mul_inv_cancel_left] at heq
      calc
        a0 * cj a0 (cj a0 u) = a0 * ((a0⁻¹ * cj a0 (cj a0 u)) * a0) := by rw [← heq]
        _ = cj a0 (cj a0 u) * a0 := by group
    have hfin1 : Finite (closure ({a0, cj a0 u} : Set G)) := Fibonacci.finite_pair h hab
    have hfin2 : Finite (closure ({a0, u} : Set G)) := (Burnside.Single.adjacent h a0 u).mp hfin1
    exact twist_commute_of_finite_pair h hT hfin2
  · rw [Triangle.cm_one_iff.mpr hc]
    exact Commute.one_right a0

/-- Under `Five G` and `TwistTest a u k` (for *any* `k : ℤ`), `E = [a, a^u]` lies in the
index-`125` stabilizer subgroup `twistSub a u k = ⟨a, w_k⟩` if and only if `Commute a (cj a u)`. -/
theorem twist_mem_sub_iff_commute_row {G : Type u} [Group G] (h : Five G)
    {a0 u : G} {k : ℤ} (hT : TwistTest a0 u k) :
    cm a0 (cj a0 u) ∈ twistSub a0 u k ↔ Commute a0 (cj a0 u) := by
  refine ⟨fun hmem ↦ ?_, fun hc ↦ ?_⟩
  · have hcent : twistSub a0 u k ≤ centralizer ({a0} : Set G) := by
      rw [twistSub, closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hza | hzw
      · rw [hza]
        exact mem_centralizer_singleton_iff.mpr (Commute.refl a0)
      · rw [Set.mem_singleton_iff.mp hzw]
        exact mem_centralizer_singleton_iff.mpr hT.symm
    have hc : Commute a0 (cm a0 (cj a0 u)) :=
      (mem_centralizer_singleton_iff.mp (hcent hmem)).symm
    exact (twist_commute_E_iff_commute_row h hT).mp hc
  · rw [Triangle.cm_one_iff.mpr hc]
    exact (twistSub a0 u k).one_mem

/-- **Just-Infinite `w_k` Shift-Centralizer Theorem:** Under `Five G` and `TwistTest a u k` with
`k % 5 ≠ 0`, `a^u` commutes with `w_k` if and only if `a` commutes with `a^u`. -/
theorem twist_commute_shift_wk_iff {G : Type u} [Group G] (h : Five G)
    {a0 u : G} {k : ℤ} (hk : k % 5 ≠ 0) (hT : TwistTest a0 u k) :
    Commute (cj a0 u) (wkWord a0 u k) ↔ Commute a0 (cj a0 u) := by
  refine ⟨fun hbw ↦ ?_, fun hab ↦ ?_⟩
  · suffices hfin : Finite (closure ({a0, u} : Set G)) from
      twist_commute_of_finite_pair h hT hfin
    by_contra hinf
    let f := Burnside.Free.lift h a0 u
    have inf_ker : ¬ f.ker.FiniteIndex := by
      intro hfi
      have _ : Finite (Burnside.Free.B ⧸ f.ker) := finiteIndex_iff_finite_quotient.mp hfi
      rw [← Burnside.Free.range_lift h a0 u] at hinf
      exact hinf (Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange f).surjective)
    obtain ⟨D, hle, hd⟩ := exists_maximal_infinite_index f.ker inferInstance inf_ker
    have _ : D.Normal := hd.1
    let q := QuotientGroup.mk' D
    have hsur : Function.Surjective q := QuotientGroup.mk'_surjective D
    have hQ : Five (Burnside.Free.B ⧸ D) := five_of_surjective Burnside.Free.five q hsur
    have genQ : closure ({q Burnside.Free.x, q Burnside.Free.y} : Set (Burnside.Free.B ⧸ D)) = ⊤ :=
      generated_of_surjective Burnside.Free.generated q hsur
    have _ : Group.FG (Burnside.Free.B ⧸ D) := Group.fg_of_surjective hsur
    obtain ⟨infQ, jiQ⟩ := (Burnside.JI.kernel_iff D).mp hd
    let wF : Burnside.Free.B := wkWord Burnside.Free.x Burnside.Free.y k
    have hsub_ker : f.ker ≤ q.ker := hle.trans (QuotientGroup.ker_mk' D).ge
    have hfw_eq : f wF = wkWord a0 u k := by
      dsimp [f, wF]
      simp [wkWord, cj, map_mul, map_inv, map_pow, map_zpow]
    have hqw_eq : q wF = wkWord (q Burnside.Free.x) (q Burnside.Free.y) k := by
      dsimp [wF]
      simp [wkWord, cj, map_mul, map_inv, map_pow, map_zpow]
    have hza : Commute (q wF) (q Burnside.Free.x) := by
      apply (Triangle.cm_one_iff.mp _)
      have hker : cm wF Burnside.Free.x ∈ f.ker := by
        rw [MonoidHom.mem_ker]
        have hfx : f Burnside.Free.x = a0 := Burnside.Free.lift_x h a0 u
        simpa only [cm, cj, map_mul, map_inv, hfw_eq, hfx] using Triangle.cm_one_iff.mpr hT.symm
      have hq1 : q (cm wF Burnside.Free.x) = 1 := MonoidHom.mem_ker.mp (hsub_ker hker)
      simpa only [cm, cj, map_mul, map_inv] using hq1
    have hzb : Commute (q wF) (cj (q Burnside.Free.x) (q Burnside.Free.y)) := by
      apply (Triangle.cm_one_iff.mp _)
      have hker : cm wF (cj Burnside.Free.x Burnside.Free.y) ∈ f.ker := by
        rw [MonoidHom.mem_ker]
        have hfx : f Burnside.Free.x = a0 := Burnside.Free.lift_x h a0 u
        have hfy : f Burnside.Free.y = u := Burnside.Free.lift_y h a0 u
        simpa only [cm, cj, map_mul, map_inv, hfw_eq, hfx, hfy]
          using Triangle.cm_one_iff.mpr hbw.symm
      have hq1 : q (cm wF (cj Burnside.Free.x Burnside.Free.y)) = 1 :=
        MonoidHom.mem_ker.mp (hsub_ker hker)
      simpa only [cm, cj, map_mul, map_inv] using hq1
    have hw_one : q wF = 1 := Burnside.Triple.ji_central hQ genQ infQ jiQ hza hzb
    rw [hqw_eq] at hw_one
    have hx_one : q Burnside.Free.x = 1 := wk_eq_one_imp_eq_one hQ hk hw_one
    have hQ_fin : Finite (Burnside.Free.B ⧸ D) := by
      let yQ := q Burnside.Free.y
      have hsub_y : (⊤ : Subgroup (Burnside.Free.B ⧸ D)) ≤ closure ({yQ} : Set _) := by
        rw [← genQ, hx_one, closure_le]
        rintro z (rfl | hzy)
        · exact (closure ({yQ} : Set _)).one_mem
        · rcases Set.mem_singleton_iff.mp hzy with rfl
          exact subset_closure (Set.mem_singleton yQ)
      let S : Subgroup (Burnside.Free.B ⧸ D) :=
        { carrier := Set.range fun i : Fin 5 ↦ yQ ^ i.val
          mul_mem' := by
            rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
            refine ⟨⟨(i.val + j.val) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
            dsimp
            rw [← pow_add]
            conv_rhs => rw [← Nat.div_add_mod (i.val + j.val) 5]
            rw [pow_add, pow_mul, hQ yQ, one_pow, one_mul]
          one_mem' := ⟨0, by simp⟩
          inv_mem' := by
            rintro _ ⟨i, rfl⟩
            refine ⟨⟨(5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
            dsimp
            apply eq_inv_of_mul_eq_one_left
            have hmod : yQ ^ ((5 - i.val) % 5) = yQ ^ (5 - i.val) := by
              conv_rhs => rw [← Nat.div_add_mod (5 - i.val) 5]
              rw [pow_add, pow_mul, hQ yQ, one_pow, one_mul]
            rw [hmod, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt i.isLt), hQ yQ] }
      have hleS : closure ({yQ} : Set _) ≤ S := by
        rw [closure_le, Set.singleton_subset_iff]
        exact ⟨1, by simp⟩
      have hsur_fin : Function.Surjective (fun i : Fin 5 ↦ yQ ^ i.val) := fun g ↦
        (hleS (hsub_y (mem_top g)))
      exact Finite.of_surjective _ hsur_fin
    exact infQ hQ_fin
  · have hrow := Fibonacci.commuting_row h hab
    have hb_mem : cj a0 u ∈ Normalizer.N u a0 := subset_closure (by simp [Normalizer.b])
    have ha_mem : a0 ∈ Normalizer.N u a0 := subset_closure (by simp)
    have hc_mem : cj a0 (u ^ 2) ∈ Normalizer.N u a0 := subset_closure (by simp [Normalizer.c])
    have hw_mem : wkWord a0 u k ∈ Normalizer.N u a0 :=
      (Normalizer.N u a0).mul_mem
        ((Normalizer.N u a0).mul_mem hb_mem ((Normalizer.N u a0).zpow_mem ha_mem k))
        ((Normalizer.N u a0).inv_mem hc_mem)
    exact congrArg Subtype.val (hrow.is_comm.comm ⟨cj a0 u, hb_mem⟩ ⟨wkWord a0 u k, hw_mem⟩)

/-- **Five-Way Twist Rigidity Equivalence (`5 ∤ k`, including `G_{tw2}^+` and `G_{tw2}^-`):**
In *any* group `G` with `Five G` and `TwistTest a u k` (`k % 5 ≠ 0`), finiteness of `⟨a, u⟩`,
row commutation `[a, a^u] = 1`, shift-operand commutation `[a^u, w_k] = 1`, operand-commutator
commutation `[a, [a, a^u]] = 1`, and stabilizer membership `[a, a^u] ∈ twistSub a u k` are all
mutually equivalent. -/
theorem twist_five_way_finiteness_equiv {G : Type u} [Group G] (h : Five G)
    {a0 u : G} {k : ℤ} (hk : k % 5 ≠ 0) (hT : TwistTest a0 u k) :
    (Finite (closure ({a0, u} : Set G)) ↔ Commute a0 (cj a0 u)) ∧
    (Commute (cj a0 u) (wkWord a0 u k) ↔ Commute a0 (cj a0 u)) ∧
    (Commute a0 (cm a0 (cj a0 u)) ↔ Commute a0 (cj a0 u)) ∧
    (cm a0 (cj a0 u) ∈ twistSub a0 u k ↔ Commute a0 (cj a0 u)) :=
  ⟨⟨twist_commute_of_finite_pair h hT, Fibonacci.finite_pair h⟩,
   twist_commute_shift_wk_iff h hk hT,
   twist_commute_E_iff_commute_row h hT,
   twist_mem_sub_iff_commute_row h hT⟩

end RowPasteAndRigidity

/-! ### Section 2: Residually-Nilpotent Self-Reproduction, Solvable Extensions & Binary Trees -/

section SelfReproductionAndExtensions

/-- **Quotient-Free Lower-Central-Series Descent for `x^r * x^s = x`:**
In *every* group `G` (requiring zero torsion or finite-generation hypothesis), any solution to
`cj x r * cj x s = x` lies in `(⊤ : Subgroup G).lowerCentralSeries n` (`γ_{n+1}(G)`) for all
`n : ℕ`. -/
theorem mem_lcs_of_conj_mul_conj {G : Type u} [Group G] {x r s : G}
    (heq : cj x r * cj x s = x) :
    ∀ n : ℕ, x ∈ (⊤ : Subgroup G).lowerCentralSeries n
  | 0 => by
    rw [Subgroup.lowerCentralSeries_zero]
    exact mem_top x
  | n + 1 => by
    have hxn : x ∈ (⊤ : Subgroup G).lowerCentralSeries n := mem_lcs_of_conj_mul_conj heq n
    let Ln := (⊤ : Subgroup G).lowerCentralSeries n
    let Ln1 := (⊤ : Subgroup G).lowerCentralSeries (n + 1)
    have hLn1 : Ln1 = ⁅Ln, (⊤ : Subgroup G)⁆ := Subgroup.lowerCentralSeries_succ _ n
    let u := ⁅x⁻¹, r⁻¹⁆
    let v := ⁅x⁻¹, s⁻¹⁆
    have hu : u ∈ Ln1 := by
      rw [hLn1]
      exact Subgroup.commutator_mem_commutator (Ln.inv_mem hxn) (mem_top r⁻¹)
    have hv : v ∈ Ln1 := by
      rw [hLn1]
      exact Subgroup.commutator_mem_commutator (Ln.inv_mem hxn) (mem_top s⁻¹)
    have hxr : cj x r = x * u := by
      unfold cj u
      rw [commutatorElement_def]
      group
    have hxs : cj x s = x * v := by
      unfold cj v
      rw [commutatorElement_def]
      group
    have hprod : x * (u * x * v) = x * 1 := by
      calc
        x * (u * x * v) = (x * u) * (x * v) := by group
        _ = cj x r * cj x s := by rw [← hxr, ← hxs]
        _ = x * 1 := by rw [heq, mul_one]
    have huxv : u * x * v = 1 := mul_left_cancel hprod
    have hx_eq : x = u⁻¹ * v⁻¹ := by
      apply mul_left_cancel (a := u)
      apply mul_right_cancel (b := v)
      calc
        u * x * v = 1 := huxv
        _ = u * (u⁻¹ * v⁻¹) * v := by group
    rw [hx_eq]
    exact Ln1.mul_mem (Ln1.inv_mem hu) (Ln1.inv_mem hv)

/-- **Residually-Nilpotent Self-Reproduction Vanishing:**
In *any* residually nilpotent group `G` (`⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n = ⊥`,
including free groups, torsion-free nilpotent groups, and finite `p`-groups),
`cj x r * cj x s = x → x = 1`. -/
theorem eq_one_of_conj_mul_conj_residuallyNilpotent {G : Type u} [Group G]
    (hres : (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥)
    {x r s : G} (heq : cj x r * cj x s = x) : x = 1 := by
  have hmem : x ∈ ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n :=
    Subgroup.mem_iInf.mpr (mem_lcs_of_conj_mul_conj heq)
  rwa [hres, Subgroup.mem_bot] at hmem

private theorem conj_mul_conj_vanish_nilpotent {G : Type u} [Group G] [Group.IsNilpotent G] :
    ∀ x r s : G, cj x r * cj x s = x → x = 1 := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun Y _ _ ↦ ∀ x r s : Y, cj x r * cj x s = x → x = 1) G ?_ ?_
  · intro Y _ _ x _ _ _
    exact Subsingleton.elim x 1
  · intro Y _ _ ih x r s eq
    let f := QuotientGroup.mk' (center Y)
    have hx : f x = 1 :=
      ih (f x) (f r) (f s) (by simpa only [cj, map_mul, map_inv] using congrArg f eq)
    have hmem : x ∈ center Y := (QuotientGroup.eq_one_iff x).mp hx
    have hfix (y : Y) : cj x y = x := Triangle.cj_fix (Subgroup.mem_center_iff.mp hmem y).symm
    rw [hfix r, hfix s] at eq
    exact mul_left_cancel (eq.trans (mul_one x).symm)

/-- In *any* group `G` satisfying `Five G`, any element `x` satisfying `cj x r * cj x s = x` lies
in the finite residual `K G`. -/
theorem mem_K_of_conj_mul_conj_five {G : Type u} [Group G] (h : Five G) {x r s : G}
    (heq : cj x r * cj x s = x) : x ∈ K G := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  let q := QuotientGroup.mk' N
  have hQ : Five (G ⧸ N) := five_of_surjective h q (QuotientGroup.mk'_surjective N)
  have hpG : IsPGroup 5 (G ⧸ N) := fun z ↦ ⟨1, by simpa only [pow_one] using hQ z⟩
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have _ : Group.IsNilpotent (G ⧸ N) := hpG.isNilpotent
  have hq : cj (q x) (q r) * cj (q x) (q s) = q x := by
    simpa only [cj, map_mul, map_inv] using congrArg q heq
  exact (QuotientGroup.eq_one_iff x).mp (conj_mul_conj_vanish_nilpotent (q x) (q r) (q s) hq)

private theorem map_le_derivedSeries_aux {G : Type u} {S : Type v} [Group G] [Group S]
    {P : Subgroup G} (hperf : ⁅P, P⁆ = P) (f : G →* S) :
    ∀ n : ℕ, P.map f ≤ Subgroup.derivedSeries S n
  | 0 => by rw [Subgroup.derivedSeries_zero]; exact le_top
  | n + 1 => by
    rw [Subgroup.derivedSeries_succ]
    calc
      P.map f = (⁅P, P⁆).map f := by rw [hperf]
      _ = ⁅P.map f, P.map f⁆ := Subgroup.map_commutator P P f
      _ ≤ ⁅Subgroup.derivedSeries S n, Subgroup.derivedSeries S n⁆ :=
        Subgroup.commutator_mono (map_le_derivedSeries_aux hperf f n)
          (map_le_derivedSeries_aux hperf f n)

/-- **Solvable-Kernel Extension Rigidity Theorem:** Given any extension homomorphism
`π : E →* Q` with solvable kernel (`[Group.IsSolvable π.ker]`) and any lift `φ : G →* E` of
`f : G →* Q` (`π.comp φ = f`), every self-commutating subgroup `P ≤ f.ker` (`⁅P, P⁆ = P`) is
annihilated by `φ` (`P ≤ φ.ker`); when `P = f.ker`, `φ.ker = f.ker`. -/
theorem perfect_ker_kills_solvable_extension {G : Type u} {E : Type v} {Q : Type*}
    [Group G] [Group E] [Group Q] (f : G →* Q) (π : E →* Q) [Group.IsSolvable π.ker]
    (φ : G →* E) (hlift : π.comp φ = f) {P : Subgroup G} (hP_le : P ≤ f.ker)
    (hperf : ⁅P, P⁆ = P) :
    P ≤ φ.ker ∧ (P = f.ker → φ.ker = f.ker) := by
  have hinto : ∀ x : P, φ x.val ∈ π.ker := fun x ↦ by
    rw [MonoidHom.mem_ker]
    have h1 : (π.comp φ) x.val = f x.val := congrFun (congrArg DFunLike.coe hlift) x.val
    exact h1.trans (hP_le x.property)
  let ψ : P →* π.ker := (φ.comp P.subtype).codRestrict π.ker hinto
  have htop : ⁅(⊤ : Subgroup P), ⊤⁆ = (⊤ : Subgroup P) := by
    apply top_unique
    intro x _
    have hx : x.val ∈ ⁅P, P⁆ := hperf.symm ▸ x.property
    have hmap : ⁅P, P⁆ = (⁅(⊤ : Subgroup P), ⊤⁆ : Subgroup P).map P.subtype := by
      rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
    rw [hmap] at hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    exact (Subtype.ext hyx) ▸ hy
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable π.ker›.solvable
  have hmap_bot : (⊤ : Subgroup P).map ψ ≤ ⊥ :=
    hn ▸ map_le_derivedSeries_aux htop ψ n
  have hP_ker : P ≤ φ.ker := by
    intro x hx
    let xp : P := ⟨x, hx⟩
    have hmem : ψ xp ∈ (⊥ : Subgroup π.ker) :=
      hmap_bot (Subgroup.mem_map_of_mem ψ (mem_top xp))
    rw [Subgroup.mem_bot] at hmem
    rw [MonoidHom.mem_ker]
    exact congrArg Subtype.val hmem
  refine ⟨hP_ker, fun hPf ↦ le_antisymm ?_ (hPf ▸ hP_ker)⟩
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  have h1 : (π.comp φ) g = f g := congrFun (congrArg DFunLike.coe hlift) g
  rw [← h1, MonoidHom.comp_apply, hg, map_one]

private theorem norm5_shift {G : Type u} [Group G] (h : Five G)
    {a0 b0 c0 d0 e0 u : G}
    (ab : cj a0 u = b0) (bc : cj b0 u = c0) (cd : cj c0 u = d0) (de : cj d0 u = e0) :
    a0 * b0 * c0 * d0 * e0 = 1 := by
  rw [← de, ← cd, ← bc, ← ab]
  calc
    _ = (a0 * u⁻¹) ^ 5 * u ^ 5 := by
      unfold cj
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = 1 := by rw [h, h, one_mul]

private theorem compare4 {G : Type u} [Group G] {a0 b0 c0 d0 : G}
    (h : a0 * b0 * c0 * d0 = b0 * d0 * a0 * c0) :
    cj (cm a0 b0) (d0 * c0) * cm c0 d0 = cj (cm d0 a0) c0 := by
  apply mul_left_cancel (a := b0 * a0 * d0 * c0)
  calc
    _ = a0 * b0 * c0 * d0 := by unfold cm cj; group
    _ = b0 * d0 * a0 * c0 := h
    _ = _ := by unfold cm cj; group

private theorem distance_two_aux {G : Type u} [Group G] (h : Five G) (a0 u : G) :
    let E0 := cm a0 (cj a0 u)
    cj E0 (u ^ 2 * a0) * cj E0 (a0⁻¹ * u⁻¹) = cm a0 (cj a0 (u ^ 2)) := by
  let b0 := cj a0 u
  let c0 := cj b0 u
  let d0 := cj c0 u
  let e0 := cj d0 u
  let E0 := cm a0 b0
  have adv (x v : G) : cj x (v ^ 2) = cj (cj x v) v := by unfold cj; rw [pow_two]; group
  have ea : cj e0 u = a0 := by
    calc
      _ = cj a0 (u ^ 5) := by
        unfold e0 d0 c0 b0 cj
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = a0 := by rw [h]; simp [cj]
  have first : c0 * d0 * e0 * a0 * b0 = 1 := norm5_shift h (u := u) rfl rfl ea rfl
  have second : c0 * e0 * b0 * d0 * a0 = 1 := by
    apply norm5_shift h (u := u ^ 2)
    · rw [adv]
    · rw [adv, ea]
    · rw [adv]
    · rw [adv]; exact ea
  have shift : d0 * e0 * a0 * b0 = e0 * b0 * d0 * a0 := by
    apply mul_left_cancel (a := c0)
    simpa only [mul_assoc] using first.trans second.symm
  have left : cm d0 e0 = cj E0 (u ^ 3) := by
    have expand (x y z : G) : cj x (y * z) = cj (cj x y) z := by unfold cj; group
    rw [show u ^ 3 = u ^ 2 * u by rw [pow_succ], expand, adv]
    simp only [E0, Triangle.cj_cm]
    rfl
  have right : cm b0 d0 = cj (cm a0 c0) u := by rw [Triangle.cj_cm]
  have rel := compare4 shift
  rw [left, right] at rel
  change cj (cj E0 (u ^ 3)) (b0 * a0) * E0 = cj (cj (cm a0 c0) u) a0 at rel
  have hc_eq : c0 = cj a0 (u ^ 2) := (adv a0 u).symm
  rw [← hc_eq]
  change cj E0 _ * cj E0 _ = cm a0 c0
  calc
    _ = cj (cj (cj E0 (u ^ 3)) (b0 * a0) * E0) (u * a0)⁻¹ := by
      unfold b0 cj
      simp only [show u ^ 3 = u ^ 2 * u by rw [pow_succ]]
      group
    _ = _ := by rw [rel]; unfold cj; group

/-- **Integer-Offset Self-Reproduction Equivalence (`k : ℤ`):** Under `Five G`, `TwistTest a u k`
holds iff `E^{u^2 * a^{1-k}} * E^{a⁻¹ * u⁻¹ * a^{-k}} = E` for `E = [a, a^u]`, and the conjugator
ratio `β_k * α_k⁻¹ = a⁻¹ * u⁻¹ * a⁻¹ * (u^2)⁻¹` is independent of `k`. -/
theorem twistTest_iff_self_reprod_int {G : Type u} [Group G] (h : Five G) (a0 u : G) (k : ℤ) :
    let E0 := cm a0 (cj a0 u)
    let αk := u ^ 2 * a0 ^ (1 - k)
    let βk := a0⁻¹ * u⁻¹ * a0 ^ (-k)
    (TwistTest a0 u k ↔ cj E0 αk * cj E0 βk = E0) ∧
      βk * αk⁻¹ = a0⁻¹ * u⁻¹ * a0⁻¹ * (u ^ 2)⁻¹ := by
  let b0 := cj a0 u
  let c0 := cj a0 (u ^ 2)
  let E0 := cm a0 b0
  let αk := u ^ 2 * a0 ^ (1 - k)
  let βk := a0⁻¹ * u⁻¹ * a0 ^ (-k)
  have h1k : a0 * a0 ^ (-k) = a0 ^ (1 - k) := by
    rw [show (1 - k : ℤ) = 1 + (-k) by omega, zpow_add, zpow_one]
  have hratio : βk * αk⁻¹ = a0⁻¹ * u⁻¹ * a0⁻¹ * (u ^ 2)⁻¹ := by
    dsimp [αk, βk]
    rw [← h1k]
    group
  refine ⟨?_, hratio⟩
  have two : cj E0 (u ^ 2 * a0) * cj E0 (a0⁻¹ * u⁻¹) = cm a0 c0 := distance_two_aux h a0 u
  have shift : cj E0 αk * cj E0 βk = cj (cm a0 c0) (a0 ^ (-k)) := by
    dsimp [αk, βk]
    rw [← h1k, ← two]
    unfold cj
    group
  change Commute a0 (b0 * a0 ^ k * c0⁻¹) ↔ cj E0 αk * cj E0 βk = E0
  rw [shift, ← Triangle.cm_one_iff]
  have hzinv : a0 ^ (-k) = (a0 ^ k)⁻¹ := zpow_neg a0 k
  rw [hzinv]
  have iden : cm a0 (b0 * a0 ^ k * c0⁻¹) =
      cj ((cj (cm a0 c0) (a0 ^ k)⁻¹)⁻¹ * E0) (a0 ^ k * c0⁻¹) := by
    unfold E0 cm cj
    group
  rw [iden]
  constructor
  · intro eq
    have e := congrArg (fun z ↦ cj z (a0 ^ k * c0⁻¹)⁻¹) eq
    have cancel (x g : G) : cj (cj x g) g⁻¹ = x := by unfold cj; group
    rw [cancel, show cj (1 : G) (a0 ^ k * c0⁻¹)⁻¹ = 1 by simp [cj]] at e
    exact inv_mul_eq_one.mp e
  · intro eq
    rw [eq, inv_mul_cancel]
    simp [cj]

/-- Finite binary trees indexing iterated self-reproduction frontier cuts. -/
inductive BinTree where
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree
  deriving DecidableEq

/-- Left-to-right frontier product of conjugates `x^w` along the leaves of `T : BinTree`. -/
def binTreeProd {G : Type u} [Group G] (x r s : G) : BinTree → G
  | BinTree.leaf => x
  | BinTree.node tl tr => cj (binTreeProd x r s tl) r * cj (binTreeProd x r s tr) s

/-- **Binary-Tree Frontier Invariance (`[propext]` only):** If `cj x r * cj x s = x`, then for
every finite binary tree `T : BinTree`, the product of leaf conjugates across the frontier of `T`
equals `x`. -/
theorem binTreeProd_eq_of_conj_mul_conj {G : Type u} [Group G] {x r s : G}
    (heq : cj x r * cj x s = x) :
    ∀ T : BinTree, binTreeProd x r s T = x
  | BinTree.leaf => rfl
  | BinTree.node tl tr => by
    simp only [binTreeProd, binTreeProd_eq_of_conj_mul_conj heq tl,
      binTreeProd_eq_of_conj_mul_conj heq tr, heq]

private theorem commuting_row_card_le_3125_local {G : Type u} [Group G] (five : Five G)
    {a0 t : G} (hcomm : Commute a0 (cj a0 t)) :
    Finite (closure ({a0, t} : Set G)) ∧ Nat.card (closure ({a0, t} : Set G)) ≤ 3125 := by
  let x0 := a0
  let x1 := cj a0 t
  let x2 := cj a0 (t ^ 2)
  let x3 := cj a0 (t ^ 3)
  let x4 := cj a0 (t ^ 4)
  have hrow := Fibonacci.commuting_row five hcomm
  have hmem0 : x0 ∈ Normalizer.N t a0 := subset_closure (by simp [x0])
  have hmem1 : x1 ∈ Normalizer.N t a0 := subset_closure (by simp [Normalizer.b, x1])
  have hmem2 : x2 ∈ Normalizer.N t a0 := subset_closure (by simp [Normalizer.c, x2])
  have hmem3 : x3 ∈ Normalizer.N t a0 := subset_closure (by simp [Normalizer.f, x3])
  have hN_comm : ∀ x ∈ Normalizer.N t a0, ∀ y ∈ Normalizer.N t a0, x * y = y * x :=
    fun x hx y hy ↦ congrArg Subtype.val (hrow.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hc01 : Commute x0 x1 := hN_comm x0 hmem0 x1 hmem1
  have hc02 : Commute x0 x2 := hN_comm x0 hmem0 x2 hmem2
  have hc03 : Commute x0 x3 := hN_comm x0 hmem0 x3 hmem3
  have hc12 : Commute x1 x2 := hN_comm x1 hmem1 x2 hmem2
  have hc13 : Commute x1 x3 := hN_comm x1 hmem1 x3 hmem3
  have hc23 : Commute x2 x3 := hN_comm x2 hmem2 x3 hmem3
  have hnorm : x0 * x1 * x2 * x3 * x4 = 1 := by
    calc
      x0 * x1 * x2 * x3 * x4 = (a0 * t⁻¹) ^ 5 * t ^ 5 := by
        unfold x0 x1 x2 x3 x4 cj
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = 1 := by rw [five, five, one_mul]
  have hx4_eq : x4 = x0 ^ 4 * x1 ^ 4 * x2 ^ 4 * x3 ^ 4 := by
    have hinv_g (g : G) : g⁻¹ = g ^ 4 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_succ']; exact five g)).symm
    have h1 : x4 = (x0 * x1 * x2 * x3)⁻¹ := eq_inv_of_mul_eq_one_right hnorm
    rw [h1, hinv_g]
    have hc_01_2 : Commute (x0 * x1) x2 := hc02.mul_left hc12
    have hc_012_3 : Commute (x0 * x1 * x2) x3 := (hc03.mul_left hc13).mul_left hc23
    rw [hc_012_3.mul_pow, hc_01_2.mul_pow, hc01.mul_pow]
  have hres (g : G) (n : ℕ) : ∃ i : Fin 5, g ^ n = g ^ i.val := by
    refine ⟨⟨n % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    change g ^ n = g ^ (n % 5)
    calc
      g ^ n = g ^ (n % 5 + 5 * (n / 5)) := by rw [Nat.mod_add_div]
      _ = g ^ (n % 5) := by rw [pow_add, pow_mul, five, one_pow, mul_one]
  let Slots5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
  let eval : Slots5 → G := fun (i0, i1, i2, i3, l) ↦
    x0 ^ i0.val * x1 ^ i1.val * x2 ^ i2.val * x3 ^ i3.val * t ^ l.val
  let P (x : G) : Prop := ∃ s : Slots5, x = eval s
  have hP_mul_row : ∀ i0 i1 i2 i3 j0 j1 j2 j3 l : Fin 5,
      ∃ k0 k1 k2 k3 : Fin 5,
        (x0 ^ i0.val * x1 ^ i1.val * x2 ^ i2.val * x3 ^ i3.val) *
        (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val * t ^ l.val) =
        eval (k0, k1, k2, k3, l) := by
    intro i0 i1 i2 i3 j0 j1 j2 j3 l
    obtain ⟨k0, hk0⟩ := hres x0 (i0.val + j0.val)
    obtain ⟨k1, hk1⟩ := hres x1 (i1.val + j1.val)
    obtain ⟨k2, hk2⟩ := hres x2 (i2.val + j2.val)
    obtain ⟨k3, hk3⟩ := hres x3 (i3.val + j3.val)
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
      (x0 ^ i0.val * x1 ^ i1.val * x2 ^ i2.val * x3 ^ i3.val) *
        (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val * t ^ l.val)
        = x0 ^ i0.val * x1 ^ i1.val * x2 ^ i2.val * (x3 ^ i3.val * x0 ^ j0.val) *
          (x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val * t ^ l.val) := by group
      _ = x0 ^ i0.val * x1 ^ i1.val * (x2 ^ i2.val * x0 ^ j0.val) * x3 ^ i3.val *
          (x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val * t ^ l.val) := by rw [hs1]; group
      _ = x0 ^ i0.val * (x1 ^ i1.val * x0 ^ j0.val) * x2 ^ i2.val * x3 ^ i3.val *
          (x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val * t ^ l.val) := by rw [hs2]; group
      _ = x0 ^ i0.val * x0 ^ j0.val * x1 ^ i1.val * x2 ^ i2.val * (x3 ^ i3.val * x1 ^ j1.val) *
          (x2 ^ j2.val * x3 ^ j3.val * t ^ l.val) := by rw [hs3]; group
      _ = x0 ^ i0.val * x0 ^ j0.val * x1 ^ i1.val * (x2 ^ i2.val * x1 ^ j1.val) * x3 ^ i3.val *
          (x2 ^ j2.val * x3 ^ j3.val * t ^ l.val) := by rw [hs4]; group
      _ = x0 ^ i0.val * x0 ^ j0.val * x1 ^ i1.val * x1 ^ j1.val * x2 ^ i2.val *
          (x3 ^ i3.val * x2 ^ j2.val) * (x3 ^ j3.val * t ^ l.val) := by rw [hs5]; group
      _ = (x0 ^ i0.val * x0 ^ j0.val) * (x1 ^ i1.val * x1 ^ j1.val) *
          (x2 ^ i2.val * x2 ^ j2.val) * (x3 ^ i3.val * x3 ^ j3.val) * t ^ l.val := by
            rw [hs6]; group
  have ht_conj_row : ∀ i0 i1 i2 i3 : Fin 5, ∃ r0 r1 r2 r3 : Fin 5,
      cj (x0 ^ i0.val * x1 ^ i1.val * x2 ^ i2.val * x3 ^ i3.val) t =
      x0 ^ r0.val * x1 ^ r1.val * x2 ^ r2.val * x3 ^ r3.val := by
    intro i0 i1 i2 i3
    have hcj_mul (u v : G) : cj (u * v) t = cj u t * cj v t := by unfold cj; group
    have hcj_pow (u : G) (n : ℕ) : cj (u ^ n) t = (cj u t) ^ n := by
      induction n with
      | zero => simp [cj]
      | succ n ih => rw [pow_succ, hcj_mul, ih, pow_succ]
    have hs0 : cj x0 t = x1 := rfl
    have hs1 : cj x1 t = x2 := by unfold x1 x2 cj; rw [pow_two]; group
    have hs2 : cj x2 t = x3 := by unfold x2 x3 cj; simp only [pow_succ, pow_zero, one_mul]; group
    have hs3 : cj x3 t = x4 := by unfold x3 x4 cj; simp only [pow_succ, pow_zero, one_mul]; group
    have hexp : cj (x0 ^ i0.val * x1 ^ i1.val * x2 ^ i2.val * x3 ^ i3.val) t =
        (x0 ^ (0 : Fin 5).val * x1 ^ i0.val * x2 ^ i1.val * x3 ^ i2.val) *
        (x4 ^ i3.val * t ^ (0 : Fin 5).val) := by
      rw [hcj_mul, hcj_mul, hcj_mul, hcj_pow, hcj_pow, hcj_pow, hcj_pow, hs0, hs1, hs2, hs3]
      simp [pow_zero]
    obtain ⟨q0, hq0⟩ := hres x0 (4 * i3.val)
    obtain ⟨q1, hq1⟩ := hres x1 (4 * i3.val)
    obtain ⟨q2, hq2⟩ := hres x2 (4 * i3.val)
    obtain ⟨q3, hq3⟩ := hres x3 (4 * i3.val)
    have hq : x4 ^ i3.val * t ^ (0 : Fin 5).val = eval (q0, q1, q2, q3, 0) := by
      dsimp [eval]
      rw [hx4_eq, ← hq0, ← hq1, ← hq2, ← hq3]
      have hc_01_2 : Commute (x0 ^ 4 * x1 ^ 4) (x2 ^ 4) :=
        (hc02.pow_pow 4 4).mul_left (hc12.pow_pow 4 4)
      have hc_012_3 : Commute (x0 ^ 4 * x1 ^ 4 * x2 ^ 4) (x3 ^ 4) :=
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
  have hP_mul_a_right : ∀ x, P x → P (x * x0) := by
    rintro _ ⟨⟨i0, i1, i2, i3, l⟩, rfl⟩
    have hshift : ∀ m : ℕ, ∃ j0 j1 j2 j3 : Fin 5,
        t ^ m * x0 = (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val) * t ^ m := by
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
        have hstep4 : t * (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val) =
            (x0 ^ f0.val * x1 ^ f1.val * x2 ^ f2.val * x3 ^ f3.val) * t := by
          have h4 :
              cj (cj (cj (cj (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val) t) t) t) t =
              x0 ^ f0.val * x1 ^ f1.val * x2 ^ f2.val * x3 ^ f3.val := by
            rw [hc1, hc2, hc3, hc4]
          calc
            t * (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val)
              = (t ^ 5)⁻¹ * t *
                  (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val) *
                  t ^ 4 * (t ^ 4)⁻¹ := by rw [five t]; group
            _ = cj (cj (cj (cj (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val) t) t) t) t *
                (t ^ 4)⁻¹ := by
                  unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
            _ = (x0 ^ f0.val * x1 ^ f1.val * x2 ^ f2.val * x3 ^ f3.val) * t := by
                  rw [h4, ← hinv_t]
        calc
          t ^ (m + 1) * x0 = t * (t ^ m * x0) := by rw [pow_succ']; group
          _ = t * (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val) * t ^ m := by
                rw [hj]; group
          _ = (x0 ^ f0.val * x1 ^ f1.val * x2 ^ f2.val * x3 ^ f3.val) * t ^ (m + 1) := by
                rw [hstep4, pow_succ']; group
    obtain ⟨j0, j1, j2, j3, hj⟩ := hshift l.val
    obtain ⟨k0, k1, k2, k3, hk⟩ := hP_mul_row i0 i1 i2 i3 j0 j1 j2 j3 l
    refine ⟨(k0, k1, k2, k3, l), ?_⟩
    calc
      eval (i0, i1, i2, i3, l) * x0
        = (x0 ^ i0.val * x1 ^ i1.val * x2 ^ i2.val * x3 ^ i3.val) * (t ^ l.val * x0) := by
            dsimp [eval]; group
      _ = (x0 ^ i0.val * x1 ^ i1.val * x2 ^ i2.val * x3 ^ i3.val) *
          (x0 ^ j0.val * x1 ^ j1.val * x2 ^ j2.val * x3 ^ j3.val * t ^ l.val) := by rw [hj]
      _ = eval (k0, k1, k2, k3, l) := hk
  let Q (y : G) : Prop := ∀ x, P x → P (x * y)
  have hQ_all : ∀ y ∈ closure ({a0, t} : Set G), Q y := by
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
      have hu5 : u * (u * u * u * u) = 1 := by
        calc
          u * (u * u * u * u) = u ^ 5 := by simp only [pow_succ, pow_zero, one_mul]; group
          _ = 1 := five u
      have hu_inv : u⁻¹ = u * u * u * u := (eq_inv_of_mul_eq_one_right hu5).symm
      rw [hu_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact hu _ (hu _ (hu _ (hu x hx)))
  have hP1 : P 1 := ⟨(0, 0, 0, 0, 0), by simp [eval]⟩
  let C := closure ({a0, t} : Set G)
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

/-- **Commuting-Sibling Bounds & `ShiftCentralizer` Consequences:** Under `Five G` and
`cj x r * cj x s = x`, sibling commutation `Commute (cj x r) (cj x s)` is equivalent to
`Commute x (cj x r)` and to `Commute x (cj x s)`, and bounds `⟨x, r⟩`, `⟨x, s⟩`, and `⟨x, s * r⁻¹⟩`
by cardinality `≤ 3125`. -/
theorem commute_siblings_finiteness {G : Type u} [Group G] (h : Five G) {x r s : G}
    (heq : cj x r * cj x s = x) :
    (Commute (cj x r) (cj x s) ↔ Commute x (cj x r)) ∧
    (Commute (cj x r) (cj x s) ↔ Commute x (cj x s)) ∧
    (Commute (cj x r) (cj x s) →
      Nat.card (closure ({x, r} : Set G)) ≤ 3125 ∧
      Nat.card (closure ({x, s} : Set G)) ≤ 3125 ∧
      Nat.card (closure ({x, s * r⁻¹} : Set G)) ≤ 3125) := by
  have h1 : Commute (cj x r) (cj x s) ↔ Commute x (cj x r) := by
    constructor
    · intro hc
      change x * cj x r = cj x r * x
      calc
        x * cj x r = (cj x r * cj x s) * cj x r := by rw [heq]
        _ = cj x r * (cj x r * cj x s) := ((Commute.refl (cj x r)).mul_left hc.symm).eq
        _ = cj x r * x := by rw [heq]
    · intro hc
      have hxs : cj x s = (cj x r)⁻¹ * x := eq_inv_mul_of_mul_eq heq
      rw [hxs]
      exact (Commute.refl (cj x r)).inv_right.mul_right hc.symm
  have h2 : Commute (cj x r) (cj x s) ↔ Commute x (cj x s) := by
    constructor
    · intro hc
      change x * cj x s = cj x s * x
      calc
        x * cj x s = (cj x r * cj x s) * cj x s := by rw [heq]
        _ = cj x s * (cj x r * cj x s) := (hc.mul_left (Commute.refl (cj x s))).eq
        _ = cj x s * x := by rw [heq]
    · intro hc
      have hxr : cj x r = x * (cj x s)⁻¹ := eq_mul_inv_of_mul_eq heq
      rw [hxr]
      exact hc.mul_left (Commute.refl (cj x s)).inv_left
  refine ⟨h1, h2, fun hc ↦ ?_⟩
  have hxr : Commute x (cj x r) := h1.mp hc
  have hxs : Commute x (cj x s) := h2.mp hc
  have hxrs : Commute x (cj x (s * r⁻¹)) := by
    have hconj := Triangle.cj_comm hc r⁻¹
    have hleft : cj (cj x r) r⁻¹ = x := by unfold cj; group
    have hright : cj (cj x s) r⁻¹ = cj x (s * r⁻¹) := by unfold cj; group
    rwa [hleft, hright] at hconj
  exact ⟨(commuting_row_card_le_3125_local h hxr).2,
    (commuting_row_card_le_3125_local h hxs).2,
    (commuting_row_card_le_3125_local h hxrs).2⟩

/-- **`ShiftCentralizer` Consequences for `w_k`-Translates:** Under `Five G` and `TwistTest a u k`,
`Commute w_k (cj w_k u)` bounds `Nat.card ⟨w_k, u⟩ ≤ 3125` and forces `Finite ⟨w_k, a^u⟩`, while
`Commute w_k (cj w_k (a^u))` bounds `Nat.card ⟨w_k, a^u⟩ ≤ 3125` and forces
`Finite ⟨w_k, a^(a^u)⟩` (`G : Type`). -/
theorem wk_shift_commute_finiteness {G : Type} [Group G] (h : Five G) {a0 u : G} {k : ℤ}
    (hT : TwistTest a0 u k) :
    let w0 := wkWord a0 u k
    let b0 := cj a0 u
    (Commute w0 (cj w0 u) →
      Nat.card (closure ({w0, u} : Set G)) ≤ 3125 ∧
      Finite (closure ({w0, b0} : Set G))) ∧
    (Commute w0 (cj w0 b0) →
      Nat.card (closure ({w0, b0} : Set G)) ≤ 3125 ∧
      Finite (closure ({w0, cj a0 b0} : Set G))) := by
  intro w0 b0
  refine ⟨fun hwu ↦ ?_, fun hwb ↦ ?_⟩
  · have hcard := (commuting_row_card_le_3125_local h hwu).2
    have hqb : Commute (cj w0 u) b0 := Triangle.cj_comm hT.symm u
    have hfinb : Finite (closure ({w0, b0} : Set G)) :=
      ShiftCentralizer.finite h w0 b0 u hqb hwu.symm
    exact ⟨hcard, hfinb⟩
  · have hcard := (commuting_row_card_le_3125_local h hwb).2
    have hqab : Commute (cj w0 b0) (cj a0 b0) := Triangle.cj_comm hT.symm b0
    have hfinab : Finite (closure ({w0, cj a0 b0} : Set G)) :=
      ShiftCentralizer.finite h w0 (cj a0 b0) b0 hqab hwb.symm
    exact ⟨hcard, hfinab⟩

end SelfReproductionAndExtensions

/-! ### Section 3: Conjugator-Subgroup Asymmetry Between `G_{tw2}^+` (`k = 2`) and `G_{tw2}^-` -/

section ConjugatorAsymmetry

/-- Single defining relator `[x, w_k(x, y)]` of `TwistGroup k` inside `Burnside.Free.B`. -/
def twistRelWord (k : ℤ) : Burnside.Free.B :=
  cm Burnside.Free.x (wkWord Burnside.Free.x Burnside.Free.y k)

/-- Normal closure of `twistRelWord k` in `Burnside.Free.B`. -/
def TwistRel (k : ℤ) : Subgroup Burnside.Free.B :=
  normalClosure (Set.singleton (twistRelWord k))

instance twistRel_normal (k : ℤ) : (TwistRel k).Normal := by
  unfold TwistRel
  infer_instance

/-- Universal two-generator offset-`k` exponent-five quotient `G_{tw, k}`
(`TwistGroup 2` is `G_{tw2}^+`, `TwistGroup (-2)` is `G_{tw2}^-`). -/
abbrev TwistGroup (k : ℤ) : Type := Burnside.Free.B ⧸ TwistRel k

/-- Quotient projection `Burnside.Free.B →* TwistGroup k`. -/
def twistProj (k : ℤ) : Burnside.Free.B →* TwistGroup k :=
  QuotientGroup.mk' (TwistRel k)

/-- Marked row generator `a` of `TwistGroup k`. -/
def twistA (k : ℤ) : TwistGroup k := twistProj k Burnside.Free.x

/-- Marked shift generator `u` of `TwistGroup k`. -/
def twistU (k : ℤ) : TwistGroup k := twistProj k Burnside.Free.y

/-- Left binary-tree conjugator `α_k = u^2 * a^{1-k}` in `TwistGroup k`. -/
def twistAlpha (k : ℤ) : TwistGroup k := (twistU k) ^ 2 * (twistA k) ^ (1 - k)

/-- Right binary-tree conjugator `β_k = a⁻¹ * u⁻¹ * a^{-k}` in `TwistGroup k`. -/
def twistBeta (k : ℤ) : TwistGroup k := (twistA k)⁻¹ * (twistU k)⁻¹ * (twistA k) ^ (-k)

private theorem twistGroup_five_local (k : ℤ) : Five (TwistGroup k) :=
  five_of_surjective Burnside.Free.five (twistProj k) (QuotientGroup.mk'_surjective (TwistRel k))

private theorem twistGroup_generated_local (k : ℤ) :
    closure ({twistA k, twistU k} : Set (TwistGroup k)) = ⊤ :=
  generated_of_surjective Burnside.Free.generated (twistProj k)
    (QuotientGroup.mk'_surjective (TwistRel k))

private theorem twistGroup_twistTest_local (k : ℤ) : TwistTest (twistA k) (twistU k) k := by
  unfold TwistTest
  apply Triangle.cm_one_iff.mp
  have hr : twistProj k (twistRelWord k) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  simpa only [twistRelWord, wkWord, twistA, twistU, cm, cj, map_mul, map_inv, map_pow,
    map_zpow] using hr

private theorem sup_center_eq_top_imp_normal_and_ab {P : Type u} [Group P] {H : Subgroup P}
    (hsup : ∀ g : P, ∃ x ∈ H, ∃ z ∈ center P, g = x * z) :
    H.Normal ∧ ∀ g1 g2 : P, ⁅g1, g2⁆ ∈ H := by
  have hcomm_mem : ∀ g1 g2 : P, ⁅g1, g2⁆ ∈ H := by
    intro g1 g2
    obtain ⟨x1, hx1, z1, hz1, rfl⟩ := hsup g1
    obtain ⟨x2, hx2, z2, hz2, rfl⟩ := hsup g2
    have hcz1 : ∀ y : P, z1 * y = y * z1 := fun y ↦ (mem_center_iff.mp hz1 y).symm
    have hcz2 : ∀ y : P, z2 * y = y * z2 := fun y ↦ (mem_center_iff.mp hz2 y).symm
    have heq : ⁅x1 * z1, x2 * z2⁆ = ⁅x1, x2⁆ := by
      rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
      calc
        x1 * z1 * (x2 * z2) * (z1⁻¹ * x1⁻¹) * (z2⁻¹ * x2⁻¹)
          = x1 * (z1 * x2) * (z2 * z1⁻¹) * x1⁻¹ * z2⁻¹ * x2⁻¹ := by group
        _ = x1 * (x2 * z1) * (z1⁻¹ * z2) * x1⁻¹ * z2⁻¹ * x2⁻¹ := by
            rw [hcz1 x2]
            have hzz : z2 * z1⁻¹ = z1⁻¹ * z2 := hcz2 z1⁻¹
            rw [hzz]
        _ = x1 * x2 * (z2 * x1⁻¹) * z2⁻¹ * x2⁻¹ := by group
        _ = x1 * x2 * (x1⁻¹ * z2) * z2⁻¹ * x2⁻¹ := by rw [hcz2 x1⁻¹]
        _ = x1 * x2 * x1⁻¹ * x2⁻¹ := by group
    rw [heq]
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hx1 hx2) (H.inv_mem hx1)) (H.inv_mem hx2)
  refine ⟨⟨fun n hn g ↦ ?_⟩, hcomm_mem⟩
  have hconj : g * n * g⁻¹ = ⁅g, n⁆ * n := by rw [commutatorElement_def]; group
  rw [hconj]
  exact H.mul_mem (hcomm_mem g n) hn

private theorem alpha_beta_pos2_bounded (n : ℕ) (P : Type u) [Group P] [Finite P]
    (h5 : Five P) (bound : Nat.card P ≤ n) (a0 u : P)
    (hgen : closure ({a0, u} : Set P) = ⊤) :
    closure ({u ^ 2 * a0 ^ (1 - (2 : ℤ)), a0⁻¹ * u⁻¹ * a0 ^ (-(2 : ℤ))} : Set P) = ⊤ := by
  induction n generalizing P with
  | zero => exact (Nat.not_lt_of_ge bound Nat.card_pos).elim
  | succ n ih =>
    let α := u ^ 2 * a0 ^ (1 - (2 : ℤ))
    let β := a0⁻¹ * u⁻¹ * a0 ^ (-(2 : ℤ))
    let H := closure ({α, β} : Set P)
    rcases subsingleton_or_nontrivial P with _ | _
    · apply top_unique
      intro g _
      rw [Subsingleton.elim g 1]
      exact H.one_mem
    let Z := center P
    let f := QuotientGroup.mk' Z
    have hsur : Function.Surjective f := QuotientGroup.mk'_surjective Z
    have hf5 : Five (P ⧸ Z) := five_of_surjective h5 f hsur
    have hfgen : closure ({f a0, f u} : Set (P ⧸ Z)) = ⊤ :=
      generated_of_surjective hgen f hsur
    have hih := ih (P ⧸ Z) hf5
      (Nat.le_of_lt_succ (lt_of_lt_of_le (card_quotient_center_lt P h5) bound))
      (f a0) (f u) hfgen
    have hmap_H : H.map f = ⊤ := by
      simpa only [H, α, β, MonoidHom.map_closure, Set.image_pair, map_mul, map_pow, map_inv,
        map_zpow] using hih
    have hsup : ∀ g : P, ∃ x ∈ H, ∃ z ∈ Z, g = x * z := by
      intro g
      have hfg : f g ∈ H.map f := hmap_H ▸ mem_top (f g)
      obtain ⟨x, hx, hfx⟩ := Subgroup.mem_map.mp hfg
      have hz : x⁻¹ * g ∈ Z := (QuotientGroup.eq.mp hfx)
      exact ⟨x, hx, x⁻¹ * g, hz, by group⟩
    obtain ⟨hnorm, _⟩ := sup_center_eq_top_imp_normal_and_ab hsup
    have _ : H.Normal := hnorm
    let q := QuotientGroup.mk' H
    have hQ_comm : ∀ x y : P ⧸ H, x * y = y * x := by
      intro x y
      obtain ⟨g1, rfl⟩ := QuotientGroup.mk'_surjective H x
      obtain ⟨g2, rfl⟩ := QuotientGroup.mk'_surjective H y
      have hcomm : ⁅g1, g2⁆ ∈ H := (sup_center_eq_top_imp_normal_and_ab hsup).2 g1 g2
      have hq1 : q ⁅g1, g2⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at hq1
      have hq2 : (q g1 * q g2) * (q g2 * q g1)⁻¹ = 1 := by
        rw [mul_inv_rev]
        simpa only [mul_assoc] using hq1
      exact mul_inv_eq_one.mp hq2
    have hQ5 : Five (P ⧸ H) := five_of_surjective h5 q (QuotientGroup.mk'_surjective H)
    have hαH : q α = 1 := (QuotientGroup.eq_one_iff _).mpr (subset_closure (by simp [α]))
    have hβH : q β = 1 := (QuotientGroup.eq_one_iff _).mpr (subset_closure (by simp [β]))
    let qa := q a0
    let qu := q u
    have hα_eq : qu ^ 2 * qa⁻¹ = 1 := by
      have e : q α = qu ^ 2 * qa⁻¹ := by
        dsimp [α, qa, qu]
        rw [zpow_neg_one, map_mul, map_pow, map_inv]
      exact e ▸ hαH
    have hβ_eq : qa⁻¹ * qu⁻¹ * (qa ^ 2)⁻¹ = 1 := by
      have e : q β = qa⁻¹ * qu⁻¹ * (qa ^ 2)⁻¹ := by
        dsimp [β, qa, qu]
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        simp only [map_mul, map_inv, map_pow]
      exact e ▸ hβH
    have hqu2 : qu ^ 2 = qa := eq_of_mul_inv_eq_one hα_eq
    have hqa5 : qa ^ 5 = 1 := hQ5 qa
    have hqu5 : qu ^ 5 = 1 := hQ5 qu
    have hβ_sq : (qa⁻¹ * qu⁻¹ * (qa ^ 2)⁻¹) * (qa⁻¹ * qu⁻¹ * (qa ^ 2)⁻¹) = 1 := by
      rw [hβ_eq, mul_one]
    have hcomm_au : Commute qa qu := hQ_comm qa qu
    have hqa_one : qa = 1 := by
      have c1 : Commute qa⁻¹ qu⁻¹ := hcomm_au.inv_left.inv_right
      have c2 : Commute qu⁻¹ ((qa ^ 2)⁻¹ * qa⁻¹) :=
        ((hcomm_au.symm.inv_left).pow_right 2).inv_right.mul_right c1.symm
      have h1 : (qa⁻¹ * qu⁻¹ * (qa ^ 2)⁻¹) * (qa⁻¹ * qu⁻¹ * (qa ^ 2)⁻¹) =
          (qa ^ 5)⁻¹ * (qa⁻¹ * (qu ^ 2)⁻¹) := by
        calc
          (qa⁻¹ * qu⁻¹ * (qa ^ 2)⁻¹) * (qa⁻¹ * qu⁻¹ * (qa ^ 2)⁻¹)
            = qa⁻¹ * (qu⁻¹ * ((qa ^ 2)⁻¹ * qa⁻¹)) * qu⁻¹ * (qa ^ 2)⁻¹ := by group
          _ = qa⁻¹ * (((qa ^ 2)⁻¹ * qa⁻¹) * qu⁻¹) * qu⁻¹ * (qa ^ 2)⁻¹ := by rw [c2.eq]
          _ = (qa⁻¹ * (qa ^ 2)⁻¹ * qa⁻¹) * ((qu⁻¹ * qu⁻¹) * (qa ^ 2)⁻¹) := by group
          _ = (qa⁻¹ * (qa ^ 2)⁻¹ * (qa ^ 2)⁻¹) * (qa⁻¹ * (qu ^ 2)⁻¹) := by
              have c3 : Commute (qu⁻¹ * qu⁻¹) (qa ^ 2)⁻¹ :=
                ((hcomm_au.symm.inv_left).mul_left (hcomm_au.symm.inv_left)).pow_right 2
                  |>.inv_right
              rw [c3.eq, show qu⁻¹ * qu⁻¹ = (qu ^ 2)⁻¹ by { rw [pow_two, mul_inv_rev] }]
              group
          _ = (qa ^ 5)⁻¹ * (qa⁻¹ * (qu ^ 2)⁻¹) := by
              simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
      rw [h1, hqa5, inv_one, one_mul, hqu2] at hβ_sq
      have hqa2 : qa ^ 2 = 1 := by
        have hinv2 : (qa ^ 2)⁻¹ = 1 := by rw [pow_two, mul_inv_rev]; exact hβ_sq
        exact inv_eq_one.mp hinv2
      calc
        qa = qa ^ 5 * ((qa ^ 2) ^ 2)⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
        _ = 1 * ((1 : P ⧸ H) ^ 2)⁻¹ := by rw [hqa5, hqa2]
        _ = 1 := by simp
    have hqu_one : qu = 1 := by
      rw [hqa_one] at hqu2
      calc
        qu = qu ^ 5 * ((qu ^ 2) ^ 2)⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
        _ = 1 * ((1 : P ⧸ H) ^ 2)⁻¹ := by rw [hqu5, hqu2]
        _ = 1 := by simp
    have ha_mem : a0 ∈ H := (QuotientGroup.eq_one_iff a0).mp hqa_one
    have hu_mem : u ∈ H := (QuotientGroup.eq_one_iff u).mp hqu_one
    apply top_unique
    rw [← hgen, closure_le]
    rintro z (rfl | hzu)
    · exact ha_mem
    · rcases Set.mem_singleton_iff.mp hzu with rfl
      exact hu_mem

/-- **Universal Finite-Quotient Generation by `(α₂, β₂)` (`k = +2`):** In *every* finite
two-generated exponent-five group `P = ⟨a, u⟩` (including `R(2,5)` and `Model3125`), the `k = +2`
self-reproduction conjugators `α₂ = u^2 * a⁻¹` and `β₂ = a⁻¹ * u⁻¹ * a⁻²` generate all of `P`. -/
theorem alpha_beta_pos2_generates_finite_five {P : Type u} [Group P] [Finite P]
    (h5 : Five P) {a0 u : P} (hgen : closure ({a0, u} : Set P) = ⊤) :
    closure ({u ^ 2 * a0 ^ (1 - (2 : ℤ)), a0⁻¹ * u⁻¹ * a0 ^ (-(2 : ℤ))} : Set P) = ⊤ :=
  alpha_beta_pos2_bounded (Nat.card P) P h5 le_rfl a0 u hgen

private theorem wk_u_bounded (n : ℕ) (P : Type u) [Group P] [Finite P]
    (h5 : Five P) (bound : Nat.card P ≤ n) (a0 u : P) {k : ℤ} (hk : k % 5 ≠ 0)
    (hgen : closure ({a0, u} : Set P) = ⊤) :
    closure ({wkWord a0 u k, u} : Set P) = ⊤ := by
  induction n generalizing P with
  | zero => exact (Nat.not_lt_of_ge bound Nat.card_pos).elim
  | succ n ih =>
    let w0 := wkWord a0 u k
    let H := closure ({w0, u} : Set P)
    rcases subsingleton_or_nontrivial P with _ | _
    · apply top_unique
      intro g _
      rw [Subsingleton.elim g 1]
      exact H.one_mem
    let Z := center P
    let f := QuotientGroup.mk' Z
    have hsur : Function.Surjective f := QuotientGroup.mk'_surjective Z
    have hf5 : Five (P ⧸ Z) := five_of_surjective h5 f hsur
    have hfgen : closure ({f a0, f u} : Set (P ⧸ Z)) = ⊤ :=
      generated_of_surjective hgen f hsur
    have hih := ih (P ⧸ Z) hf5
      (Nat.le_of_lt_succ (lt_of_lt_of_le (card_quotient_center_lt P h5) bound))
      (f a0) (f u) hfgen
    have hmap_H : H.map f = ⊤ := by
      simpa only [H, w0, wkWord, cj, MonoidHom.map_closure, Set.image_pair, map_mul, map_pow,
        map_inv, map_zpow] using hih
    have hsup : ∀ g : P, ∃ x ∈ H, ∃ z ∈ Z, g = x * z := by
      intro g
      have hfg : f g ∈ H.map f := hmap_H ▸ mem_top (f g)
      obtain ⟨x, hx, hfx⟩ := Subgroup.mem_map.mp hfg
      exact ⟨x, hx, x⁻¹ * g, QuotientGroup.eq.mp hfx, by group⟩
    obtain ⟨hnorm, _⟩ := sup_center_eq_top_imp_normal_and_ab hsup
    have _ : H.Normal := hnorm
    let q := QuotientGroup.mk' H
    have hQ5 : Five (P ⧸ H) := five_of_surjective h5 q (QuotientGroup.mk'_surjective H)
    have hwH : q w0 = 1 := (QuotientGroup.eq_one_iff _).mpr (subset_closure (by simp [w0]))
    have hw_eq : wkWord (q a0) (q u) k = 1 := by
      simpa only [w0, wkWord, cj, map_mul, map_inv, map_pow, map_zpow] using hwH
    have hqa_one : q a0 = 1 := wk_eq_one_imp_eq_one hQ5 hk hw_eq
    have ha_mem : a0 ∈ H := (QuotientGroup.eq_one_iff a0).mp hqa_one
    have hu_mem : u ∈ H := subset_closure (by simp)
    apply top_unique
    rw [← hgen, closure_le]
    rintro z (rfl | hzu)
    · exact ha_mem
    · rcases Set.mem_singleton_iff.mp hzu with rfl
      exact hu_mem

/-- **Universal Finite-Quotient Generation by `(w_k, u)` (`5 ∤ k`):** In *every* finite
two-generated exponent-five group `P = ⟨a, u⟩` and *every* `k : ℤ` with `k % 5 ≠ 0`,
`{wkWord a u k, u}` generates all of `P`. -/
theorem wk_u_generates_finite_five {P : Type u} [Group P] [Finite P]
    (h5 : Five P) {a0 u : P} {k : ℤ} (hk : k % 5 ≠ 0)
    (hgen : closure ({a0, u} : Set P) = ⊤) :
    closure ({wkWord a0 u k, u} : Set P) = ⊤ :=
  wk_u_bounded (Nat.card P) P h5 le_rfl a0 u hk hgen

@[ext]
private structure Cyc5 where
  val : ZMod 5
  deriving DecidableEq

private instance : CommGroup Cyc5 where
  mul x y := ⟨x.val + y.val⟩
  one := ⟨0⟩
  inv x := ⟨-x.val⟩
  mul_assoc _ _ _ := by ext; exact add_assoc _ _ _
  one_mul _ := by ext; exact zero_add _
  mul_one _ := by ext; exact add_zero _
  inv_mul_cancel _ := by ext; exact neg_add_cancel _
  mul_comm _ _ := by ext; exact add_comm _ _

private instance : Fintype Cyc5 :=
  Fintype.ofEquiv (ZMod 5)
    { toFun := fun z ↦ ⟨z⟩
      invFun := fun c ↦ c.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

private theorem cyc5_card : Nat.card Cyc5 = 5 := by
  rw [Nat.card_eq_fintype_card]
  have e : Cyc5 ≃ ZMod 5 :=
    { toFun := fun c ↦ c.val
      invFun := fun z ↦ ⟨z⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, ZMod.card]

private theorem cyc5_five : Five Cyc5 := by
  rintro ⟨v⟩
  have hp5 (x : Cyc5) : x ^ 5 = x * (x * (x * (x * x))) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hp5]
  ext
  change v + (v + (v + (v + v))) = 0
  have h5 : (5 : ZMod 5) = 0 := rfl
  linear_combination v * h5

/-- **Index-`5` Trap Theorem for `G_{tw2}^-` (`k = -2`):** Unconditionally in `TwistGroup (-2)`
(whether finite or infinite), `⟨α_{-2}, β_{-2}⟩` is contained in a normal subgroup `N` of exact
index `5` that contains neither `twistA (-2)` nor `twistU (-2)`, so `⟨α_{-2}, β_{-2}⟩ ≠ ⊤`. -/
theorem twistGroup_neg2_alpha_beta_index_five :
    ∃ N : Subgroup (TwistGroup (-2)),
      N.Normal ∧
      N.index = 5 ∧
      closure ({twistAlpha (-2), twistBeta (-2)} : Set (TwistGroup (-2))) ≤ N ∧
      twistA (-2) ∉ N ∧
      twistU (-2) ∉ N := by
  let c1 : Cyc5 := ⟨1⟩
  have hT_cyc : TwistTest c1 c1 (-2) := mul_comm _ _
  let χ : TwistGroup (-2) →* Cyc5 :=
    QuotientGroup.lift (TwistRel (-2)) (Burnside.Free.lift cyc5_five c1 c1) (by
      apply normalClosure_le_normal
      rintro _ rfl
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simpa only [twistRelWord, wkWord, cm, cj, map_mul, map_inv, map_pow, map_zpow,
        Burnside.Free.lift_x, Burnside.Free.lift_y] using Triangle.cm_one_iff.mpr hT_cyc)
  have hχa : χ (twistA (-2)) = c1 := Burnside.Free.lift_x cyc5_five c1 c1
  have hχu : χ (twistU (-2)) = c1 := Burnside.Free.lift_y cyc5_five c1 c1
  have hsur : Function.Surjective χ := by
    rintro ⟨v⟩
    refine ⟨(twistA (-2)) ^ v.val, ?_⟩
    rw [map_pow, hχa]
    have hpow : ∀ m : ℕ, (c1 ^ m).val = (m : ZMod 5) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ]
        change (c1 ^ m).val + (1 : ZMod 5) = ((m + 1 : ℕ) : ZMod 5)
        rw [ih, Nat.cast_add, Nat.cast_one]
    ext
    rw [hpow v.val, ZMod.natCast_zmod_val]
  refine ⟨χ.ker, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [index_ker, MonoidHom.range_eq_top.mpr hsur]
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans cyc5_card
  · rw [closure_le]
    rintro z (rfl | hzb)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      unfold twistAlpha
      rw [show (1 - (-2 : ℤ)) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast,
        map_mul, map_pow, map_pow, hχu, hχa]
      decide
    · rcases Set.mem_singleton_iff.mp hzb with rfl
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      unfold twistBeta
      rw [show (-(-2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast,
        map_mul, map_mul, map_inv, map_inv, map_pow, hχa, hχu]
      decide
  · intro ha
    rw [MonoidHom.mem_ker, hχa] at ha
    exact (by decide : c1 ≠ 1) ha
  · intro hu
    rw [MonoidHom.mem_ker, hχu] at hu
    exact (by decide : c1 ≠ 1) hu

/-- **Full Generation of `TwistGroup 2 ⧸ K` by `(α₂, β₂)` (`k = +2`):** In the maximal finite
quotient `TwistGroup 2 ⧸ K (TwistGroup 2)` (`≅ Model3125` of order `3125`), the images of
`twistAlpha 2` and `twistBeta 2` generate the entire quotient. -/
theorem twistGroup_pos2_alpha_beta_quotient_K_top :
    let q := QuotientGroup.mk' (K (TwistGroup 2))
    closure ({q (twistAlpha 2), q (twistBeta 2)} : Set (TwistGroup 2 ⧸ K (TwistGroup 2))) = ⊤ := by
  intro q
  let L := normalClosure (Set.singleton (cm (twistA 2) (cj (twistA 2) (twistU 2))))
  have fL : Finite (TwistGroup 2 ⧸ L) := by
    let pL := QuotientGroup.mk' L
    have surL := QuotientGroup.mk'_surjective L
    apply Fibonacci.finite_marked (five_of_surjective (twistGroup_five_local 2) pL surL)
      (generated_of_surjective (twistGroup_generated_local 2) pL surL)
    apply Triangle.cm_one_iff.mp
    have e : pL (cm (twistA 2) (cj (twistA 2) (twistU 2))) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    simpa only [cm, cj, map_inv, map_mul] using e
  have hL_fi : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr fL
  have hL_le_K : L ≤ K (TwistGroup 2) :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr
      (mem_K_of_conj_mul_conj_five (twistGroup_five_local 2)
        ((twistTest_iff_self_reprod_int (twistGroup_five_local 2) (twistA 2) (twistU 2) 2).1.mp
          (twistGroup_twistTest_local 2))))
  have hLK : L = K (TwistGroup 2) := le_antisymm hL_le_K (K_le L)
  have hK_fi : (K (TwistGroup 2)).FiniteIndex := hLK ▸ hL_fi
  have _ : Finite (TwistGroup 2 ⧸ K (TwistGroup 2)) := finiteIndex_iff_finite_quotient.mp hK_fi
  have hsur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hQ5 : Five (TwistGroup 2 ⧸ K (TwistGroup 2)) :=
    five_of_surjective (twistGroup_five_local 2) q hsur
  have hQgen : closure ({q (twistA 2), q (twistU 2)} : Set _) = ⊤ :=
    generated_of_surjective (twistGroup_generated_local 2) q hsur
  have hres := alpha_beta_pos2_generates_finite_five hQ5 hQgen
  simpa only [twistAlpha, twistBeta, map_mul, map_pow, map_inv, map_zpow] using hres

end ConjugatorAsymmetry

/-! ### Section 4: Finite Pointed-Action Criterion (`TwistLocalWitness`) & `Fin 5 × Ω₀` Lift -/

section PointedActionsAndWreathLift

/-- Two-generator free group `F₂ = FreeGroup Bool` (`false = a`, `true = u`). -/
abbrev F2 := FreeGroup Bool

/-- Free row generator `a ∈ F₂`. -/
def fA : F2 := FreeGroup.of false

/-- Free shift generator `u ∈ F₂`. -/
def fU : F2 := FreeGroup.of true

/-- Free offset-`k` operand `w_k(a, u) ∈ F₂`. -/
def fWk (k : ℤ) : F2 := wkWord fA fU k

/-- Free offset-`k` twist relator `[a, w_k(a, u)] ∈ F₂`. -/
def fTw (k : ℤ) : F2 := cm fA (fWk k)

/-- Free adjacent row commutator `E = [a, a^u] ∈ F₂`. -/
def fE : F2 := cm fA (cj fA fU)

/-- Signed words in `F₂` representable by a list of length at most `n`. -/
def ballF2 (n : ℕ) : Set F2 :=
  {w | ∃ l : List (Bool × Bool), l.length ≤ n ∧ w = FreeGroup.mk l}

private theorem finite_ballF2 (n : ℕ) : (ballF2 n).Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (1 : F2)).subset
    rintro w ⟨l, h, rfl⟩
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
    exact Set.mem_singleton _
  | succ n ih =>
    let f (i : Bool × Bool) (x : F2) := FreeGroup.mk [i] * x
    apply ((Set.finite_iUnion (fun i ↦ ih.image (f i))).insert 1).subset
    rintro _ ⟨l, h, rfl⟩
    cases l with
    | nil => exact Set.mem_insert _ _
    | cons i l =>
      apply Set.mem_insert_of_mem
      exact Set.mem_iUnion.mpr ⟨i, FreeGroup.mk l, ⟨l, Nat.le_of_succ_le_succ h, rfl⟩, rfl⟩

/-- Pointed local action conditions at offset `k` and radius `n`:
both generators have fifth power `1` everywhere, `a` and `w_k` fix the basepoint `p`, and for every
`v ∈ ballF2 n`, both `v^5` and the twist conjugate `[a, w_k]^v` fix `p`. -/
structure TwistLocalTest {Ω : Type} (k : ℤ) (n : ℕ) (ρ : F2 →* Equiv.Perm Ω) (p : Ω) : Prop where
  gen5 : ∀ b : Bool, ρ (FreeGroup.of b) ^ 5 = 1
  fixA : ρ fA p = p
  fixWk : ρ (fWk k) p = p
  fifthLoops : ∀ v ∈ ballF2 n, ρ (v ^ 5) p = p
  twistLoops : ∀ v ∈ ballF2 n, ρ (cj (fTw k) v) p = p

/-- Existence of a **finite** pointed permutation witness at offset `k` and radius `n` moving
`E = [a, a^u]`. -/
def TwistLocalWitness (k : ℤ) (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (ρ : F2 →* Equiv.Perm Ω) (p : Ω),
    TwistLocalTest k n ρ p ∧ ρ fE p ≠ p

/-- Canonical projection `F₂ →* TwistGroup k`. -/
def twistF2Proj (k : ℤ) : F2 →* TwistGroup k :=
  (twistProj k).comp Burnside.Free.π

/-- **Global Finite-Action Collapse:** Every homomorphism from `TwistGroup k` into `Equiv.Perm Ω`
on any finite set `Ω` maps `E = [a, a^u]` to `1` (fixing every point of `Ω`). -/
theorem twistGroup_global_finite_fixes_E {Ω : Type u} [Finite Ω] (k : ℤ)
    (φ : TwistGroup k →* Equiv.Perm Ω) (p : Ω) :
    φ (cm (twistA k) (cj (twistA k) (twistU k))) p = p := by
  have hmem : cm (twistA k) (cj (twistA k) (twistU k)) ∈ K (TwistGroup k) :=
    mem_K_of_conj_mul_conj_five (twistGroup_five_local k)
      ((twistTest_iff_self_reprod_int (twistGroup_five_local k) (twistA k) (twistU k) k).1.mp
        (twistGroup_twistTest_local k))
  have hker : K (TwistGroup k) ≤ φ.ker := finite_image_kills_K φ
  have h1 : φ (cm (twistA k) (cj (twistA k) (twistU k))) = 1 :=
    MonoidHom.mem_ker.mp (hker hmem)
  rw [h1, Equiv.Perm.one_apply]

private def fixedPermSub {Ω : Type} (ρ : F2 →* Equiv.Perm Ω) (p : Ω) : Subgroup F2 where
  carrier := {g | ρ g p = p}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ρ x p = p at hx
    change ρ y p = p at hy
    change ρ (x * y) p = p
    rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
  inv_mem' {x} hx := by
    change ρ x p = p at hx
    change ρ x⁻¹ p = p
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]

private def forcedTwist (k : ℤ) (n : ℕ) : Subgroup F2 :=
  ⨅ (Ω : Type) (_ : Finite Ω) (ρ : F2 →* Equiv.Perm Ω) (p : Ω) (_ : TwistLocalTest k n ρ p),
    fixedPermSub ρ p

private theorem mem_forcedTwist_iff {k : ℤ} {n : ℕ} {w : F2} :
    w ∈ forcedTwist k n ↔
      ∀ (Ω : Type) (_ : Finite Ω) (ρ : F2 →* Equiv.Perm Ω) (p : Ω),
        TwistLocalTest k n ρ p → ρ w p = p := by
  simp only [forcedTwist, mem_iInf]
  rfl

private theorem forcedTwist_monotone (k : ℤ) : Monotone (forcedTwist k) := by
  intro i j hij w hw
  apply mem_forcedTwist_iff.mpr
  intro Ω hfin ρ p hT
  have hsub : ballF2 i ⊆ ballF2 j := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, hl.trans hij, rfl⟩
  exact mem_forcedTwist_iff.mp hw Ω hfin ρ p
    ⟨hT.gen5, hT.fixA, hT.fixWk,
     fun v hv ↦ hT.fifthLoops v (hsub hv),
     fun v hv ↦ hT.twistLoops v (hsub hv)⟩

private theorem twistSub_comap_le_iSup_forced (k : ℤ) :
    (twistSub (twistA k) (twistU k) k).comap (twistF2Proj k) ≤ ⨆ n, forcedTwist k n := by
  have hfifth_all : ∀ w : F2, w ^ 5 ∈ ⨆ n, forcedTwist k n := by
    intro w
    refine Quot.inductionOn w fun l ↦ ?_
    exact le_iSup (forcedTwist k) l.length
      (mem_forcedTwist_iff.mpr fun _ _ _ _ hT ↦ hT.fifthLoops _ ⟨l, le_rfl, rfl⟩)
  let N5 : Subgroup F2 := closure (Set.range fun w : F2 ↦ w ^ 5)
  have hN5_norm : N5.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨w, rfl⟩
      have hconj : g * w ^ 5 * g⁻¹ = (cj w g⁻¹) ^ 5 := by
        unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
      rw [hconj]
      exact subset_closure ⟨cj w g⁻¹, rfl⟩
    | one => simp
    | mul x y _ _ hx hy =>
      have hm : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [hm]
      exact N5.mul_mem hx hy
    | inv x _ hx =>
      have hi : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [hi]
      exact N5.inv_mem hx
  have hfree_rel : Burnside.Free.relations ≤ ⨆ n, forcedTwist k n := by
    have h1 : Burnside.Free.relations ≤ N5 :=
      @normalClosure_le_normal _ _ _ N5 hN5_norm (fun _ hz ↦ subset_closure hz)
    have h2 : N5 ≤ ⨆ n, forcedTwist k n := by
      rw [closure_le]
      rintro _ ⟨w, rfl⟩
      exact hfifth_all w
    exact h1.trans h2
  have htw_all : ∀ v : F2, cj (fTw k) v ∈ ⨆ n, forcedTwist k n := by
    intro v
    refine Quot.inductionOn v fun l ↦ ?_
    exact le_iSup (forcedTwist k) l.length
      (mem_forcedTwist_iff.mpr fun _ _ _ _ hT ↦ hT.twistLoops _ ⟨l, le_rfl, rfl⟩)
  let Ntw : Subgroup F2 := closure (Set.range fun v : F2 ↦ cj (fTw k) v)
  have hNtw_norm : Ntw.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨v, rfl⟩
      have hconj : g * cj (fTw k) v * g⁻¹ = cj (fTw k) (v * g⁻¹) := by unfold cj; group
      rw [hconj]
      exact subset_closure ⟨v * g⁻¹, rfl⟩
    | one => simp
    | mul x y _ _ hx hy =>
      have hm : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [hm]
      exact Ntw.mul_mem hx hy
    | inv x _ hx =>
      have hi : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [hi]
      exact Ntw.inv_mem hx
  have hNtw_le : Ntw ≤ ⨆ n, forcedTwist k n := by
    rw [closure_le]
    rintro _ ⟨v, rfl⟩
    exact htw_all v
  have hker_proj : (twistF2Proj k).ker ≤ ⨆ n, forcedTwist k n := by
    have hsur_pi : Function.Surjective Burnside.Free.π := QuotientGroup.mk'_surjective _
    have hmap_norm : (Ntw.map Burnside.Free.π).Normal := hNtw_norm.map Burnside.Free.π hsur_pi
    have htw_eq : Burnside.Free.π (fTw k) = twistRelWord k := by
      simp [fTw, fWk, fA, fU, twistRelWord, wkWord, cm, cj, Burnside.Free.x, Burnside.Free.y,
        map_mul, map_inv, map_pow, map_zpow]
    have hTwistRel_le : TwistRel k ≤ Ntw.map Burnside.Free.π := by
      apply @normalClosure_le_normal _ _ _ (Ntw.map Burnside.Free.π) hmap_norm
      apply Set.singleton_subset_iff.mpr
      rw [← htw_eq]
      exact Subgroup.mem_map_of_mem Burnside.Free.π
        (subset_closure ⟨1, by simp [cj]⟩)
    intro w hw
    rw [MonoidHom.mem_ker, twistF2Proj, MonoidHom.comp_apply, twistProj] at hw
    have hw_mem : Burnside.Free.π w ∈ TwistRel k := (QuotientGroup.eq_one_iff _).mp hw
    obtain ⟨u, hu, huw⟩ := Subgroup.mem_map.mp (hTwistRel_le hw_mem)
    have hdiff : u⁻¹ * w ∈ Burnside.Free.relations := by
      rw [← QuotientGroup.ker_mk' Burnside.Free.relations]
      change Burnside.Free.π (u⁻¹ * w) = 1
      rw [map_mul, map_inv, huw, inv_mul_cancel]
    have hu_mem : u ∈ ⨆ n, forcedTwist k n := hNtw_le hu
    have hd_mem : u⁻¹ * w ∈ ⨆ n, forcedTwist k n := hfree_rel hdiff
    have hw_eq : w = u * (u⁻¹ * w) := by group
    rw [hw_eq]
    exact (⨆ n, forcedTwist k n).mul_mem hu_mem hd_mem
  have hsub_map : twistSub (twistA k) (twistU k) k =
      (closure ({fA, fWk k} : Set F2)).map (twistF2Proj k) := by
    rw [twistSub, MonoidHom.map_closure, Set.image_pair]
    have h1 : twistF2Proj k fA = twistA k := rfl
    have h2 : twistF2Proj k (fWk k) = wkWord (twistA k) (twistU k) k := by
      simp [fWk, fA, fU, wkWord, twistF2Proj, twistA, twistU, Burnside.Free.x, Burnside.Free.y, cj,
        map_mul, map_inv, map_pow, map_zpow]
    rw [h1, h2]
  rw [hsub_map, Subgroup.comap_map_eq]
  refine sup_le ((closure_le _).mpr ?_) hker_proj
  rw [Set.pair_subset_iff]
  exact ⟨le_iSup (forcedTwist k) 0 (mem_forcedTwist_iff.mpr fun _ _ _ _ hT ↦ hT.fixA),
    le_iSup (forcedTwist k) 0 (mem_forcedTwist_iff.mpr fun _ _ _ _ hT ↦ hT.fixWk)⟩

private theorem track_word {Y : Type} (σ : F2 →* Equiv.Perm Y) (w : F2) (p : Y) :
    ∃ S : Set Y, S.Finite ∧ ∀ (T : Set Y) (ρ : F2 →* Equiv.Perm T),
      S ⊆ T →
      (∀ (b : Bool) (v : T), v.val ∈ S →
        (ρ (FreeGroup.of b) v).val = σ (FreeGroup.of b) v.val) →
      ∀ v : T, v.val = p → (ρ w v).val = σ w p := by
  induction w using FreeGroup.induction_on generalizing p with
  | one =>
    refine ⟨∅, Set.finite_empty, fun _ _ _ _ v hv ↦ ?_⟩
    simpa using hv
  | of b =>
    refine ⟨{p}, Set.finite_singleton p, fun T ρ _ he v hv ↦ ?_⟩
    exact (he b v (hv ▸ Set.mem_singleton p)).trans (congrArg _ hv)
  | inv_of b _ =>
    let g := σ (FreeGroup.of b)
    refine ⟨{g⁻¹ p}, Set.finite_singleton _, fun T ρ hsub he v hv ↦ ?_⟩
    rw [map_inv, map_inv]
    have hu : g⁻¹ p ∈ T := hsub (Set.mem_singleton _)
    have hf := he b ⟨_, hu⟩ (Set.mem_singleton _)
    have hh : ρ (FreeGroup.of b) ⟨_, hu⟩ = v := by
      apply Subtype.ext
      rw [hf, hv]
      exact Equiv.apply_symm_apply g p
    exact congrArg Subtype.val (Equiv.Perm.inv_eq_iff_eq.mpr hh.symm)
  | mul u v iu iv =>
    obtain ⟨S1, hs1, hleft⟩ := iu (σ v p)
    obtain ⟨S2, hs2, hright⟩ := iv p
    refine ⟨S1 ∪ S2, hs1.union hs2, fun T ρ hsub he x hx ↦ ?_⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    apply hleft T ρ (Set.Subset.trans Set.subset_union_left hsub)
      (fun b y hy ↦ he b y (Or.inl hy))
    exact hright T ρ (Set.Subset.trans Set.subset_union_right hsub)
      (fun b y hy ↦ he b y (Or.inr hy)) x hx

private theorem track_finSet {Y : Type} (σ : F2 →* Equiv.Perm Y) {W : Set F2} (hW : W.Finite)
    (p : Y) :
    ∃ S : Set Y, S.Finite ∧ p ∈ S ∧ ∀ w ∈ W, ∀ (T : Set Y) (ρ : F2 →* Equiv.Perm T),
      S ⊆ T →
      (∀ (b : Bool) (v : T), v.val ∈ S →
        (ρ (FreeGroup.of b) v).val = σ (FreeGroup.of b) v.val) →
      ∀ v : T, v.val = p → (ρ w v).val = σ w p := by
  refine Set.Finite.induction_on W hW ?_ ?_
  · refine ⟨{p}, Set.finite_singleton p, Set.mem_singleton p, fun _ hw ↦ hw.elim⟩
  · intro w0 W0 _ _ ih
    obtain ⟨S0, hs0, hp0, htrack0⟩ := ih
    obtain ⟨Sw, hsw, htrackw⟩ := track_word σ w0 p
    refine ⟨Sw ∪ S0, hsw.union hs0, Or.inr hp0, fun w hw T ρ hsub he v hv ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hw0
    · exact htrackw T ρ (Set.Subset.trans Set.subset_union_left hsub)
        (fun b y hy ↦ he b y (Or.inl hy)) v hv
    · exact htrack0 w hw0 T ρ (Set.Subset.trans Set.subset_union_right hsub)
        (fun b y hy ↦ he b y (Or.inr hy)) v hv

private theorem restrict_cycle_five {Y : Type} (g : Equiv.Perm Y) (hg : g ^ 5 = 1)
    (S : Set Y) (hS : S.Finite) :
    ∃ U : Set Y, U.Finite ∧ S ⊆ U ∧ ∀ T : Set Y, U ⊆ T →
      ∃ f : Equiv.Perm T, f ^ 5 = 1 ∧ ∀ v : T, v.val ∈ S → (f v).val = g v.val := by
  classical
  let U : Set Y := ⋃ i : Fin 5, (g ^ i.val) '' S
  have hsub : S ⊆ U := fun x hx ↦ Set.mem_iUnion.mpr ⟨0, x, hx, by simp⟩
  have hstable (x : Y) (hx : x ∈ U) : g x ∈ U := by
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    by_cases hlt : i.val + 1 < 5
    · exact Set.mem_iUnion.mpr ⟨⟨i.val + 1, hlt⟩, y, hy, by rw [pow_succ']; rfl⟩
    · have heq5 : i.val + 1 = 5 := by omega
      exact Set.mem_iUnion.mpr ⟨0, y, hy, by
        change (g ^ 0) y = (g * g ^ i.val) y
        rw [← pow_succ', heq5, hg, pow_zero]⟩
  have hstable_inv (x : Y) (hx : x ∈ U) : g⁻¹ x ∈ U := by
    have hg4 : g⁻¹ = g ^ 4 :=
      (eq_inv_of_mul_eq_one_right (by rw [← pow_succ']; exact hg)).symm
    rw [hg4]
    exact hstable _ (hstable _ (hstable _ (hstable x hx)))
  refine ⟨U, Set.finite_iUnion (fun _ ↦ hS.image _), hsub, fun T hUT ↦ ?_⟩
  let toFun (v : T) : T := if hv : v.val ∈ U then ⟨g v.val, hUT (hstable _ hv)⟩ else v
  let invFun (v : T) : T := if hv : v.val ∈ U then ⟨g⁻¹ v.val, hUT (hstable_inv _ hv)⟩ else v
  have hact_to (v : T) (hv : v.val ∈ U) : (toFun v).val = g v.val := by simp [toFun, hv]
  have hact_inv (v : T) (hv : v.val ∈ U) : (invFun v).val = g⁻¹ v.val := by simp [invFun, hv]
  have hfix_to (v : T) (hv : v.val ∉ U) : toFun v = v := by simp [toFun, hv]
  have hfix_inv (v : T) (hv : v.val ∉ U) : invFun v = v := by simp [invFun, hv]
  have hleft (v : T) : invFun (toFun v) = v := by
    by_cases hv : v.val ∈ U
    · have hgv : (toFun v).val ∈ U := by rw [hact_to v hv]; exact hstable _ hv
      apply Subtype.ext
      rw [hact_inv (toFun v) hgv, hact_to v hv]
      exact Equiv.symm_apply_apply g v.val
    · rw [hfix_to v hv, hfix_inv v hv]
  have hright (v : T) : toFun (invFun v) = v := by
    by_cases hv : v.val ∈ U
    · have hgv : (invFun v).val ∈ U := by rw [hact_inv v hv]; exact hstable_inv _ hv
      apply Subtype.ext
      rw [hact_to (invFun v) hgv, hact_inv v hv]
      exact Equiv.apply_symm_apply g v.val
    · rw [hfix_inv v hv, hfix_to v hv]
  let f : Equiv.Perm T := ⟨toFun, invFun, hleft, hright⟩
  have hact (v : T) (hv : v.val ∈ U) : (f v).val = g v.val := hact_to v hv
  have hnext (v : T) (hv : v.val ∈ U) : (f v).val ∈ U := by
    rw [hact v hv]
    exact hstable _ hv
  have hf5 : f ^ 5 = 1 := by
    ext v
    have hp5 : (f ^ 5) v = f (f (f (f (f v)))) := by
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
    rw [hp5, Equiv.Perm.one_apply]
    by_cases hv : v.val ∈ U
    · have h1 := hnext v hv
      have h2 := hnext (f v) h1
      have h3 := hnext (f (f v)) h2
      have h4 := hnext (f (f (f v))) h3
      rw [hact _ h4, hact _ h3, hact _ h2, hact _ h1, hact v hv]
      change ((g ^ 5) v.val) = v.val
      rw [hg, Equiv.Perm.one_apply]
    · have hfix : f v = v := hfix_to v hv
      rw [hfix, hfix, hfix, hfix, hfix]
  exact ⟨f, hf5, fun v hv ↦ hact v (hsub hv)⟩

/-- **Unconditional Finite Pointed-Action Characterization of Infinitude for `TwistGroup k`:**
For *every* `k : ℤ` (in particular `k = 2` for `G_{tw2}^+` and `k = -2` for `G_{tw2}^-`),
`TwistGroup k` is infinite if and only if a finite pointed permutation witness
`TwistLocalWitness k n` exists at every radius `n : ℕ` (standard axioms only, zero
`native_decide`). -/
theorem twistGroup_infinite_iff_localWitness (k : ℤ) :
    ¬ Finite (TwistGroup k) ↔ ∀ n : ℕ, TwistLocalWitness k n := by
  have hfive := twistGroup_five_local k
  have hgen := twistGroup_generated_local k
  have htest := twistGroup_twistTest_local k
  have hfin_iff_comm :
      Finite (TwistGroup k) ↔ Commute (twistA k) (cj (twistA k) (twistU k)) := by
    refine ⟨fun _ ↦ twist_bounded_aux (Nat.card (TwistGroup k)) _ hfive le_rfl _ _ k htest,
      fun hc ↦ ?_⟩
    obtain ⟨hfC, _⟩ := commuting_row_card_le_3125_local hfive hc
    rw [hgen] at hfC
    exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)
  refine ⟨fun hinf n ↦ ?_, fun hall hfin ↦ ?_⟩
  · have hnc : ¬ Commute (twistA k) (cj (twistA k) (twistU k)) :=
      fun hc ↦ hinf (hfin_iff_comm.mpr hc)
    let H := twistSub (twistA k) (twistU k) k
    have hE_not_mem : cm (twistA k) (cj (twistA k) (twistU k)) ∉ H :=
      fun hm ↦ hnc ((twist_mem_sub_iff_commute_row hfive htest).mp hm)
    let Y := TwistGroup k ⧸ H
    let p0 : Y := ((1 : TwistGroup k) : Y)
    let σG : TwistGroup k →* Equiv.Perm Y := MulAction.toPermHom (TwistGroup k) Y
    let σ : F2 →* Equiv.Perm Y := σG.comp (twistF2Proj k)
    have hσ5 : ∀ b : Bool, σ (FreeGroup.of b) ^ 5 = 1 := fun b ↦ by
      rw [← map_pow]
      change σG ((twistF2Proj k (FreeGroup.of b)) ^ 5) = 1
      rw [hfive _, map_one]
    have hstab_iff (g : TwistGroup k) : σG g p0 = p0 ↔ g ∈ H := by
      change ((g * 1 : TwistGroup k) : TwistGroup k ⧸ H) =
          ((1 : TwistGroup k) : TwistGroup k ⧸ H) ↔ g ∈ H
      rw [mul_one, QuotientGroup.eq]
      exact ⟨fun h ↦ by simpa using H.inv_mem h, fun h ↦ by simpa using H.inv_mem h⟩
    have hσ_fixA : σ fA p0 = p0 :=
      (hstab_iff (twistA k)).mpr (subset_closure (by simp))
    have hproj_wk : twistF2Proj k (fWk k) = wkWord (twistA k) (twistU k) k := by
      simp [fWk, fA, fU, wkWord, twistF2Proj, twistA, twistU, Burnside.Free.x, Burnside.Free.y, cj,
        map_mul, map_inv, map_pow, map_zpow]
    have hσ_fixWk : σ (fWk k) p0 = p0 := by
      change σG (twistF2Proj k (fWk k)) p0 = p0
      rw [hproj_wk]
      exact (hstab_iff _).mpr (subset_closure (by simp))
    have hσ_fifth : ∀ v : F2, σ (v ^ 5) p0 = p0 := fun v ↦ by
      change σG (twistF2Proj k (v ^ 5)) p0 = p0
      rw [map_pow, hfive _, map_one, Equiv.Perm.one_apply]
    have hproj_tw : twistF2Proj k (fTw k) = 1 := by
      have h1 : Burnside.Free.π (fTw k) = twistRelWord k := by
        simp [fTw, fWk, fA, fU, twistRelWord, wkWord, cm, cj, Burnside.Free.x, Burnside.Free.y,
          map_mul, map_inv, map_pow, map_zpow]
      change twistProj k (Burnside.Free.π (fTw k)) = 1
      rw [h1]
      exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    have hσ_twist : ∀ v : F2, σ (cj (fTw k) v) p0 = p0 := fun v ↦ by
      change σG (twistF2Proj k (cj (fTw k) v)) p0 = p0
      have hz : twistF2Proj k (cj (fTw k) v) = 1 := by
        simp [cj, map_mul, map_inv, hproj_tw]
      rw [hz, map_one, Equiv.Perm.one_apply]
    have hproj_E : twistF2Proj k fE = cm (twistA k) (cj (twistA k) (twistU k)) := by
      simp [fE, fA, fU, twistF2Proj, twistA, twistU, Burnside.Free.x, Burnside.Free.y, cm, cj,
        map_mul, map_inv]
    have hσ_moveE : σ fE p0 ≠ p0 := by
      change σG (twistF2Proj k fE) p0 ≠ p0
      rw [hproj_E]
      exact fun heq ↦ hE_not_mem ((hstab_iff _).mp heq)
    let Wn : Set F2 :=
      ({fA, fWk k, fE} : Set F2) ∪
      ((fun v : F2 ↦ v ^ 5) '' ballF2 n) ∪
      ((fun v : F2 ↦ cj (fTw k) v) '' ballF2 n)
    have hWn_fin : Wn.Finite := by
      have h1 : ({fA, fWk k, fE} : Set F2).Finite := by simp
      exact (h1.union ((finite_ballF2 n).image _)).union ((finite_ballF2 n).image _)
    obtain ⟨S, hS_fin, hp0_S, htrack⟩ := track_finSet σ hWn_fin p0
    obtain ⟨U0, hU0_fin, hSU0, hres0⟩ := restrict_cycle_five (σ (FreeGroup.of false))
      (hσ5 false) S hS_fin
    obtain ⟨U1, hU1_fin, hSU1, hres1⟩ := restrict_cycle_five (σ (FreeGroup.of true))
      (hσ5 true) S hS_fin
    let T : Set Y := U0 ∪ U1
    have hT_fin : Finite T := (hU0_fin.union hU1_fin).to_subtype
    obtain ⟨f0, hf0_5, hf0_eq⟩ := hres0 T Set.subset_union_left
    obtain ⟨f1, hf1_5, hf1_eq⟩ := hres1 T Set.subset_union_right
    let ρ : F2 →* Equiv.Perm T := FreeGroup.lift fun b ↦ cond b f1 f0
    have hST : S ⊆ T := Set.Subset.trans hSU0 Set.subset_union_left
    have hagree : ∀ (b : Bool) (v : T), v.val ∈ S →
        (ρ (FreeGroup.of b) v).val = σ (FreeGroup.of b) v.val := by
      intro b v hv
      cases b
      · simpa [ρ] using hf0_eq v hv
      · simpa [ρ] using hf1_eq v hv
    let pT : T := ⟨p0, hST hp0_S⟩
    have heval (w : F2) (hw : w ∈ Wn) : (ρ w pT).val = σ w p0 :=
      htrack w hw T ρ hST hagree pT rfl
    refine ⟨T, hT_fin, ρ, pT, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro b
        cases b
        · simpa [ρ] using hf0_5
        · simpa [ρ] using hf1_5
      · apply Subtype.ext
        rw [heval fA (Or.inl (Or.inl (by simp))), hσ_fixA]
      · apply Subtype.ext
        rw [heval (fWk k) (Or.inl (Or.inl (by simp))), hσ_fixWk]
      · intro v hv
        apply Subtype.ext
        rw [heval (v ^ 5) (Or.inl (Or.inr ⟨v, hv, rfl⟩)), hσ_fifth v]
      · intro v hv
        apply Subtype.ext
        rw [heval (cj (fTw k) v) (Or.inr ⟨v, hv, rfl⟩), hσ_twist v]
    · intro hfixE
      have hval := congrArg Subtype.val hfixE
      rw [heval fE (Or.inl (Or.inl (by simp)))] at hval
      exact hσ_moveE hval
  · have hc : Commute (twistA k) (cj (twistA k) (twistU k)) := hfin_iff_comm.mp hfin
    have hmem_sub : cm (twistA k) (cj (twistA k) (twistU k)) ∈
        twistSub (twistA k) (twistU k) k :=
      (twist_mem_sub_iff_commute_row hfive htest).mpr hc
    have hproj_E : twistF2Proj k fE = cm (twistA k) (cj (twistA k) (twistU k)) := by
      simp [fE, fA, fU, twistF2Proj, twistA, twistU, Burnside.Free.x, Burnside.Free.y, cm, cj,
        map_mul, map_inv]
    have hcomap : fE ∈ (twistSub (twistA k) (twistU k) k).comap (twistF2Proj k) := by
      rw [Subgroup.mem_comap, hproj_E]
      exact hmem_sub
    have hiSup : fE ∈ ⨆ n, forcedTwist k n := twistSub_comap_le_iSup_forced k hcomap
    obtain ⟨n, hn⟩ :=
      (Subgroup.mem_iSup_of_directed (forcedTwist_monotone k).directed_le).mp hiSup
    obtain ⟨Ω, hfinΩ, ρ, p, hT, hmove⟩ := hall n
    exact hmove (mem_forcedTwist_iff.mp hn Ω hfinΩ ρ p hT)

/-- **Two-Generator Burnside Infinitude From Offset-`k` Pointed Witnesses:**
If for some `k : ℤ`, finite pointed permutation witnesses `TwistLocalWitness k n` survive at all
radii `n : ℕ`, then `B(2,5) = Burnside.Free.B` is infinite (standard axioms only, zero
`native_decide`). -/
theorem free_infinite_of_all_twistLocalWitness (k : ℤ)
    (hall : ∀ n : ℕ, TwistLocalWitness k n) :
    ¬ Finite Burnside.Free.B := by
  have hinf : ¬ Finite (TwistGroup k) := (twistGroup_infinite_iff_localWitness k).mpr hall
  intro hfinB
  exact hinf (Finite.of_surjective (twistProj k) (QuotientGroup.mk'_surjective (TwistRel k)))

/-- Cyclic layer-shift permutation `(i, x) ↦ (i + 1, x)` on `Fin 5 × Ω₀`. -/
def wreathU {Ω₀ : Type u} : Equiv.Perm (Fin 5 × Ω₀) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Blockwise 5-row generator permutation `(i, x) ↦ (i, τ i x)` on `Fin 5 × Ω₀`. -/
def wreathA {Ω₀ : Type u} (τ : Fin 5 → Equiv.Perm Ω₀) : Equiv.Perm (Fin 5 × Ω₀) where
  toFun p := (p.1, τ p.1 p.2)
  invFun p := (p.1, (τ p.1)⁻¹ p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- **Wreath-Lift Order-Five Preservation:** Whenever each row permutation `τ i` satisfies
`(τ i) ^ 5 = 1` on `Ω₀`, both `wreathU` and `wreathA τ` satisfy `g ^ 5 = 1` globally on
`Fin 5 × Ω₀`, and `cj (wreathA τ) (wreathU ^ j.val)` acts on layer `0` as `(0, τ j x)`. -/
theorem wreathLift_gen_pow_five {Ω₀ : Type u} (τ : Fin 5 → Equiv.Perm Ω₀)
    (hτ5 : ∀ i : Fin 5, (τ i) ^ 5 = 1) :
    (wreathU : Equiv.Perm (Fin 5 × Ω₀)) ^ 5 = 1 ∧
    (wreathA τ) ^ 5 = 1 ∧
    ∀ (j : Fin 5) (x : Ω₀),
      (cj (wreathA τ) ((wreathU : Equiv.Perm (Fin 5 × Ω₀)) ^ j.val)) (0, x) = (0, τ j x) := by
  have hu5 : (wreathU : Equiv.Perm (Fin 5 × Ω₀)) ^ 5 = 1 := by
    ext ⟨i, x⟩
    · change (i + 1 + 1 + 1 + 1 + 1 : Fin 5).val = i.val
      fin_cases i <;> rfl
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      rfl
  have ha5 : (wreathA τ) ^ 5 = 1 := by
    ext ⟨i, x⟩
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      rfl
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      change ((τ i) ^ 5) x = x
      rw [hτ5 i, Equiv.Perm.one_apply]
  refine ⟨hu5, ha5, fun j x ↦ ?_⟩
  have hu_ap (p : Fin 5 × Ω₀) : (wreathU : Equiv.Perm (Fin 5 × Ω₀)) p = (p.1 + 1, p.2) := rfl
  have hu_inv (p : Fin 5 × Ω₀) : ((wreathU : Equiv.Perm (Fin 5 × Ω₀))⁻¹) p = (p.1 - 1, p.2) := rfl
  have ha_ap (p : Fin 5 × Ω₀) : (wreathA τ) p = (p.1, τ p.1 p.2) := rfl
  fin_cases j <;>
  · dsimp only [cj]
    simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, inv_one, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, hu_ap, hu_inv, ha_ap]
    rfl

/-- **Wreath-Lift Adjacent Commutator Detection:** On `Fin 5 × Ω₀`,
`E = [wreathA τ, (wreathA τ)^u]` moves `(0, p₀)` if and only if `[τ 0, τ 1]` moves `p₀` in `Ω₀`. -/
theorem wreathLift_moves_E_iff {Ω₀ : Type u} (τ : Fin 5 → Equiv.Perm Ω₀) (p₀ : Ω₀) :
    (cm (wreathA τ) (cj (wreathA τ) (wreathU : Equiv.Perm (Fin 5 × Ω₀)))) (0, p₀) ≠ (0, p₀) ↔
      (cm (τ 0) (τ 1)) p₀ ≠ p₀ := by
  have hu_ap (p : Fin 5 × Ω₀) : (wreathU : Equiv.Perm (Fin 5 × Ω₀)) p = (p.1 + 1, p.2) := rfl
  have hu_inv (p : Fin 5 × Ω₀) : ((wreathU : Equiv.Perm (Fin 5 × Ω₀))⁻¹) p = (p.1 - 1, p.2) := rfl
  have ha_ap (p : Fin 5 × Ω₀) : (wreathA τ) p = (p.1, τ p.1 p.2) := rfl
  have ha_inv (p : Fin 5 × Ω₀) : ((wreathA τ)⁻¹) p = (p.1, (τ p.1)⁻¹ p.2) := rfl
  have hcm_eq :
      (cm (wreathA τ) (cj (wreathA τ) (wreathU : Equiv.Perm (Fin 5 × Ω₀)))) (0, p₀) =
      (0, (cm (τ 0) (τ 1)) p₀) := by
    dsimp only [cm, cj]
    simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hu_ap, hu_inv, ha_ap, ha_inv]
    rfl
  rw [hcm_eq]
  simp

end PointedActionsAndWreathLift

#print axioms wk_neg1_eq_one_of_two_fifths
#print axioms wk_pos1_eq_one_of_three_fifths
#print axioms wk_pos2_eq_one_of_three_fifths
#print axioms wk_neg2_eq_one_of_three_fifths
#print axioms wk_eq_one_imp_eq_one_of_four_fifths
#print axioms wk_eq_one_imp_eq_one
#print axioms twist_commute_E_iff_commute_row
#print axioms twist_mem_sub_iff_commute_row
#print axioms twist_commute_shift_wk_iff
#print axioms twist_five_way_finiteness_equiv
#print axioms mem_lcs_of_conj_mul_conj
#print axioms eq_one_of_conj_mul_conj_residuallyNilpotent
#print axioms mem_K_of_conj_mul_conj_five
#print axioms perfect_ker_kills_solvable_extension
#print axioms twistTest_iff_self_reprod_int
#print axioms binTreeProd_eq_of_conj_mul_conj
#print axioms commute_siblings_finiteness
#print axioms wk_shift_commute_finiteness
#print axioms alpha_beta_pos2_generates_finite_five
#print axioms wk_u_generates_finite_five
#print axioms twistGroup_neg2_alpha_beta_index_five
#print axioms twistGroup_pos2_alpha_beta_quotient_K_top
#print axioms twistGroup_global_finite_fixes_E
#print axioms twistGroup_infinite_iff_localWitness
#print axioms free_infinite_of_all_twistLocalWitness
#print axioms wreathLift_gen_pow_five
#print axioms wreathLift_moves_E_iff

end Burnside5.Burnside.TwistPointedActionsAndRigidity


