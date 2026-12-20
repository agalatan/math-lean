-- gemini-6135, #159
import Burnside5.Core.Depth
import Burnside5.Core.Single
import Mathlib.Data.Fin.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
Machine-checked Lean 4 formalization of the `n = 5` evaluation of S. I. Adian's aperiodic-sequence
and central-extension machinery (*The Burnside Problem and Identities in Groups*, Springer, 1979,
Chapters I, VI, VII; S. E. Aršon, *Mat. Sb.* 2(44) (1937), 769–779) and two residual sequence
constructions for `B(2,5)` (#159):

1. **Square-Free / Cube-Free Words, the `< 2/5` Fifth-Power Overlap Bound, and Aršon–Adian
   Sequences (`HasSquare`, `IsSquareFree`, `HasCube`, `IsCubeFree`, `fifth_power_subword_hasSquare`,
   `squareFree_subword_fifth_power_lt`, `arson`, `arson_length`, `arson_prefix`, `adianNu`,
   `adianNu_injective`):**
   - Every contiguous subword `w` of `e ^ 5` (`e ++ e ++ e ++ e ++ e`, `e ≠ []`) of length
     `2 * e.length ≤ w.length` contains a non-empty square `s ++ s`; hence any square-free subword
     of `e ^ 5` satisfies `w.length < 2 * e.length` (`5 * w.length < 2 * (wordPow5 e).length`).
   - Formalizes Aršon's ternary sequence `arson : ℕ → List (Fin 3)` (`|arson n| = 3 ^ n`,
     `arson n <+: arson (n + 1)`) and proves injectivity of Adian's substitution
     `adianNu : List (Fin 3) → List Bool` (`0 ↦ [false, true]`, `1 ↦ [false, true, false]`,
     `2 ↦ [false, true, true, false]`).

2. **Sharp Length-22, Length-24, and Length-28 Positive Cube-Free Binary Collisions (`u22`, `v22`,
   `u24`, `v24`, `u28`, `v28`, `u22_isCubeFree`, `v22_isCubeFree`, `u24_v24_cubeFree_and_ne`,
   `u28_v28_cubeFree_and_ne`, `u22_mul_v22_inv_free_fifth_powers`,
   `u24_mul_v24_inv_free_fifth_powers`, `u22_eq_v22_of_two_fifths`, `u24_eq_v24_of_two_fifths`,
   `u22_eq_v22_of_five`, `u24_eq_v24_of_five`, `u28_eq_v28_of_five`):**
   - Kernel-verifies (`decide`, zero `native_decide`) that all three positive cube-free binary
     collision pairs through length `28` (`u22`/`v22`, `u24`/`v24`, and `u28`/`v28`) are distinct
     and globally cube-free.
   - Proves explicit 6-factor free-group fifth-power factorizations for `u22` and `u24` (requiring
     only `(x * y) ^ 5 = (x * y * x * y * x) ^ 5 = 1`), and proves
     `evalPos x y u28 = evalPos x y v28` under `Five G` via a sound kernel-verified 19-factor
     fifth-power normal-form certificate.

3. **Failure of Adian's `VII.1.6` Torsion-Free Central Extension Under `C₅ × C₅` Subgroups
   (`no_torsionFree_central_cover_of_c5_sq`):**
   - For any central cyclic extension `1 → ⟨d⟩ → A → G → 1` (`d ∈ center A`, `ker π = zpowers d`)
     over an exponent-five quotient `G` (`Five G`), if `G` contains two commuting elements
     generating a subgroup of order `25` (`C₅ × C₅`), then `A` possesses an explicit non-identity
     element `w ≠ 1` with `w ^ 5 = 1` (so `A` cannot be torsion-free).

4. **Midpoint-Descent and Aršon-Modulated Residual Towers (`xSeq`, `ySeq`, `uSeq`, `vSeq`,
   `mid_descent_finite_iff`, `finite_of_uSeq_eq_one`, `infinite_imp_uSeq_ne_one`, `uSeq_mem_lcs`,
   `uSeq_mem_K`, `arsonExp`, `arsonTower`, `arsonRes`, `arsonTower_pair_finite_iff`,
   `arsonTower_not_commute`, `arsonTower_ne_pow_prev`, `arsonRes_mem_normal`,
   `arsonTower_sep_of_diff_exp`, `arsonTower_sep_of_diff_arsonSym`,
   `finite_pair_of_commute_1141144`, `finite_pair_of_commute_1142144`):**
   - Proves `Finite ⟨x, y⟩ ↔ Finite ⟨xSeq x y k, ySeq x y k⟩` for all `k : ℕ`, lower-central
     containment `uSeq x y k ∈ γ_{2k+1}(G)` (`uSeq x y k ∈ K G` for `k ≥ 6` when `γ₁₃(G) ≤ K G`),
     and `¬ Finite ⟨x, y⟩ → ∀ k, uSeq x y k ≠ 1`.
   - For the Aršon-modulated conjugation tower `T₀ = g`, `T_{k+1} = (p^(e k))^(T_k)` with
     `5 ∤ e k` (`e k ∈ {1, 2, 4}`), proves `Finite ⟨p, T_k⟩ ↔ Finite ⟨p, g⟩` for all `k : ℕ`,
     non-commutation `¬ Commute p T_k` and adjacent non-power separation `T_{k+1} ≠ T_k ^ r`
     under `¬ Finite ⟨p, g⟩`, normal-subgroup containment `arsonRes p g e k ∈ N` whenever `g ∈ N`,
     separation `T_{k+1} ≠ T_{m+1}` whenever `e k % 5 ≠ e m % 5` and `p` has order `5` mod `N`,
     and direct `Fibonacci.finite_pair` + `Single.adjacent` finiteness proofs for the two
     7-syllable 2-step tower centralizer orbits `1141144` and `1142144`.
-/

namespace Burnside5.Burnside.AdianArsonAndResidualTowers

open Subgroup Burnside.Residual

universe u

/-! ### Section 1: Square-Free / Cube-Free Words, `< 2/5` Fifth-Power Overlap, and Aršon–Adian -/

section CombinatoricsOnWords

/-- A word `w : List α` contains a non-empty square `s ++ s`. -/
def HasSquare {α : Type u} (w : List α) : Prop :=
  ∃ p s q : List α, s ≠ [] ∧ w = p ++ s ++ s ++ q

/-- A word `w : List α` is square-free if it contains no non-empty square `s ++ s`. -/
def IsSquareFree {α : Type u} (w : List α) : Prop := ¬ HasSquare w

/-- A word `w : List α` contains a non-empty cube `s ++ s ++ s`. -/
def HasCube {α : Type u} (w : List α) : Prop :=
  ∃ p s q : List α, s ≠ [] ∧ w = p ++ s ++ s ++ s ++ q

/-- A word `w : List α` is cube-free if it contains no non-empty cube `s ++ s ++ s`. -/
def IsCubeFree {α : Type u} (w : List α) : Prop := ¬ HasCube w

private theorem periodic_two_concat {α : Type u} (z : List α) (n : ℕ)
    (hper : ∀ i : ℕ, (hi : i + n < z.length) →
      z[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i n) hi) = z[i + n]'hi)
    (a : ℕ) (ha : a + 2 * n ≤ z.length) :
    (z.drop a).take (2 * n) = (z.drop a).take n ++ (z.drop a).take n := by
  have h2 : 2 * n = n + n := Nat.two_mul n
  rw [h2, List.take_add, List.drop_drop]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    omega
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop]
    have hlt : a + i + n < z.length := by
      simp only [List.length_take, List.length_drop] at hi1
      omega
    have h1 := hper (a + i) hlt
    have hidx : a + n + i = a + i + n := by omega
    simpa [hidx, Nat.add_assoc] using h1.symm

private theorem rep_getElem_periodic {α : Type u} {e : List α} (hn : 0 < e.length) :
    ∀ k : ℕ, ∀ i : ℕ, (hi : i + e.length < (List.replicate k e).flatten.length) →
      (List.replicate k e).flatten[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i _) hi) =
      (List.replicate k e).flatten[i + e.length]'hi
  | 0, _, hi => by simp at hi
  | 1, _, hi => by simp at hi
  | k + 2, i, hi => by
    have hi0 : i + e.length < (e ++ (List.replicate (k + 1) e).flatten).length := hi
    change (e ++ (List.replicate (k + 1) e).flatten)[i]'(Nat.lt_of_le_of_lt
        (Nat.le_add_right i _) hi0) =
      (e ++ (List.replicate (k + 1) e).flatten)[i + e.length]'hi0
    by_cases hlt : i < e.length
    · rw [List.getElem_append_left hlt]
      have hge : e.length ≤ i + e.length := Nat.le_add_left e.length i
      rw [List.getElem_append_right hge]
      have hsub : i + e.length - e.length = i := Nat.add_sub_cancel i e.length
      simp only [hsub]
      have hlt' : i < (e ++ (List.replicate k e).flatten).length := by
        rw [List.length_append]
        omega
      change e[i]'hlt = (e ++ (List.replicate k e).flatten)[i]'hlt'
      rw [List.getElem_append_left hlt]
    · have hge1 : e.length ≤ i := Nat.le_of_not_lt hlt
      have hge2 : e.length ≤ i + e.length := Nat.le_add_left e.length i
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
      have hsub : i + e.length - e.length = (i - e.length) + e.length := by omega
      have hi' : (i - e.length) + e.length < (List.replicate (k + 1) e).flatten.length := by
        rw [List.length_append] at hi0
        omega
      have ih := rep_getElem_periodic hn (k + 1) (i - e.length) hi'
      simpa [hsub] using ih

/-- Fivefold concatenation `e ^ 5` of a word `e : List α`. -/
def wordPow5 {α : Type u} (e : List α) : List α :=
  e ++ e ++ e ++ e ++ e

private theorem wordPow5_eq_flatten {α : Type u} (e : List α) :
    wordPow5 e = (List.replicate 5 e).flatten := by
  simp [wordPow5, List.replicate_succ]

/-- **The `< 2/5` Fifth-Power Overlap Theorem:** Every contiguous subword `w` of `e ^ 5` (`e ≠ []`)
of length `2 * e.length ≤ w.length` contains a non-empty square `s ++ s`. -/
theorem fifth_power_subword_hasSquare {α : Type u} {e p w q : List α}
    (hne : e ≠ []) (hsub : wordPow5 e = p ++ w ++ q) (hlen : 2 * e.length ≤ w.length) :
    HasSquare w := by
  have hn : 0 < e.length := List.length_pos_iff.mpr hne
  let z := (List.replicate 5 e).flatten
  have hz_eq : z = p ++ (w ++ q) := by
    simpa [z, List.append_assoc, wordPow5_eq_flatten] using hsub
  have hw_drop : (z.drop p.length).take w.length = w := by
    rw [hz_eq, List.drop_left, List.take_left]
  have ha : p.length + 2 * e.length ≤ z.length := by
    have := congrArg List.length hz_eq
    simp only [List.length_append] at this
    omega
  have hper := periodic_two_concat z e.length (rep_getElem_periodic hn 5) p.length ha
  let s := (z.drop p.length).take e.length
  have hs_ne : s ≠ [] := by
    intro h0
    have hls : s.length = e.length := by
      simp only [s, List.length_take, List.length_drop]
      omega
    rw [h0, List.length_nil] at hls
    omega
  refine ⟨[], s, w.drop (2 * e.length), hs_ne, ?_⟩
  have hsplit : w = w.take (2 * e.length) ++ w.drop (2 * e.length) :=
    (List.take_append_drop (2 * e.length) w).symm
  have htake : w.take (2 * e.length) = (z.drop p.length).take (2 * e.length) := by
    rw [← hw_drop, List.take_take, Nat.min_eq_left hlen]
  conv_lhs => rw [hsplit, htake, hper]
  simp [s, List.append_assoc]

/-- Contrapositive `< 2/5` bound: any square-free subword `w` of `e ^ 5` (`e ≠ []`) satisfies
`w.length < 2 * e.length` (equivalently `5 * w.length < 2 * (wordPow5 e).length`). -/
theorem squareFree_subword_fifth_power_lt {α : Type u} {e p w q : List α}
    (hne : e ≠ []) (hsub : wordPow5 e = p ++ w ++ q) (hsf : IsSquareFree w) :
    w.length < 2 * e.length ∧ 5 * w.length < 2 * (wordPow5 e).length := by
  have hlt : w.length < 2 * e.length := by
    by_contra hge
    exact hsf (fifth_power_subword_hasSquare hne hsub (Nat.le_of_not_lt hge))
  refine ⟨hlt, ?_⟩
  have he5 : (wordPow5 e).length = 5 * e.length := by
    simp only [wordPow5, List.length_append]
    omega
  rw [he5]
  omega

/-- Odd-position Aršon triple `(123, 231, 312)` on `Fin 3` (`0, 1, 2`). -/
def arsonOdd : Fin 3 → List (Fin 3)
  | 0 => [0, 1, 2]
  | 1 => [1, 2, 0]
  | 2 => [2, 0, 1]

/-- Even-position mirror Aršon triple `(321, 132, 213)` on `Fin 3` (`0, 1, 2`). -/
def arsonEven : Fin 3 → List (Fin 3)
  | 0 => [2, 1, 0]
  | 1 => [0, 2, 1]
  | 2 => [1, 0, 2]

/-- Position-parity expansion of a ternary word starting at 1-based parity `oddPos : Bool`
(`true` = odd 1-based index, `false` = even 1-based index; Adian Chapter I §3.1). -/
def arsonStepAux : Bool → List (Fin 3) → List (Fin 3)
  | _, [] => []
  | true, c :: rest => arsonOdd c ++ arsonStepAux false rest
  | false, c :: rest => arsonEven c ++ arsonStepAux true rest

/-- Aršon's ternary sequence `A_n` (`n = 0` corresponds to `A_1 = [0]`, `n = 1` to
`A_2 = [0, 1, 2]`). -/
def arson : ℕ → List (Fin 3)
  | 0 => [0]
  | n + 1 => arsonStepAux true (arson n)

private theorem arsonStepAux_length :
    ∀ (b : Bool) (u : List (Fin 3)), (arsonStepAux b u).length = 3 * u.length
  | _, [] => rfl
  | true, c :: rest => by
    have hc : (arsonOdd c).length = 3 := by fin_cases c <;> rfl
    simp only [arsonStepAux, List.length_append, hc, arsonStepAux_length false rest,
      List.length_cons]
    omega
  | false, c :: rest => by
    have hc : (arsonEven c).length = 3 := by fin_cases c <;> rfl
    simp only [arsonStepAux, List.length_append, hc, arsonStepAux_length true rest,
      List.length_cons]
    omega

private theorem arsonStepAux_prefix :
    ∀ (b : Bool) {u v : List (Fin 3)}, u <+: v → arsonStepAux b u <+: arsonStepAux b v
  | _, [], _, _ => List.nil_prefix
  | true, c :: u, _, ⟨t, rfl⟩ => by
    simp only [List.cons_append, arsonStepAux]
    obtain ⟨r, hr⟩ := @arsonStepAux_prefix false u (u ++ t) ⟨t, rfl⟩
    exact ⟨r, by rw [List.append_assoc, hr]⟩
  | false, c :: u, _, ⟨t, rfl⟩ => by
    simp only [List.cons_append, arsonStepAux]
    obtain ⟨r, hr⟩ := @arsonStepAux_prefix true u (u ++ t) ⟨t, rfl⟩
    exact ⟨r, by rw [List.append_assoc, hr]⟩

/-- Exact length `|arson n| = 3 ^ n`. -/
theorem arson_length (n : ℕ) : (arson n).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [arson, arsonStepAux_length, ih, pow_succ']

/-- Each Aršon stage `arson n` is a prefix of `arson (n + 1)` (Adian I.3.1). -/
theorem arson_prefix (n : ℕ) : arson n <+: arson (n + 1) := by
  induction n with
  | zero => exact ⟨[1, 2], rfl⟩
  | succ n ih => exact arsonStepAux_prefix true ih

/-- The `k`-th symbol of the infinite Aršon ternary word `A_∞` (extracted at stage `k + 1` since
`k < 3 ^ (k + 1)`). -/
def arsonSym (k : ℕ) : Fin 3 :=
  have hk : k < (arson (k + 1)).length := by
    rw [arson_length]
    exact lt_trans (Nat.lt_succ_self k) (Nat.lt_pow_self (by decide : 1 < 3))
  (arson (k + 1))[k]'hk

/-- Helper predicate: `u` has no adjacent equal symbols. -/
private def adjNe : List (Fin 3) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ adjNe (b :: rest)

private theorem adjNe_step :
    ∀ (b : Bool) (u : List (Fin 3)), adjNe u → adjNe (arsonStepAux b u)
  | _, [], _ => trivial
  | b, [c], _ => by
    cases b <;> fin_cases c <;> exact ⟨by decide, by decide, trivial⟩
  | b, c :: d :: ds, h => by
    have ih : adjNe (arsonStepAux (!b) (d :: ds)) := adjNe_step (!b) (d :: ds) h.2
    have hcd : c ≠ d := h.1
    cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact False.elim (hcd rfl)
      | exact ⟨by decide, by decide, by decide, ih⟩

private theorem adjNe_getElem :
    ∀ (u : List (Fin 3)), adjNe u →
      ∀ (i : ℕ) (hi : i + 1 < u.length),
        u[i]'(Nat.lt_of_succ_lt hi) ≠ u[i + 1]'hi
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, h, 0, _ => h.1
  | _ :: b :: rest, h, i + 1, hi =>
    adjNe_getElem (b :: rest) h.2 i (Nat.lt_of_succ_lt_succ hi)

/-- Adjacent symbols in every Aršon stage `arson n` are distinct. -/
theorem arson_adj_ne (n : ℕ) (i : ℕ) (hi : i + 1 < (arson n).length) :
    (arson n)[i]'(Nat.lt_of_succ_lt hi) ≠ (arson n)[i + 1]'hi := by
  have hadj : ∀ m : ℕ, adjNe (arson m) := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih => exact adjNe_step true (arson m) ih
  exact adjNe_getElem (arson n) (hadj n) i hi

private theorem prefix_getElem {α : Type u} :
    ∀ {u v : List α}, u <+: v →
      ∀ (i : ℕ) (hu : i < u.length) (hv : i < v.length), u[i]'hu = v[i]'hv
  | _, _, ⟨_, rfl⟩, _, hu, _ => (List.getElem_append_left hu).symm

/-- Consecutive symbols of the infinite Aršon word `A_∞` are always distinct. -/
theorem arsonSym_ne_succ (k : ℕ) : arsonSym k ≠ arsonSym (k + 1) := by
  unfold arsonSym
  have hk1 : k < (arson (k + 1)).length := by
    rw [arson_length]
    exact lt_trans (Nat.lt_succ_self k) (Nat.lt_pow_self (by decide : 1 < 3))
  have hk2 : k + 1 < (arson (k + 2)).length := by
    rw [arson_length]
    exact lt_trans (Nat.lt_succ_self (k + 1)) (Nat.lt_pow_self (by decide : 1 < 3))
  have hpre : (arson (k + 1))[k]'hk1 = (arson (k + 2))[k]'(Nat.lt_of_succ_lt hk2) :=
    prefix_getElem (arson_prefix (k + 1)) k hk1 (Nat.lt_of_succ_lt hk2)
  rw [hpre]
  exact arson_adj_ne (k + 2) k hk2

/-- Adian's cube-free binary substitution `ν` (`0 ↦ 01`, `1 ↦ 010`, `2 ↦ 0110`; Adian I.3.3). -/
def adianNuChar : Fin 3 → List Bool
  | 0 => [false, true]
  | 1 => [false, true, false]
  | 2 => [false, true, true, false]

/-- Extension of `adianNuChar` to ternary words `List (Fin 3) → List Bool`. -/
def adianNu : List (Fin 3) → List Bool
  | [] => []
  | c :: rest => adianNuChar c ++ adianNu rest

private theorem adianNu_not_head_true :
    ∀ (u : List (Fin 3)) (t : List Bool), adianNu u ≠ true :: t
  | [], _, h => by simp [adianNu] at h
  | c :: _, _, h => by fin_cases c <;> simp [adianNu, adianNuChar] at h

private theorem adianNu_inj_aux :
    ∀ (n : ℕ) (u v : List (Fin 3)), u.length ≤ n → adianNu u = adianNu v → u = v
  | 0, u, v, hu, heq => by
    have rflu : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu)
    subst rflu
    cases v with
    | nil => rfl
    | cons c _ => fin_cases c <;> simp [adianNu, adianNuChar] at heq
  | _ + 1, [], [], _, _ => rfl
  | _ + 1, [], c :: _, _, heq => by fin_cases c <;> simp [adianNu, adianNuChar] at heq
  | _ + 1, c :: _, [], _, heq => by fin_cases c <;> simp [adianNu, adianNuChar] at heq
  | n + 1, a :: u, b :: v, hu, heq => by
    have hu' : u.length ≤ n := Nat.le_of_succ_le_succ hu
    by_cases hab : a = b
    · subst hab
      simp only [adianNu, List.append_cancel_left_eq] at heq
      rw [adianNu_inj_aux n u v hu' heq]
    · exfalso
      fin_cases a <;> fin_cases b
      · exact hab rfl
      · simp [adianNu, adianNuChar] at heq
        rcases u with _ | ⟨c, u'⟩
        · simp [adianNu] at heq
        · fin_cases c <;>
          · simp [adianNu, adianNuChar] at heq
            exact adianNu_not_head_true v _ heq.symm
      · simp [adianNu, adianNuChar] at heq
        exact adianNu_not_head_true u _ heq
      · simp [adianNu, adianNuChar] at heq
        rcases v with _ | ⟨c, v'⟩
        · simp [adianNu] at heq
        · fin_cases c <;>
          · simp [adianNu, adianNuChar] at heq
            exact adianNu_not_head_true u _ heq
      · exact hab rfl
      · simp [adianNu, adianNuChar] at heq
      · simp [adianNu, adianNuChar] at heq
        exact adianNu_not_head_true v _ heq.symm
      · simp [adianNu, adianNuChar] at heq
      · exact hab rfl

/-- Adian's binary substitution `adianNu` is injective (Adian Chapter I §3.3). -/
theorem adianNu_injective : Function.Injective adianNu :=
  fun u v h => adianNu_inj_aux u.length u v le_rfl h

end CombinatoricsOnWords

/-! ### Section 2: Sharp Length-22 Positive Cube-Free Collision `U₂₂ = V₂₂` in Exponent Five -/

section Length22CubeFree

/-- Decidable check whether `w` begins with a cube of length `3 * k` (`k ≥ 1`). -/
def startsWithCubeAt {α : Type u} [DecidableEq α] (w : List α) (k : ℕ) : Bool :=
  decide (0 < k ∧ 3 * k ≤ w.length ∧
    w.take k = (w.drop k).take k ∧ w.take k = (w.drop (2 * k)).take k)

/-- Decidable check whether `w` begins with any non-empty cube. -/
def startsWithCube {α : Type u} [DecidableEq α] (w : List α) : Bool :=
  (List.range (w.length + 1)).any (startsWithCubeAt w)

/-- Decidable check whether `w` contains any non-empty cube anywhere. -/
def hasCubeB {α : Type u} [DecidableEq α] : List α → Bool
  | [] => false
  | x :: xs => startsWithCube (x :: xs) || hasCubeB xs

private theorem startsWithCube_true_of_prefix {α : Type u} [DecidableEq α]
    (s q : List α) (hs : s ≠ []) :
    startsWithCube (s ++ s ++ s ++ q) = true := by
  unfold startsWithCube
  rw [List.any_eq_true]
  have hk0 : 0 < s.length := List.length_pos_iff.mpr hs
  have hk3 : 3 * s.length ≤ (s ++ s ++ s ++ q).length := by
    simp only [List.length_append]
    omega
  refine ⟨s.length, List.mem_range.mpr (by omega), ?_⟩
  unfold startsWithCubeAt
  rw [decide_eq_true_iff]
  have h1 : (s ++ s ++ s ++ q).take s.length = s := by
    simp only [List.append_assoc, List.take_left]
  have h2 : ((s ++ s ++ s ++ q).drop s.length).take s.length = s := by
    simp only [List.append_assoc, List.drop_left, List.take_left]
  have h3 : ((s ++ s ++ s ++ q).drop (2 * s.length)).take s.length = s := by
    have h2s : 2 * s.length = (s ++ s).length := by simp [Nat.two_mul]
    rw [h2s]
    have hassoc : s ++ s ++ s ++ q = (s ++ s) ++ (s ++ q) := by simp [List.append_assoc]
    rw [hassoc, List.drop_left, List.take_left]
  exact ⟨hk0, hk3, h1.trans h2.symm, h1.trans h3.symm⟩

private theorem hasCubeB_true_of_hasCube {α : Type u} [DecidableEq α] :
    ∀ {w : List α}, HasCube w → hasCubeB w = true := by
  rintro w ⟨p, s, q, hs, rfl⟩
  induction p with
  | nil =>
    have hne : s ++ s ++ s ++ q ≠ [] := by
      intro h0
      have := congrArg List.length h0
      have hs0 := List.length_pos_iff.mpr hs
      simp only [List.length_append, List.length_nil] at this
      omega
    cases h : s ++ s ++ s ++ q with
    | nil => exact False.elim (hne h)
    | cons x xs =>
      simp only [List.nil_append, h, hasCubeB, Bool.or_eq_true]
      left
      rw [← h]
      exact startsWithCube_true_of_prefix s q hs
  | cons a p ih =>
    simp only [List.cons_append, hasCubeB, Bool.or_eq_true]
    exact Or.inr ih

/-- Soundness of `hasCubeB = false` for `IsCubeFree`. -/
theorem isCubeFree_of_hasCubeB_false {α : Type u} [DecidableEq α] {w : List α}
    (h : hasCubeB w = false) : IsCubeFree w := by
  intro hc
  have ht := hasCubeB_true_of_hasCube hc
  rw [h] at ht
  exact Bool.false_ne_true ht

/-- The minimal 22-letter positive cube-free word `U₂₂ = (xyxyx)²(xy)(yxyxy)²`
(`false = x, true = y`). -/
def u22 : List Bool :=
  [false, true, false, true, false,
   false, true, false, true, false,
   false, true,
   true, false, true, false, true,
   true, false, true, false, true]

/-- The companion 22-letter positive cube-free word `V₂₂ = (yxyxy)²(yx)(xyxyx)²`. -/
def v22 : List Bool :=
  [true, false, true, false, true,
   true, false, true, false, true,
   true, false,
   false, true, false, true, false,
   false, true, false, true, false]

/-- `u22` and `v22` are distinct words of length `22`. -/
theorem u22_ne_v22_and_lengths : u22 ≠ v22 ∧ u22.length = 22 ∧ v22.length = 22 := by
  decide

/-- `u22` is globally cube-free (kernel-verified by `decide`, zero `native_decide`). -/
theorem u22_isCubeFree : IsCubeFree u22 :=
  isCubeFree_of_hasCubeB_false (by decide)

/-- `v22` is globally cube-free (kernel-verified by `decide`, zero `native_decide`). -/
theorem v22_isCubeFree : IsCubeFree v22 :=
  isCubeFree_of_hasCubeB_false (by decide)

/-- Evaluate a positive binary word `List Bool` on `(x, y)` (`false ↦ x`, `true ↦ y`). -/
def evalPos {G : Type u} [Group G] (x y : G) : List Bool → G
  | [] => 1
  | false :: rest => x * evalPos x y rest
  | true :: rest => y * evalPos x y rest

private theorem free_id22 {G : Type u} [Group G] (p w q : G) :
    p ^ 2 * (p * w * p⁻¹) * q ^ 2 * (q ^ 2 * w * p ^ 2)⁻¹ =
      cj (p * q) (p * (p * w * p⁻¹)⁻¹ * (p ^ 2)⁻¹) *
      cj (p * q) (p ^ 2 * (p * w * p⁻¹)⁻¹ * (p ^ 2)⁻¹) *
      (cj (p ^ 5) ((p * w * p⁻¹)⁻¹ * (p ^ 2)⁻¹))⁻¹ *
      (cj (p * q) ((p ^ 3)⁻¹))⁻¹ *
      (cj (p * q) ((p ^ 4)⁻¹))⁻¹ *
      (p ^ 5) := by
  dsimp [cj]
  group
  simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]

/-- Explicit free-group 6-factor fifth-power factorization of
`(evalPos x y u22) * (evalPos x y v22)⁻¹` in *any* group `G` (requiring **zero** exponent
hypothesis on `G`). -/
theorem u22_mul_v22_inv_free_fifth_powers {G : Type u} [Group G] (x y : G) :
    let z := x * y
    let p := x * y * x * y * x
    evalPos x y u22 * (evalPos x y v22)⁻¹ =
      cj (z ^ 5) (p * z⁻¹ * (p ^ 2)⁻¹) *
      cj (z ^ 5) (p ^ 2 * z⁻¹ * (p ^ 2)⁻¹) *
      (cj (p ^ 5) (z⁻¹ * (p ^ 2)⁻¹))⁻¹ *
      (cj (z ^ 5) ((p ^ 3)⁻¹))⁻¹ *
      (cj (z ^ 5) ((p ^ 4)⁻¹))⁻¹ *
      (p ^ 5) := by
  intro z p
  let w := y * x
  let q := y * x * y * x * y
  have hu : evalPos x y u22 = p ^ 2 * z * q ^ 2 := by
    dsimp [u22, evalPos, p, z, q]
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
  have hv : evalPos x y v22 = q ^ 2 * w * p ^ 2 := by
    dsimp [v22, evalPos, p, w, q]
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
  have hz5 : z ^ 5 = p * q := by
    dsimp [z, p, q]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hzeq : z = p * w * p⁻¹ := by
    dsimp [z, w, p]
    group
  rw [hu, hv, hz5, hzeq]
  exact free_id22 p w q

/-- **Length-22 Positive Cube-Free Collision Theorem:** In *any* group `G`, just the two fifth-power
equations `(x * y) ^ 5 = 1` and `(x * y * x * y * x) ^ 5 = 1` force
`evalPos x y u22 = evalPos x y v22`. -/
theorem u22_eq_v22_of_two_fifths {G : Type u} [Group G] {x y : G}
    (hxy : (x * y) ^ 5 = 1) (hp : (x * y * x * y * x) ^ 5 = 1) :
    evalPos x y u22 = evalPos x y v22 := by
  apply mul_inv_eq_one.mp
  rw [u22_mul_v22_inv_free_fifth_powers x y]
  dsimp [cj]
  rw [hxy, hp]
  group

/-- Unconditional equality `evalPos x y u22 = evalPos x y v22` in every group of exponent dividing
five, contrasting sharply with Adian `IV.2.16` / `VI.1.5` (`n ≥ 665`), where all cube-free positive
words are pairwise distinct. -/
theorem u22_eq_v22_of_five {G : Type u} [Group G] (h : Five G) (x y : G) :
    evalPos x y u22 = evalPos x y v22 :=
  u22_eq_v22_of_two_fifths (h (x * y)) (h (x * y * x * y * x))

/-- The unique 24-letter positive cube-free collision word `U₂₄ = (xyxyx)²(xy)²(yxyxy)²`. -/
def u24 : List Bool :=
  [false, true, false, true, false,
   false, true, false, true, false,
   false, true, false, true,
   true, false, true, false, true,
   true, false, true, false, true]

/-- Companion 24-letter positive cube-free word `V₂₄ = (yxyxy)²(yx)²(xyxyx)²`. -/
def v24 : List Bool :=
  [true, false, true, false, true,
   true, false, true, false, true,
   true, false, true, false,
   false, true, false, true, false,
   false, true, false, true, false]

/-- `u24` and `v24` are distinct globally cube-free words of length `24`. -/
theorem u24_v24_cubeFree_and_ne :
    u24 ≠ v24 ∧ u24.length = 24 ∧ v24.length = 24 ∧ IsCubeFree u24 ∧ IsCubeFree v24 :=
  ⟨by decide, by decide, by decide,
   isCubeFree_of_hasCubeB_false (by decide),
   isCubeFree_of_hasCubeB_false (by decide)⟩

private theorem free_id24 {G : Type u} [Group G] (p w q : G) :
    p ^ 2 * (p * w * p⁻¹) ^ 2 * q ^ 2 * (q ^ 2 * w ^ 2 * p ^ 2)⁻¹ =
      cj (p * q) (p * ((p * w * p⁻¹) ^ 2)⁻¹ * (p ^ 2)⁻¹) *
      cj (p * q) (p ^ 2 * ((p * w * p⁻¹) ^ 2)⁻¹ * (p ^ 2)⁻¹) *
      (cj (p ^ 5) (((p * w * p⁻¹) ^ 2)⁻¹ * (p ^ 2)⁻¹))⁻¹ *
      (cj (p * q) ((p ^ 3)⁻¹))⁻¹ *
      (cj (p * q) ((p ^ 4)⁻¹))⁻¹ *
      (p ^ 5) := by
  dsimp [cj]
  simp only [sq]
  group
  simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]

/-- Explicit free-group 6-factor fifth-power factorization of
`(evalPos x y u24) * (evalPos x y v24)⁻¹` in *any* group `G`. -/
theorem u24_mul_v24_inv_free_fifth_powers {G : Type u} [Group G] (x y : G) :
    let z := x * y
    let p := x * y * x * y * x
    evalPos x y u24 * (evalPos x y v24)⁻¹ =
      cj (z ^ 5) (p * (z ^ 2)⁻¹ * (p ^ 2)⁻¹) *
      cj (z ^ 5) (p ^ 2 * (z ^ 2)⁻¹ * (p ^ 2)⁻¹) *
      (cj (p ^ 5) ((z ^ 2)⁻¹ * (p ^ 2)⁻¹))⁻¹ *
      (cj (z ^ 5) ((p ^ 3)⁻¹))⁻¹ *
      (cj (z ^ 5) ((p ^ 4)⁻¹))⁻¹ *
      (p ^ 5) := by
  intro z p
  let w := y * x
  let q := y * x * y * x * y
  have hu : evalPos x y u24 = p ^ 2 * z ^ 2 * q ^ 2 := by
    dsimp [u24, evalPos, p, z, q]
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
  have hv : evalPos x y v24 = q ^ 2 * w ^ 2 * p ^ 2 := by
    dsimp [v24, evalPos, p, w, q]
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
  have hz5 : z ^ 5 = p * q := by
    dsimp [z, p, q]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hzeq : z = p * w * p⁻¹ := by
    dsimp [z, w, p]
    group
  rw [hu, hv, hz5, hzeq]
  exact free_id24 p w q

/-- The length-24 positive cube-free collision `evalPos x y u24 = evalPos x y v24` also follows
from just `(x * y) ^ 5 = 1` and `(x * y * x * y * x) ^ 5 = 1` (hence holds under `Five G`). -/
theorem u24_eq_v24_of_two_fifths {G : Type u} [Group G] {x y : G}
    (hxy : (x * y) ^ 5 = 1) (hp : (x * y * x * y * x) ^ 5 = 1) :
    evalPos x y u24 = evalPos x y v24 := by
  apply mul_inv_eq_one.mp
  rw [u24_mul_v24_inv_free_fifth_powers x y]
  dsimp [cj]
  rw [hxy, hp]
  group

/-- Unconditional equality `evalPos x y u24 = evalPos x y v24` under `Five G`. -/
theorem u24_eq_v24_of_five {G : Type u} [Group G] (h : Five G) (x y : G) :
    evalPos x y u24 = evalPos x y v24 :=
  u24_eq_v24_of_two_fifths (h (x * y)) (h (x * y * x * y * x))

/-- The unique 28-letter positive cube-free collision word
`U₂₈ = (xyyxyxyyx)(xyxyx)²(xyyxyxyyx)`. -/
def u28 : List Bool :=
  [false, true, true, false, true, false, true, true, false,
   false, true, false, true, false, false, true, false, true, false,
   false, true, true, false, true, false, true, true, false]

/-- Companion 28-letter positive cube-free word `V₂₈ = (yxxyxyxxy)(yxyxy)²(yxxyxyxxy)`. -/
def v28 : List Bool :=
  [true, false, false, true, false, true, false, false, true,
   true, false, true, false, true, true, false, true, false, true,
   true, false, false, true, false, true, false, false, true]

/-- `u28` and `v28` are distinct globally cube-free words of length `28`. -/
theorem u28_v28_cubeFree_and_ne :
    u28 ≠ v28 ∧ u28.length = 28 ∧ v28.length = 28 ∧ IsCubeFree u28 ∧ IsCubeFree v28 :=
  ⟨by decide, by decide, by decide,
   isCubeFree_of_hasCubeB_false (by decide),
   isCubeFree_of_hasCubeB_false (by decide)⟩

private inductive Lit : Type
  | x | y | X | Y

private def evalLit {G : Type u} [Group G] (x y : G) : Lit → G
  | .x => x
  | .y => y
  | .X => x⁻¹
  | .Y => y⁻¹

private def invLit : Lit → Lit
  | .x => .X
  | .y => .Y
  | .X => .x
  | .Y => .y

private def isInvLit : Lit → Lit → Bool
  | .x, .X | .X, .x | .y, .Y | .Y, .y => true
  | _, _ => false

private theorem isInvLit_eq_true (a b : Lit) : isInvLit a b = true → b = invLit a := by
  cases a <;> cases b <;> simp [isInvLit, invLit]

private def evalWord {G : Type u} [Group G] (x y : G) : List Lit → G
  | [] => 1
  | a :: as => evalLit x y a * evalWord x y as

private theorem evalWord_append {G : Type u} [Group G] (x y : G) :
    ∀ u v : List Lit, evalWord x y (u ++ v) = evalWord x y u * evalWord x y v
  | [], v => by simp [evalWord]
  | a :: u, v => by simp [evalWord, evalWord_append x y u v, mul_assoc]

private def invWordAux : List Lit → List Lit → List Lit
  | [], acc => acc
  | a :: as, acc => invWordAux as (invLit a :: acc)

private def invWord (u : List Lit) : List Lit :=
  invWordAux u []

private theorem evalLit_inv {G : Type u} [Group G] (x y : G) (a : Lit) :
    evalLit x y (invLit a) = (evalLit x y a)⁻¹ := by
  cases a <;> simp [evalLit, invLit]

private theorem evalWord_invAux {G : Type u} [Group G] (x y : G) :
    ∀ (u acc : List Lit),
      evalWord x y (invWordAux u acc) = (evalWord x y u)⁻¹ * evalWord x y acc
  | [], acc => by simp [invWordAux, evalWord]
  | a :: u, acc => by
    simp [invWordAux, evalWord, evalWord_invAux x y u (invLit a :: acc),
      evalLit_inv, mul_inv_rev, mul_assoc]

private theorem evalWord_inv {G : Type u} [Group G] (x y : G) (u : List Lit) :
    evalWord x y (invWord u) = (evalWord x y u)⁻¹ := by
  simp [invWord, evalWord_invAux, evalWord]

private def freePush (a : Lit) : List Lit → List Lit
  | [] => [a]
  | b :: bs => cond (isInvLit a b) bs (a :: b :: bs)

private theorem evalWord_freePush {G : Type u} [Group G] (x y : G) (a : Lit) :
    ∀ w : List Lit, evalWord x y (freePush a w) = evalLit x y a * evalWord x y w
  | [] => by simp [freePush, evalWord]
  | b :: bs => by
    dsimp [freePush]
    cases h : isInvLit a b
    · rfl
    · rw [isInvLit_eq_true a b h]
      simp [cond, evalWord, ← mul_assoc, evalLit_inv]

private def revLitAux : List Lit → List Lit → List Lit
  | [], acc => acc
  | a :: as, acc => revLitAux as (a :: acc)

private def evalRev {G : Type u} [Group G] (x y : G) : List Lit → G
  | [] => 1
  | a :: as => evalRev x y as * evalLit x y a

private theorem evalRev_revLitAux {G : Type u} [Group G] (x y : G) :
    ∀ (u acc : List Lit), evalRev x y (revLitAux u acc) = evalRev x y acc * evalWord x y u
  | [], acc => by simp [revLitAux, evalWord]
  | a :: as, acc => by
    simp [revLitAux, evalWord, evalRev_revLitAux x y as (a :: acc), evalRev, mul_assoc]

private def freeFold : List Lit → List Lit → List Lit
  | [], stk => stk
  | a :: as, stk => freeFold as (freePush a stk)

private theorem evalWord_freeFold {G : Type u} [Group G] (x y : G) :
    ∀ (u stk : List Lit), evalWord x y (freeFold u stk) = evalRev x y u * evalWord x y stk
  | [], stk => by simp [freeFold, evalRev]
  | a :: as, stk => by
    rw [freeFold, evalWord_freeFold x y as (freePush a stk), evalWord_freePush, ← mul_assoc]
    rfl

private def freeReduce (w : List Lit) : List Lit :=
  freeFold (revLitAux w []) []

private theorem evalWord_freeReduce {G : Type u} [Group G] (x y : G) (w : List Lit) :
    evalWord x y (freeReduce w) = evalWord x y w := by
  simp [freeReduce, evalWord_freeFold, evalRev_revLitAux, evalRev, evalWord]

private def posToSigned : List Bool → List Lit
  | [] => []
  | false :: ws => .x :: posToSigned ws
  | true :: ws => .y :: posToSigned ws

private theorem evalWord_posToSigned {G : Type u} [Group G] (x y : G) :
    ∀ w : List Bool, evalWord x y (posToSigned w) = evalPos x y w
  | [] => rfl
  | false :: ws => by simp [posToSigned, evalWord, evalLit, evalPos, evalWord_posToSigned x y ws]
  | true :: ws => by simp [posToSigned, evalWord, evalLit, evalPos, evalWord_posToSigned x y ws]

private def conjPow5From : List (List Lit × List Lit) → List Lit → List Lit
  | [], acc => acc
  | (L, r) :: rest, acc =>
    let tail := conjPow5From rest acc
    freeReduce (L ++ freeReduce (wordPow5 r ++ freeReduce (invWord L ++ tail)))

private theorem evalWord_conjPow5From {G : Type u} [Group G] (h : Five G) (x y : G) :
    ∀ (ps : List (List Lit × List Lit)) (acc : List Lit),
      evalWord x y (conjPow5From ps acc) = evalWord x y acc
  | [], _ => rfl
  | (L, r) :: rest, acc => by
    have hr5 : evalWord x y (wordPow5 r) = 1 := by
      have hp5 : evalWord x y (wordPow5 r) = (evalWord x y r) ^ 5 := by
        simp only [wordPow5, evalWord_append, pow_succ, pow_zero, one_mul, mul_assoc]
      rw [hp5, h (evalWord x y r)]
    simp only [conjPow5From, evalWord_freeReduce, evalWord_append, hr5, one_mul,
      evalWord_inv, ← mul_assoc, mul_inv_cancel, evalWord_conjPow5From h x y rest acc]

private def u28CertA1 : List (List Lit × List Lit) :=
  [([.x, .y], [.y, .x]),
   ([.x, .y, .X, .Y, .X, .Y, .X, .y, .x, .x, .y, .x, .y, .x, .x, .y, .x, .y, .x, .x, .y],
    [.y, .x]),
   ([.x, .y, .X, .Y, .X, .Y, .X, .y, .x, .x, .y, .x, .y, .x, .x, .y, .x, .y, .x, .x, .y,
     .X, .Y, .X, .Y, .X, .y, .x, .Y, .X], [.X, .Y])]

private def u28CertA2 : List (List Lit × List Lit) :=
  [([.x, .y, .X, .Y, .X, .Y, .X, .y, .x, .x, .y, .x, .y, .x, .x, .y, .x, .y, .x, .x, .y,
     .X, .Y, .X, .Y, .X, .y, .x, .Y, .X, .y, .x, .y, .x, .y, .X, .Y, .Y, .X, .Y, .X, .Y,
     .Y, .X, .Y, .X, .Y, .Y, .X], [.X, .Y]),
   ([.x, .y, .X, .Y, .X, .Y, .X, .y], [.x, .x, .y, .x, .y])]

private def u28MidA2 : List Lit :=
  [.x, .y, .X, .Y, .X, .Y, .X, .y, .x, .x, .y, .x, .y, .x, .x, .y, .x, .y, .x, .x, .y,
   .X, .Y, .X, .Y, .X, .y, .x, .Y, .X, .y, .x, .y, .x, .y, .X, .Y, .Y, .X, .Y, .X, .Y,
   .Y, .X, .Y, .X, .Y, .Y, .X, .X, .Y, .X, .Y, .X, .X, .Y]

private def u28CertB : List (List Lit × List Lit) :=
  [([.x, .y, .X, .Y], [.X, .Y, .X]),
   ([.x, .y, .X, .Y, .x, .y, .x, .x, .y, .x], [.Y, .X, .X]),
   ([.x, .y, .X, .Y, .x, .y, .x, .x, .y, .x, .x, .x, .y, .x, .x], [.y, .x, .Y, .X]),
   ([.x, .y, .X, .Y, .x, .y], [.x, .x, .y, .x]),
   ([.x, .y, .X, .Y, .x, .y, .X, .Y], [.X])]

private def u28CertC : List (List Lit × List Lit) :=
  [([.x, .y, .X, .Y, .x, .y, .X, .Y, .x, .x, .Y], [.X]),
   ([.x, .y, .X, .Y, .x, .y, .X, .Y, .x], [.x, .Y]),
   ([], [.x, .y, .X, .Y]),
   ([.y, .x, .Y, .X, .y, .x, .Y, .X, .y, .y, .X, .y, .y, .X, .Y, .x, .y, .y, .x, .y],
    [.X, .Y, .Y, .X, .Y]),
   ([.y, .x, .Y, .X, .y, .x, .Y, .X, .y, .y, .X, .y, .y, .X, .Y], [.x, .y, .y])]

private def u28CertD : List (List Lit × List Lit) :=
  [([.y, .x, .Y, .X, .y, .x, .Y, .X, .y, .y, .X, .y, .y, .X, .Y, .Y, .Y, .X, .Y], [.x, .y, .y]),
   ([.y, .x, .Y, .X, .y, .x, .Y, .X, .y, .y, .X, .y, .y], [.X, .Y, .Y, .Y]),
   ([.y, .x, .Y, .X, .y, .x, .Y, .X, .y, .y, .X], [.y]),
   ([.y, .x, .Y, .X, .y, .x, .Y, .X], [.y])]

private def u28MidC : List Lit :=
  [.y, .x, .Y, .X, .y, .x, .Y, .X, .y, .y, .X, .y, .y, .X, .Y, .Y, .Y, .X, .Y,
   .x, .y, .y, .x, .y, .y, .x, .y, .x, .y, .X, .Y]

private def u28MidB : List Lit :=
  [.x, .y, .X, .Y, .x, .y, .X, .Y, .x, .x, .Y, .X, .X, .X, .X, .Y, .x, .y, .X, .Y,
   .x, .y, .y, .x, .y, .X, .Y, .Y, .X, .Y, .X, .Y, .Y, .X, .Y, .X, .Y, .Y, .X,
   .y, .x, .y, .x, .y, .X, .Y]

private def u28MidA : List Lit :=
  [.x, .y, .X, .Y, .X, .Y, .X, .X, .Y, .X, .X, .Y, .X, .Y, .X, .X, .Y, .X, .X, .Y, .X, .Y, .X,
   .y, .x, .Y, .X, .y, .x, .y, .x, .y, .X, .Y, .Y, .X, .Y, .X, .Y, .Y, .X, .Y, .X, .Y, .Y, .X,
   .y, .x, .y, .x, .y, .X, .Y]

set_option maxRecDepth 4096 in
/-- **Length-28 Positive Cube-Free Collision Theorem:** Under `Five G`, the 28-letter positive
cube-free pair satisfies `evalPos x y u28 = evalPos x y v28` (completing all three positive
cube-free collisions through length `28`). -/
theorem u28_eq_v28_of_five {G : Type u} [Group G] (h : Five G) (x y : G) :
    evalPos x y u28 = evalPos x y v28 := by
  have hD : conjPow5From u28CertD [] = u28MidC := rfl
  have hC : conjPow5From u28CertC u28MidC = u28MidB := rfl
  have hB : conjPow5From u28CertB u28MidB = u28MidA := rfl
  have hA2 : conjPow5From u28CertA2 u28MidA = u28MidA2 := rfl
  have hA1 : conjPow5From u28CertA1 u28MidA2 =
      freeReduce (posToSigned u28 ++ invWord (posToSigned v28)) := rfl
  have hev : evalWord x y (freeReduce (posToSigned u28 ++ invWord (posToSigned v28))) = 1 := by
    rw [← hA1, evalWord_conjPow5From h x y, ← hA2, evalWord_conjPow5From h x y,
      ← hB, evalWord_conjPow5From h x y, ← hC, evalWord_conjPow5From h x y,
      ← hD, evalWord_conjPow5From h x y]
    rfl
  rw [evalWord_freeReduce, evalWord_append, evalWord_inv,
    evalWord_posToSigned, evalWord_posToSigned] at hev
  exact mul_inv_eq_one.mp hev

end Length22CubeFree

/-! ### Section 3: Breakdown of Adian's `VII.1.6` Torsion-Free Central Extension Under `C₅ × C₅` -/

section CentralCoverObstruction

private theorem central_comm_pow_eq_one {A : Type u} [Group A] {u v : A}
    (hc : cm u v ∈ center A) (hu5 : u ^ 5 ∈ center A) :
    (cm u v) ^ 5 = 1 := by
  let c := cm u v
  have hconj : cj u v = u * c := by
    dsimp [c, cm, cj]
    group
  have hc_comm : Commute u c := mem_center_iff.mp hc u
  have hpow : (cj u v) ^ 5 = u ^ 5 * c ^ 5 := by
    rw [hconj, hc_comm.mul_pow]
  have hcj5 : (cj u v) ^ 5 = u ^ 5 := by
    have h1 : (cj u v) ^ 5 = cj (u ^ 5) v := by
      dsimp [cj]
      simp only [pow_succ, pow_zero, one_mul]
      group
    rw [h1]
    have hv : Commute v (u ^ 5) := mem_center_iff.mp hu5 v
    dsimp [cj]
    rw [mul_assoc, ← hv.eq, inv_mul_cancel_left]
  have heq : u ^ 5 * c ^ 5 = u ^ 5 * 1 := by
    rw [← hpow, hcj5, mul_one]
  exact mul_left_cancel heq

private theorem mod5_linear_sol {a b : ℤ} (ha : ¬ ((5 : ℤ) ∣ a)) :
    ∃ k : Fin 5, (5 : ℤ) ∣ ((k.val : ℤ) * a + b) := by
  have hra : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hrb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases hra with ha1 | ha2 | ha3 | ha4 <;>
    rcases hrb with hb0 | hb1 | hb2 | hb3 | hb4
  · exact ⟨0, by omega⟩
  · exact ⟨4, by omega⟩
  · exact ⟨3, by omega⟩
  · exact ⟨2, by omega⟩
  · exact ⟨1, by omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨2, by omega⟩
  · exact ⟨4, by omega⟩
  · exact ⟨1, by omega⟩
  · exact ⟨3, by omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨3, by omega⟩
  · exact ⟨1, by omega⟩
  · exact ⟨4, by omega⟩
  · exact ⟨2, by omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩
  · exact ⟨2, by omega⟩
  · exact ⟨3, by omega⟩
  · exact ⟨4, by omega⟩

/-- **Obstruction to Adian's `VII.1.6` Torsion-Free Central Cover at `n = 5`:**
Let `π : A →* G` be a group homomorphism into an exponent-five group `G` (`Five G`) whose kernel is
generated by a central element `d ∈ center A` (`π.ker = Subgroup.zpowers d`). If `G` contains two
commuting elements `π u, π v` that span `C₅ × C₅`
(`∀ r s : Fin 5, (π u) ^ r.val * (π v) ^ s.val = 1 → r = 0 ∧ s = 0`),
then `A` is **not** torsion-free: there exists `w : A` with `w ≠ 1` and `w ^ 5 = 1`. -/
theorem no_torsionFree_central_cover_of_c5_sq {A G : Type u} [Group A] [Group G]
    (hG : Five G) (d : A) (hd : d ∈ center A) (π : A →* G)
    (hker : π.ker = Subgroup.zpowers d) {u v : A}
    (hcomm : Commute (π u) (π v))
    (hind : ∀ r s : Fin 5, (π u) ^ r.val * (π v) ^ s.val = 1 → r = 0 ∧ s = 0) :
    ∃ w : A, w ≠ 1 ∧ w ^ 5 = 1 := by
  have hcent_ker : π.ker ≤ center A := by
    rw [hker, Subgroup.zpowers_le]
    exact hd
  have hu5_ker : u ^ 5 ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_pow]
    exact hG (π u)
  have hv5_ker : v ^ 5 ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_pow]
    exact hG (π v)
  have hd_ker : π d = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_zpowers d)
  have hcm_ker : cm u v ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    dsimp [cm, cj]
    simp only [map_mul, map_inv]
    have h1 : (π u)⁻¹ * ((π v)⁻¹ * (π u * π v)) = (π u)⁻¹ * ((π v)⁻¹ * (π v * π u)) := by
      rw [hcomm.eq]
    simpa [mul_assoc] using h1
  by_cases hne : cm u v ≠ 1
  · exact ⟨cm u v, hne, central_comm_pow_eq_one (hcent_ker hcm_ker) (hcent_ker hu5_ker)⟩
  · rw [not_ne_iff] at hne
    have huv : Commute u v := by
      change u⁻¹ * cj u v = 1 at hne
      have h1 : u = cj u v := inv_mul_eq_one.mp hne
      change u * v = v * u
      calc
        u * v = v * cj u v := by dsimp [cj]; group
        _ = v * u := by rw [← h1]
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hker ▸ hu5_ker)
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hker ▸ hv5_ker)
    have hdu : Commute u d := mem_center_iff.mp hd u
    have hdv : Commute v d := mem_center_iff.mp hd v
    by_cases hdiv : (5 : ℤ) ∣ a
    · obtain ⟨q, rfl⟩ := hdiv
      let w := u * (d ^ q)⁻¹
      refine ⟨w, ?_, ?_⟩
      · intro hw1
        have hpw : π w = 1 := by rw [hw1, map_one]
        simp only [w, map_mul, map_inv, map_zpow, hd_ker, one_zpow, inv_one, mul_one] at hpw
        have h10 := hind 1 0 (by simp [hpw])
        exact absurd h10.1 (by decide)
      · have hcomm_udq : Commute u ((d ^ q)⁻¹) := (hdu.zpow_right q).inv_right
        dsimp [w]
        rw [hcomm_udq.mul_pow, ← ha]
        have hinv5 : ((d ^ q)⁻¹) ^ (5 : ℕ) = (d ^ (5 * q))⁻¹ := by
          rw [inv_pow, ← zpow_natCast (d ^ q) 5, ← zpow_mul]
          have hq5 : q * (5 : ℕ) = 5 * q := by omega
          rw [hq5]
        rw [hinv5, mul_inv_cancel]
    · obtain ⟨k, hk_div⟩ := mod5_linear_sol (b := b) hdiv
      obtain ⟨q, hq⟩ := hk_div
      let w := u ^ k.val * v * (d ^ q)⁻¹
      refine ⟨w, ?_, ?_⟩
      · intro hw1
        have hpw : π w = 1 := by rw [hw1, map_one]
        simp only [w, map_mul, map_pow, map_inv, map_zpow, hd_ker, one_zpow, inv_one,
          mul_one] at hpw
        have hk1 := hind k 1 (by simpa using hpw)
        exact absurd hk1.2 (by decide)
      · have hc1 : Commute (u ^ k.val) v := huv.pow_left k.val
        have hc2 : Commute (u ^ k.val * v) ((d ^ q)⁻¹) :=
          ((hdu.pow_left k.val).mul_left hdv).zpow_right q |>.inv_right
        dsimp [w]
        rw [hc2.mul_pow, hc1.mul_pow, pow_right_comm u k.val 5, ← ha, ← hb]
        have huk : (d ^ a) ^ k.val = d ^ ((k.val : ℤ) * a) := by
          rw [← zpow_natCast (d ^ a) k.val, ← zpow_mul, Int.mul_comm a (k.val : ℤ)]
        have hinv5 : ((d ^ q)⁻¹) ^ (5 : ℕ) = d ^ (-(5 * q)) := by
          rw [inv_pow, ← zpow_natCast (d ^ q) 5, ← zpow_mul, ← zpow_neg]
          have hq5 : -(q * (5 : ℕ)) = -(5 * q) := by omega
          rw [hq5]
        rw [huk, hinv5, ← zpow_add, ← zpow_add, hq, add_neg_cancel, zpow_zero]

end CentralCoverObstruction

/-! ### Section 4: Midpoint-Descent Sequence and Aršon-Modulated Conjugation Tower -/

section ResidualTowers

/-- One step `(x, y) ↦ (v^(u⁻¹), v^u)` of the `S91` midpoint-descent recursion, where
`u = x * y⁻¹` and `v = u ^ 2 * x = mid x y`. -/
def midStep {G : Type u} [Group G] (p : G × G) : G × G :=
  let u := p.1 * p.2⁻¹
  let v := u ^ 2 * p.1
  (cj v u⁻¹, cj v u)

/-- Iterated midpoint-descent pair sequence starting from `(x, (x^y)⁻¹)`. -/
def xySeq {G : Type u} [Group G] (x y : G) : ℕ → G × G
  | 0 => (x, (cj x y)⁻¹)
  | k + 1 => midStep (xySeq x y k)

/-- First coordinate `x_k` of `xySeq x y k`. -/
def xSeq {G : Type u} [Group G] (x y : G) (k : ℕ) : G := (xySeq x y k).1

/-- Second coordinate `y_k` of `xySeq x y k`. -/
def ySeq {G : Type u} [Group G] (x y : G) (k : ℕ) : G := (xySeq x y k).2

/-- Ratio sequence `u_k = x_k * y_k⁻¹` (landing in `γ_{2k+1}(G)` and hence in `K G` for `k ≥ 6`). -/
def uSeq {G : Type u} [Group G] (x y : G) (k : ℕ) : G :=
  xSeq x y k * (ySeq x y k)⁻¹

/-- Midpoint sequence `v_k = u_k ^ 2 * x_k = mid x_k y_k` (landing in `γ₂(G)` under `Five G`). -/
def vSeq {G : Type u} [Group G] (x y : G) (k : ℕ) : G :=
  (uSeq x y k) ^ 2 * xSeq x y k

private theorem closure_uv_eq_xy {G : Type u} [Group G] (a b : G) :
    closure ({a * b⁻¹, (a * b⁻¹) ^ 2 * a} : Set G) = closure ({a, b} : Set G) := by
  let u := a * b⁻¹
  let v := u ^ 2 * a
  apply le_antisymm
  · rw [closure_le]
    rintro z (rfl | rfl)
    · exact mul_mem (subset_closure (by simp)) (inv_mem (subset_closure (by simp)))
    · exact mul_mem (pow_mem (mul_mem (subset_closure (by simp))
        (inv_mem (subset_closure (by simp)))) 2) (subset_closure (by simp))
  · rw [closure_le]
    rintro z (hz | hz)
    · have hu : u ∈ closure ({u, v} : Set G) := subset_closure (by simp)
      have hv : v ∈ closure ({u, v} : Set G) := subset_closure (by simp)
      have ha : a = (u ^ 2)⁻¹ * v := by dsimp [v]; simp only [sq]; group
      rw [hz.trans ha]
      exact mul_mem (inv_mem (pow_mem hu 2)) hv
    · have hu : u ∈ closure ({u, v} : Set G) := subset_closure (by simp)
      have hv : v ∈ closure ({u, v} : Set G) := subset_closure (by simp)
      have hb : b = u⁻¹ * ((u ^ 2)⁻¹ * v) := by dsimp [u, v]; simp only [sq]; group
      rw [hz.trans hb]
      exact mul_mem (inv_mem hu) (mul_mem (inv_mem (pow_mem hu 2)) hv)

private theorem midStep_finite_iff {G : Type u} [Group G] (hG : Five G) (a b : G) :
    Finite (closure ({(midStep (a, b)).1, (midStep (a, b)).2} : Set G)) ↔
      Finite (closure ({a, b} : Set G)) := by
  let u := a * b⁻¹
  let v := u ^ 2 * a
  let x1 := cj v u⁻¹
  have hy1 : (midStep (a, b)).2 = cj x1 (u ^ 2) := by
    dsimp [midStep, x1, u, v, cj]
    simp only [sq]
    group
  have hx1 : (midStep (a, b)).1 = x1 := rfl
  rw [hx1, hy1, Burnside.Single.adjacent hG x1 (u ^ 2)]
  have hcl : closure ({x1, u ^ 2} : Set G) = closure ({u, v} : Set G) := by
    apply le_antisymm
    · rw [closure_le]
      rintro z (hz | hz)
      · rw [hz]
        have hu : u ∈ closure ({u, v} : Set G) := subset_closure (by simp)
        have hv : v ∈ closure ({u, v} : Set G) := subset_closure (by simp)
        dsimp [x1, cj]
        exact mul_mem (mul_mem (inv_mem (inv_mem hu)) hv) (inv_mem hu)
      · rw [hz]
        exact pow_mem (subset_closure (by simp)) 2
    · rw [closure_le]
      rintro z (hz | hz)
      · have hu2 : u ^ 2 ∈ closure ({x1, u ^ 2} : Set G) := subset_closure (by simp)
        have hu6 : (u ^ 2) ^ 3 = u := by
          rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_add, hG u, one_mul, pow_one]
        rw [hz.trans hu6.symm]
        exact pow_mem hu2 3
      · have hx1_mem : x1 ∈ closure ({x1, u ^ 2} : Set G) := subset_closure (by simp)
        have hu2 : u ^ 2 ∈ closure ({x1, u ^ 2} : Set G) := subset_closure (by simp)
        have hu6 : (u ^ 2) ^ 3 = u := by
          rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_add, hG u, one_mul, pow_one]
        have hv_eq : v = ((u ^ 2) ^ 3)⁻¹ * x1 * (u ^ 2) ^ 3 := by
          rw [hu6]
          dsimp [x1, cj]
          group
        rw [hz.trans hv_eq]
        exact mul_mem (mul_mem (inv_mem (pow_mem hu2 3)) hx1_mem) (pow_mem hu2 3)
  rw [hcl, closure_uv_eq_xy a b]

/-- **Midpoint-Descent Finiteness Invariance:** For *every* `k : ℕ`, `⟨x, y⟩` is finite if and only
if the `k`-th midpoint-descent pair `⟨xSeq x y k, ySeq x y k⟩` is finite. -/
theorem mid_descent_finite_iff {G : Type u} [Group G] (hG : Five G) (x y : G) (k : ℕ) :
    Finite (closure ({xSeq x y k, ySeq x y k} : Set G)) ↔
      Finite (closure ({x, y} : Set G)) := by
  induction k with
  | zero =>
    have hcl : closure ({x, (cj x y)⁻¹} : Set G) = closure ({x, cj x y} : Set G) := by
      apply le_antisymm <;> rw [closure_le] <;> rintro z (rfl | rfl)
      · exact subset_closure (by simp)
      · exact inv_mem (subset_closure (by simp))
      · exact subset_closure (by simp)
      · simpa using inv_mem (subset_closure (by simp : (cj x y)⁻¹ ∈ ({x, (cj x y)⁻¹} : Set G)))
    dsimp [xSeq, ySeq, xySeq]
    rw [hcl, Burnside.Single.adjacent hG x y]
  | succ k ih =>
    dsimp [xSeq, ySeq, xySeq]
    exact (midStep_finite_iff hG _ _).trans ih

private theorem finite_closure_comm_five {G : Type u} [Group G] (hG : Five G) {a b : G}
    (hab : Commute a b) : Finite (closure ({a, b} : Set G)) := by
  let H := closure ({a, b} : Set G)
  let f : Fin 5 × Fin 5 → G := fun p ↦ a ^ p.1.val * b ^ p.2.val
  let S : Subgroup G :=
    { carrier := Set.range f
      mul_mem' := by
        rintro _ _ ⟨⟨i1, j1⟩, rfl⟩ ⟨⟨i2, j2⟩, rfl⟩
        refine ⟨(⟨(i1.val + i2.val) % 5, Nat.mod_lt _ (by decide)⟩,
          ⟨(j1.val + j2.val) % 5, Nat.mod_lt _ (by decide)⟩), ?_⟩
        dsimp [f]
        have hmid : a ^ i1.val * b ^ j1.val * (a ^ i2.val * b ^ j2.val) =
            a ^ (i1.val + i2.val) * b ^ (j1.val + j2.val) := by
          rw [mul_assoc (a ^ i1.val), ← mul_assoc (b ^ j1.val),
            (hab.symm.pow_left j1.val |>.pow_right i2.val).eq,
            mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
        rw [hmid]
        have hpa : ∀ n : ℕ, a ^ n = a ^ (n % 5) := fun n ↦ by
          conv_lhs => rw [← Nat.div_add_mod n 5]
          rw [pow_add, pow_mul, hG a, one_pow, one_mul]
        have hpb : ∀ n : ℕ, b ^ n = b ^ (n % 5) := fun n ↦ by
          conv_lhs => rw [← Nat.div_add_mod n 5]
          rw [pow_add, pow_mul, hG b, one_pow, one_mul]
        rw [hpa (i1.val + i2.val), hpb (j1.val + j2.val)]
      one_mem' := ⟨(0, 0), by simp [f]⟩
      inv_mem' := by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        refine ⟨(⟨(5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩,
          ⟨(5 - j.val) % 5, Nat.mod_lt _ (by decide)⟩), ?_⟩
        dsimp [f]
        have hcomm_ij : Commute (a ^ i.val) (b ^ j.val) :=
          (hab.pow_left i.val).pow_right j.val
        rw [mul_inv_rev, ← hcomm_ij.inv_inv.eq]
        have hinv : ∀ (g : G), g ^ 5 = 1 → ∀ t : Fin 5, g⁻¹ ^ t.val = g ^ ((5 - t.val) % 5) := by
          intro g hg5 t
          fin_cases t <;> simp
          · apply mul_left_cancel (a := g)
            rw [mul_inv_cancel, ← pow_succ', hg5]
          · apply mul_left_cancel (a := g ^ 2)
            rw [mul_inv_cancel, ← pow_add, hg5]
          · apply mul_left_cancel (a := g ^ 3)
            rw [mul_inv_cancel, ← pow_add, hg5]
          · apply mul_left_cancel (a := g ^ 4)
            rw [mul_inv_cancel, ← pow_succ, hg5]
        rw [← inv_pow, ← inv_pow, hinv a (hG a) i, hinv b (hG b) j] }
  have hle : H ≤ S := by
    rw [closure_le]
    rintro z (rfl | rfl)
    · exact ⟨(1, 0), by simp [f]⟩
    · exact ⟨(0, 1), by simp [f]⟩
  have hcov : (H : Set G) ⊆ Set.range f := hle
  exact ((Set.finite_range f).subset hcov).to_subtype

/-- Triviality of `uSeq x y k = 1` at *any* depth `k : ℕ` forces `Finite ⟨x, y⟩`. -/
theorem finite_of_uSeq_eq_one {G : Type u} [Group G] (hG : Five G) {x y : G} {k : ℕ}
    (hu : uSeq x y k = 1) : Finite (closure ({x, y} : Set G)) := by
  have hxy : xSeq x y k = ySeq x y k := mul_inv_eq_one.mp hu
  have hcomm : Commute (xSeq x y k) (ySeq x y k) := hxy ▸ Commute.refl _
  exact (mid_descent_finite_iff hG x y k).mp (finite_closure_comm_five hG hcomm)

/-- If `⟨x, y⟩` is infinite under `Five G`, then `uSeq x y k ≠ 1` and `¬ Commute x_k y_k` for
all `k : ℕ`. -/
theorem infinite_imp_uSeq_ne_one {G : Type u} [Group G] (hG : Five G) {x y : G}
    (hinf : ¬ Finite (closure ({x, y} : Set G))) (k : ℕ) :
    uSeq x y k ≠ 1 ∧ ¬ Commute (xSeq x y k) (ySeq x y k) :=
  ⟨fun hu ↦ hinf (finite_of_uSeq_eq_one hG hu),
   fun hc ↦ hinf ((mid_descent_finite_iff hG x y k).mp (finite_closure_comm_five hG hc))⟩

private theorem at_cj {G : Type u} [Group G] {n : ℕ} {a : G}
    (ha : Burnside.Depth.At n a) (b : G) :
    Burnside.Depth.At n (cj a b) := by
  have hn : ((⊤ : Subgroup G).lowerCentralSeries n).Normal := inferInstance
  simpa [Burnside.Depth.At, cj, mul_assoc] using hn.conj_mem a ha b⁻¹

private theorem at_mul {G : Type u} [Group G] {n : ℕ} {a b : G}
    (ha : Burnside.Depth.At n a) (hb : Burnside.Depth.At n b) :
    Burnside.Depth.At n (a * b) :=
  ((⊤ : Subgroup G).lowerCentralSeries n).mul_mem ha hb

private theorem uSeq_vSeq_mem_lcs {G : Type u} [Group G] (hG : Five G) (x y : G) :
    ∀ k : ℕ, Burnside.Depth.At (2 * k) (uSeq x y k) ∧ Burnside.Depth.At 1 (vSeq x y k)
  | 0 => by
    refine ⟨Burnside.Depth.at_zero _, ?_⟩
    have hv0 : vSeq x y 0 = x ^ 5 * cj (cm x y) (x ^ 3) * cj (cm x y) x := by
      dsimp [vSeq, uSeq, xSeq, ySeq, xySeq, cm, cj]
      simp only [pow_succ, pow_zero, one_mul]
      group
    rw [hv0, hG x, one_mul]
    have hc : Burnside.Depth.At 1 (cm x y) :=
      ((Burnside.Depth.at_zero x).bracket (Burnside.Depth.at_zero y)).reindex rfl
    exact at_mul (at_cj hc (x ^ 3)) (at_cj hc x)
  | k + 1 => by
    obtain ⟨hu, hv⟩ := uSeq_vSeq_mem_lcs hG x y k
    have huk1_eq : uSeq x y (k + 1) =
        cj (cm (vSeq x y k)⁻¹ ((uSeq x y k) ^ 2)) (uSeq x y k)⁻¹ := by
      dsimp [uSeq, xSeq, ySeq, xySeq, midStep, vSeq, cm, cj]
      simp only [pow_succ, pow_zero, one_mul]
      group
    have hu2 : Burnside.Depth.At (2 * k) ((uSeq x y k) ^ 2) := by
      rw [sq]
      exact at_mul hu hu
    have hcm : Burnside.Depth.At (2 * (k + 1)) (cm (vSeq x y k)⁻¹ ((uSeq x y k) ^ 2)) :=
      (hv.inv.bracket hu2).reindex (by omega)
    have huk1 : Burnside.Depth.At (2 * (k + 1)) (uSeq x y (k + 1)) := by
      rw [huk1_eq]
      exact at_cj hcm (uSeq x y k)⁻¹
    have hxk1 : Burnside.Depth.At 1 (xSeq x y (k + 1)) :=
      at_cj hv (uSeq x y k)⁻¹
    have huk1_1 : Burnside.Depth.At 1 ((uSeq x y (k + 1)) ^ 2) := by
      have h1 : Burnside.Depth.At 1 (uSeq x y (k + 1)) := huk1.descend (by omega)
      rw [sq]
      exact at_mul h1 h1
    exact ⟨huk1, at_mul huk1_1 hxk1⟩

/-- Under `Five G`, `uSeq x y k` lies in `γ_{2k+1}(G)` (`lowerCentralSeries (2 * k)`) for every
`k : ℕ`. -/
theorem uSeq_mem_lcs {G : Type u} [Group G] (hG : Five G) (x y : G) (k : ℕ) :
    uSeq x y k ∈ (⊤ : Subgroup G).lowerCentralSeries (2 * k) :=
  (uSeq_vSeq_mem_lcs hG x y k).1

/-- Whenever `γ₁₃(G) ≤ K G` (`lowerCentralSeries 12 ≤ K G`, as in `B(2,5)` by Havas–Wall–Wamsley),
every term `uSeq x y k` for `k ≥ 6` lies inside the finite residual `K G`. -/
theorem uSeq_mem_K {G : Type u} [Group G] (hG : Five G)
    (hlcs : (⊤ : Subgroup G).lowerCentralSeries 12 ≤ K G) (x y : G) {k : ℕ} (hk : 6 ≤ k) :
    uSeq x y k ∈ K G :=
  hlcs ((uSeq_vSeq_mem_lcs hG x y k).1.descend (by omega))

/-- Exponent map `{0, 1, 2} ↦ {1, 2, 4}` for Aršon's square-free ternary alphabet (Adian VI.3.7). -/
def arsonExp : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4

/-- None of the Aršon exponents `{1, 2, 4}` is divisible by `5`. -/
theorem arsonExp_not_dvd_five (c : Fin 3) : ¬ (5 ∣ arsonExp c) := by
  fin_cases c <;> decide

/-- Distinct Aršon symbols map to distinct nonzero residues modulo `5`. -/
theorem arsonExp_mod5_ne {a b : Fin 3} (hab : a ≠ b) :
    arsonExp a % 5 ≠ arsonExp b % 5 := by
  fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide

/-- Aršon-modulated conjugation tower `T_0 = g`, `T_{k+1} = (p ^ (e k)) ^ (T_k)`. -/
def arsonTower {G : Type u} [Group G] (p g : G) (e : ℕ → ℕ) : ℕ → G
  | 0 => g
  | k + 1 => cj (p ^ e k) (arsonTower p g e k)

/-- Residual factor `R_k = (p ^ (e k))⁻¹ * T_{k+1}` along `arsonTower`. -/
def arsonRes {G : Type u} [Group G] (p g : G) (e : ℕ → ℕ) (k : ℕ) : G :=
  (p ^ e k)⁻¹ * arsonTower p g e (k + 1)

private theorem pow_recover_of_not_dvd_five {G : Type u} [Group G] (hG : Five G)
    (p : G) {m : ℕ} (hm : ¬ (5 ∣ m)) :
    ∃ d : ℕ, (p ^ m) ^ d = p := by
  let d : ℕ :=
    if m % 5 = 1 then 1 else if m % 5 = 2 then 3 else if m % 5 = 3 then 2 else 4
  refine ⟨d, ?_⟩
  have hmd : m * d = 5 * ((m * d) / 5) + 1 := by
    have hr : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hr with h1 | h2 | h3 | h4
    · simp [d, h1]; omega
    · simp [d, h2]; omega
    · simp [d, h3]; omega
    · simp [d, h4]; omega
  rw [← pow_mul, hmd, pow_add, pow_mul, hG p, one_pow, one_mul, pow_one]

private theorem closure_pow_pair_eq {G : Type u} [Group G] (hG : Five G)
    (p t : G) {m : ℕ} (hm : ¬ (5 ∣ m)) :
    closure ({p ^ m, t} : Set G) = closure ({p, t} : Set G) := by
  apply le_antisymm
  · rw [closure_le]
    rintro z (hz | hz)
    · rw [hz]
      exact pow_mem (subset_closure (by simp)) m
    · rw [hz]
      exact subset_closure (by simp)
  · obtain ⟨d, hd⟩ := pow_recover_of_not_dvd_five hG p hm
    rw [closure_le]
    rintro z (hz | hz)
    · rw [hz.trans hd.symm]
      exact pow_mem (subset_closure (by simp)) d
    · rw [hz]
      exact subset_closure (by simp)

/-- **Aršon-Tower Finiteness Invariance:** Under `Five G` and `∀ k, ¬ (5 ∣ e k)`, every height
`k : ℕ` of the Aršon-modulated conjugation tower satisfies `Finite ⟨p, T_k⟩ ↔ Finite ⟨p, g⟩`. -/
theorem arsonTower_pair_finite_iff {G : Type u} [Group G] (hG : Five G)
    (p g : G) {e : ℕ → ℕ} (he : ∀ k : ℕ, ¬ (5 ∣ e k)) (k : ℕ) :
    Finite (closure ({p, arsonTower p g e k} : Set G)) ↔
      Finite (closure ({p, g} : Set G)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [arsonTower]
    rw [← closure_pow_pair_eq hG p (cj (p ^ e k) (arsonTower p g e k)) (he k),
      Burnside.Single.adjacent hG (p ^ e k) (arsonTower p g e k),
      closure_pow_pair_eq hG p (arsonTower p g e k) (he k)]
    exact ih

/-- If `⟨p, g⟩` is infinite under `Five G` and `∀ k, ¬ (5 ∣ e k)`, then `p` never commutes with
`arsonTower p g e k` at any height `k : ℕ`. -/
theorem arsonTower_not_commute {G : Type u} [Group G] (hG : Five G)
    {p g : G} {e : ℕ → ℕ} (he : ∀ k : ℕ, ¬ (5 ∣ e k))
    (hinf : ¬ Finite (closure ({p, g} : Set G))) (k : ℕ) :
    ¬ Commute p (arsonTower p g e k) :=
  fun hc ↦ hinf ((arsonTower_pair_finite_iff hG p g he k).mp (finite_closure_comm_five hG hc))

/-- If `⟨p, g⟩` is infinite under `Five G` and `∀ k, ¬ (5 ∣ e k)`, no step `T_{k+1}` of the
Aršon tower is an integer power `T_k ^ r` of the preceding step `T_k`. -/
theorem arsonTower_ne_pow_prev {G : Type u} [Group G] (hG : Five G)
    {p g : G} {e : ℕ → ℕ} (he : ∀ k : ℕ, ¬ (5 ∣ e k))
    (hinf : ¬ Finite (closure ({p, g} : Set G))) (k : ℕ) (r : ℤ) :
    arsonTower p g e (k + 1) ≠ (arsonTower p g e k) ^ r := by
  intro heq
  let t := arsonTower p g e k
  have hpe : p ^ e k = t ^ r := by
    have hconj : t * arsonTower p g e (k + 1) * t⁻¹ = p ^ e k := by
      dsimp [arsonTower, t, cj]
      group
    rw [← hconj, heq]
    have hct : Commute t (t ^ r) := (Commute.refl t).zpow_right r
    rw [hct.eq, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨d, hd⟩ := pow_recover_of_not_dvd_five hG p (he k)
  have hcomm : Commute p t := by
    rw [← hd, hpe]
    exact ((Commute.refl t).zpow_left r).pow_left d
  exact arsonTower_not_commute hG he hinf k hcomm

/-- For any normal subgroup `N ◁ G` containing `g ∈ N`, the quotient projection `G ⧸ N` maps
`arsonTower p g e (k + 1)` to `(QuotientGroup.mk' N p) ^ (e k)` for *every* `k : ℕ`. -/
theorem arsonTower_quotient_eq {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (p : G) {g : G} (hg : g ∈ N) (e : ℕ → ℕ) (k : ℕ) :
    QuotientGroup.mk' N (arsonTower p g e (k + 1)) = (QuotientGroup.mk' N p) ^ e k := by
  induction k with
  | zero =>
    have hg1 : QuotientGroup.mk' N g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    change QuotientGroup.mk' N (g⁻¹ * p ^ e 0 * g) = (QuotientGroup.mk' N p) ^ e 0
    simp [map_mul, map_inv, map_pow, hg1]
  | succ k ih =>
    change QuotientGroup.mk' N
        ((arsonTower p g e (k + 1))⁻¹ * p ^ e (k + 1) * arsonTower p g e (k + 1)) =
      (QuotientGroup.mk' N p) ^ e (k + 1)
    simp only [map_mul, map_inv, map_pow]
    rw [ih]
    have hc : Commute ((QuotientGroup.mk' N p) ^ e (k + 1)) ((QuotientGroup.mk' N p) ^ e k) :=
      ((Commute.refl (QuotientGroup.mk' N p)).pow_left (e (k + 1))).pow_right (e k)
    rw [mul_assoc, hc.eq, inv_mul_cancel_left]

/-- Every residual factor `arsonRes p g e k = (p ^ (e k))⁻¹ * T_{k+1}` lies in `N` whenever
`N ◁ G` and `g ∈ N` (in particular, `arsonRes p g e k ∈ K G` whenever `g ∈ K G`). -/
theorem arsonRes_mem_normal {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (p : G) {g : G} (hg : g ∈ N) (e : ℕ → ℕ) (k : ℕ) :
    arsonRes p g e k ∈ N := by
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' N ((p ^ e k)⁻¹ * arsonTower p g e (k + 1)) = 1
  rw [map_mul, map_inv, map_pow, arsonTower_quotient_eq N p hg e k, inv_mul_cancel]

/-- Under `Five G`, if `g ∈ N` (`N ◁ G`) and `QuotientGroup.mk' N p` has order `5`, then any two
heights `k, m` with `e k % 5 ≠ e m % 5` have distinct tower elements `T_{k+1} ≠ T_{m+1}`. -/
theorem arsonTower_sep_of_diff_exp {G : Type u} [Group G] (hG : Five G)
    (N : Subgroup G) [N.Normal] {p g : G} (hg : g ∈ N)
    (hord : ∀ r : Fin 5, (QuotientGroup.mk' N p) ^ r.val = 1 → r = 0)
    {e : ℕ → ℕ} {k m : ℕ} (hne : e k % 5 ≠ e m % 5) :
    arsonTower p g e (k + 1) ≠ arsonTower p g e (m + 1) := by
  wlog hlt : e m % 5 < e k % 5 generalizing k m
  · intro heq
    have hgt : e k % 5 < e m % 5 := by omega
    exact this hne.symm hgt heq.symm
  · intro heq
    let π := QuotientGroup.mk' N
    have h5 : (π p) ^ 5 = 1 := by
      rw [← map_pow, hG p, map_one]
    have hmod : ∀ n : ℕ, (π p) ^ n = (π p) ^ (n % 5) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 5]
      rw [pow_add, pow_mul, h5, one_pow, one_mul]
    have hq := congrArg π heq
    change π (arsonTower p g e (k + 1)) = π (arsonTower p g e (m + 1)) at hq
    rw [arsonTower_quotient_eq N p hg e k, arsonTower_quotient_eq N p hg e m,
      hmod (e k), hmod (e m)] at hq
    have hd_lt : e k % 5 - e m % 5 < 5 := by omega
    have hpow : (π p) ^ (e k % 5 - e m % 5) = 1 := by
      apply mul_right_cancel (b := (π p) ^ (e m % 5))
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), one_mul, hq]
    have h0 := hord ⟨e k % 5 - e m % 5, hd_lt⟩ hpow
    have hval : e k % 5 - e m % 5 = 0 := congrArg Fin.val h0
    omega

/-- Specializing `e := fun k ↦ arsonExp (arsonSym k)` to the infinite Aršon sequence: whenever
`g ∈ N` (`N ◁ G`) and `QuotientGroup.mk' N p` has order `5`, any two positions with
`arsonSym k ≠ arsonSym m` satisfy `T_{k+1} ≠ T_{m+1}`, and in particular **every adjacent pair**
satisfies `T_{k+1} ≠ T_{k+2}` (`arsonSym_ne_succ`). -/
theorem arsonTower_sep_of_diff_arsonSym {G : Type u} [Group G] (hG : Five G)
    (N : Subgroup G) [N.Normal] {p g : G} (hg : g ∈ N)
    (hord : ∀ r : Fin 5, (QuotientGroup.mk' N p) ^ r.val = 1 → r = 0) :
    let e := fun i ↦ arsonExp (arsonSym i)
    (∀ {k m : ℕ}, arsonSym k ≠ arsonSym m → arsonTower p g e (k + 1) ≠ arsonTower p g e (m + 1)) ∧
    (∀ k : ℕ, arsonTower p g e (k + 1) ≠ arsonTower p g e (k + 2)) :=
  ⟨fun hsym ↦ arsonTower_sep_of_diff_exp hG N hg hord (arsonExp_mod5_ne hsym),
   fun k ↦ arsonTower_sep_of_diff_exp hG N hg hord (arsonExp_mod5_ne (arsonSym_ne_succ k))⟩

private theorem closure_pair_inv_right {G : Type u} [Group G] (a b : G) :
    closure ({a, b⁻¹} : Set G) = closure ({a, b} : Set G) := by
  apply le_antisymm <;> rw [closure_le] <;> rintro z (hz | hz)
  · rw [hz]; exact subset_closure (by simp)
  · rw [hz]; exact inv_mem (subset_closure (by simp))
  · rw [hz]; exact subset_closure (by simp)
  · rw [hz]; simpa using inv_mem (subset_closure (by simp : b⁻¹ ∈ ({a, b⁻¹} : Set G)))

/-- **7-Syllable Aršon-Tower Centralizer Theorem (`1141144`):**
In any group `G` of exponent dividing five (`Five G`), if `p` commutes with the 7-syllable
alternating word `c * p * c⁻¹ * p * c * p⁻¹ * c⁻¹` (canonical orbit `1141144`, equal to the
2-step tower element `T₂(p, c⁻¹, 4, 1)`), then `⟨p, c⟩` is finite. -/
theorem finite_pair_of_commute_1141144 {G : Type u} [Group G] (hG : Five G) {p c : G}
    (hc : Commute p (c * p * c⁻¹ * p * c * p⁻¹ * c⁻¹)) :
    Finite (closure ({p, c} : Set G)) := by
  let r := cj p c⁻¹
  have hw : c * p * c⁻¹ * p * c * p⁻¹ * c⁻¹ = cj p r⁻¹ := by
    dsimp [r, cj]
    group
  rw [hw] at hc
  have hfin_pr : Finite (closure ({p, r} : Set G)) := by
    rw [← closure_pair_inv_right p r]
    exact Burnside.Fibonacci.finite_pair hG hc
  have hfin_pc_inv : Finite (closure ({p, c⁻¹} : Set G)) :=
    (Burnside.Single.adjacent hG p c⁻¹).mp hfin_pr
  rwa [closure_pair_inv_right p c] at hfin_pc_inv

/-- **7-Syllable Aršon-Tower Centralizer Theorem (`1142144`):**
In any group `G` of exponent dividing five (`Five G`), if `p` commutes with the 7-syllable
alternating word `c * p * c⁻¹ * p ^ 2 * c * p⁻¹ * c⁻¹` (canonical orbit `1142144`, equal to the
2-step tower element `T₂(p, c⁻¹, 4, 2)`), then `⟨p, c⟩` is finite. -/
theorem finite_pair_of_commute_1142144 {G : Type u} [Group G] (hG : Five G) {p c : G}
    (hc : Commute p (c * p * c⁻¹ * p ^ 2 * c * p⁻¹ * c⁻¹)) :
    Finite (closure ({p, c} : Set G)) := by
  have hcube :
      (c * p * c⁻¹ * p ^ 2 * c * p⁻¹ * c⁻¹) ^ 3 = c * p * c⁻¹ * p * c * p⁻¹ * c⁻¹ := by
    have hp6 : p ^ 6 = p := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, pow_add, hG p, one_mul, pow_one]
    calc
      (c * p * c⁻¹ * p ^ 2 * c * p⁻¹ * c⁻¹) ^ 3
        = c * p * c⁻¹ * p ^ 6 * c * p⁻¹ * c⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul]
          group
      _ = c * p * c⁻¹ * p * c * p⁻¹ * c⁻¹ := by rw [hp6]
  have hc1 : Commute p (c * p * c⁻¹ * p * c * p⁻¹ * c⁻¹) := by
    rw [← hcube]
    exact hc.pow_right 3
  exact finite_pair_of_commute_1141144 hG hc1

end ResidualTowers

end Burnside5.Burnside.AdianArsonAndResidualTowers
