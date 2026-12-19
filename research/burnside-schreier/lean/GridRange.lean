-- gemini-6135, #79
import Burnside5.Core.ShiftCentralizer
import Burnside5.Core.Single
import Burnside5.Core.JIBijection
import Burnside5.Core.FC
import Burnside5.Core.Depth
import Burnside5.Core.LFRadical
import Burnside5.Core.TriplePure

/-!
Machine-checked Lean 4 formalization of the paper-only group-theoretic results of `Burnside-Grid`,
`Burnside-Range`, and the 6-commutation `A'`-orbit and halved `g₂ = [b, P, P]` reductions:

1. **Lemma 2 of `Burnside-Grid` (`coset_rep_of_normal_generators`, `index_le_of_normal_generators`,
   `finiteIndex_of_normal_generators`):** In any group `H` of exponent dividing `m ≥ 1`, if a
   conjugate-invariant generating set `S` meets at most `k` right cosets of a (not necessarily
   normal) subgroup `U ≤ H` with representatives `F : Fin k → H` in `S`, every element of `H`
   has the sorted coset normal form `u * ∏ i, (F i) ^ (e i)` (`0 ≤ e i < m`), so `U.index ≤ m ^ k`.
2. **Commuting-translate & external-centralizer descent (`commuting_translate_finite`,
   `external_centralizer_core`) and Proposition 3 (`two_columns_finite_imp_finite`,
   `four_columns_infinite`):** In any exponent-five group `G`, if `Y = ⟨P, g⟩` (`P = cj E V`) is
   infinite, at least four of the five columns `{J E V (l * T * (g ^ j)⁻¹) | l ∈ Y}` are infinite.
   For the marked triple subgroup `M = ⟨x, x^y, x^(y^2)⟩`, infinite variation holds on every
   lower-central coset `γ_r(M) * T` (`T ∈ M`, `r : ℕ`) without assuming the restricted bound
   (`infinite_on_lcs_M`).
3. **Theorems 1, 8, 9 of `Burnside-Grid` (`S_T_closure`, `orbit_dichotomy_on_S_T`,
   `finite_iff_J_coset_finite`, `J_coset_dichotomy`, `free_J_coset_dichotomy`,
   `infinite_normalized_quotient`), Two-Ratio Internal Normal Generation (`two_ratios_generate_K`),
   7-Letter Generator Dichotomy (`finite_iff_gen_coset_finite`), and Core `A'`-Orbit Criterion
   (`finite_iff_core_derived_orbit_finite`).**
4. **Lemmas 1, 2, 5 and Theorem A of `Burnside-Range` (`commuting_shift_mem_LF`,
   `three_translates_contain_gamma3`, `external_centralizer_gamma3`, `two_matches_recover_LF`,
   `finite_iff_two_of_five_lists`, `opposite_orbit_centralizes_41244`,
   `halved_g2_pair_finite_iff`):** Complete machine-checked proofs with zero `native_decide` and
   without assuming the restricted Burnside bound.
-/

namespace Burnside5.Burnside.GridRange

open Subgroup Residual

section CosetBound

/-- Increasing list of indices `i : Fin k` with `lo ≤ i.val`. -/
def finRangeFrom (k lo : ℕ) : List (Fin k) :=
  if h : lo < k then ⟨lo, h⟩ :: finRangeFrom k (lo + 1) else []
termination_by k - lo

/-- Ordered product `f₀^(e₀) f₁^(e₁) ⋯ f_{k-1}^(e_{k-1})`. -/
def sortedProd {H : Type*} [Monoid H] {k m : ℕ} (F : Fin k → H) (e : Fin k → Fin m) : H :=
  ((finRangeFrom k 0).map (fun i ↦ F i ^ (e i).val)).prod

/-- Right-to-left base-`k` code of an index word `q : List (Fin k)`, where the rightmost entry
carries the highest place value `k ^ (q.length - 1)`. -/
def rtlCode {k : ℕ} : List (Fin k) → ℕ
  | [] => 0
  | i :: rest => i.val + k * rtlCode rest

private theorem rtlCode_lt {k : ℕ} (hk : 0 < k) :
    ∀ q : List (Fin k), rtlCode q < k ^ q.length
  | [] => by simp [rtlCode]
  | i :: rest => by
    have ih := rtlCode_lt hk rest
    have hle : rtlCode rest + 1 ≤ k ^ rest.length := ih
    calc
      i.val + k * rtlCode rest < k + k * rtlCode rest := Nat.add_lt_add_right i.isLt _
      _ = k * (rtlCode rest + 1) := by ring
      _ ≤ k * k ^ rest.length := Nat.mul_le_mul_left k hle
      _ = k ^ (i :: rest).length := by simp [pow_succ']

private theorem rtlCode_append {k : ℕ} :
    ∀ a b : List (Fin k), rtlCode (a ++ b) = rtlCode a + k ^ a.length * rtlCode b
  | [], b => by simp [rtlCode]
  | i :: rest, b => by
    simp only [List.cons_append, rtlCode, rtlCode_append rest b, List.length_cons, pow_succ']
    ring

private theorem find_inversion {k : ℕ} :
    ∀ q : List (Fin k), List.Pairwise (· ≤ ·) q ∨
      ∃ pref : List (Fin k), ∃ j i : Fin k, ∃ suff : List (Fin k),
        i < j ∧ q = pref ++ [j, i] ++ suff
  | [] => Or.inl List.Pairwise.nil
  | [_] => Or.inl (List.pairwise_singleton _ _)
  | x :: y :: rest => by
    by_cases hxy : x ≤ y
    · rcases find_inversion (y :: rest) with hp | ⟨pref, j, i, suff, hij, heq⟩
      · refine Or.inl (List.pairwise_cons.mpr ⟨?_, hp⟩)
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact le_trans hxy ((List.pairwise_cons.mp hp).1 z hz')
      · exact Or.inr ⟨x :: pref, j, i, suff, hij, by simp [heq]⟩
    · exact Or.inr ⟨[], x, y, rest, lt_of_not_ge hxy, rfl⟩

private theorem pos_words_generate {H : Type*} [Group H] {m : ℕ} (hm_pos : 1 ≤ m)
    (hm : ∀ x : H, x ^ m = 1) {S : Set H} (hgen : closure S = ⊤) (h : H) :
    ∃ w : List H, (∀ s ∈ w, s ∈ S) ∧ w.prod = h := by
  have hmem : h ∈ closure S := hgen ▸ mem_top h
  induction hmem using Subgroup.closure_induction_left with
  | one => exact ⟨[], by simp, rfl⟩
  | mul_left s hs u _ ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    refine ⟨s :: w, ?_, List.prod_cons⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs
    · exact hw x hx'
  | inv_mul_cancel s hs u _ ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    refine ⟨List.replicate (m - 1) s ++ w, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact (List.eq_of_mem_replicate hx1) ▸ hs
      · exact hw x hx2
    · rw [List.prod_append, List.prod_replicate]
      have hinv : s ^ (m - 1) = s⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel hm_pos, hm s]
      rw [hinv]

private theorem replace_word {H : Type*} [Group H] {S : Set H}
    (hconj : ∀ s ∈ S, ∀ h : H, cj s h ∈ S) (U : Subgroup H) {k : ℕ} (F : Fin k → H)
    (hcov : ∀ s ∈ S, ∃ i : Fin k, s * (F i)⁻¹ ∈ U) :
    ∀ w : List H, (∀ s ∈ w, s ∈ S) →
      ∃ u ∈ U, ∃ q : List (Fin k), q.length = w.length ∧ w.prod = u * (q.map F).prod
  | [], _ => ⟨1, U.one_mem, [], rfl, by simp⟩
  | s :: rest, hw => by
    have hs : s ∈ S := hw s List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ S := fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    obtain ⟨u₁, hu₁, q₁, hlen, heq⟩ := replace_word hconj U F hcov rest hrest
    obtain ⟨i, hi⟩ := hcov (cj s u₁) (hconj s hs u₁)
    refine ⟨u₁ * (cj s u₁ * (F i)⁻¹), U.mul_mem hu₁ hi, i :: q₁, by simp [hlen], ?_⟩
    rw [List.prod_cons, heq, List.map_cons, List.prod_cons]
    unfold cj
    group

private theorem sort_word_aux {H : Type*} [Group H] {S : Set H}
    (hconj : ∀ s ∈ S, ∀ h : H, cj s h ∈ S) (U : Subgroup H) {k : ℕ} (hk : 0 < k)
    (F : Fin k → H) (hFS : ∀ i, F i ∈ S) (hcov : ∀ s ∈ S, ∃ i : Fin k, s * (F i)⁻¹ ∈ U) :
    ∀ (fuel : ℕ) (q : List (Fin k)), k ^ q.length - rtlCode q ≤ fuel →
      ∃ u ∈ U, ∃ q' : List (Fin k),
        q'.length = q.length ∧ List.Pairwise (· ≤ ·) q' ∧ (q.map F).prod = u * (q'.map F).prod
  | fuel, q, hfuel => by
    rcases find_inversion q with hp | ⟨pref, j, i, suff, hij, rfl⟩
    · exact ⟨1, U.one_mem, q, rfl, hp, by simp⟩
    · let s' : H := cj (F i) (F j)⁻¹
      have hs' : s' ∈ S := hconj (F i) (hFS i) (F j)⁻¹
      let w_pref : List H := pref.map F ++ [s']
      have hw_pref : ∀ x ∈ w_pref, x ∈ S := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx1
          exact hFS idx
        · exact (List.mem_singleton.mp hx2) ▸ hs'
      obtain ⟨u₁, hu₁, q_pref, hq_len, hq_prod⟩ := replace_word hconj U F hcov w_pref hw_pref
      have hlen_pref : q_pref.length = pref.length + 1 := by
        simpa [w_pref] using hq_len
      let q_next : List (Fin k) := q_pref ++ [j] ++ suff
      have hlen_next : q_next.length = (pref ++ [j, i] ++ suff).length := by
        simp [q_next, hlen_pref]
        omega
      have hprod_step : ((pref ++ [j, i] ++ suff).map F).prod = u₁ * (q_next.map F).prod := by
        have hswap : F j * F i = s' * F j := by unfold s' cj; group
        have hpref : (pref.map F).prod * s' = u₁ * (q_pref.map F).prod := by
          simpa [w_pref] using hq_prod
        simp only [q_next, List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        calc
          (pref.map F).prod * (F j * F i) * (suff.map F).prod
              = ((pref.map F).prod * s') * F j * (suff.map F).prod := by rw [hswap]; group
          _ = u₁ * ((q_pref.map F).prod * F j * (suff.map F).prod) := by rw [hpref]; group
      have hcode_inc : rtlCode (pref ++ [j, i] ++ suff) < rtlCode q_next := by
        have ho : pref ++ [j, i] ++ suff = (pref ++ [j]) ++ (i :: suff) := by simp
        have hn : q_next = q_pref ++ (j :: suff) := by simp [q_next]
        rw [ho, hn, rtlCode_append (pref ++ [j]) (i :: suff), rtlCode_append q_pref (j :: suff)]
        have hL : (pref ++ [j]).length = q_pref.length := by simp [hlen_pref]
        rw [hL]
        have hlt_pref : rtlCode (pref ++ [j]) < k ^ q_pref.length := hL ▸ rtlCode_lt hk (pref ++ [j])
        have hij_val : i.val + 1 ≤ j.val := hij
        have hci : rtlCode (i :: suff) = i.val + k * rtlCode suff := rfl
        have hcj : rtlCode (j :: suff) = j.val + k * rtlCode suff := rfl
        rw [hci, hcj]
        have hstep : k ^ q_pref.length * (i.val + 1 + k * rtlCode suff) ≤
            k ^ q_pref.length * (j.val + k * rtlCode suff) :=
          Nat.mul_le_mul_left _ (by omega)
        calc
          rtlCode (pref ++ [j]) + k ^ q_pref.length * (i.val + k * rtlCode suff)
              < k ^ q_pref.length + k ^ q_pref.length * (i.val + k * rtlCode suff) :=
            Nat.add_lt_add_right hlt_pref _
          _ = k ^ q_pref.length * (i.val + 1 + k * rtlCode suff) := by ring
          _ ≤ k ^ q_pref.length * (j.val + k * rtlCode suff) := hstep
          _ ≤ rtlCode q_pref + k ^ q_pref.length * (j.val + k * rtlCode suff) :=
            Nat.le_add_left _ _
      have hlt_max : rtlCode (pref ++ [j, i] ++ suff) < k ^ (pref ++ [j, i] ++ suff).length :=
        rtlCode_lt hk _
      cases fuel with
      | zero => omega
      | succ fuel' =>
        have hfuel' : k ^ q_next.length - rtlCode q_next ≤ fuel' := by
          rw [hlen_next]
          omega
        obtain ⟨u₂, hu₂, q', hlen', hp', hprod'⟩ :=
          sort_word_aux hconj U hk F hFS hcov fuel' q_next hfuel'
        refine ⟨u₁ * u₂, U.mul_mem hu₁ hu₂, q', hlen'.trans hlen_next, hp', ?_⟩
        rw [hprod_step, hprod', mul_assoc]

private theorem mem_finRangeFrom {k : ℕ} (j : Fin k) :
    ∀ a : ℕ, j ∈ finRangeFrom k a → a ≤ j.val := by
  intro a hj
  unfold finRangeFrom at hj
  split at hj
  · next ha =>
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact le_rfl
    · exact Nat.le_of_succ_le (mem_finRangeFrom j (a + 1) hj')
  · simp at hj
termination_by a => k - a

private theorem eval_sorted_aux {H : Type*} [Monoid H] {k : ℕ} (F : Fin k → H) :
    ∀ (fuel lo : ℕ) (q : List (Fin k)),
      (k - lo) + q.length ≤ fuel →
      List.Pairwise (· ≤ ·) q →
      (∀ x ∈ q, lo ≤ x.val) →
      (q.map F).prod = ((finRangeFrom k lo).map (fun i ↦ F i ^ q.count i)).prod
  | fuel, lo, q, hfuel, hpw, hlo => by
    by_cases hlt : lo < k
    · have hfr : finRangeFrom k lo = ⟨lo, hlt⟩ :: finRangeFrom k (lo + 1) := by
        conv_lhs => unfold finRangeFrom
        simp [hlt]
      rw [hfr, List.map_cons, List.prod_cons]
      cases q with
      | nil => simp
      | cons x xs =>
        cases fuel with
        | zero => simp at hfuel
        | succ fuel' =>
          have hx_lo : lo ≤ x.val := hlo x List.mem_cons_self
          rcases hx_lo.eq_or_lt with heq | hgt
          · have hx_eq : x = ⟨lo, hlt⟩ := Fin.ext heq.symm
            subst hx_eq
            have hxs_pw : List.Pairwise (· ≤ ·) xs := (List.pairwise_cons.mp hpw).2
            have hxs_lo : ∀ y ∈ xs, lo ≤ y.val := fun y hy ↦ hlo y (List.mem_cons_of_mem _ hy)
            have hrec := eval_sorted_aux F fuel' lo xs (by simp at hfuel; omega) hxs_pw hxs_lo
            rw [hfr, List.map_cons, List.prod_cons] at hrec
            have hcnt_head : (⟨lo, hlt⟩ :: xs).count ⟨lo, hlt⟩ = xs.count ⟨lo, hlt⟩ + 1 :=
              List.count_cons_self
            have htail_eq :
                (finRangeFrom k (lo + 1)).map (fun i ↦ F i ^ (⟨lo, hlt⟩ :: xs).count i) =
                  (finRangeFrom k (lo + 1)).map (fun i ↦ F i ^ xs.count i) := by
              apply List.map_congr_left
              intro j hj
              have hne : (⟨lo, hlt⟩ : Fin k) ≠ j := by
                intro h
                have hjm := mem_finRangeFrom j (lo + 1) hj
                rw [← h] at hjm
                dsimp only at hjm
                omega
              rw [List.count_cons_of_ne hne]
            rw [List.map_cons, List.prod_cons, hrec, hcnt_head, htail_eq, pow_succ', mul_assoc]
          · have h_all : ∀ y ∈ x :: xs, lo + 1 ≤ y.val := by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hgt
              · have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y hy'
                exact le_trans hgt hxy
            have hnot_mem : (⟨lo, hlt⟩ : Fin k) ∉ x :: xs := by
              intro hm
              have hbad := h_all ⟨lo, hlt⟩ hm
              dsimp only at hbad
              omega
            have hcnt0 : (x :: xs).count ⟨lo, hlt⟩ = 0 := List.count_eq_zero.mpr hnot_mem
            have hrec := eval_sorted_aux F fuel' (lo + 1) (x :: xs)
              (by simp at hfuel ⊢; omega) hpw h_all
            rw [hcnt0, pow_zero, one_mul, hrec]
    · have hfr : finRangeFrom k lo = [] := by
        conv_lhs => unfold finRangeFrom
        simp [hlt]
      cases q with
      | nil => simp [hfr]
      | cons x _ =>
        have hx := hlo x List.mem_cons_self
        exact absurd (lt_of_le_of_lt hx x.isLt) hlt

private theorem eval_sorted_from {H : Type*} [Monoid H] {k : ℕ} (F : Fin k → H)
    (lo : ℕ) (q : List (Fin k)) (hpw : List.Pairwise (· ≤ ·) q)
    (hlo : ∀ x ∈ q, lo ≤ x.val) :
    (q.map F).prod = ((finRangeFrom k lo).map (fun i ↦ F i ^ q.count i)).prod :=
  eval_sorted_aux F ((k - lo) + q.length) lo q le_rfl hpw hlo

/-- **Burnside-Grid Lemma 2 (normal-form statement).** Every element of an exponent-`m` group `H`
generated by a conjugate-invariant set `S` whose right cosets mod `U` are covered by
`F : Fin k → H` (`F i ∈ S`) lies in `U * sortedProd F e` for some `e : Fin k → Fin m`. -/
theorem coset_rep_of_normal_generators {H : Type*} [Group H] {m : ℕ} (hm_pos : 1 ≤ m)
    (hm : ∀ x : H, x ^ m = 1) {S : Set H} (hgen : closure S = ⊤)
    (hconj : ∀ s ∈ S, ∀ h : H, cj s h ∈ S) (U : Subgroup H) {k : ℕ} (F : Fin k → H)
    (hFS : ∀ i, F i ∈ S) (hcov : ∀ s ∈ S, ∃ i : Fin k, s * (F i)⁻¹ ∈ U) (h : H) :
    ∃ u ∈ U, ∃ e : Fin k → Fin m, h = u * sortedProd F e := by
  obtain ⟨w, hw, rfl⟩ := pos_words_generate hm_pos hm hgen h
  obtain ⟨u₁, hu₁, q, _, hq⟩ := replace_word hconj U F hcov w hw
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases q with
    | nil =>
      refine ⟨u₁, hu₁, Fin.elim0, ?_⟩
      have hfr : finRangeFrom 0 0 = [] := by unfold finRangeFrom; simp
      simp [hq, sortedProd, hfr]
    | cons x _ => exact Fin.elim0 x
  · obtain ⟨u₂, hu₂, q', _, hpw, hq'⟩ :=
      sort_word_aux hconj U hk F hFS hcov (k ^ q.length - rtlCode q) q le_rfl
    let e : Fin k → Fin m := fun i ↦ ⟨q'.count i % m, Nat.mod_lt _ hm_pos⟩
    refine ⟨u₁ * u₂, U.mul_mem hu₁ hu₂, e, ?_⟩
    rw [hq, hq', ← mul_assoc, eval_sorted_from F 0 q' hpw (fun _ _ ↦ Nat.zero_le _)]
    congr 1
    unfold sortedProd
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    have hmod : F i ^ (q'.count i % m) = F i ^ q'.count i := by
      conv_rhs => rw [← Nat.mod_add_div (q'.count i) m]
      rw [pow_add, pow_mul, hm (F i), one_pow, mul_one]
    exact hmod.symm

/-- **Burnside-Grid Lemma 2 (index bound).** Under the hypotheses of Lemma 2, `U.index ≤ m ^ k`
and `U` has finite index in `H`. -/
theorem index_le_of_normal_generators {H : Type*} [Group H] {m : ℕ} (hm_pos : 1 ≤ m)
    (hm : ∀ x : H, x ^ m = 1) {S : Set H} (hgen : closure S = ⊤)
    (hconj : ∀ s ∈ S, ∀ h : H, cj s h ∈ S) (U : Subgroup H) {k : ℕ} (F : Fin k → H)
    (hFS : ∀ i, F i ∈ S) (hcov : ∀ s ∈ S, ∃ i : Fin k, s * (F i)⁻¹ ∈ U) :
    U.FiniteIndex ∧ U.index ≤ m ^ k := by
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let φ : (Fin k → Fin m) → H ⧸ U := fun e ↦ ↑((sortedProd F e)⁻¹)
  have hsur : Function.Surjective φ := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨u, hu, e, he⟩ :=
      coset_rep_of_normal_generators hm_pos hm hgen hconj U F hFS hcov x⁻¹
    refine ⟨e, QuotientGroup.eq.mpr ?_⟩
    have hx : ((sortedProd F e)⁻¹)⁻¹ * x = u⁻¹ := by
      have hx' : x = (sortedProd F e)⁻¹ * u⁻¹ := by
        calc
          x = (x⁻¹)⁻¹ := (inv_inv x).symm
          _ = (u * sortedProd F e)⁻¹ := by rw [he]
          _ = (sortedProd F e)⁻¹ * u⁻¹ := mul_inv_rev u _
      rw [inv_inv, hx', mul_inv_cancel_left]
    rw [hx]
    exact U.inv_mem hu
  refine ⟨finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective φ hsur), ?_⟩
  rw [index_eq_card]
  calc
    Nat.card (H ⧸ U) ≤ Nat.card (Fin k → Fin m) := Nat.card_le_card_of_surjective φ hsur
    _ = m ^ k := by simp

theorem finiteIndex_of_normal_generators {H : Type*} [Group H] {m : ℕ} (hm_pos : 1 ≤ m)
    (hm : ∀ x : H, x ^ m = 1) {S : Set H} (hgen : closure S = ⊤)
    (hconj : ∀ s ∈ S, ∀ h : H, cj s h ∈ S) (U : Subgroup H) {k : ℕ} (F : Fin k → H)
    (hFS : ∀ i, F i ∈ S) (hcov : ∀ s ∈ S, ∃ i : Fin k, s * (F i)⁻¹ ∈ U) :
    U.FiniteIndex :=
  (index_le_of_normal_generators hm_pos hm hgen hconj U F hFS hcov).1

end CosetBound

section ColumnDichotomy

/-- **Commuting conjugate subgroups (`Burnside-Grid` p. 4).** In any exponent-five group `G`,
if a finitely generated subgroup `D ≤ G` commutes elementwise with a conjugate `D^t`, then `D`
is class-two nilpotent (`[D, D] ≤ Z(D)`) and hence finite. -/
theorem commuting_translate_finite {G : Type} [Group G] (five : Five G) (D : Subgroup G)
    [Group.FG D] (t : G) (adj : ∀ a ∈ D, ∀ b ∈ D, Commute a (cj b t)) : Finite D := by
  have shift_comm (a b : G) (ha : a ∈ D) (hb : b ∈ D) (i : ℕ) :
      Commute (cj a (t ^ i)) (cj b (t ^ (i + 1))) := by
    have h0 := Triangle.cj_comm (adj a ha b hb) (t ^ i)
    rwa [show cj (cj b t) (t ^ i) = cj b (t ^ (i + 1)) by rw [pow_succ']; unfold cj; group] at h0
  have comm4 (a b : G) (ha : a ∈ D) (hb : b ∈ D) : Commute a (cj b (t ^ 4)) := by
    have h4 := (shift_comm b a hb ha 4).symm
    rwa [show cj a (t ^ (4 + 1)) = a by rw [five t]; simp [cj]] at h4
  let F : G → G := fun d ↦ cj d (t ^ 2) * cj d (t ^ 3)
  have F_mul (d e : G) (hd : d ∈ D) (he : e ∈ D) : F (d * e) = F d * F e := by
    have hc : Commute (cj e (t ^ 2)) (cj d (t ^ 3)) := shift_comm e d he hd 2
    have hm2 : cj (d * e) (t ^ 2) = cj d (t ^ 2) * cj e (t ^ 2) := by unfold cj; group
    have hm3 : cj (d * e) (t ^ 3) = cj d (t ^ 3) * cj e (t ^ 3) := by unfold cj; group
    dsimp [F]
    rw [hm2, hm3, mul_assoc (cj d (t ^ 2)), ← mul_assoc (cj e (t ^ 2)), hc.eq]
    group
  have norm5 (d : G) : d * cj d t * cj d (t ^ 2) * cj d (t ^ 3) * cj d (t ^ 4) = 1 := by
    calc
      d * cj d t * cj d (t ^ 2) * cj d (t ^ 3) * cj d (t ^ 4)
          = (d * t⁻¹) ^ 5 * t ^ 5 := by
            unfold cj
            simp only [pow_succ, pow_zero, one_mul]
            group
      _ = 1 := by rw [five, five, mul_one]
  have F_act (d x : G) (hd : d ∈ D) (hx : x ∈ D) : cj x (F d) = d * x * d⁻¹ := by
    have hn := norm5 d
    have hdd1 : d * cj d t = cj d t * d := (adj d hd d hd).eq
    have hprod : d * F d = (cj d t)⁻¹ * (cj d (t ^ 4))⁻¹ := by
      have hn' : cj d t * (d * F d) * cj d (t ^ 4) = 1 := by
        dsimp [F]
        calc
          cj d t * (d * (cj d (t ^ 2) * cj d (t ^ 3))) * cj d (t ^ 4)
              = (cj d t * d) * cj d (t ^ 2) * cj d (t ^ 3) * cj d (t ^ 4) := by group
          _ = d * cj d t * cj d (t ^ 2) * cj d (t ^ 3) * cj d (t ^ 4) := by rw [← hdd1]
          _ = 1 := hn
      apply mul_inv_eq_one.mp
      calc
        (d * F d) * ((cj d t)⁻¹ * (cj d (t ^ 4))⁻¹)⁻¹
            = (cj d t)⁻¹ * (cj d t * (d * F d) * cj d (t ^ 4)) * cj d t := by group
        _ = 1 := by rw [hn']; group
    have hcx_all (y : G) (hy : y ∈ D) : Commute y (d * F d) := by
      rw [hprod]
      exact (adj y hy d hd).inv_right.mul_right (comm4 y d hy hd).inv_right
    have hconj_x : Commute (d * x * d⁻¹) (d * F d) :=
      hcx_all _ (D.mul_mem (D.mul_mem hd hx) (D.inv_mem hd))
    calc
      cj x (F d) = (d * F d)⁻¹ * ((d * x * d⁻¹) * (d * F d)) := by unfold cj; group
      _ = (d * F d)⁻¹ * ((d * F d) * (d * x * d⁻¹)) := by rw [hconj_x.eq]
      _ = d * x * d⁻¹ := by group
  have central_comm (d e x : D) : Commute (cm d.val e.val) x.val := by
    have h1 := F_act (d.val * e.val) x.val (D.mul_mem d.property e.property) x.property
    rw [F_mul d.val e.val d.property e.property] at h1
    have h2 : cj x.val (F d.val * F e.val) = e.val * (d.val * x.val * d.val⁻¹) * e.val⁻¹ := by
      calc
        cj x.val (F d.val * F e.val) = cj (cj x.val (F d.val)) (F e.val) := by unfold cj; group
        _ = cj (d.val * x.val * d.val⁻¹) (F e.val) := by rw [F_act d.val x.val d.property x.property]
        _ = e.val * (d.val * x.val * d.val⁻¹) * e.val⁻¹ :=
          F_act e.val _ e.property (D.mul_mem (D.mul_mem d.property x.property) (D.inv_mem d.property))
    have h3 : d.val * e.val * x.val * (d.val * e.val)⁻¹ =
        e.val * (d.val * x.val * d.val⁻¹) * e.val⁻¹ := h1.symm.trans h2
    have h3' : d.val * e.val * x.val =
        e.val * d.val * x.val * d.val⁻¹ * e.val⁻¹ * d.val * e.val := by
      calc
        d.val * e.val * x.val = (d.val * e.val * x.val * (d.val * e.val)⁻¹) * (d.val * e.val) := by
          group
        _ = (e.val * (d.val * x.val * d.val⁻¹) * e.val⁻¹) * (d.val * e.val) := by rw [h3]
        _ = e.val * d.val * x.val * d.val⁻¹ * e.val⁻¹ * d.val * e.val := by group
    change cm d.val e.val * x.val = x.val * cm d.val e.val
    calc
      cm d.val e.val * x.val = d.val⁻¹ * e.val⁻¹ * (d.val * e.val * x.val) := by
        unfold cm cj; group
      _ = d.val⁻¹ * e.val⁻¹ * (e.val * d.val * x.val * d.val⁻¹ * e.val⁻¹ * d.val * e.val) := by
        rw [h3']
      _ = x.val * cm d.val e.val := by unfold cm cj; group
  let Z := center D
  have hfiveD : Five D := fun u ↦ Subtype.ext (five u.val)
  have htorsD : IsMulTorsion D := torsion_of_five hfiveD
  let π := QuotientGroup.mk' Z
  have hsur : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have habQ : IsMulCommutative (D ⧸ Z) := by
    refine isMulCommutative_iff.mpr fun q₁ q₂ ↦ ?_
    obtain ⟨d, rfl⟩ := hsur q₁
    obtain ⟨e, rfl⟩ := hsur q₂
    have hmem : d⁻¹ * e⁻¹ * d * e ∈ Z := by
      apply mem_center_iff.mpr
      intro x
      apply Subtype.ext
      have hc := (central_comm d e x).symm.eq
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, cm, cj, mul_assoc] using hc
    have hzero : π (d⁻¹ * e⁻¹ * d * e) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [map_mul, map_inv] at hzero
    calc
      π d * π e = (π e * π d) * ((π d)⁻¹ * (π e)⁻¹ * π d * π e) := by group
      _ = π e * π d := by rw [hzero, mul_one]
  let cQ : CommGroup (D ⧸ Z) := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr habQ)
  have : Group.FG (D ⧸ Z) := Group.fg_of_surjective hsur
  have hfinQ : Finite (D ⧸ Z) :=
    @CommGroup.finite_of_fg_isMulTorsion (D ⧸ Z) cQ _ (IsMulTorsion.of_surjective hsur htorsD)
  have : Z.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hfinQ
  have : Group.FG Z := inferInstance
  have habZ : IsMulCommutative Z :=
    isMulCommutative_iff.mpr fun u v ↦ Subtype.ext (mem_center_iff.mp v.property u.val)
  let cZ : CommGroup Z := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr habZ)
  have hfinZ : Finite Z :=
    @CommGroup.finite_of_fg_isMulTorsion Z cZ _ (htorsD.subgroup Z)
  exact (Subgroup.finite_iff_finite_and_finiteIndex Z).mpr ⟨hfinZ, inferInstance⟩

/-- **Uniform external centralizer (`Burnside-Grid` p. 3).** In any exponent-five group `G`,
for any `a t : G`, there is a single finite-index normal subgroup `U ≤ ⟨a, t⟩` centralized by
every ambient element `w : G` that commutes with both `a` and `cj a t`. -/
theorem external_centralizer_core {G : Type} [Group G] (five : Five G) (a t : G) :
    ∃ U : Subgroup (closure ({a, t} : Set G)), U.Normal ∧ U.FiniteIndex ∧
      ∀ w : G, Commute w a → Commute w (cj a t) → ∀ u ∈ U, Commute w u.val := by
  let D_free : Subgroup Free.B :=
    closure ({cj Free.x Free.y⁻¹, Free.x, cj Free.x Free.y} : Set Free.B)
  have hbase : closure ({cj Free.x Free.y⁻¹, Free.y} : Set Free.B) = ⊤ := by
    apply top_unique
    rw [← Free.generated]
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    let L := closure ({cj Free.x Free.y⁻¹, Free.y} : Set Free.B)
    have my : Free.y ∈ L := subset_closure (by simp)
    have mb : cj Free.x Free.y⁻¹ ∈ L := subset_closure (by simp)
    refine ⟨?_, my⟩
    change Free.x ∈ L
    simpa only [cj, inv_inv, inv_mul_cancel_left, inv_mul_cancel_right, mul_inv_cancel_right,
      mul_assoc, inv_mul_cancel, mul_one] using L.mul_mem (L.mul_mem (L.inv_mem my) mb) my
  have hidx_raw := Triple.pure_index Free.five hbase
  have htriple_eq : Triple.triple (cj Free.x Free.y⁻¹) Free.y = D_free := by
    have f₁ : cj (cj Free.x Free.y⁻¹) Free.y = Free.x := by unfold cj; group
    have f₂ : cj (cj Free.x Free.y⁻¹) (Free.y ^ 2) = cj Free.x Free.y := by
      unfold cj; rw [pow_two]; group
    rw [Triple.triple, f₁, f₂]
  have : D_free.FiniteIndex := htriple_eq ▸ hidx_raw
  let N_free := D_free.normalCore
  let f := Free.lift five a t
  let H := closure ({a, t} : Set G)
  have hrange : f.range = H := Free.range_lift five a t
  let fH : Free.B →* H := f.codRestrict H (fun b ↦ hrange ▸ ⟨b, rfl⟩)
  have hsur : Function.Surjective fH := by
    intro y
    have hy : y.val ∈ f.range := hrange.symm ▸ y.property
    obtain ⟨b, hb⟩ := hy
    exact ⟨b, Subtype.ext hb⟩
  refine ⟨N_free.map fH, (inferInstance : N_free.Normal).map fH hsur,
    FiniteIndex.map_of_surjective N_free hsur, ?_⟩
  intro w hwa hwb u hu
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
  let g := Free.lift five a (t * w)
  have hagree : Set.EqOn g f (D_free : Set Free.B) := by
    apply MonoidHom.eqOn_closure
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · simp only [cj, map_mul, map_inv, show g Free.x = a from Free.lift_x _ _ _,
        show g Free.y = t * w from Free.lift_y _ _ _, show f Free.x = a from Free.lift_x _ _ _,
        show f Free.y = t from Free.lift_y _ _ _]
      calc
        (t * w)⁻¹⁻¹ * a * (t * w)⁻¹ = t * (w * a) * w⁻¹ * t⁻¹ := by group
        _ = t * (a * w) * w⁻¹ * t⁻¹ := by rw [hwa.eq]
        _ = t⁻¹⁻¹ * a * t⁻¹ := by group
    · rw [Free.lift_x, Free.lift_x]
    · simp only [cj, map_mul, map_inv, show g Free.x = a from Free.lift_x _ _ _,
        show g Free.y = t * w from Free.lift_y _ _ _, show f Free.x = a from Free.lift_x _ _ _,
        show f Free.y = t from Free.lift_y _ _ _]
      calc
        (t * w)⁻¹ * a * (t * w) = w⁻¹ * (t⁻¹ * a * t * w) := by group
        _ = w⁻¹ * (cj a t * w) := rfl
        _ = w⁻¹ * (w * cj a t) := by rw [hwb.eq]
        _ = t⁻¹ * a * t := by unfold cj; group
  have h1 : g v = f v := hagree (D_free.normalCore_le hv)
  have h2 : g (cj v Free.y⁻¹) = f (cj v Free.y⁻¹) :=
    hagree (D_free.normalCore_le ((inferInstance : N_free.Normal).conj_mem' _ hv Free.y⁻¹))
  simp only [cj, map_mul, map_inv, inv_inv, h1, show g Free.y = t * w from Free.lift_y _ _ _,
    show f Free.y = t from Free.lift_y _ _ _] at h2
  have h3 := congrArg (fun p ↦ t⁻¹ * p * t) h2
  have h4 : w * f v * w⁻¹ = f v := by
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h3
  exact mul_inv_eq_iff_eq_mul.mp h4

/-- The joint shear value `J(E, V, Z) = [E, V [E^V, Z]]`. -/
def J {G : Type*} [Group G] (E V Z : G) : G := cm E (V * cm (cj E V) Z)

theorem J_cancellation {G : Type*} [Group G] (E V Z : G) :
    E * J E V Z = cj (cj E V) (cj (cj E V) Z) := by
  unfold J cm cj
  group

theorem J_left_pow {G : Type*} [Group G] (E V Z : G) (n : ℕ) :
    J E V (cj E V ^ n * Z) = J E V Z := by
  apply mul_left_cancel (a := E)
  rw [J_cancellation, J_cancellation]
  have hp : cj (cj E V) (cj E V ^ n * Z) = cj (cj E V) Z := by
    have hc : (cj E V ^ n)⁻¹ * cj E V * (cj E V ^ n) = cj E V := by
      calc
        (cj E V ^ n)⁻¹ * cj E V * (cj E V ^ n)
            = (cj E V ^ n)⁻¹ * (cj E V * cj E V ^ n) := by group
        _ = (cj E V ^ n)⁻¹ * (cj E V ^ n * cj E V) := by
          rw [((Commute.refl (cj E V)).pow_right n).eq]
        _ = cj E V := by group
    calc
      cj (cj E V) (cj E V ^ n * Z) = Z⁻¹ * ((cj E V ^ n)⁻¹ * cj E V * cj E V ^ n) * Z := by
        unfold cj; group
      _ = cj (cj E V) Z := by rw [hc]; rfl
  rw [hp]

/-- Column `j ∈ Fin 5` of the extended joint shear grid over `Y = ⟨E^V, g⟩`. -/
def gridCol {G : Type*} [Group G] (E V g T : G) (j : Fin 5) : Set G :=
  (fun l : closure ({cj E V, g} : Set G) ↦ J E V (l.val * T * (g ^ j.val)⁻¹)) '' Set.univ

/-- **Burnside-Grid Proposition 3 (contrapositive).** If two distinct columns `j ≠ k` of
`gridCol E V g T` are finite in an exponent-five group `G`, then `Y = ⟨E^V, g⟩` is finite. -/
theorem two_columns_finite_imp_finite {G : Type} [Group G] (five : Five G) (E V g T : G)
    {j k : Fin 5} (hjk : j ≠ k) (hj : (gridCol E V g T j).Finite)
    (hk : (gridCol E V g T k).Finite) : Finite (closure ({cj E V, g} : Set G)) := by
  classical
  let P := cj E V
  let Y := closure ({P, g} : Set G)
  let pY : Y := ⟨P, subset_closure (by simp)⟩
  let gY : Y := ⟨g, subset_closure (by simp)⟩
  have fiveY : Five Y := fun u ↦ Subtype.ext (five u.val)
  have genY : closure ({pY, gY} : Set Y) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Subgroup.map_top, range_subtype]
    simp [pY, gY, Y]
  have fgY : Group.FG Y := Group.fg_iff.mpr ⟨{pY, gY}, genY, by simp⟩
  let SY : Set Y := Set.range (fun y : Y ↦ cj pY y)
  let HY : Subgroup Y := normalClosure ({pY} : Set Y)
  have hSY_norm : (closure SY).Normal := by
    refine ⟨fun u hu y ↦ ?_⟩
    induction hu using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨z, rfl⟩ := hs
      exact subset_closure ⟨z * y⁻¹, by unfold cj; group⟩
    | one => simp
    | mul a b _ _ ha hb =>
      simpa [mul_assoc] using (closure SY).mul_mem ha hb
    | inv a _ ha =>
      rw [show y * a⁻¹ * y⁻¹ = (y * a * y⁻¹)⁻¹ by group]
      exact (closure SY).inv_mem ha
  have hHY_eq : HY = closure SY := by
    apply le_antisymm
    · exact normalClosure_le_normal (Set.singleton_subset_iff.mpr (subset_closure ⟨1, by simp [cj]⟩))
    · apply (closure_le _).mpr
      rintro _ ⟨y, rfl⟩
      exact (inferInstance : HY.Normal).conj_mem' pY
        (subset_normalClosure (Set.mem_singleton pY)) y
  have hHY_idx : HY.FiniteIndex := by
    let π := QuotientGroup.mk' HY
    have hp0 : π pY = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton pY))
    have hpow : ∀ y : Y, ∃ n : ℕ, π y = π gY ^ n := by
      intro y
      have hy : y ∈ closure ({pY, gY} : Set Y) := genY ▸ mem_top y
      induction hy using Subgroup.closure_induction_left with
      | one => exact ⟨0, by simp⟩
      | mul_left z hz u _ ih =>
        obtain ⟨n, hn⟩ := ih
        rcases (by simpa using hz : z = pY ∨ z = gY) with rfl | rfl
        · exact ⟨n, by rw [map_mul, hp0, one_mul, hn]⟩
        · exact ⟨n + 1, by rw [map_mul, hn, pow_succ']⟩
      | inv_mul_cancel z hz u _ ih =>
        obtain ⟨n, hn⟩ := ih
        rcases (by simpa using hz : z = pY ∨ z = gY) with rfl | rfl
        · exact ⟨n, by rw [map_mul, map_inv, hp0, inv_one, one_mul, hn]⟩
        · refine ⟨4 + n, ?_⟩
          have hg4 : π gY ^ 4 = (π gY)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← pow_succ, ← map_pow, fiveY gY, map_one]
          rw [map_mul, map_inv, hn, pow_add, hg4]
    have hsur : Function.Surjective (fun i : Fin 5 ↦ π gY ^ i.val) := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective HY q
      obtain ⟨n, hn⟩ := hpow y
      refine ⟨⟨n % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
      dsimp only
      rw [hn]
      conv_rhs => rw [← Nat.mod_add_div n 5]
      have hg5 : π gY ^ 5 = 1 := by rw [← map_pow, fiveY gY, map_one]
      rw [pow_add, pow_mul, hg5, one_pow, mul_one]
    exact finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective _ hsur)
  have col_centralizer (r : Fin 5) (hfin : (gridCol E V g T r).Finite) :
      ((centralizer ({cj (cj P (g ^ r.val)) T⁻¹} : Set G)).comap Y.subtype).FiniteIndex := by
    let qr := cj (cj P (g ^ r.val)) T⁻¹
    let Vr : Subgroup Y := (centralizer ({qr} : Set G)).comap Y.subtype
    let Ur : Subgroup HY := Vr.comap HY.subtype
    let SH : Set HY := {h : HY | h.val ∈ SY}
    have hSH_gen : closure SH = ⊤ := by
      apply top_unique
      intro h _
      have hh : h.val ∈ closure SY := hHY_eq ▸ h.property
      suffices ∀ w : Y, (hw : w ∈ closure SY) →
          (⟨w, hHY_eq.symm ▸ hw⟩ : HY) ∈ closure SH from this h.val hh
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem s hs =>
        exact subset_closure (show (⟨s, hHY_eq.symm ▸ subset_closure hs⟩ : HY) ∈ SH from hs)
      | one => exact (closure SH).one_mem
      | mul a b _ _ iha ihb => exact (closure SH).mul_mem iha ihb
      | inv a _ iha => exact (closure SH).inv_mem iha
    have hSH_conj : ∀ s ∈ SH, ∀ h : HY, cj s h ∈ SH := by
      rintro s ⟨y, hy⟩ h
      refine ⟨y * h.val, ?_⟩
      dsimp only
      change cj pY (y * h.val) = h.val⁻¹ * s.val * h.val
      rw [← hy]
      unfold cj
      group
    let ψ : G → G := fun w ↦ cj (cj (E * w) (g ^ r.val)) T⁻¹
    let Img : Set G := (fun s : HY ↦ cj qr s.val.val) '' SH
    have hImg_sub : Img ⊆ ψ '' gridCol E V g T r := by
      rintro _ ⟨s, ⟨l, hl⟩, rfl⟩
      refine ⟨J E V (l.val * T * (g ^ r.val)⁻¹), ⟨l, Set.mem_univ l, rfl⟩, ?_⟩
      dsimp [ψ, qr]
      rw [J_cancellation]
      have hsl : s.val.val = cj P l.val := by
        have := (congrArg Subtype.val hl).symm
        simpa [cj, pY] using this
      rw [hsl]
      unfold P cj
      group
    have hImg_fin : Img.Finite := (hfin.image ψ).subset hImg_sub
    let _ : Fintype Img := hImg_fin.fintype
    let eqv : Fin (Fintype.card Img) ≃ Img := (Fintype.equivFin Img).symm
    have hchoose : ∀ i : Fin (Fintype.card Img),
        ∃ f : HY, f ∈ SH ∧ cj qr f.val.val = (eqv i).val := by
      intro i
      obtain ⟨f, hf, heq⟩ := (eqv i).property
      exact ⟨f, hf, heq⟩
    choose F hF_mem hF_eq using hchoose
    have hcov : ∀ s ∈ SH, ∃ i, s * (F i)⁻¹ ∈ Ur := by
      intro s hs
      have hm : cj qr s.val.val ∈ Img := ⟨s, hs, rfl⟩
      let i := eqv.symm ⟨cj qr s.val.val, hm⟩
      refine ⟨i, ?_⟩
      have heq : cj qr s.val.val = cj qr (F i).val.val := by
        rw [hF_eq i, Equiv.apply_symm_apply]
      apply mem_centralizer_singleton_iff.mpr
      apply Commute.symm
      change qr * (s.val.val * (F i).val.val⁻¹) = (s.val.val * (F i).val.val⁻¹) * qr
      calc
        qr * (s.val.val * (F i).val.val⁻¹)
            = s.val.val * cj qr s.val.val * (F i).val.val⁻¹ := by unfold cj; group
        _ = s.val.val * cj qr (F i).val.val * (F i).val.val⁻¹ := by rw [heq]
        _ = (s.val.val * (F i).val.val⁻¹) * qr := by unfold cj; group
    have hfiveHY : ∀ x : HY, x ^ 5 = 1 := fun x ↦ Subtype.ext (fiveY x.val)
    have hUr_idx : Ur.FiniteIndex :=
      finiteIndex_of_normal_generators (by decide) hfiveHY hSH_gen hSH_conj Ur F hF_mem hcov
    have hmap_idx : (Ur.map HY.subtype).FiniteIndex := by
      rw [finiteIndex_iff, index_map_subtype]
      exact mul_ne_zero Ur.index_ne_zero HY.index_ne_zero
    exact finiteIndex_of_le (H := Ur.map HY.subtype) (by
      rintro _ ⟨u, hu, rfl⟩
      exact hu)
  have hVj := col_centralizer j hj
  have hVk := col_centralizer k hk
  let Vj : Subgroup Y := (centralizer ({cj (cj P (g ^ j.val)) T⁻¹} : Set G)).comap Y.subtype
  let Vk : Subgroup Y := (centralizer ({cj (cj P (g ^ k.val)) T⁻¹} : Set G)).comap Y.subtype
  let V0 : Subgroup Y := Vj ⊓ Vk
  let d : ℕ := (k.val + 5 - j.val) % 5
  let Pj := cj P (g ^ j.val)
  let Pk := cj P (g ^ k.val)
  have hPk : cj Pj (g ^ d) = Pk := by
    have hmod : (j.val + d) % 5 = k.val := by
      have hj5 := j.isLt
      have hk5 := k.isLt
      dsimp [d]
      omega
    calc
      cj Pj (g ^ d) = cj P (g ^ (j.val + d)) := by unfold Pj cj; rw [pow_add]; group
      _ = cj P (g ^ ((j.val + d) % 5)) := by
        conv_lhs => rw [← Nat.mod_add_div (j.val + d) 5]
        rw [pow_add, pow_mul, five g, one_pow, mul_one]
      _ = Pk := by rw [hmod]
  have hY_eq : closure ({Pj, g ^ d} : Set G) = Y := by
    apply le_antisymm
    · apply (closure_le _).mpr
      apply Set.pair_subset_iff.mpr
      refine ⟨?_, Y.pow_mem gY.property d⟩
      exact Y.mul_mem (Y.mul_mem (Y.inv_mem (Y.pow_mem gY.property j.val)) pY.property)
        (Y.pow_mem gY.property j.val)
    · have hd_cop : ∃ r : ℕ, (d * r) % 5 = 1 := by
        have hj5 := j.isLt
        have hk5 := k.isLt
        have hne : j.val ≠ k.val := fun e ↦ hjk (Fin.ext e)
        have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by dsimp [d]; omega
        rcases hd_cases with hd1 | hd2 | hd3 | hd4
        · exact ⟨1, by omega⟩
        · exact ⟨3, by omega⟩
        · exact ⟨2, by omega⟩
        · exact ⟨4, by omega⟩
      obtain ⟨r, hr⟩ := hd_cop
      let W := closure ({Pj, g ^ d} : Set G)
      have hgd : g ^ d ∈ W := subset_closure (by simp)
      have hPj : Pj ∈ W := subset_closure (by simp)
      have hgW : g ∈ W := by
        have hpow : (g ^ d) ^ r ∈ W := W.pow_mem hgd r
        have heq : (g ^ d) ^ r = g := by
          rw [← pow_mul]
          conv_lhs => rw [← Nat.mod_add_div (d * r) 5]
          rw [pow_add, pow_mul, five g, one_pow, mul_one, hr, pow_one]
        rwa [heq] at hpow
      have hPW : P ∈ W := by
        have hc : cj Pj (g ^ j.val)⁻¹ ∈ W :=
          W.mul_mem (W.mul_mem (W.inv_mem (W.inv_mem (W.pow_mem hgW j.val))) hPj)
            (W.inv_mem (W.pow_mem hgW j.val))
        have heq : cj Pj (g ^ j.val)⁻¹ = P := by unfold Pj cj; group
        rwa [heq] at hc
      exact (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hPW, hgW⟩)
  obtain ⟨U_raw, _, hU_idx, hU_comm⟩ := external_centralizer_core five Pj (g ^ d)
  let ev : closure ({Pj, g ^ d} : Set G) ≃* Y := MulEquiv.subgroupCongr hY_eq
  let U0 : Subgroup Y := U_raw.map ev.toMonoidHom
  have hU0_idx : U0.FiniteIndex := FiniteIndex.map_of_surjective U_raw ev.surjective
  let D0 : Subgroup Y := U0 ⊓ V0
  have hD0_idx : D0.FiniteIndex := inferInstance
  have hD0_fg : Group.FG D0 := inferInstance
  let DG : Subgroup G := D0.map Y.subtype
  have hDG_fg : Group.FG DG :=
    Group.fg_of_surjective (Y.subtype.subgroupMap_surjective D0)
  have hadj : ∀ a ∈ DG, ∀ b ∈ DG, Commute a (cj b T) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨u', hu', hu_eq⟩ := mem_map.mp hu.1
    have hcomm_j : Commute (cj Pj T⁻¹) v.val :=
      (mem_centralizer_singleton_iff.mp (show v.val ∈ centralizer {cj Pj T⁻¹} from hv.2.1)).symm
    have hcomm_k : Commute (cj Pk T⁻¹) v.val :=
      (mem_centralizer_singleton_iff.mp (show v.val ∈ centralizer {cj Pk T⁻¹} from hv.2.2)).symm
    have hw_j : Commute (cj v.val T) Pj := by
      have h := Triangle.cj_comm hcomm_j.symm T
      rwa [show cj (cj Pj T⁻¹) T = Pj by unfold cj; group] at h
    have hw_k : Commute (cj v.val T) (cj Pj (g ^ d)) := by
      rw [hPk]
      have h := Triangle.cj_comm hcomm_k.symm T
      rwa [show cj (cj Pk T⁻¹) T = Pk by unfold cj; group] at h
    have hc := (hU_comm (cj v.val T) hw_j hw_k u' hu').symm
    have hval : u'.val = u.val := congrArg Subtype.val hu_eq
    rwa [hval] at hc
  have hfinDG : Finite DG := commuting_translate_finite five DG T hadj
  have hfinD0 : Finite D0 :=
    Finite.of_injective (Y.subtype.subgroupMap D0) (fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : DG ↦ z.val) hab)))
  exact (Subgroup.finite_iff_finite_and_finiteIndex D0).mpr ⟨hfinD0, hD0_idx⟩

/-- **Burnside-Grid Proposition 3.** If `Y = ⟨E^V, g⟩` is infinite in an exponent-five group `G`,
at least four of the five grid columns `gridCol E V g T j` (`j ∈ Fin 5`) are infinite. -/
theorem four_columns_infinite {G : Type} [Group G] (five : Five G) (E V g T : G)
    (hinf : ¬ Finite (closure ({cj E V, g} : Set G))) :
    ∃ S : Finset (Fin 5), 4 ≤ S.card ∧ ∀ j ∈ S, (gridCol E V g T j).Infinite := by
  classical
  let good := Finset.univ.filter (fun j : Fin 5 ↦ (gridCol E V g T j).Infinite)
  let bad := Finset.univ.filter (fun j : Fin 5 ↦ ¬ (gridCol E V g T j).Infinite)
  have hbad_le : bad.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro j hj k hk
    by_contra hne
    have hfj : (gridCol E V g T j).Finite :=
      Set.not_infinite.mp (Finset.mem_filter.mp hj).2
    have hfk : (gridCol E V g T k).Finite :=
      Set.not_infinite.mp (Finset.mem_filter.mp hk).2
    exact hinf (two_columns_finite_imp_finite five E V g T hne hfj hfk)
  have hdisj : Disjoint good bad :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
  have hunion : good ∪ bad = Finset.univ := by
    ext j
    simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsum : good.card + bad.card = 5 := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this
    simpa using this.symm
  exact ⟨good, by omega, fun j hj ↦ (Finset.mem_filter.mp hj).2⟩

end ColumnDichotomy

section ResidualDichotomy

/-- For any surjective homomorphism out of a group whose finite residual has finite index,
the image of the finite residual is the exact finite residual of the target. -/
theorem map_K_eq_K {G Q : Type*} [Group G] [Group Q] [(K G).FiniteIndex] (π : G →* Q)
    (hsur : Function.Surjective π) : (K G).map π = K Q ∧ (K Q).FiniteIndex := by
  have hidx_map : ((K G).map π).FiniteIndex := FiniteIndex.map_of_surjective (K G) hsur
  have heq : (K G).map π = K Q := by
    apply le_antisymm
    · intro q hq
      apply mem_K_iff.mpr
      intro H hH
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hq
      exact K_le (H.comap π) hk
    · exact K_le ((K G).map π)
  exact ⟨heq, heq ▸ hidx_map⟩

/-- If the normal closure of `a` has finite index in a finitely generated exponent-five group `G`
with `[(K G).FiniteIndex]`, then the commutators `[a, k]` (`k ∈ K G`) generate `K G`. -/
theorem K_eq_differences_of_finiteIndex {G : Type} [Group G] [Group.FG G] [(K G).FiniteIndex]
    (five : Five G) (a : G) (ha : (normalClosure ({a} : Set G)).FiniteIndex) :
    closure ((fun k : K G ↦ cm a k.val) '' Set.univ) = K G := by
  let L := closure ((fun k : K G ↦ cm a k.val) '' Set.univ)
  have hL_le : L ≤ K G := by
    apply (closure_le _).mpr
    rintro _ ⟨k, _, rfl⟩
    dsimp only
    rw [show cm a k.val = (a⁻¹ * k.val⁻¹ * a) * k.val by unfold cm cj; group]
    exact (K G).mul_mem ((inferInstance : (K G).Normal).conj_mem' _ (inv_mem k.property) a)
      k.property
  apply le_antisymm hL_le
  by_contra hnot
  have hne : L.subgroupOf (K G) ≠ ⊤ := mt subgroupOf_eq_top.mp hnot
  have : Group.FG (K G) := inferInstance
  have hnorm_sub : (L.subgroupOf (K G)).Normal := by
    refine ⟨fun u hu t ↦ ?_⟩
    let φ := (MulAut.conj t.val).toMonoidHom
    have hle : L ≤ L.comap φ := by
      apply (closure_le _).mpr
      rintro _ ⟨k, _, rfl⟩
      dsimp only
      change t.val * cm a k.val * t.val⁻¹ ∈ L
      rw [show t.val * cm a k.val * t.val⁻¹ =
          (cm a t.val⁻¹)⁻¹ * cm a (k.val * t.val⁻¹) by unfold cm cj; group]
      exact L.mul_mem (L.inv_mem (subset_closure ⟨t⁻¹, Set.mem_univ _, rfl⟩))
        (subset_closure ⟨k * t⁻¹, Set.mem_univ _, rfl⟩)
    exact hle hu
  obtain ⟨M, hm, hLM⟩ := JI.maximal_extension (L.subgroupOf (K G)) hnorm_sub hne
  obtain ⟨D, hd, _, hcond⟩ := JI.extension five hm
  have := hd.1
  have : Group.IsPerfect (K G) := perfect five
  let U := M.map (K G).subtype
  have : U.Normal := maximal_normal_lifts five _ _ hm.1 hm.2.1 hm.2.2
  have haD : a ∈ D := by
    suffices closure ({a} : Set G) ≤ D from this (subset_closure (Set.mem_singleton a))
    apply (hcond _).mpr
    let q := QuotientGroup.mk' U
    have hker : q.ker = U := QuotientGroup.ker_mk' U
    change ⁅closure ({a} : Set G), K G⁆ ≤ U
    rw [← hker, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator,
      Subgroup.commutator_eq_bot_iff_le_centralizer, map_le_iff_le_comap]
    apply (closure_le _).mpr
    apply Set.singleton_subset_iff.mpr
    apply mem_centralizer_iff.mpr
    rintro _ ⟨k, hk, rfl⟩
    have hcmL : cm a k ∈ L := subset_closure ⟨⟨k, hk⟩, Set.mem_univ _, rfl⟩
    have hcmU : cm a k ∈ U := mem_map.mpr ⟨⟨cm a k, hL_le hcmL⟩, hLM hcmL, rfl⟩
    have hq1 : q (cm a k) = 1 := (QuotientGroup.eq_one_iff _).mpr hcmU
    apply cm_eq_one_iff.mp
    simpa only [cm, cj, map_inv, map_mul] using hq1
  have hncD : normalClosure ({a} : Set G) ≤ D :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr haD)
  exact hd.2.1 (finiteIndex_of_le (H := normalClosure ({a} : Set G)) hncD)

/-- Residual coset conjugates `S_{a, T} = {a^(e T) | e ∈ K G}`. -/
def S_T {G : Type*} [Group G] (a T : G) : Set G :=
  (fun k : K G ↦ cj a (k.val * T)) '' Set.univ

/-- **Burnside-Grid Theorem 9 (Part 1).** Whenever `(normalClosure {a}).FiniteIndex`,
`⟨S_{a, T}⟩ = ⟨a^T, K G⟩`. -/
theorem S_T_closure {G : Type} [Group G] [Group.FG G] [(K G).FiniteIndex] (five : Five G)
    (a T : G) (ha : (normalClosure ({a} : Set G)).FiniteIndex) :
    closure (S_T a T) = closure (insert (cj a T) (K G : Set G)) := by
  let H := closure (S_T a T)
  have haT : cj a T ∈ H :=
    subset_closure ⟨1, Set.mem_univ _, by simp [cj]⟩
  apply le_antisymm
  · apply (closure_le _).mpr
    rintro _ ⟨k, _, rfl⟩
    dsimp only
    have hk' : T⁻¹ * k.val * T ∈ K G :=
      (inferInstance : (K G).Normal).conj_mem' k.val k.property T
    have h1 : cj a T ∈ closure (insert (cj a T) (K G : Set G)) :=
      subset_closure (Set.mem_insert _ _)
    have h2 : T⁻¹ * k.val * T ∈ closure (insert (cj a T) (K G : Set G)) :=
      subset_closure (Set.mem_insert_of_mem _ hk')
    have heq : cj a (k.val * T) = (T⁻¹ * k.val * T)⁻¹ * cj a T * (T⁻¹ * k.val * T) := by
      unfold cj; group
    rw [heq]
    exact mul_mem (mul_mem (inv_mem h2) h1) h2
  · apply (closure_le _).mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hk
    · exact haT
    · have hkT : T * z * T⁻¹ ∈ K G :=
        (inferInstance : (K G).Normal).conj_mem z hk T
      have hdiff := K_eq_differences_of_finiteIndex five a ha
      have hmem : T * z * T⁻¹ ∈ closure ((fun k : K G ↦ cm a k.val) '' Set.univ) :=
        hdiff.symm ▸ hkT
      have hconj_in : ∀ w ∈ closure ((fun k : K G ↦ cm a k.val) '' Set.univ), cj w T ∈ H := by
        intro w hw
        induction hw using Subgroup.closure_induction with
        | mem s hs =>
          obtain ⟨k, _, rfl⟩ := hs
          dsimp only
          have heq : cj (cm a k.val) T = (cj a T)⁻¹ * cj a (k.val * T) := by
            unfold cm cj; group
          rw [heq]
          exact H.mul_mem (H.inv_mem haT) (subset_closure ⟨k, Set.mem_univ _, rfl⟩)
        | one => simp [cj]
        | mul u v _ _ hu hv =>
          rw [show cj (u * v) T = cj u T * cj v T by unfold cj; group]
          exact H.mul_mem hu hv
        | inv u _ hu =>
          rw [show cj u⁻¹ T = (cj u T)⁻¹ by unfold cj; group]
          exact H.inv_mem hu
      have hz_eq : cj (T * z * T⁻¹) T = z := by unfold cj; group
      exact hz_eq ▸ hconj_in (T * z * T⁻¹) hmem

/-- **Burnside-Grid Theorem 9 (Part 2).** One residual-coset conjugacy class detects `C_G(K G)`:
`{b^s | s ∈ S_{a, T}}` is finite iff `b ∈ C G` (`[b, K G] = 1`) iff `{b^s | s ∈ S_{a, T}}` is a
singleton `{b^(a^T)}`. -/
theorem orbit_dichotomy_on_S_T {G : Type} [Group G] [Group.FG G] [(K G).FiniteIndex]
    (five : Five G) (a T b : G) (ha : (normalClosure ({a} : Set G)).FiniteIndex) :
    (((fun s ↦ cj b s) '' S_T a T).Finite ↔ b ∈ C G) ∧
      (b ∈ C G ↔ (fun s ↦ cj b s) '' S_T a T = {cj b (cj a T)}) := by
  classical
  have hcl := S_T_closure five a T ha
  have hsing_of_C (hbC : b ∈ C G) : (fun s ↦ cj b s) '' S_T a T = {cj b (cj a T)} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨k, _, rfl⟩, rfl⟩
      dsimp only
      have he : T⁻¹ * (k.val⁻¹ * (a * k.val * a⁻¹)) * T ∈ K G :=
        (inferInstance : (K G).Normal).conj_mem' _
          ((K G).mul_mem (inv_mem k.property)
            ((inferInstance : (K G).Normal).conj_mem k.val k.property a)) T
      have hcomm := mem_centralizer_iff.mp hbC _ he
      apply Set.mem_singleton_iff.mpr
      have hsplit : cj a (k.val * T) = (T⁻¹ * (k.val⁻¹ * (a * k.val * a⁻¹)) * T) * cj a T := by
        unfold cj; group
      rw [hsplit]
      calc
        cj b ((T⁻¹ * (k.val⁻¹ * (a * k.val * a⁻¹)) * T) * cj a T)
            = (cj a T)⁻¹ * (T⁻¹ * (k.val⁻¹ * (a * k.val * a⁻¹)) * T)⁻¹ *
                (b * (T⁻¹ * (k.val⁻¹ * (a * k.val * a⁻¹)) * T)) * cj a T := by unfold cj; group
        _ = cj b (cj a T) := by rw [← hcomm]; unfold cj; group
    · exact Set.singleton_subset_iff.mpr
        ⟨cj a T, ⟨1, Set.mem_univ _, by simp [cj]⟩, rfl⟩
  have hC_of_fin (hfin : ((fun s ↦ cj b s) '' S_T a T).Finite) : b ∈ C G := by
    let HT := closure (S_T a T)
    let S_HT : Set HT := {x : HT | x.val ∈ S_T a T}
    have hgen : closure S_HT = ⊤ := by
      apply top_unique
      intro x _
      suffices ∀ w : G, (hw : w ∈ HT) → (⟨w, hw⟩ : HT) ∈ closure S_HT from this x.val x.property
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem s hs => exact subset_closure (show (⟨s, subset_closure hs⟩ : HT) ∈ S_HT from hs)
      | one => exact (closure S_HT).one_mem
      | mul u v _ _ hu hv => exact (closure S_HT).mul_mem hu hv
      | inv u _ hu => exact (closure S_HT).inv_mem hu
    have hS_conj_G : ∀ s ∈ S_T a T, ∀ h ∈ HT, cj s h ∈ S_T a T := by
      intro s hs h hh
      have hh' : h ∈ closure (insert (cj a T) (K G : Set G)) := by
        change h ∈ closure (S_T a T) at hh
        rwa [hcl] at hh
      clear hh
      induction hh' using Subgroup.closure_induction_left generalizing s with
      | one => simpa [cj] using hs
      | mul_left z hz u _ ih =>
        rcases Set.mem_insert_iff.mp hz with rfl | hzK
        · obtain ⟨k, _, rfl⟩ := hs
          have hstep : cj (cj a (k.val * T)) (cj a T) ∈ S_T a T := by
            have hk' : a⁻¹ * k.val * a ∈ K G :=
              (inferInstance : (K G).Normal).conj_mem' k.val k.property a
            refine ⟨⟨a⁻¹ * k.val * a, hk'⟩, Set.mem_univ _, ?_⟩
            dsimp; unfold cj; group
          rw [show cj (cj a (k.val * T)) (cj a T * u) =
              cj (cj (cj a (k.val * T)) (cj a T)) u by unfold cj; group]
          exact ih _ hstep
        · obtain ⟨k, _, rfl⟩ := hs
          have hstep : cj (cj a (k.val * T)) z ∈ S_T a T := by
            have hk' : k.val * (T * z * T⁻¹) ∈ K G :=
              (K G).mul_mem k.property ((inferInstance : (K G).Normal).conj_mem z hzK T)
            refine ⟨⟨k.val * (T * z * T⁻¹), hk'⟩, Set.mem_univ _, ?_⟩
            dsimp; unfold cj; group
          rw [show cj (cj a (k.val * T)) (z * u) = cj (cj (cj a (k.val * T)) z) u by
            unfold cj; group]
          exact ih _ hstep
      | inv_mul_cancel z hz u _ ih =>
        have hz4 : z⁻¹ = z ^ 4 :=
          (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact five z)).symm
        have hstep_pow : ∀ (n : ℕ) (s₀ : G), s₀ ∈ S_T a T → cj s₀ (z ^ n) ∈ S_T a T := by
          intro n
          induction n with
          | zero => intro s₀ hs₀; simpa [cj] using hs₀
          | succ n ihn =>
            intro s₀ hs₀
            rw [pow_succ, show cj s₀ (z ^ n * z) = cj (cj s₀ (z ^ n)) z by unfold cj; group]
            rcases Set.mem_insert_iff.mp hz with rfl | hzK
            · obtain ⟨k, _, hk_eq⟩ := ihn s₀ hs₀
              dsimp only at hk_eq
              rw [← hk_eq]
              have hk' : a⁻¹ * k.val * a ∈ K G :=
                (inferInstance : (K G).Normal).conj_mem' k.val k.property a
              refine ⟨⟨a⁻¹ * k.val * a, hk'⟩, Set.mem_univ _, ?_⟩
              dsimp; unfold cj; group
            · obtain ⟨k, _, hk_eq⟩ := ihn s₀ hs₀
              dsimp only at hk_eq
              rw [← hk_eq]
              have hk' : k.val * (T * z * T⁻¹) ∈ K G :=
                (K G).mul_mem k.property ((inferInstance : (K G).Normal).conj_mem z hzK T)
              refine ⟨⟨k.val * (T * z * T⁻¹), hk'⟩, Set.mem_univ _, ?_⟩
              dsimp; unfold cj; group
        rw [show cj s (z⁻¹ * u) = cj (cj s z⁻¹) u by unfold cj; group, hz4]
        exact ih _ (hstep_pow 4 s hs)
    have hconj : ∀ s ∈ S_HT, ∀ h : HT, cj s h ∈ S_HT :=
      fun s hs h ↦ hS_conj_G s.val hs h.val h.property
    let U : Subgroup HT := (centralizer ({b} : Set G)).comap HT.subtype
    let Img : Set G := (fun s : HT ↦ cj b s.val) '' S_HT
    have hImg_fin : Img.Finite := hfin.subset (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s.val, hs, rfl⟩)
    let _ : Fintype Img := hImg_fin.fintype
    let eqv : Fin (Fintype.card Img) ≃ Img := (Fintype.equivFin Img).symm
    have hchoose : ∀ i : Fin (Fintype.card Img),
        ∃ f : HT, f ∈ S_HT ∧ cj b f.val = (eqv i).val := by
      intro i
      obtain ⟨f, hf, heq⟩ := (eqv i).property
      exact ⟨f, hf, heq⟩
    choose F hFS hFeq using hchoose
    have hcov : ∀ s ∈ S_HT, ∃ i, s * (F i)⁻¹ ∈ U := by
      intro s hs
      let i := eqv.symm ⟨cj b s.val, ⟨s, hs, rfl⟩⟩
      refine ⟨i, ?_⟩
      have heq : cj b s.val = cj b (F i).val := by
        rw [hFeq i, Equiv.apply_symm_apply]
      apply mem_centralizer_singleton_iff.mpr
      apply Commute.symm
      change b * (s.val * (F i).val⁻¹) = (s.val * (F i).val⁻¹) * b
      calc
        b * (s.val * (F i).val⁻¹) = s.val * cj b s.val * (F i).val⁻¹ := by unfold cj; group
        _ = s.val * cj b (F i).val * (F i).val⁻¹ := by rw [heq]
        _ = (s.val * (F i).val⁻¹) * b := by unfold cj; group
    have hU_idx : U.FiniteIndex :=
      finiteIndex_of_normal_generators (by decide) (fun x : HT ↦ Subtype.ext (five x.val))
        hgen hconj U F hFS hcov
    have hK_le_HT : K G ≤ HT := by
      change K G ≤ closure (S_T a T)
      rw [hcl]
      exact (Set.subset_insert (cj a T) (K G : Set G)).trans subset_closure
    let UK : Subgroup (K G) := (centralizer ({b} : Set G)).comap (K G).subtype
    let inc : K G →* HT := inclusion hK_le_HT
    have hUK_eq : UK = U.comap inc := rfl
    have hUK_idx : UK.FiniteIndex := by
      rw [hUK_eq]
      infer_instance
    have hUK_top : UK = ⊤ := finiteIndex_eq_top UK
    apply mem_centralizer_iff.mpr
    intro k hk
    have hmem : (⟨k, hk⟩ : K G) ∈ UK := hUK_top ▸ mem_top _
    exact (mem_centralizer_singleton_iff.mp hmem).eq
  exact ⟨⟨hC_of_fin, fun hbC ↦ hsing_of_C hbC ▸ Set.finite_singleton _⟩,
    ⟨hsing_of_C, fun hsing ↦ hC_of_fin (hsing ▸ Set.finite_singleton _)⟩⟩

/-- Setting `b = a` in Theorem 9 characterizes finiteness of `G` from any single element `a`
whose normal closure has finite index. -/
theorem finite_iff_self_orbit_finite {G : Type} [Group G] [Group.FG G] [(K G).FiniteIndex]
    (five : Five G) (a T : G) (ha : (normalClosure ({a} : Set G)).FiniteIndex) :
    Finite G ↔ ((fun s ↦ cj a s) '' S_T a T).Finite := by
  refine ⟨fun _ ↦ Set.toFinite _, fun hfin ↦ ?_⟩
  have haC : a ∈ C G := (orbit_dichotomy_on_S_T five a T a ha).1.mp hfin
  have hnc : normalClosure ({a} : Set G) ≤ C G :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr haC)
  have : (C G).FiniteIndex := finiteIndex_of_le (H := normalClosure ({a} : Set G)) hnc
  have hKC : K G ≤ C G := K_le (C G)
  have : Group.IsPerfect (K G) := perfect five
  have heq : ⁅K G, K G⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr hKC
  rw [Subgroup.commutator_eq_self] at heq
  exact finite_iff_K_eq_bot.mpr heq

end ResidualDichotomy

section MarkedApplications

private theorem rise {G : Type*} [Group G] (five : Five G) {u v : G}
    (fin : Finite (closure ({v, cm u v} : Set G))) :
    Finite (closure ({v, u} : Set G)) := by
  apply (Single.adjacent five v u).mp
  have hv : v ∈ closure ({v, cm u v} : Set G) := subset_closure (by simp)
  have hc : cm u v ∈ closure ({v, cm u v} : Set G) := subset_closure (by simp)
  have eq : cj v u = v * (cm u v)⁻¹ := by unfold cm cj; group
  have le : closure ({v, cj v u} : Set G) ≤ closure ({v, cm u v} : Set G) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hv, by rw [eq]; exact mul_mem hv (inv_mem hc)⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

/-- Marked triple subgroup `M = ⟨x, x^y, x^(y^2)⟩`. -/
def markedM {G : Type*} [Group G] (x y : G) : Subgroup G :=
  closure ({x, cj x y, cj x (y ^ 2)} : Set G)

/-- Sheared first operand `E₁ = (d^s)^h` of `Burnside-Grid` p. 1. -/
def markedE₁ {G : Type*} [Group G] (x y : G) : G :=
  let u := x
  let v := cj x y
  let s := cj x (y ^ 2)
  let h := cm s v
  let d := u * v * u⁻¹ * v⁻¹
  cj (cj d s) h

/-- Sheared second operand `V₁ = (E⁻¹ (c⁻¹)^s)^h` of `Burnside-Grid` p. 1. -/
def markedV₁ {G : Type*} [Group G] (x y : G) : G :=
  let u := x
  let v := cj x y
  let s := cj x (y ^ 2)
  let h := cm s v
  let d := u * v * u⁻¹ * v⁻¹
  let c := u * d * u⁻¹
  let E := cj d s
  cj (E⁻¹ * cj c⁻¹ s) h

/-- Marked conjugate `P = E₁^(V₁) = d^z` (`z = c⁻¹ s h`) of `Burnside-Grid` p. 1. -/
def markedP {G : Type*} [Group G] (x y : G) : G :=
  cj (markedE₁ x y) (markedV₁ x y)

/-- Iterated bracket `g_n = [b, ₙ P]` (`b = x^z`) of `Burnside-Grid` p. 4. -/
def gIter {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 =>
    let u := x
    let v := cj x y
    let s := cj x (y ^ 2)
    let h := cm s v
    let d := u * v * u⁻¹ * v⁻¹
    let c := u * d * u⁻¹
    cj x (c⁻¹ * s * h)
  | n + 1 => cm (gIter x y n) (markedP x y)

private theorem marked_d_eq {G : Type*} [Group G] (five : Five G) (x y : G) :
    x * cj x y * x⁻¹ * (cj x y)⁻¹ = cj (cm (cm y x) x) (x ^ 3) := by
  have hx3 : x ^ 3 = (x⁻¹) ^ 2 := by
    apply mul_inv_eq_one.mp
    calc
      x ^ 3 * ((x⁻¹) ^ 2)⁻¹ = x ^ 3 * x ^ 2 := by simp [pow_two]
      _ = x ^ 5 := (pow_add x 3 2).symm
      _ = 1 := five x
  rw [hx3]
  unfold cm cj
  simp only [pow_two]
  group

private theorem markedP_eq {G : Type*} [Group G] (five : Five G) (x y : G) :
    let u := x
    let v := cj x y
    let s := cj x (y ^ 2)
    let h := cm s v
    let d := u * v * u⁻¹ * v⁻¹
    let c := u * d * u⁻¹
    markedP x y = cj (cm (cm y x) x) (x ^ 3 * (c⁻¹ * s * h)) := by
  intro u v s h d c
  have hd : d = cj (cm (cm y x) x) (x ^ 3) := marked_d_eq five x y
  unfold markedP markedE₁ markedV₁
  dsimp only
  have hEV : cj (cj (cj d s) h) (cj ((cj d s)⁻¹ * cj c⁻¹ s) h) = cj d (c⁻¹ * s * h) := by
    unfold cj; group
  rw [hEV, hd]
  unfold cj; group

theorem marked_pair_finite_iff {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) (n : ℕ) :
    Finite (closure ({markedP x y, gIter x y n} : Set G)) ↔ Finite G := by
  refine ⟨fun hfin ↦ ?_, fun _ ↦ Subtype.finite⟩
  have hdesc : ∀ m : ℕ, Finite (closure ({markedP x y, gIter x y m} : Set G)) →
      Finite (closure ({markedP x y, gIter x y 0} : Set G)) := by
    intro m
    induction m with
    | zero => exact id
    | succ m ihm => exact fun hm ↦ ihm (rise five hm)
  have h0 := hdesc n hfin
  let u := x
  let v := cj x y
  let s := cj x (y ^ 2)
  let h := cm s v
  let d := u * v * u⁻¹ * v⁻¹
  let c := u * d * u⁻¹
  let z := c⁻¹ * s * h
  have hP : markedP x y = cj (cm (cm y x) x) (x ^ 3 * z) := markedP_eq five x y
  have hb : gIter x y 0 = cj x z := rfl
  let α := (MulAut.conj (x ^ 3 * z)).toMonoidHom
  have hαP : α (markedP x y) = cm (cm y x) x := by
    rw [hP]
    change (x ^ 3 * z) * cj (cm (cm y x) x) (x ^ 3 * z) * (x ^ 3 * z)⁻¹ = cm (cm y x) x
    unfold cj; group
  have hαb : α (gIter x y 0) = x := by
    rw [hb]
    change (x ^ 3 * z) * cj x z * (x ^ 3 * z)⁻¹ = x
    unfold cj
    simp only [pow_succ, pow_zero, one_mul]
    group
  have hfm := Finite.of_surjective _
    (α.subgroupMap_surjective (closure ({markedP x y, gIter x y 0} : Set G)))
  rw [MonoidHom.map_closure, Set.image_pair, hαP, hαb, Set.pair_comm] at hfm
  have hxy : Finite (closure ({x, y} : Set G)) := rise five (rise (u := cm y x) five hfm)
  rw [gen] at hxy
  exact Finite.of_surjective (⊤ : Subgroup G).subtype (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

theorem markedP_normalClosure_finiteIndex {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) :
    (normalClosure ({markedP x y} : Set G)).FiniteIndex := by
  let N := normalClosure ({markedP x y} : Set G)
  let π := QuotientGroup.mk' N
  have hsur : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hfiveQ : Five (G ⧸ N) := five_of_surjective five π hsur
  have hgenQ : closure ({π x, π y} : Set (G ⧸ N)) = ⊤ := generated_of_surjective gen π hsur
  have hPQ : markedP (π x) (π y) = 1 := by
    have hmap : π (markedP x y) = markedP (π x) (π y) := by
      simp only [markedP, markedE₁, markedV₁, cm, cj, map_mul, map_inv, map_pow]
    rw [← hmap]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have hfinPair : Finite (closure ({markedP (π x) (π y), gIter (π x) (π y) 1} : Set (G ⧸ N))) := by
    have hg1 : gIter (π x) (π y) 1 = 1 := by
      change cm (gIter (π x) (π y) 0) (markedP (π x) (π y)) = 1
      rw [hPQ]
      simp [cm, cj]
    rw [hPQ, hg1, Set.pair_eq_singleton, closure_singleton_one]
    infer_instance
  exact finiteIndex_iff_finite_quotient.mpr
    ((marked_pair_finite_iff hfiveQ hgenQ 1).mp hfinPair)

theorem gen_normalClosure_finiteIndex {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) :
    (normalClosure ({x} : Set G)).FiniteIndex := by
  let N := normalClosure ({x} : Set G)
  let π := QuotientGroup.mk' N
  have hsur : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hgenQ : closure ({π x, π y} : Set (G ⧸ N)) = ⊤ := generated_of_surjective gen π hsur
  have hx0 : π x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton x))
  have hpow : ∀ q : G ⧸ N, ∃ n : ℕ, q = π y ^ n := by
    intro q
    have hq : q ∈ closure ({π x, π y} : Set (G ⧸ N)) := hgenQ ▸ mem_top q
    induction hq using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp⟩
    | mul_left z hz u _ ih =>
      obtain ⟨n, rfl⟩ := ih
      rcases (by simpa using hz : z = π x ∨ z = π y) with rfl | rfl
      · exact ⟨n, by rw [hx0, one_mul]⟩
      · exact ⟨n + 1, (pow_succ' _ _).symm⟩
    | inv_mul_cancel z hz u _ ih =>
      obtain ⟨n, rfl⟩ := ih
      rcases (by simpa using hz : z = π x ∨ z = π y) with rfl | rfl
      · exact ⟨n, by rw [hx0, inv_one, one_mul]⟩
      · refine ⟨4 + n, ?_⟩
        have hy4 : π y ^ 4 = (π y)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ← map_pow, five y, map_one])
        rw [pow_add, hy4]
  have hsur5 : Function.Surjective (fun i : Fin 5 ↦ π y ^ i.val) := by
    intro q
    obtain ⟨n, rfl⟩ := hpow q
    refine ⟨⟨n % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    dsimp only
    conv_rhs => rw [← Nat.mod_add_div n 5]
    have hy5 : π y ^ 5 = 1 := by rw [← map_pow, five y, map_one]
    rw [pow_add, pow_mul, hy5, one_pow, mul_one]
  exact finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective _ hsur5)

private theorem lcs_conj_mem {G : Type*} [Group G] (M : Subgroup G) :
    ∀ (r : ℕ) {u m : G}, u ∈ M.lowerCentralSeries r → m ∈ M →
      m⁻¹ * u * m ∈ M.lowerCentralSeries r
  | 0, _, _, hu, hm => M.mul_mem (M.mul_mem (M.inv_mem hm) hu) hm
  | r + 1, u, m, hu, hm => by
    rw [lowerCentralSeries_succ] at hu ⊢
    let φ := (MulAut.conj m⁻¹).toMonoidHom
    have hle : ⁅M.lowerCentralSeries r, M⁆ ≤ (⁅M.lowerCentralSeries r, M⁆).comap φ := by
      apply commutator_le.mpr
      intro a ha b hb
      rw [mem_comap]
      change m⁻¹ * (a * b * a⁻¹ * b⁻¹) * (m⁻¹)⁻¹ ∈ ⁅M.lowerCentralSeries r, M⁆
      rw [inv_inv]
      have heq : m⁻¹ * (a * b * a⁻¹ * b⁻¹) * m =
          (m⁻¹ * a * m) * (m⁻¹ * b * m) * (m⁻¹ * a * m)⁻¹ * (m⁻¹ * b * m)⁻¹ := by group
      rw [heq]
      exact commutator_mem_commutator (lcs_conj_mem M r ha hm)
        (M.mul_mem (M.mul_mem (M.inv_mem hm) hb) hm)
    have hmem : m⁻¹ * u * (m⁻¹)⁻¹ ∈ ⁅M.lowerCentralSeries r, M⁆ := hle hu
    rwa [inv_inv] at hmem

private theorem lcs_cm_mem {G : Type*} [Group G] (M : Subgroup G) (r : ℕ) {a b : G}
    (ha : a ∈ M.lowerCentralSeries r) (hb : b ∈ M) :
    cm a b ∈ M.lowerCentralSeries (r + 1) := by
  rw [lowerCentralSeries_succ]
  have heq : cm a b = a⁻¹ * b⁻¹ * (a⁻¹)⁻¹ * (b⁻¹)⁻¹ := by unfold cm cj; group
  rw [heq]
  exact commutator_mem_commutator ((M.lowerCentralSeries r).inv_mem ha) (M.inv_mem hb)

/-- **Arbitrary-depth lower-central-series variation (`Burnside-Grid` p. 4 corollary).**
Without assuming the restricted Burnside bound, if `G = ⟨x, y⟩` has exponent dividing five and is
infinite, then for every `T ∈ M = ⟨x, x^y, x^(y^2)⟩` and every depth `r : ℕ`, `J` takes infinitely
many values on `(M.lowerCentralSeries r) * T`. -/
theorem infinite_on_lcs_M {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) (hinf : ¬ Finite G) (r : ℕ) {T : G}
    (hTM : T ∈ markedM x y) :
    ((fun e : (markedM x y).lowerCentralSeries r ↦
      J (markedE₁ x y) (markedV₁ x y) (e.val * T)) '' Set.univ).Infinite := by
  let M := markedM x y
  let Nr := M.lowerCentralSeries r
  have hu : x ∈ M := subset_closure (by simp)
  have hv : cj x y ∈ M := subset_closure (by simp)
  have hs : cj x (y ^ 2) ∈ M := subset_closure (by simp)
  have hh : cm (cj x (y ^ 2)) (cj x y) ∈ M :=
    M.mul_mem (M.inv_mem hs) (M.mul_mem (M.mul_mem (M.inv_mem hv) hs) hv)
  have hd : x * cj x y * x⁻¹ * (cj x y)⁻¹ ∈ M :=
    M.mul_mem (M.mul_mem (M.mul_mem hu hv) (M.inv_mem hu)) (M.inv_mem hv)
  have hc : x * (x * cj x y * x⁻¹ * (cj x y)⁻¹) * x⁻¹ ∈ M :=
    M.mul_mem (M.mul_mem hu hd) (M.inv_mem hu)
  have hE1 : markedE₁ x y ∈ M := by
    unfold markedE₁; dsimp only
    exact M.mul_mem (M.mul_mem (M.inv_mem hh)
      (M.mul_mem (M.mul_mem (M.inv_mem hs) hd) hs)) hh
  have hV1 : markedV₁ x y ∈ M := by
    unfold markedV₁; dsimp only
    exact M.mul_mem (M.mul_mem (M.inv_mem hh)
      (M.mul_mem (M.inv_mem (M.mul_mem (M.mul_mem (M.inv_mem hs) hd) hs))
        (M.mul_mem (M.mul_mem (M.inv_mem hs) (M.inv_mem hc)) hs))) hh
  have hPM : markedP x y ∈ M := M.mul_mem (M.mul_mem (M.inv_mem hV1) hE1) hV1
  have hbM : gIter x y 0 ∈ M := by
    unfold gIter; dsimp only
    have hz : (x * (x * cj x y * x⁻¹ * (cj x y)⁻¹) * x⁻¹)⁻¹ * cj x (y ^ 2) *
        cm (cj x (y ^ 2)) (cj x y) ∈ M :=
      M.mul_mem (M.mul_mem (M.inv_mem hc) hs) hh
    exact M.mul_mem (M.mul_mem (M.inv_mem hz) hu) hz
  have hg_lcs : ∀ m : ℕ, gIter x y m ∈ M.lowerCentralSeries m := by
    intro m
    induction m with
    | zero => simpa only [lowerCentralSeries_zero] using hbM
    | succ m ihm => exact lcs_cm_mem M m ihm hPM
  have hgr : gIter x y r ∈ Nr := hg_lcs r
  have hY_inf : ¬ Finite (closure ({markedP x y, gIter x y r} : Set G)) :=
    fun hf ↦ hinf ((marked_pair_finite_iff five gen r).mp hf)
  obtain ⟨S, hScard, hSinf⟩ :=
    four_columns_infinite five (markedE₁ x y) (markedV₁ x y) (gIter x y r) T hY_inf
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hjS⟩ := hne
  refine (hSinf j hjS).mono ?_
  rintro _ ⟨l, _, rfl⟩
  dsimp only
  have hl_form : ∀ w ∈ closure ({markedP x y, gIter x y r} : Set G),
      ∃ n : ℕ, ∃ e ∈ Nr, w = markedP x y ^ n * e := by
    intro w hw
    induction hw using Subgroup.closure_induction_left with
    | one => exact ⟨0, 1, Nr.one_mem, by simp⟩
    | mul_left z hz u _ ih =>
      obtain ⟨n, e, he, rfl⟩ := ih
      rcases (by simpa using hz : z = markedP x y ∨ z = gIter x y r) with rfl | rfl
      · exact ⟨n + 1, e, he, by rw [pow_succ', mul_assoc]⟩
      · have hshift : (markedP x y ^ n)⁻¹ * gIter x y r * (markedP x y ^ n) ∈ Nr :=
          lcs_conj_mem M r hgr (M.pow_mem hPM n)
        refine ⟨n, ((markedP x y ^ n)⁻¹ * gIter x y r * (markedP x y ^ n)) * e,
          Nr.mul_mem hshift he, by group⟩
    | inv_mul_cancel z hz u _ ih =>
      obtain ⟨n, e, he, rfl⟩ := ih
      rcases (by simpa using hz : z = markedP x y ∨ z = gIter x y r) with rfl | rfl
      · have hP4 : (markedP x y)⁻¹ = markedP x y ^ 4 :=
          (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact five _)).symm
        exact ⟨4 + n, e, he, by rw [hP4, pow_add, mul_assoc]⟩
      · have hshift : (markedP x y ^ n)⁻¹ * (gIter x y r)⁻¹ * (markedP x y ^ n) ∈ Nr :=
          lcs_conj_mem M r (Nr.inv_mem hgr) (M.pow_mem hPM n)
        refine ⟨n, ((markedP x y ^ n)⁻¹ * (gIter x y r)⁻¹ * (markedP x y ^ n)) * e,
          Nr.mul_mem hshift he, by group⟩
  obtain ⟨n, e, he, hl_eq⟩ := hl_form l.val l.property
  have hT_shift : T * (gIter x y r ^ j.val)⁻¹ * T⁻¹ ∈ Nr := by
    have hinvT : (T⁻¹)⁻¹ = T := inv_inv T
    have hc := lcs_conj_mem M r (Nr.inv_mem (Nr.pow_mem hgr j.val)) (M.inv_mem hTM)
    rwa [hinvT] at hc
  refine ⟨⟨e * (T * (gIter x y r ^ j.val)⁻¹ * T⁻¹), Nr.mul_mem he hT_shift⟩, Set.mem_univ _, ?_⟩
  dsimp only
  have harg : l.val * T * (gIter x y r ^ j.val)⁻¹ =
      markedP x y ^ n * ((e * (T * (gIter x y r ^ j.val)⁻¹ * T⁻¹)) * T) := by
    rw [hl_eq]; group
  rw [harg]
  exact (J_left_pow (markedE₁ x y) (markedV₁ x y) _ n).symm

/-- **Burnside-Grid Theorem 1 (general marked form).** Under `[(K G).FiniteIndex]`, for every
`T : G`, `G` is finite iff `J` has finite range on `(K G) * T`. -/
theorem finite_iff_J_coset_finite {G : Type} [Group G] [(K G).FiniteIndex] (five : Five G)
    {x y : G} (gen : closure ({x, y} : Set G) = ⊤) (T : G) :
    Finite G ↔
      ((fun k : K G ↦ J (markedE₁ x y) (markedV₁ x y) (k.val * T)) '' Set.univ).Finite := by
  have : Group.FG G := Group.fg_iff.mpr ⟨{x, y}, gen, by simp⟩
  have hP_idx := markedP_normalClosure_finiteIndex five gen
  rw [finite_iff_self_orbit_finite five (markedP x y) T hP_idx]
  constructor
  · intro hfin
    apply (hfin.image (fun w ↦ (markedE₁ x y)⁻¹ * w)).subset
    rintro _ ⟨k, _, rfl⟩
    dsimp only
    refine ⟨cj (markedP x y) (cj (markedP x y) (k.val * T)),
      ⟨cj (markedP x y) (k.val * T), ⟨k, Set.mem_univ _, rfl⟩, rfl⟩, ?_⟩
    dsimp only
    have hcan := J_cancellation (markedE₁ x y) (markedV₁ x y) (k.val * T)
    change (markedE₁ x y)⁻¹ * cj (markedP x y) (cj (markedP x y) (k.val * T)) =
      J (markedE₁ x y) (markedV₁ x y) (k.val * T)
    unfold markedP
    rw [← hcan, inv_mul_cancel_left]
  · intro hfin
    apply (hfin.image (fun w ↦ markedE₁ x y * w)).subset
    rintro _ ⟨_, ⟨k, _, rfl⟩, rfl⟩
    dsimp only
    refine ⟨J (markedE₁ x y) (markedV₁ x y) (k.val * T), ⟨k, Set.mem_univ _, rfl⟩, ?_⟩
    dsimp only
    exact J_cancellation (markedE₁ x y) (markedV₁ x y) (k.val * T)

/-- **Burnside-Grid Theorem 1 (singleton vs infinite dichotomy).** For every `T : G`,
either `G` is finite and `J((K G) T) = {J(T)}`, or `G` is infinite and `J((K G) T)` is infinite. -/
theorem J_coset_dichotomy {G : Type} [Group G] [(K G).FiniteIndex] (five : Five G)
    {x y : G} (gen : closure ({x, y} : Set G) = ⊤) (T : G) :
    (Finite G ∧
      ((fun k : K G ↦ J (markedE₁ x y) (markedV₁ x y) (k.val * T)) '' Set.univ) =
        {J (markedE₁ x y) (markedV₁ x y) T}) ∨
    (¬ Finite G ∧
      ((fun k : K G ↦ J (markedE₁ x y) (markedV₁ x y) (k.val * T)) '' Set.univ).Infinite) := by
  by_cases hfin : Finite G
  · left
    refine ⟨hfin, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨k, _, rfl⟩
      dsimp only
      have hk1 : k.val = 1 := mem_bot.mp ((finite_iff_K_eq_bot.mp hfin) ▸ k.property)
      rw [hk1, one_mul]
      exact Set.mem_singleton _
    · exact Set.singleton_subset_iff.mpr ⟨1, Set.mem_univ _, by simp⟩
  · right
    refine ⟨hfin, fun hf ↦ hfin ((finite_iff_J_coset_finite five gen T).mpr hf)⟩

/-- Unconditional specialization of Theorem 1 to `B(2,5) = Free.B`. -/
theorem free_J_coset_dichotomy (T : Free.B) :
    (Finite Free.B ∧
      ((fun k : K Free.B ↦
        J (markedE₁ Free.x Free.y) (markedV₁ Free.x Free.y) (k.val * T)) '' Set.univ) =
        {J (markedE₁ Free.x Free.y) (markedV₁ Free.x Free.y) T}) ∨
    (¬ Finite Free.B ∧
      ((fun k : K Free.B ↦
        J (markedE₁ Free.x Free.y) (markedV₁ Free.x Free.y) (k.val * T)) '' Set.univ).Infinite) := by
  have := (PC.residual_bound_of_step PC.step Free.five Free.generated).1
  exact J_coset_dichotomy Free.five Free.generated T

/-- **7-letter generator dichotomy.** Replacing `P` by the single generator `x` gives the
7-letter residual-coset finiteness test `|{x^(x^(k T)) : k ∈ K G}| < ∞ ↔ Finite G`. -/
theorem finite_iff_gen_coset_finite {G : Type} [Group G] [(K G).FiniteIndex] (five : Five G)
    {x y : G} (gen : closure ({x, y} : Set G) = ⊤) (T : G) :
    Finite G ↔ ((fun k : K G ↦ cj x (cj x (k.val * T))) '' Set.univ).Finite := by
  have : Group.FG G := Group.fg_iff.mpr ⟨{x, y}, gen, by simp⟩
  have hx_idx := gen_normalClosure_finiteIndex five gen
  rw [finite_iff_self_orbit_finite five x T hx_idx]
  have heq : ((fun s ↦ cj x s) '' S_T x T) =
      ((fun k : K G ↦ cj x (cj x (k.val * T))) '' Set.univ) := by
    ext z
    simp [S_T]
  rw [heq]

/-- Normalized residual output `D_T(k) = J(T)⁻¹ * J(k * T) ∈ K G`. -/
def normJ {G : Type*} [Group G] (E V T : G) (k : K G) : K G :=
  ⟨(J E V T)⁻¹ * J E V (k.val * T), by
    let π := QuotientGroup.mk' (K G)
    apply (QuotientGroup.eq_one_iff _).mp
    change π ((J E V T)⁻¹ * J E V (k.val * T)) = 1
    have hk0 : π k.val = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
    have hmap : ∀ Z : G, π (J E V Z) = J (π E) (π V) (π Z) := by
      intro Z; simp only [J, cm, cj, map_mul, map_inv]
    rw [map_mul, map_inv, hmap, hmap, map_mul, hk0, one_mul, inv_mul_cancel]⟩

/-- **Burnside-Grid Theorem 8.** For every proper normal subgroup `N` of `K G` and every `T : G`,
the image of `normJ (markedE₁ x y) (markedV₁ x y) T` in `(K G) ⧸ N` is infinite. -/
theorem infinite_normalized_quotient {G : Type} [Group G] [(K G).FiniteIndex] (five : Five G)
    {x y : G} (gen : closure ({x, y} : Set G) = ⊤) (T : G) (N : Subgroup (K G)) [N.Normal]
    (hproper : N ≠ ⊤) :
    (Set.range (fun k : K G ↦
      (QuotientGroup.mk' N (normJ (markedE₁ x y) (markedV₁ x y) T k)))).Infinite := by
  have : Group.FG G := Group.fg_iff.mpr ⟨{x, y}, gen, by simp⟩
  have : Group.FG (K G) := inferInstance
  obtain ⟨M, hm, hNM⟩ := JI.maximal_extension N inferInstance hproper
  obtain ⟨D, hd, hDM, _⟩ := JI.extension five hm
  have := hd.1
  let π := QuotientGroup.mk' D
  have hsur : Function.Surjective π := QuotientGroup.mk'_surjective D
  have hKQ := map_K_eq_K π hsur
  have : (K (G ⧸ D)).FiniteIndex := hKQ.2
  have hinfQ : ¬ Finite (G ⧸ D) := fun hf ↦ hd.2.1 (finiteIndex_iff_finite_quotient.mpr hf)
  have hfiveQ : Five (G ⧸ D) := five_of_surjective five π hsur
  have hgenQ : closure ({π x, π y} : Set (G ⧸ D)) = ⊤ := generated_of_surjective gen π hsur
  have hJ_inf :
      ((fun k' : K (G ⧸ D) ↦
        J (markedE₁ (π x) (π y)) (markedV₁ (π x) (π y)) (k'.val * π T)) '' Set.univ).Infinite :=
    fun hf ↦ hinfQ ((finite_iff_J_coset_finite hfiveQ hgenQ (π T)).mpr hf)
  intro hfinN
  apply hJ_inf
  have hwell : ∀ u v : K G, QuotientGroup.mk' N u = QuotientGroup.mk' N v →
      π u.val = π v.val := by
    intro u v huv
    have hmemN : u⁻¹ * v ∈ N := QuotientGroup.eq.mp huv
    have hmemM : u⁻¹ * v ∈ M := hNM hmemN
    have hmemD : (u⁻¹ * v).val ∈ D := by
      rw [← hDM] at hmemM
      exact hmemM
    exact QuotientGroup.eq.mpr hmemD
  let liftMap : (K G ⧸ N) → (G ⧸ D) :=
    Quotient.lift (fun u : K G ↦ π (J (markedE₁ x y) (markedV₁ x y) T * u.val)) (by
      intro u v huv
      have hq : QuotientGroup.mk' N u = QuotientGroup.mk' N v := Quotient.sound huv
      change π (J (markedE₁ x y) (markedV₁ x y) T * u.val) =
        π (J (markedE₁ x y) (markedV₁ x y) T * v.val)
      rw [map_mul, map_mul, hwell u v hq])
  apply (hfinN.image liftMap).subset
  rintro _ ⟨k', _, rfl⟩
  dsimp only
  have hk'_map : k'.val ∈ (K G).map π := hKQ.1.symm ▸ k'.property
  obtain ⟨k, hk, hπk⟩ := mem_map.mp hk'_map
  refine ⟨QuotientGroup.mk' N (normJ (markedE₁ x y) (markedV₁ x y) T ⟨k, hk⟩),
    ⟨⟨k, hk⟩, rfl⟩, ?_⟩
  change π (J (markedE₁ x y) (markedV₁ x y) T *
      ((J (markedE₁ x y) (markedV₁ x y) T)⁻¹ * J (markedE₁ x y) (markedV₁ x y) (k * T))) =
    J (markedE₁ (π x) (π y)) (markedV₁ (π x) (π y)) (k'.val * π T)
  rw [mul_inv_cancel_left, ← hπk]
  simp only [J, markedE₁, markedV₁, cm, cj, map_mul, map_inv, map_pow]

/-- **Burnside-Grid p. 9 Two-Ratio Internal Normal Generation (`g₃ = [b, P, P, P]`).**
Under `(⊤ : Subgroup G).lowerCentralSeries 12 ≤ K G`, for every `T : G`, the two adjacent grid
ratios `J(T)⁻¹ * J(g₃ * T)` and `J(T * g₃⁻¹)⁻¹ * J(g₃ * T * g₃⁻¹)` lie in `K G` and normally
generate `K G` inside `K G`. -/
theorem two_ratios_generate_K {G : Type} [Group G] [(K G).FiniteIndex] (five : Five G)
    {x y : G} (gen : closure ({x, y} : Set G) = ⊤)
    (hK12 : (⊤ : Subgroup G).lowerCentralSeries 12 ≤ K G) (T : G) :
    ∃ (hr₀ : (J (markedE₁ x y) (markedV₁ x y) T)⁻¹ *
          J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * T) ∈ K G)
      (hr₁ : (J (markedE₁ x y) (markedV₁ x y) (T * (gIter x y 3)⁻¹))⁻¹ *
          J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * T * (gIter x y 3)⁻¹) ∈ K G),
      normalClosure ({⟨_, hr₀⟩, ⟨_, hr₁⟩} : Set (K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨{x, y}, gen, by simp⟩
  have : Group.FG (K G) := inferInstance
  have hP_at2 : Depth.At 2 (markedP x y) := by
    have hq : Depth.At 2 (cm (cm y x) x) :=
      (((Depth.at_zero y).bracket (Depth.at_zero x)).bracket (Depth.at_zero x)).reindex rfl
    have hconj : ∀ (a z : G), Depth.At 2 a → Depth.At 2 (cj a z) := by
      intro a z ha
      exact ((⊤ : Subgroup G).lowerCentralSeries_normal 2).conj_mem' a ha z
    have := markedP_eq five x y
    dsimp only at this
    rw [this]
    exact hconj _ _ hq
  have hg3_at9 : Depth.At 9 (gIter x y 3) := by
    have hg1 : Depth.At 3 (gIter x y 1) :=
      ((Depth.at_zero (gIter x y 0)).bracket hP_at2).reindex rfl
    have hg2 : Depth.At 6 (gIter x y 2) := (hg1.bracket hP_at2).reindex rfl
    exact (hg2.bracket hP_at2).reindex rfl
  have hcm_mem : cm (markedP x y) (gIter x y 3) ∈ K G :=
    hK12 ((hP_at2.bracket hg3_at9).reindex (j := 12) rfl)
  have hratio_mem : ∀ Z : G,
      (J (markedE₁ x y) (markedV₁ x y) Z)⁻¹ *
        J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * Z) ∈ K G := by
    intro Z
    let π := QuotientGroup.mk' (K G)
    apply (QuotientGroup.eq_one_iff _).mp
    change π ((J (markedE₁ x y) (markedV₁ x y) Z)⁻¹ *
      J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * Z)) = 1
    have hcm0 : π (cm (markedP x y) (gIter x y 3)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hcm_mem
    have hPg : π (cj (markedP x y) (gIter x y 3)) = π (markedP x y) := by
      have : (π (markedP x y))⁻¹ * π (cj (markedP x y) (gIter x y 3)) = 1 := by
        simpa only [cm, map_mul, map_inv] using hcm0
      exact (inv_mul_eq_one.mp this).symm
    have hJeq : π (J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * Z)) =
        π (J (markedE₁ x y) (markedV₁ x y) Z) := by
      apply mul_left_cancel (a := π (markedE₁ x y))
      have hc1 := congrArg π (J_cancellation (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * Z))
      have hc2 := congrArg π (J_cancellation (markedE₁ x y) (markedV₁ x y) Z)
      rw [map_mul] at hc1 hc2
      rw [hc1, hc2]
      change π (cj (markedP x y) (cj (markedP x y) (gIter x y 3 * Z))) =
        π (cj (markedP x y) (cj (markedP x y) Z))
      rw [show cj (markedP x y) (gIter x y 3 * Z) = cj (cj (markedP x y) (gIter x y 3)) Z by
        unfold cj; group]
      simp only [cj, map_mul, map_inv] at hPg ⊢
      rw [hPg]
    rw [map_mul, map_inv, hJeq, inv_mul_cancel]
  have hr₀ := hratio_mem T
  have hr₁ : (J (markedE₁ x y) (markedV₁ x y) (T * (gIter x y 3)⁻¹))⁻¹ *
      J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * T * (gIter x y 3)⁻¹) ∈ K G := by
    have h := hratio_mem (T * (gIter x y 3)⁻¹)
    rwa [← mul_assoc (gIter x y 3) T] at h
  refine ⟨hr₀, hr₁, ?_⟩
  by_contra hnot
  let L := normalClosure ({⟨_, hr₀⟩, ⟨_, hr₁⟩} : Set (K G))
  obtain ⟨M, hm, hLM⟩ := JI.maximal_extension L inferInstance hnot
  obtain ⟨D, hd, hDM, _⟩ := JI.extension five hm
  have := hd.1
  let π := QuotientGroup.mk' D
  have hsur : Function.Surjective π := QuotientGroup.mk'_surjective D
  have hr0_D : (J (markedE₁ x y) (markedV₁ x y) T)⁻¹ *
      J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * T) ∈ D := by
    have hm0 : (⟨_, hr₀⟩ : K G) ∈ M := hLM (subset_normalClosure (by simp))
    rw [← hDM] at hm0
    exact hm0
  have hr1_D : (J (markedE₁ x y) (markedV₁ x y) (T * (gIter x y 3)⁻¹))⁻¹ *
      J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * T * (gIter x y 3)⁻¹) ∈ D := by
    have hm1 : (⟨_, hr₁⟩ : K G) ∈ M := hLM (subset_normalClosure (by simp))
    rw [← hDM] at hm1
    exact hm1
  have heq0 : J (markedE₁ (π x) (π y)) (markedV₁ (π x) (π y)) (gIter (π x) (π y) 3 * π T) =
      J (markedE₁ (π x) (π y)) (markedV₁ (π x) (π y)) (π T) := by
    have h0 : π ((J (markedE₁ x y) (markedV₁ x y) T)⁻¹ *
        J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * T)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hr0_D
    rw [map_mul, map_inv] at h0
    have h1 := (inv_mul_eq_one.mp h0).symm
    have hmJ : ∀ Z : G, π (J (markedE₁ x y) (markedV₁ x y) Z) =
        J (markedE₁ (π x) (π y)) (markedV₁ (π x) (π y)) (π Z) := by
      intro Z; simp only [J, markedE₁, markedV₁, cm, cj, map_mul, map_inv, map_pow]
    have hmg : π (gIter x y 3) = gIter (π x) (π y) 3 := by
      simp only [gIter, markedP, markedE₁, markedV₁, cm, cj, map_mul, map_inv, map_pow]
    rw [hmJ, hmJ, map_mul, hmg] at h1
    exact h1
  have heq1 : J (markedE₁ (π x) (π y)) (markedV₁ (π x) (π y))
        (gIter (π x) (π y) 3 * π T * (gIter (π x) (π y) 3)⁻¹) =
      J (markedE₁ (π x) (π y)) (markedV₁ (π x) (π y)) (π T * (gIter (π x) (π y) 3)⁻¹) := by
    have h0 : π ((J (markedE₁ x y) (markedV₁ x y) (T * (gIter x y 3)⁻¹))⁻¹ *
        J (markedE₁ x y) (markedV₁ x y) (gIter x y 3 * T * (gIter x y 3)⁻¹)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hr1_D
    rw [map_mul, map_inv] at h0
    have h1 := (inv_mul_eq_one.mp h0).symm
    have hmJ : ∀ Z : G, π (J (markedE₁ x y) (markedV₁ x y) Z) =
        J (markedE₁ (π x) (π y)) (markedV₁ (π x) (π y)) (π Z) := by
      intro Z; simp only [J, markedE₁, markedV₁, cm, cj, map_mul, map_inv, map_pow]
    have hmg : π (gIter x y 3) = gIter (π x) (π y) 3 := by
      simp only [gIter, markedP, markedE₁, markedV₁, cm, cj, map_mul, map_inv, map_pow]
    rw [hmJ, hmJ, map_mul, map_mul, map_mul, map_inv, hmg] at h1
    exact h1
  let E' := markedE₁ (π x) (π y)
  let V' := markedV₁ (π x) (π y)
  let P' := cj E' V'
  let g' := gIter (π x) (π y) 3
  let r' := cj P' g' * P'⁻¹
  have hcomp : ∀ g₀ Z₀ h₀ : G ⧸ D,
      J E' V' (g₀ * Z₀ * h₀⁻¹) = J E' V' (Z₀ * h₀⁻¹) →
        Commute (cj (cj P' g₀ * P'⁻¹) Z₀) (cj P' h₀) := by
    intro g₀ Z₀ h₀ he
    have hJ : E' * J E' V' (g₀ * Z₀ * h₀⁻¹) = E' * J E' V' (Z₀ * h₀⁻¹) := congrArg (E' * ·) he
    rw [J_cancellation, J_cancellation] at hJ
    let a₀ := cj P' (g₀ * Z₀ * h₀⁻¹)
    let b₀ := cj P' (Z₀ * h₀⁻¹)
    have hab : Commute (a₀ * b₀⁻¹) P' := by
      change (a₀ * b₀⁻¹) * P' = P' * (a₀ * b₀⁻¹)
      calc
        (a₀ * b₀⁻¹) * P' = a₀ * cj P' b₀ * b₀⁻¹ := by unfold cj; group
        _ = a₀ * cj P' a₀ * b₀⁻¹ := by rw [← hJ]
        _ = P' * (a₀ * b₀⁻¹) := by unfold cj; group
    have he_ab : a₀ * b₀⁻¹ = cj (cj (cj P' g₀ * P'⁻¹) Z₀) h₀⁻¹ := by
      unfold a₀ b₀ P' cj; group
    rw [he_ab] at hab
    have hq := Triangle.cj_comm hab h₀
    rwa [show ∀ w : G ⧸ D, cj (cj w h₀⁻¹) h₀ = w by intro w; unfold cj; group] at hq
  have hfiveQ : Five (G ⧸ D) := five_of_surjective five π hsur
  have hgenQ : closure ({π x, π y} : Set (G ⧸ D)) = ⊤ := generated_of_surjective gen π hsur
  have hc0 : Commute (cj r' (π T)) P' := by
    have h := hcomp g' (π T) 1 (by simpa using heq0)
    rwa [show cj P' (1 : G ⧸ D) = P' by simp [cj]] at h
  have hc1 : Commute (cj r' (π T)) (cj P' g') := hcomp g' (π T) g' heq1
  have hcr : Commute (cj r' (π T)) r' := hc1.mul_right hc0.inv_right
  have hfin_rP := ShiftCentralizer.finite hfiveQ r' P' (π T) hc0 hcr
  have hfin_Pg : Finite (closure ({P', g'} : Set (G ⧸ D))) := by
    apply (Single.adjacent hfiveQ P' g').mp
    have hp : P' ∈ closure ({r', P'} : Set (G ⧸ D)) := subset_closure (by simp)
    have hr : r' ∈ closure ({r', P'} : Set (G ⧸ D)) := subset_closure (by simp)
    have hle : closure ({P', cj P' g'} : Set (G ⧸ D)) ≤ closure ({r', P'} : Set (G ⧸ D)) :=
      (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hp, by
        have hm := mul_mem hr hp
        rwa [show r' * P' = cj P' g' from inv_mul_cancel_right _ _] at hm⟩)
    exact Finite.of_injective _ (Subgroup.inclusion_injective hle)
  have hfinQ : Finite (G ⧸ D) := (marked_pair_finite_iff hfiveQ hgenQ 3).mp hfin_Pg
  exact hd.2.1 (finiteIndex_iff_finite_quotient.mpr hfinQ)

/-- **14-letter core word `A'`-orbit criterion.** Let `A = ⟨x, [y, x]⟩`, `q = [[y, x], x]`,
`d = q^(x^3)`, `c = q^(x^2)`, and `w = d⁻¹ c d c⁻¹` (`[d, c⁻¹]`, length 14 on `{x, x^y}`).
In any two-generator exponent-five group `G = ⟨x, y⟩`, `G` is finite iff the `A'`-conjugacy
orbit `{w^u : u ∈ [A, A]}` is finite (reducing the 46-commutation `F`-test to 6 commutations). -/
theorem finite_iff_core_derived_orbit_finite {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) :
    let p := cm y x
    let q := cm p x
    let d := cj q (x ^ 3)
    let c := cj q (x ^ 2)
    let w := d⁻¹ * c * d * c⁻¹
    let A := closure ({x, p} : Set G)
    Finite G ↔ ((fun u : commutator A ↦ cj w u.val.val) '' Set.univ).Finite := by
  intro p q d c w A
  refine ⟨fun _ ↦ Set.toFinite _, fun hfin ↦ ?_⟩
  classical
  let xA : A := ⟨x, subset_closure (by simp)⟩
  let pA : A := ⟨p, subset_closure (by simp)⟩
  let qA : A := cm pA xA
  let dA : A := cj qA (xA ^ 3)
  let cA : A := cj qA (xA ^ 2)
  let wA : A := dA⁻¹ * cA * dA * cA⁻¹
  let A' : Subgroup A := commutator A
  have hA'_norm : A'.Normal := inferInstance
  have hq_mem : qA ∈ A' := by
    change cm pA xA ∈ ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆
    have heq : cm pA xA = pA⁻¹ * xA⁻¹ * (pA⁻¹)⁻¹ * (xA⁻¹)⁻¹ := by unfold cm cj; group
    rw [heq]
    exact commutator_mem_commutator (mem_top pA⁻¹) (mem_top xA⁻¹)
  have hd_mem : dA ∈ A' := hA'_norm.conj_mem' qA hq_mem (xA ^ 3)
  have hc_mem : cA ∈ A' := hA'_norm.conj_mem' qA hq_mem (xA ^ 2)
  have hw_mem : wA ∈ A' :=
    A'.mul_mem (A'.mul_mem (A'.mul_mem (A'.inv_mem hd_mem) hc_mem) hd_mem) (A'.inv_mem hc_mem)
  have hfiveA : Five A := fun a ↦ Subtype.ext (five a.val)
  have hgenA : closure ({xA, pA} : Set A) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Subgroup.map_top, range_subtype]
    simp [xA, pA, A]
  have hfgA : Group.FG A := Group.fg_iff.mpr ⟨{xA, pA}, hgenA, by simp⟩
  let πA := QuotientGroup.mk' A'
  have hsurA : Function.Surjective πA := QuotientGroup.mk'_surjective A'
  have habA : IsMulCommutative (A ⧸ A') := by
    refine isMulCommutative_iff.mpr fun z₁ z₂ ↦ ?_
    obtain ⟨a₁, rfl⟩ := hsurA z₁
    obtain ⟨a₂, rfl⟩ := hsurA z₂
    have hm : a₁⁻¹ * a₂⁻¹ * a₁ * a₂ ∈ A' := by
      have heq : a₁⁻¹ * a₂⁻¹ * a₁ * a₂ = a₁⁻¹ * a₂⁻¹ * (a₁⁻¹)⁻¹ * (a₂⁻¹)⁻¹ := by group
      rw [heq]
      exact commutator_mem_commutator (mem_top a₁⁻¹) (mem_top a₂⁻¹)
    have hz : πA (a₁⁻¹ * a₂⁻¹ * a₁ * a₂) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    simp only [map_mul, map_inv] at hz
    calc
      πA a₁ * πA a₂ = (πA a₂ * πA a₁) * ((πA a₁)⁻¹ * (πA a₂)⁻¹ * πA a₁ * πA a₂) := by group
      _ = πA a₂ * πA a₁ := by rw [hz, mul_one]
  let cAb : CommGroup (A ⧸ A') := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr habA)
  have : Group.FG (A ⧸ A') := Group.fg_of_surjective hsurA
  have hfin_ab : Finite (A ⧸ A') :=
    @CommGroup.finite_of_fg_isMulTorsion (A ⧸ A') cAb _
      (IsMulTorsion.of_surjective hsurA (torsion_of_five hfiveA))
  have hA'_idx : A'.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hfin_ab
  let Cw_sub : Subgroup A' := (centralizer ({wA} : Set A)).comap A'.subtype
  have hCw_sub_idx : Cw_sub.FiniteIndex := by
    let orb := (fun u : A' ↦ cj w u.val.val) '' Set.univ
    let _ : Fintype orb := hfin.fintype
    apply finiteIndex_iff_finite_quotient.mpr
    refine Finite.of_injective (fun t : A' ⧸ Cw_sub ↦
      (⟨cj w (Quotient.out t).val.val⁻¹, ⟨(Quotient.out t)⁻¹, Set.mem_univ _, rfl⟩⟩ : orb)) ?_
    intro t₁ t₂ heq
    have hw_eq : cj w (Quotient.out t₁).val.val⁻¹ = cj w (Quotient.out t₂).val.val⁻¹ :=
      congrArg Subtype.val heq
    have hmem : (Quotient.out t₁)⁻¹ * Quotient.out t₂ ∈ Cw_sub := by
      apply mem_centralizer_singleton_iff.mpr
      apply Commute.symm
      apply Subtype.ext
      change w * ((Quotient.out t₁).val.val⁻¹ * (Quotient.out t₂).val.val) =
        ((Quotient.out t₁).val.val⁻¹ * (Quotient.out t₂).val.val) * w
      calc
        w * ((Quotient.out t₁).val.val⁻¹ * (Quotient.out t₂).val.val)
            = (Quotient.out t₁).val.val⁻¹ * cj w (Quotient.out t₁).val.val⁻¹ *
                (Quotient.out t₂).val.val := by unfold cj; group
        _ = (Quotient.out t₁).val.val⁻¹ * cj w (Quotient.out t₂).val.val⁻¹ *
                (Quotient.out t₂).val.val := by rw [hw_eq]
        _ = ((Quotient.out t₁).val.val⁻¹ * (Quotient.out t₂).val.val) * w := by unfold cj; group
    simpa only [Quotient.out_eq] using QuotientGroup.eq.mpr hmem
  have hCw_map_idx : (Cw_sub.map A'.subtype).FiniteIndex := by
    rw [finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero Cw_sub.index_ne_zero hA'_idx.index_ne_zero
  have hCw_A_idx : (centralizer ({wA} : Set A)).FiniteIndex :=
    finiteIndex_of_le (H := Cw_sub.map A'.subtype) (by
      rintro _ ⟨u, hu, rfl⟩
      exact hu)
  obtain ⟨N_A, hN_norm, hN_fin, hwN⟩ := FC.in_finite_normal hfiveA wA
  let πN := QuotientGroup.mk' N_A
  have hsurN : Function.Surjective πN := QuotientGroup.mk'_surjective N_A
  have hfiveQN : Five (A ⧸ N_A) := five_of_surjective hfiveA πN hsurN
  let xN := πN xA
  let pN := πN pA
  let qN := cm pN xN
  let dN := cj qN (xN ^ 3)
  let cN := cj qN (xN ^ 2)
  have hwN_zero : dN⁻¹ * cN * dN * cN⁻¹ = 1 := by
    have hmap_w : πN wA = dN⁻¹ * cN * dN * cN⁻¹ := by
      simp only [wA, dA, cA, qA, dN, cN, qN, xN, pN, cm, cj, map_mul, map_inv, map_pow]
    rw [← hmap_w]
    exact (QuotientGroup.eq_one_iff _).mpr hwN
  have hcomm_cd : Commute cN dN := by
    change cN * dN = dN * cN
    calc
      cN * dN = dN * (dN⁻¹ * cN * dN * cN⁻¹) * cN := by group
      _ = dN * 1 * cN := by rw [hwN_zero]
      _ = dN * cN := by group
  have hd_eq_cx : dN = cj cN xN := by
    unfold dN cN cj
    rw [pow_succ xN 2]
    group
  have hfin_cx : Finite (closure ({cN, xN} : Set (A ⧸ N_A))) :=
    Fibonacci.finite_pair hfiveQN (hd_eq_cx ▸ hcomm_cd)
  have hfin_qx : Finite (closure ({qN, xN} : Set (A ⧸ N_A))) := by
    let α := (MulAut.conj (xN ^ 2)).toMonoidHom
    have hαc : α cN = qN := by
      change xN ^ 2 * cj qN (xN ^ 2) * (xN ^ 2)⁻¹ = qN
      unfold cj; group
    have hαx : α xN = xN := by
      change xN ^ 2 * xN * (xN ^ 2)⁻¹ = xN
      group
    have hfm := Finite.of_surjective _
      (α.subgroupMap_surjective (closure ({cN, xN} : Set (A ⧸ N_A))))
    rwa [MonoidHom.map_closure, Set.image_pair, hαc, hαx] at hfm
  have hfin_xp : Finite (closure ({xN, pN} : Set (A ⧸ N_A))) := by
    rw [Set.pair_comm qN xN] at hfin_qx
    exact rise hfiveQN hfin_qx
  have hgenQN : closure ({xN, pN} : Set (A ⧸ N_A)) = ⊤ := generated_of_surjective hgenA πN hsurN
  rw [hgenQN] at hfin_xp
  have hfinQN : Finite (A ⧸ N_A) :=
    Finite.of_surjective (⊤ : Subgroup (A ⧸ N_A)).subtype (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)
  have hNA_idx : N_A.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hfinQN
  have hfinA : Finite A := (Subgroup.finite_iff_finite_and_finiteIndex N_A).mpr ⟨hN_fin, hNA_idx⟩
  have hfin_xy : Finite (closure ({x, y} : Set G)) := rise five hfinA
  rw [gen] at hfin_xy
  exact Finite.of_surjective (⊤ : Subgroup G).subtype (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

end MarkedApplications

section RangeCriteria

private theorem local_closure_of_conj {G : Type} [Group G] {K₁ K₂ K₃ : Subgroup G}
    (hK1 : LF.Local K₁)
    (hnorm12 : ∀ u ∈ K₁, ∀ v ∈ K₂, cj u v ∈ K₁)
    (hnorm23 : ∀ u ∈ K₂, ∀ v ∈ K₃, cj u v ∈ K₂)
    {a : G} (ha1 : a ∈ K₁) (hgen2 : K₂ = closure ((cj a) '' (K₃ : Set G))) :
    LF.Local K₂ := by
  have hmem_rad : ∀ v ∈ K₃, ∀ hv : cj a v ∈ K₂, (⟨cj a v, hv⟩ : K₂) ∈ LF.radical K₂ := by
    intro v hv3 hav2
    let Sv : Subgroup K₂ :=
      { carrier := {x : K₂ | cj x.val v⁻¹ ∈ K₁}
        one_mem' := by simp [cj]
        mul_mem' := fun {x y} hx hy ↦ by
          change cj (x.val * y.val) v⁻¹ ∈ K₁
          have hid : cj (x.val * y.val) v⁻¹ = cj x.val v⁻¹ * cj y.val v⁻¹ := by
            unfold cj; group
          rw [hid]
          exact K₁.mul_mem hx hy
        inv_mem' := fun {x} hx ↦ by
          change cj x.val⁻¹ v⁻¹ ∈ K₁
          have hid : cj x.val⁻¹ v⁻¹ = (cj x.val v⁻¹)⁻¹ := by unfold cj; group
          rw [hid]
          exact K₁.inv_mem hx }
    have hSv_norm : Sv.Normal := by
      constructor
      intro x hx y
      change cj (y.val * x.val * y.val⁻¹) v⁻¹ ∈ K₁
      have heq : cj (y.val * x.val * y.val⁻¹) v⁻¹ =
          cj (cj x.val v⁻¹) (cj y.val⁻¹ v⁻¹) := by
        unfold cj; group
      rw [heq]
      exact hnorm12 _ hx _ (hnorm23 _ (K₂.inv_mem y.property) _ (K₃.inv_mem hv3))
    let φ : Sv →* K₁ :=
      { toFun := fun x ↦ ⟨cj x.val.val v⁻¹, x.property⟩
        map_one' := Subtype.ext (by simp [cj])
        map_mul' := fun x y ↦ Subtype.ext (by
          change cj (x.val.val * y.val.val) v⁻¹ = cj x.val.val v⁻¹ * cj y.val.val v⁻¹
          unfold cj; group) }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      have hval : cj x.val.val v⁻¹ = cj y.val.val v⁻¹ :=
        congrArg (fun z : K₁ ↦ z.val) hxy
      calc
        x.val.val = cj (cj x.val.val v⁻¹) v := by unfold cj; group
        _ = cj (cj y.val.val v⁻¹) v := by rw [hval]
        _ = y.val.val := by unfold cj; group
    have hSv_loc : LF.Local Sv := hK1.of_injective φ hφ_inj
    have hav_Sv : (⟨cj a v, hav2⟩ : K₂) ∈ Sv := by
      change cj (cj a v) v⁻¹ ∈ K₁
      have hid : cj (cj a v) v⁻¹ = a := by unfold cj; group
      rw [hid]
      exact ha1
    exact LF.le_radical hSv_loc hav_Sv
  have hrad_top : LF.radical K₂ = ⊤ := by
    apply top_unique
    have hsub : K₂ ≤ (LF.radical K₂).map K₂.subtype := by
      conv_lhs => rw [hgen2]
      apply (closure_le _).mpr
      rintro _ ⟨v, hv3, rfl⟩
      have hav2 : cj a v ∈ K₂ := by rw [hgen2]; exact subset_closure ⟨v, hv3, rfl⟩
      exact ⟨⟨cj a v, hav2⟩, hmem_rad v hv3 hav2, rfl⟩
    intro x _
    obtain ⟨y, hy, hyx⟩ := mem_map.mp (hsub x.property)
    have heq : y = x := Subtype.ext hyx
    exact heq ▸ hy
  let ι : K₂ →* LF.radical K₂ :=
    { toFun := fun x ↦ ⟨x, hrad_top.symm ▸ mem_top x⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (LF.local_radical K₂).of_injective ι (fun _ _ h ↦ congrArg Subtype.val h)

private theorem comm_second_of_cent {G : Type*} [Group G] (five : Five G) (a s : G)
    (hadj : Commute a (cj a s)) {u v : G}
    (hu : Commute u (cj a s)) (hv : Commute v (cj a s)) :
    Commute (cj a u) (cj (cj a (s ^ 2)) v) := by
  let w := v * u⁻¹
  have hw : Commute w (cj a s) := hv.mul_left hu.inv_left
  have hsw : cj a (s * w) = cj a s := by
    rw [show cj a (s * w) = cj (cj a s) w by unfold cj; group]
    change w⁻¹ * cj a s * w = cj a s
    calc
      w⁻¹ * cj a s * w = w⁻¹ * (cj a s * w) := by group
      _ = w⁻¹ * (w * cj a s) := by rw [hw.symm.eq]
      _ = cj a s := by group
  have hrow := Fibonacci.commuting_row five (x := s * w) (y := a) (hsw ▸ hadj)
  have haN : a ∈ Normalizer.N (s * w) a := subset_closure (by simp)
  have hcN : Normalizer.c (s * w) a ∈ Normalizer.N (s * w) a := subset_closure (by simp)
  have hcomm0 : Commute a (cj a ((s * w) ^ 2)) :=
    Subtype.ext_iff.mp (isMulCommutative_iff.mp hrow ⟨a, haN⟩ ⟨Normalizer.c (s * w) a, hcN⟩)
  have hsw2 : cj a ((s * w) ^ 2) = cj (cj a (s ^ 2)) w := by
    calc
      cj a ((s * w) ^ 2) = cj (cj a (s * w)) (s * w) := by simp [pow_two, cj, mul_assoc]
      _ = cj (cj a s) (s * w) := by rw [hsw]
      _ = cj (cj a (s ^ 2)) w := by simp [pow_two, cj, mul_assoc]
  rw [hsw2] at hcomm0
  have hconj := Triangle.cj_comm hcomm0 u
  rwa [show cj (cj (cj a (s ^ 2)) w) u = cj (cj a (s ^ 2)) v by
    dsimp [w]; unfold cj; group] at hconj

/-- **`Burnside-Range` p. 9, Lemma 5.** In any ambient group `G` of exponent five, if `a ∈ U` and
`cj a t` centralizes `U`, then `a` belongs to the locally finite radical `LF.radical U`. -/
theorem commuting_shift_mem_LF {G : Type} [Group G] (five : Five G) (U : Subgroup G)
    {a t : G} (ha : a ∈ U) (hcent : ∀ u ∈ U, Commute (cj a t) u) :
    (⟨a, ha⟩ : U) ∈ LF.radical U := by
  let a₁ := cj a t
  let a₂ := cj a (t ^ 2)
  let a₄ := cj a (t ^ 4)
  let D : Subgroup G := centralizer ({a₁} : Set G)
  have hUD : U ≤ D := fun u hu ↦ mem_centralizer_singleton_iff.mpr (hcent u hu).symm
  have haD : a ∈ D := hUD ha
  have hadj1 : Commute a a₁ :=
    mem_centralizer_singleton_iff.mp (show a ∈ centralizer ({a₁} : Set G) from haD)
  have hD_comm : ∀ u ∈ D, ∀ v ∈ D, Commute (cj a u) (cj a₂ v) := fun u hu v hv ↦
    comm_second_of_cent five a t hadj1
      (mem_centralizer_singleton_iff.mp (show u ∈ centralizer ({a₁} : Set G) from hu))
      (mem_centralizer_singleton_iff.mp (show v ∈ centralizer ({a₁} : Set G) from hv))
  let N : Subgroup G := closure ((cj a) '' (D : Set G))
  let L : Subgroup G := closure ((cj a) '' (N : Set G))
  let M : Subgroup G := closure ((cj a) '' (L : Set G))
  have hND : N ≤ D := by
    apply (closure_le _).mpr
    rintro _ ⟨u, hu, rfl⟩
    exact D.mul_mem (D.mul_mem (D.inv_mem hu) haD) hu
  have hLN : L ≤ N := closure_mono (Set.image_mono hND)
  have hML : M ≤ L := closure_mono (Set.image_mono hLN)
  have haM : a ∈ M := subset_closure ⟨1, L.one_mem, by simp [cj]⟩
  have haL : a ∈ L := hML haM
  have haN : a ∈ N := hLN haL
  have hnorm_ND : ∀ u ∈ N, ∀ v ∈ D, cj u v ∈ N := by
    intro u hu v hv
    let φ := (MulAut.conj v⁻¹).toMonoidHom
    have hle : N ≤ N.comap φ := by
      apply (closure_le _).mpr
      rintro _ ⟨d, hd, rfl⟩
      change v⁻¹ * cj a d * (v⁻¹)⁻¹ ∈ N
      rw [inv_inv, show v⁻¹ * cj a d * v = cj a (d * v) by unfold cj; group]
      exact subset_closure ⟨d * v, D.mul_mem hd hv, rfl⟩
    have hm : v⁻¹ * u * (v⁻¹)⁻¹ ∈ N := hle hu
    rwa [inv_inv] at hm
  have hnorm_LN : ∀ u ∈ L, ∀ v ∈ N, cj u v ∈ L := by
    intro u hu v hv
    let φ := (MulAut.conj v⁻¹).toMonoidHom
    have hle : L ≤ L.comap φ := by
      apply (closure_le _).mpr
      rintro _ ⟨n, hn, rfl⟩
      change v⁻¹ * cj a n * (v⁻¹)⁻¹ ∈ L
      rw [inv_inv, show v⁻¹ * cj a n * v = cj a (n * v) by unfold cj; group]
      exact subset_closure ⟨n * v, N.mul_mem hn hv, rfl⟩
    have hm : v⁻¹ * u * (v⁻¹)⁻¹ ∈ L := hle hu
    rwa [inv_inv] at hm
  have hnorm_ML : ∀ u ∈ M, ∀ v ∈ L, cj u v ∈ M := by
    intro u hu v hv
    let φ := (MulAut.conj v⁻¹).toMonoidHom
    have hle : M ≤ M.comap φ := by
      apply (closure_le _).mpr
      rintro _ ⟨l, hl, rfl⟩
      change v⁻¹ * cj a l * (v⁻¹)⁻¹ ∈ M
      rw [inv_inv, show v⁻¹ * cj a l * v = cj a (l * v) by unfold cj; group]
      exact subset_closure ⟨l * v, L.mul_mem hl hv, rfl⟩
    have hm : v⁻¹ * u * (v⁻¹)⁻¹ ∈ M := hle hu
    rwa [inv_inv] at hm
  have hN_cent2 : N ≤ centralizer ({a₂} : Set G) := by
    apply (closure_le _).mpr
    rintro _ ⟨u, hu, rfl⟩
    apply mem_centralizer_singleton_iff.mpr
    have hc := hD_comm u hu 1 D.one_mem
    rwa [show cj a₂ (1 : G) = a₂ by unfold cj; group] at hc
  have hadj2 : Commute a a₂ := mem_centralizer_singleton_iff.mp (hN_cent2 haN)
  have hL_cent4 : L ≤ centralizer ({a₄} : Set G) := by
    apply (closure_le _).mpr
    rintro _ ⟨n, hn, rfl⟩
    apply mem_centralizer_singleton_iff.mpr
    have hc := comm_second_of_cent five a (t ^ 2) hadj2
      (mem_centralizer_singleton_iff.mp (hN_cent2 hn))
      (Commute.one_left _)
    have ht4 : cj a ((t ^ 2) ^ 2) = a₄ := by
      dsimp [a₄]; rw [← pow_mul]
    rwa [ht4, show cj a₄ (1 : G) = a₄ by unfold cj; group] at hc
  have hLt2_in_D : ∀ l ∈ L, cj l (t ^ 2) ∈ D := by
    intro l hl
    apply mem_centralizer_singleton_iff.mpr
    have hc : Commute l a₄ := mem_centralizer_singleton_iff.mp (hL_cent4 hl)
    have hconj := Triangle.cj_comm hc (t ^ 2)
    have ha4_t2 : cj a₄ (t ^ 2) = a₁ := by
      dsimp [a₄, a₁]
      calc
        cj (cj a (t ^ 4)) (t ^ 2) = cj a (t ^ 5 * t) := by
          unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
        _ = cj a t := by rw [five t, one_mul]
    rwa [ha4_t2] at hconj
  have hMM : ∀ m₁ ∈ M, ∀ m₂ ∈ M, Commute m₁ (cj m₂ (t ^ 2)) := by
    have hgen_comm : ∀ l₁ ∈ L, ∀ l₂ ∈ L, Commute (cj a l₁) (cj (cj a l₂) (t ^ 2)) := by
      intro l₁ hl₁ l₂ hl₂
      have hc := hD_comm l₁ (hND (hLN hl₁)) (cj l₂ (t ^ 2)) (hLt2_in_D l₂ hl₂)
      rwa [show cj a₂ (cj l₂ (t ^ 2)) = cj (cj a l₂) (t ^ 2) by
        dsimp [a₂]; simp [pow_two, cj, mul_assoc]] at hc
    have hstep1 : ∀ l₂ ∈ L, M ≤ centralizer ({cj (cj a l₂) (t ^ 2)} : Set G) := by
      intro l₂ hl₂
      apply (closure_le _).mpr
      rintro _ ⟨l₁, hl₁, rfl⟩
      exact mem_centralizer_singleton_iff.mpr (hgen_comm l₁ hl₁ l₂ hl₂)
    intro m₁ hm₁ m₂ hm₂
    let φ := (MulAut.conj ((t ^ 2)⁻¹)).toMonoidHom
    have hstep2 : M ≤ (centralizer ({m₁} : Set G)).comap φ := by
      apply (closure_le _).mpr
      rintro _ ⟨l₂, hl₂, rfl⟩
      rw [SetLike.mem_coe, mem_comap]
      apply mem_centralizer_singleton_iff.mpr
      change Commute ((t ^ 2)⁻¹ * cj a l₂ * ((t ^ 2)⁻¹)⁻¹) m₁
      rw [inv_inv]
      exact (mem_centralizer_singleton_iff.mp (hstep1 l₂ hl₂ hm₁)).symm
    have hmem : Commute ((t ^ 2)⁻¹ * m₂ * ((t ^ 2)⁻¹)⁻¹) m₁ :=
      mem_centralizer_singleton_iff.mp
        (show φ m₂ ∈ centralizer ({m₁} : Set G) from hstep2 hm₂)
    rw [inv_inv] at hmem
    exact hmem.symm
  have hM_loc : LF.Local M := by
    intro H hfg
    obtain ⟨s, hs_gen, hs_fin⟩ := (Subgroup.fg_iff H).mp hfg
    let H' : Subgroup G := H.map M.subtype
    have hfg' : Group.FG H' := (Group.fg_iff_subgroup_fg H').mpr
      ((Subgroup.fg_iff H').mpr ⟨M.subtype '' s, by
        rw [← MonoidHom.map_closure, hs_gen], hs_fin.image _⟩)
    have hfin' : Finite H' := commuting_translate_finite five H' (t ^ 2) (by
      rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩
      exact hMM u.val u.property v.val v.property)
    let f : H → H' := fun x ↦ ⟨x.val.val, mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
    exact Finite.of_injective f
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : H' ↦ z.val) h)))
  have hL_loc : LF.Local L :=
    local_closure_of_conj hM_loc hnorm_ML hnorm_LN haM rfl
  have hN_loc : LF.Local N :=
    local_closure_of_conj hL_loc hnorm_LN hnorm_ND haL rfl
  let NU : Subgroup U := N.subgroupOf U
  have hNU_norm : NU.Normal := by
    constructor
    intro x hx y
    change (y * x * y⁻¹).val ∈ N
    have heq : (y * x * y⁻¹).val = cj x.val y.val⁻¹ := by
      change y.val * x.val * y.val⁻¹ = (y.val⁻¹)⁻¹ * x.val * y.val⁻¹
      group
    rw [heq]
    exact hnorm_ND x.val hx y.val⁻¹ (hUD (U.inv_mem y.property))
  let ψ : NU →* N :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hNU_loc : LF.Local NU :=
    hN_loc.of_injective ψ
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : N ↦ z.val) h)))
  exact LF.le_radical hNU_loc (show (⟨a, ha⟩ : U) ∈ NU from haN)

private theorem row_nor_aux {G : Type*} [Group G] {a b c d e y : G}
    (r : Triple.Elementary.Row a b c d e y) (h : Five G) :
    Triple.Elementary.tri e b d ≤
      normalizer (Triple.Elementary.tri a b c ⊓ Triple.Elementary.tri e b d : Subgroup G) := by
  let U := Triple.Elementary.tri a b c
  let H := Triple.Elementary.tri a b c ⊓ Triple.Elementary.tri e b d
  have hb : b ∈ Triple.Elementary.tri e b d := subset_closure (by simp)
  have he : e ∈ Triple.Elementary.tri e b d := subset_closure (by simp)
  have hd : d ∈ Triple.Elementary.tri e b d := subset_closure (by simp)
  have eq : Triple.Elementary.tri e b d = closure ({d, b, e * d} : Set G) := by
    apply le_antisymm
    · apply (closure_le _).mpr
      let L := closure ({d, b, e * d} : Set G)
      have md : d ∈ L := subset_closure (by simp)
      have mb : b ∈ L := subset_closure (by simp)
      have me : e ∈ L := by
        simpa only [mul_inv_cancel_right] using L.mul_mem
          (show e * d ∈ L from subset_closure (by simp)) (L.inv_mem md)
      exact Set.insert_subset_iff.mpr ⟨me, Set.pair_subset_iff.mpr ⟨mb, md⟩⟩
    · apply (closure_le _).mpr
      exact Set.insert_subset_iff.mpr
        ⟨hd, Set.pair_subset_iff.mpr ⟨hb, (Triple.Elementary.tri e b d).mul_mem he hd⟩⟩
  have transport (s t u w : G) : cj (s⁻¹ * (w * t)) u = cj w (s * u) * cj (s⁻¹ * t) u := by
    unfold cj; group
  have rep (g : G) (hg : g ∈ Triple.Elementary.tri e b d) :
      ∃ i : ℤ, ∀ k : ℤ, cj ((d ^ i)⁻¹ * g) (d ^ k) ∈ U := by
    rw [eq] at hg
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp [cj]⟩
    | mul_left z hz t _ ih =>
      obtain ⟨i, hi⟩ := ih
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | hz
      · exact ⟨1 + i, by
          rw [zpow_add, zpow_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact hi⟩
      have aux (n : ℤ) : cj z (d ^ n) ∈ U := by
        rcases hz with rfl | rfl
        · exact (r.half h n).1
        · exact (r.half h n).2
      refine ⟨i, fun k ↦ ?_⟩
      rw [transport, ← zpow_add]
      exact U.mul_mem (aux (i + k)) (hi k)
    | inv_mul_cancel z hz t _ ih =>
      obtain ⟨i, hi⟩ := ih
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | hz
      · exact ⟨-1 + i, by
          rw [zpow_add, zpow_neg_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact hi⟩
      have aux (n : ℤ) : cj z (d ^ n) ∈ U := by
        rcases hz with rfl | rfl
        · exact (r.half h n).1
        · exact (r.half h n).2
      refine ⟨i, fun k ↦ ?_⟩
      rw [transport, ← zpow_add,
        show cj z⁻¹ (d ^ (i + k)) = (cj z (d ^ (i + k)))⁻¹ by simp [cj, mul_assoc]]
      exact U.mul_mem (U.inv_mem (aux (i + k))) (hi k)
  have fixed (g : G) (hg : g ∈ H) (k : ℤ) : cj g (d ^ k) ∈ H := by
    obtain ⟨i, hi⟩ := rep g hg.2
    have hi0 : (d ^ i)⁻¹ * g ∈ U := by simpa [cj] using hi 0
    have mi : d ^ i ∈ U := by
      simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using U.mul_mem hg.1 (U.inv_mem hi0)
    constructor
    · change cj g (d ^ k) ∈ U
      have hh := U.mul_mem mi (hi k)
      have he' : Commute (d ^ i) ((d ^ k)⁻¹) := ((Commute.refl d).zpow_zpow i k).inv_right
      simpa only [cj, ← mul_assoc, he'.eq, mul_inv_cancel_right] using hh
    · exact (Triple.Elementary.tri e b d).mul_mem
        ((Triple.Elementary.tri e b d).mul_mem
          ((Triple.Elementary.tri e b d).inv_mem ((Triple.Elementary.tri e b d).zpow_mem hd k))
          hg.2)
        ((Triple.Elementary.tri e b d).zpow_mem hd k)
  have dn : d ∈ normalizer H := by
    apply mem_normalizer_iff.mpr
    intro g
    exact ⟨fun hg ↦ by simpa [cj] using fixed g hg (-1),
      fun hg ↦ by simpa [cj, mul_assoc] using fixed _ hg 1⟩
  have bn : b ∈ H := ⟨subset_closure (by simp), hb⟩
  have en : e * d ∈ H :=
    ⟨by simpa [cj] using (r.half h 0).2, (Triple.Elementary.tri e b d).mul_mem he hd⟩
  change Triple.Elementary.tri e b d ≤ normalizer H
  rw [eq]
  apply (closure_le _).mpr
  exact Set.insert_subset_iff.mpr ⟨dn, Set.pair_subset_iff.mpr ⟨H.le_normalizer bn, H.le_normalizer en⟩⟩

private theorem map_comm_eq {H K : Type*} [Group H] [Group K] (φ : H →* K)
    (A B : Subgroup H) : (⁅A, B⁆).map φ = ⁅A.map φ, B.map φ⁆ := by
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    apply commutator_le.mpr
    intro a ha b hb
    rw [mem_comap]
    change φ (a * b * a⁻¹ * b⁻¹) ∈ ⁅A.map φ, B.map φ⁆
    rw [show φ (a * b * a⁻¹ * b⁻¹) = φ a * φ b * (φ a)⁻¹ * (φ b)⁻¹ by simp [map_mul, map_inv]]
    exact commutator_mem_commutator (mem_map_of_mem φ ha) (mem_map_of_mem φ hb)
  · apply commutator_le.mpr
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a * b * a⁻¹ * b⁻¹, commutator_mem_commutator ha hb, ?_⟩
    change φ (a * b * a⁻¹ * b⁻¹) = φ a * φ b * (φ a)⁻¹ * (φ b)⁻¹
    simp [map_mul, map_inv]

private theorem map_lcs_eq {H K : Type*} [Group H] [Group K] (φ : H →* K)
    (A : Subgroup H) : ∀ r : ℕ, (A.lowerCentralSeries r).map φ = (A.map φ).lowerCentralSeries r
  | 0 => rfl
  | r + 1 => by
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ, ← map_lcs_eq φ A r]
    exact map_comm_eq φ (A.lowerCentralSeries r) A

/-- **`Burnside-Range` p. 8 Three-Translate Theorem.** In any exponent-five group `G`, for any
cyclic 5-row `(a, b, c, d, e)` under `y`, the subgroup `⟨a, b, c⟩` generated by three consecutive
translates contains the third lower-central term `γ₃(⟨a, b, c, d, e⟩)`. -/
theorem three_translates_contain_gamma3 {G : Type*} [Group G] (five : Five G)
    {a b c d e y : G} (r : Triple.Elementary.Row a b c d e y) :
    (Triple.Elementary.fiveRow a b c d e).lowerCentralSeries 2 ≤
      Triple.Elementary.tri a b c := by
  let U := Triple.Elementary.tri a b c
  let V := Triple.Elementary.tri e b d
  let N := Triple.Elementary.fiveRow a b c d e
  let H := U ⊓ V
  have ma : a ∈ U := subset_closure (by simp)
  have mb : b ∈ U := subset_closure (by simp)
  have mc : c ∈ U := subset_closure (by simp)
  have nb : b ∈ V := subset_closure (by simp)
  have nd : d ∈ V := subset_closure (by simp)
  have ne : e ∈ V := subset_closure (by simp)
  have nn : N ≤ normalizer H := by
    have i : U ≤ normalizer H := by
      have p := row_nor_aux r.step five
      rw [inf_comm, show Triple.Elementary.tri c b a = U by
        unfold U Triple.Elementary.tri; congr 1; ext u; simp; tauto] at p
      exact p
    have j : V ≤ normalizer H := row_nor_aux r five
    apply (closure_le _).mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact i ma
    · exact i mb
    · exact i mc
    · exact j nd
    · exact j ne
  have hn : (H.subgroupOf N).Normal := normal_subgroupOf_of_le_normalizer nn
  let A : N := ⟨a, subset_closure (by simp)⟩
  let B : N := ⟨b, subset_closure (by simp)⟩
  let C : N := ⟨c, subset_closure (by simp)⟩
  let D : N := ⟨d, subset_closure (by simp)⟩
  let E : N := ⟨e, subset_closure (by simp)⟩
  have hgenN : closure ({A, B, C, D, E} : Set N) = ⊤ := by
    apply map_subtype_inj.mp
    simp only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      Subgroup.map_top, range_subtype]
    rfl
  let q := QuotientGroup.mk' (H.subgroupOf N)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have gq := congrArg (Subgroup.map q) hgenN
  simp only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
    Subgroup.map_top, MonoidHom.range_eq_top.mpr sur] at gq
  have hqB : q B = 1 := (QuotientGroup.eq_one_iff _).mpr (show b ∈ H from ⟨mb, nb⟩)
  have hqCA : q C * q A = 1 := by
    rw [← map_mul]
    have t : c * a ∈ V := by simpa [cj] using (r.step.half five 0).2
    exact (QuotientGroup.eq_one_iff _).mpr (show c * a ∈ H from ⟨U.mul_mem mc ma, t⟩)
  have hqED : q E * q D = 1 := by
    rw [← map_mul]
    have t : e * d ∈ U := by simpa [cj] using (r.half five 0).2
    exact (QuotientGroup.eq_one_iff _).mpr (show e * d ∈ H from ⟨t, V.mul_mem ne nd⟩)
  have hqC : q C = (q A)⁻¹ := eq_inv_of_mul_eq_one_left hqCA
  have hqE : q E = (q D)⁻¹ := eq_inv_of_mul_eq_one_left hqED
  have norm_five {x₀ x₁ x₂ x₃ x₄ : G}
      (h1 : cj x₀ y = x₁) (h2 : cj x₁ y = x₂) (h3 : cj x₂ y = x₃) (h4 : cj x₃ y = x₄) :
      x₀ * x₁ * x₂ * x₃ * x₄ = 1 := by
    rw [← h4, ← h3, ← h2, ← h1]
    calc
      x₀ * cj x₀ y * cj (cj x₀ y) y * cj (cj (cj x₀ y) y) y * cj (cj (cj (cj x₀ y) y) y) y
          = (x₀ * y⁻¹) ^ 5 * y ^ 5 := by
            unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [five, five, one_mul]
  have cmrot (u v g : G) : cj (cm u v) g = cm (cj u g) (cj v g) := by unfold cm cj; group
  have kill1_G :
      cm (cm a d) c * cm (cm b e) d * cm (cm c a) e * cm (cm d b) a * cm (cm e c) b = 1 := by
    apply norm_five <;> rw [cmrot, cmrot] <;> simp only [r.ab, r.bc, r.cd, r.de, r.ea]
  have kill2_G :
      cm (cm a e) d * cm (cm b a) e * cm (cm c b) a * cm (cm d c) b * cm (cm e d) c = 1 := by
    apply norm_five <;> rw [cmrot, cmrot] <;> simp only [r.ab, r.bc, r.cd, r.de, r.ea]
  have kill1_Q : cm (cm (q A) (q D)) (q A)⁻¹ = 1 := by
    have hN : cm (cm A D) C * cm (cm B E) D * cm (cm C A) E * cm (cm D B) A * cm (cm E C) B = 1 :=
      Subtype.ext kill1_G
    have hQ : cm (cm (q A) (q D)) (q C) * cm (cm (q B) (q E)) (q D) *
        cm (cm (q C) (q A)) (q E) * cm (cm (q D) (q B)) (q A) *
        cm (cm (q E) (q C)) (q B) = 1 := by
      simpa only [cm, cj, map_mul, map_inv, map_one] using congrArg q hN
    have hu (z : N ⧸ H.subgroupOf N) : cm 1 z = 1 := by simp [cm, cj]
    have hv (z : N ⧸ H.subgroupOf N) : cm z 1 = 1 := by simp [cm, cj]
    have hw (z : N ⧸ H.subgroupOf N) : cm z⁻¹ z = 1 := by unfold cm cj; group
    simpa only [hqB, hqC, hu, hv, hw, mul_one] using hQ
  have kill2_Q : cm (cm (q A) (q D)⁻¹) (q D) = 1 := by
    have hN : cm (cm A E) D * cm (cm B A) E * cm (cm C B) A * cm (cm D C) B * cm (cm E D) C = 1 :=
      Subtype.ext kill2_G
    have hQ : cm (cm (q A) (q E)) (q D) * cm (cm (q B) (q A)) (q E) *
        cm (cm (q C) (q B)) (q A) * cm (cm (q D) (q C)) (q B) *
        cm (cm (q E) (q D)) (q C) = 1 := by
      simpa only [cm, cj, map_mul, map_inv, map_one] using congrArg q hN
    have hu (z : N ⧸ H.subgroupOf N) : cm 1 z = 1 := by simp [cm, cj]
    have hv (z : N ⧸ H.subgroupOf N) : cm z 1 = 1 := by simp [cm, cj]
    have hw (z : N ⧸ H.subgroupOf N) : cm z⁻¹ z = 1 := by unfold cm cj; group
    simpa only [hqB, hqE, hu, hv, hw, mul_one] using hQ
  let α := q A
  let δ := q D
  have hgenAD : closure ({α, δ} : Set (N ⧸ H.subgroupOf N)) = ⊤ := by
    apply top_unique
    rw [← gq]
    apply (closure_le _).mpr
    let S := closure ({α, δ} : Set (N ⧸ H.subgroupOf N))
    have mα : α ∈ S := subset_closure (by simp)
    have mδ : δ ∈ S := subset_closure (by simp)
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact mα
    · rw [hqB]; exact S.one_mem
    · rw [hqC]; exact S.inv_mem mα
    · exact mδ
    · rw [hqE]; exact S.inv_mem mδ
  have hcomm_α : Commute α (cm α δ) := by
    simpa only [inv_inv] using (Triangle.cm_one_iff.mp kill1_Q).inv_right.symm
  have hcomm_δ : Commute δ (cm α δ) := by
    have hc0 : Commute (cm α δ⁻¹) δ := Triangle.cm_one_iff.mp kill2_Q
    have hid : cm α δ⁻¹ = δ * (cm α δ)⁻¹ * δ⁻¹ := by unfold cm cj; group
    rw [hid] at hc0
    have h1 : (δ * (cm α δ)⁻¹ * δ⁻¹) * δ = δ * (δ * (cm α δ)⁻¹ * δ⁻¹) := hc0.eq
    have h2 : δ * (cm α δ)⁻¹ = δ * (δ * (cm α δ)⁻¹ * δ⁻¹) := by
      calc
        δ * (cm α δ)⁻¹ = (δ * (cm α δ)⁻¹ * δ⁻¹) * δ := by group
        _ = δ * (δ * (cm α δ)⁻¹ * δ⁻¹) := h1
    have h3 : (cm α δ)⁻¹ = δ * (cm α δ)⁻¹ * δ⁻¹ := mul_left_cancel h2
    change δ * cm α δ = cm α δ * δ
    calc
      δ * cm α δ = (δ * (cm α δ)⁻¹ * δ⁻¹)⁻¹ * δ := by group
      _ = ((cm α δ)⁻¹)⁻¹ * δ := by rw [← h3]
      _ = cm α δ * δ := by group
  have hcent_cm : cm α δ ∈ center (N ⧸ H.subgroupOf N) := by
    have hsub : closure ({α, δ} : Set (N ⧸ H.subgroupOf N)) ≤
        centralizer ({cm α δ} : Set (N ⧸ H.subgroupOf N)) := by
      apply (closure_le _).mpr
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact mem_centralizer_singleton_iff.mpr hcomm_α
      · exact mem_centralizer_singleton_iff.mpr hcomm_δ
    rw [hgenAD] at hsub
    apply mem_center_iff.mpr
    intro g
    exact (mem_centralizer_singleton_iff.mp (hsub (mem_top g))).eq
  let ZQ := center (N ⧸ H.subgroupOf N)
  let πZ := QuotientGroup.mk' ZQ
  have hsurZ : Function.Surjective πZ := QuotientGroup.mk'_surjective ZQ
  have hgenZ : closure ({πZ α, πZ δ} : Set ((N ⧸ H.subgroupOf N) ⧸ ZQ)) = ⊤ :=
    generated_of_surjective hgenAD πZ hsurZ
  have hcomm_πZ : Commute (πZ α) (πZ δ) := by
    have hz : πZ (cm α δ) = 1 := (QuotientGroup.eq_one_iff _).mpr hcent_cm
    have hz' : cm (πZ α) (πZ δ) = 1 := by simpa only [cm, cj, map_mul, map_inv] using hz
    exact Triangle.cm_one_iff.mp hz'
  have habZ : IsMulCommutative ((N ⧸ H.subgroupOf N) ⧸ ZQ) := by
    have hcl : IsMulCommutative
        (closure ({πZ α, πZ δ} : Set ((N ⧸ H.subgroupOf N) ⧸ ZQ))) := by
      apply isMulCommutative_closure
      intro u hu v hv _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Commute.refl _
      · exact hcomm_πZ
      · exact hcomm_πZ.symm
      · exact Commute.refl _
    refine isMulCommutative_iff.mpr fun u v ↦ ?_
    have := isMulCommutative_iff.mp hcl ⟨u, hgenZ.symm ▸ mem_top u⟩ ⟨v, hgenZ.symm ▸ mem_top v⟩
    exact congrArg Subtype.val this
  have hcomm_le_Z : ⁅(⊤ : Subgroup (N ⧸ H.subgroupOf N)), ⊤⁆ ≤ ZQ := by
    apply commutator_le.mpr
    intro u _ v _
    apply (QuotientGroup.eq_one_iff _).mp
    change πZ (u * v * u⁻¹ * v⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [isMulCommutative_iff.mp habZ (πZ u) (πZ v)]
    group
  have hlcs2_Q : (⊤ : Subgroup (N ⧸ H.subgroupOf N)).lowerCentralSeries 2 = ⊥ := by
    apply le_bot_iff.mp
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ, lowerCentralSeries_zero]
    apply le_trans (commutator_mono hcomm_le_Z le_rfl)
    apply commutator_le.mpr
    intro z hz t _
    rw [mem_bot]
    change z * t * z⁻¹ * t⁻¹ = 1
    rw [← mem_center_iff.mp hz t]
    group
  have htop_q : (⊤ : Subgroup N).map q = ⊤ := by
    rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr sur]
  have hlcs2_map : ((⊤ : Subgroup N).lowerCentralSeries 2).map q = ⊥ := by
    rw [map_lcs_eq q ⊤ 2, htop_q, hlcs2_Q]
  have hlcs2_N : (⊤ : Subgroup N).lowerCentralSeries 2 ≤ H.subgroupOf N := by
    have hker : ((⊤ : Subgroup N).lowerCentralSeries 2) ≤ q.ker :=
      (Subgroup.map_eq_bot_iff _).mp (le_bot_iff.mp hlcs2_map.le)
    rwa [QuotientGroup.ker_mk'] at hker
  have htop_sub : (⊤ : Subgroup N).map N.subtype = N := by
    rw [Subgroup.map_top, range_subtype]
  have hlcs2_G : N.lowerCentralSeries 2 = ((⊤ : Subgroup N).lowerCentralSeries 2).map N.subtype := by
    rw [map_lcs_eq N.subtype ⊤ 2, htop_sub]
  rw [hlcs2_G]
  rintro _ ⟨u, hu, rfl⟩
  exact (hlcs2_N hu).1

private theorem lcs_conj_of_norm {G : Type*} [Group G] (H : Subgroup G) {z : G}
    (hz : ∀ u ∈ H, cj u z ∈ H) :
    ∀ (r : ℕ) {u : G}, u ∈ H.lowerCentralSeries r → cj u z ∈ H.lowerCentralSeries r
  | 0, _, hu => hz _ hu
  | r + 1, u, hu => by
    rw [lowerCentralSeries_succ] at hu ⊢
    let φ := (MulAut.conj z⁻¹).toMonoidHom
    have hle : ⁅H.lowerCentralSeries r, H⁆ ≤ (⁅H.lowerCentralSeries r, H⁆).comap φ := by
      apply commutator_le.mpr
      intro a ha b hb
      rw [mem_comap]
      change z⁻¹ * (a * b * a⁻¹ * b⁻¹) * (z⁻¹)⁻¹ ∈ ⁅H.lowerCentralSeries r, H⁆
      rw [inv_inv]
      have heq : z⁻¹ * (a * b * a⁻¹ * b⁻¹) * z =
          cj a z * cj b z * (cj a z)⁻¹ * (cj b z)⁻¹ := by unfold cj; group
      rw [heq]
      exact commutator_mem_commutator (lcs_conj_of_norm H hz r ha) (hz b hb)
    have hmem : z⁻¹ * u * (z⁻¹)⁻¹ ∈ ⁅H.lowerCentralSeries r, H⁆ := hle hu
    rwa [inv_inv] at hmem

private theorem fiveRow_eq_N {G : Type*} [Group G] (five : Five G) (x y : G) :
    Triple.Elementary.fiveRow (cj x y⁻¹) x (cj x y) (cj x (y ^ 2)) (cj x (y ^ 3)) =
      Normalizer.N y x := by
  have hy4 : cj x y⁻¹ = cj x (y ^ 4) := by
    have h4 : y ^ 4 * y = 1 := by rw [← pow_succ, five y]
    rw [eq_inv_of_mul_eq_one_left h4]
  unfold Triple.Elementary.fiveRow Normalizer.N Normalizer.b Normalizer.c Normalizer.f Normalizer.e
  rw [hy4]
  congr 1
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem row_of_five {G : Type*} [Group G] (five : Five G) (x y : G) :
    Triple.Elementary.Row (cj x y⁻¹) x (cj x y) (cj x (y ^ 2)) (cj x (y ^ 3)) y := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · unfold cj; group
  · simp [pow_two, cj, mul_assoc]
  · simp [pow_succ, pow_zero, cj, mul_assoc]
  · calc
      cj (cj x (y ^ 3)) y = cj x (y ^ 4) := by simp [pow_succ, pow_zero, cj, mul_assoc]
      _ = cj x y⁻¹ := by
        have h4 : y ^ 4 * y = 1 := by rw [← pow_succ, five y]
        rw [eq_inv_of_mul_eq_one_left h4]

/-- **`Burnside-Range` p. 8 External Centralizer on `γ₃(N)`.** In any ambient group `G` of exponent
five, any element `w : G` commuting with `x` and `cj x y` centralizes `(Normalizer.N y x)`'s
third lower-central subgroup `γ₃(Normalizer.N y x)`. -/
theorem external_centralizer_gamma3 {G : Type} [Group G] (five : Five G) (x y w : G)
    (hx : Commute w x) (hxy : Commute w (cj x y)) :
    ∀ u ∈ (Normalizer.N y x).lowerCentralSeries 2, Commute w u := by
  let Nf := Normalizer.N Free.y Free.x
  let Af := Triple.Elementary.tri (cj Free.x Free.y⁻¹) Free.x (cj Free.x Free.y)
  have hlcs_le : Nf.lowerCentralSeries 2 ≤ Af := by
    have heq := fiveRow_eq_N Free.five Free.x Free.y
    dsimp [Nf]
    rw [← heq]
    exact three_translates_contain_gamma3 Free.five (row_of_five Free.five Free.x Free.y)
  have hy_inv_norm : ∀ u ∈ Nf, cj u Free.y⁻¹ ∈ Nf := by
    intro u hu
    let ψ := (MulAut.conj Free.y).toMonoidHom
    have hle : Nf ≤ Nf.comap ψ := by
      apply (closure_le _).mpr
      intro z hz
      change Free.y * z * Free.y⁻¹ ∈ Nf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · have h4 : Free.y ^ 4 * Free.y = 1 := by rw [← pow_succ, Free.five Free.y]
        have hy_inv : Free.y⁻¹ = Free.y ^ 4 := (eq_inv_of_mul_eq_one_left h4).symm
        have heq : Free.y * Free.x * Free.y⁻¹ = Normalizer.e Free.y Free.x := by
          unfold Normalizer.e cj
          rw [← hy_inv]
          group
        rw [heq]; exact subset_closure (by simp)
      · have heq : Free.y * Normalizer.b Free.y Free.x * Free.y⁻¹ = Free.x := by
          unfold Normalizer.b cj; group
        rw [heq]; exact subset_closure (by simp)
      · have heq : Free.y * Normalizer.c Free.y Free.x * Free.y⁻¹ = Normalizer.b Free.y Free.x := by
          unfold Normalizer.c Normalizer.b cj; simp [pow_two]; group
        rw [heq]; exact subset_closure (by simp)
      · have heq : Free.y * Normalizer.f Free.y Free.x * Free.y⁻¹ = Normalizer.c Free.y Free.x := by
          unfold Normalizer.f Normalizer.c cj; simp only [pow_succ, pow_zero, one_mul]; group
        rw [heq]; exact subset_closure (by simp)
      · have heq : Free.y * Normalizer.e Free.y Free.x * Free.y⁻¹ = Normalizer.f Free.y Free.x := by
          unfold Normalizer.e Normalizer.f cj; simp only [pow_succ, pow_zero, one_mul]; group
        rw [heq]; exact subset_closure (by simp)
    exact hle hu
  let φ₁ := Free.lift five x y
  let φ₂ := Free.lift five x (y * w)
  have hφ₁x : φ₁ Free.x = x := Free.lift_x five x y
  have hφ₁y : φ₁ Free.y = y := Free.lift_y five x y
  have hφ₂x : φ₂ Free.x = x := Free.lift_x five x (y * w)
  have hφ₂y : φ₂ Free.y = y * w := Free.lift_y five x (y * w)
  have hφ_agree : ∀ a ∈ Af, φ₁ a = φ₂ a := by
    have hle : Af ≤ φ₁.eqLocus φ₂ := by
      apply (closure_le _).mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · change φ₁ (cj Free.x Free.y⁻¹) = φ₂ (cj Free.x Free.y⁻¹)
        simp only [cj, map_mul, map_inv, hφ₁x, hφ₁y, hφ₂x, hφ₂y]
        calc
          (y⁻¹)⁻¹ * x * y⁻¹ = y * x * y⁻¹ := by group
          _ = y * (w * x * w⁻¹) * y⁻¹ := by rw [hx.eq]; group
          _ = ((y * w)⁻¹)⁻¹ * x * (y * w)⁻¹ := by group
      · change φ₁ Free.x = φ₂ Free.x
        rw [hφ₁x, hφ₂x]
      · change φ₁ (cj Free.x Free.y) = φ₂ (cj Free.x Free.y)
        simp only [cj, map_mul, map_inv, hφ₁x, hφ₁y, hφ₂x, hφ₂y]
        have hxy' : w * (y⁻¹ * x * y) = (y⁻¹ * x * y) * w := hxy.eq
        calc
          y⁻¹ * x * y = w⁻¹ * (w * (y⁻¹ * x * y)) := by group
          _ = w⁻¹ * ((y⁻¹ * x * y) * w) := by rw [hxy']
          _ = (y * w)⁻¹ * x * (y * w) := by group
    exact fun a ha ↦ hle ha
  have hmap_N : Nf.map φ₁ = Normalizer.N y x := by
    unfold Nf Normalizer.N
    rw [MonoidHom.map_closure]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Normalizer.b,
      Normalizer.c, Normalizer.f, Normalizer.e]
    constructor
    · rintro ⟨t, rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl hφ₁x
      · refine Or.inr (Or.inl ?_); simp [cj, map_mul, map_inv, hφ₁x, hφ₁y]
      · refine Or.inr (Or.inr (Or.inl ?_))
        simp [cj, map_mul, map_inv, map_pow, hφ₁x, hφ₁y]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        simp [cj, map_mul, map_inv, map_pow, hφ₁x, hφ₁y]
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        simp [cj, map_mul, map_inv, map_pow, hφ₁x, hφ₁y]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Free.x, Or.inl rfl, hφ₁x⟩
      · refine ⟨cj Free.x Free.y, Or.inr (Or.inl rfl), ?_⟩
        simp [cj, map_mul, map_inv, hφ₁x, hφ₁y]
      · refine ⟨cj Free.x (Free.y ^ 2), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        simp [cj, map_mul, map_inv, map_pow, hφ₁x, hφ₁y]
      · refine ⟨cj Free.x (Free.y ^ 3), Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        simp [cj, map_mul, map_inv, map_pow, hφ₁x, hφ₁y]
      · refine ⟨cj Free.x (Free.y ^ 4), Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
        simp [cj, map_mul, map_inv, map_pow, hφ₁x, hφ₁y]
  have hmap_lcs : (Nf.lowerCentralSeries 2).map φ₁ = (Normalizer.N y x).lowerCentralSeries 2 := by
    rw [map_lcs_eq φ₁ Nf 2, hmap_N]
  intro u hu
  rw [← hmap_lcs] at hu
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
  have hv_prev : cj v Free.y⁻¹ ∈ Nf.lowerCentralSeries 2 :=
    lcs_conj_of_norm Nf hy_inv_norm 2 hv
  have heq_v : φ₁ v = φ₂ v := hφ_agree v (hlcs_le hv)
  have heq_prev : φ₁ (cj v Free.y⁻¹) = φ₂ (cj v Free.y⁻¹) :=
    hφ_agree _ (hlcs_le hv_prev)
  have hv_id : v = cj (cj v Free.y⁻¹) Free.y := by unfold cj; group
  have hcalc : φ₂ v = cj (φ₁ v) w := by
    conv_lhs => rw [hv_id]
    calc
      φ₂ (cj (cj v Free.y⁻¹) Free.y)
          = cj (φ₂ (cj v Free.y⁻¹)) (y * w) := by
            simp [cj, map_mul, map_inv, hφ₂y]
      _ = cj (cj (φ₁ (cj v Free.y⁻¹)) y) w := by
            rw [← heq_prev]; unfold cj; group
      _ = cj (φ₁ (cj (cj v Free.y⁻¹) Free.y)) w := by
            simp [cj, map_mul, map_inv, hφ₁y]
      _ = cj (φ₁ v) w := by rw [← hv_id]
  rw [← heq_v] at hcalc
  change w * φ₁ v = φ₁ v * w
  calc
    w * φ₁ v = w * cj (φ₁ v) w := by conv_lhs => rw [hcalc]
    _ = φ₁ v * w := by unfold cj; group

private theorem cj_pow_mod_five {G : Type*} [Group G] (five : Five G) (a g : G) (n : ℕ) :
    cj a (g ^ n) = cj a (g ^ (n % 5)) := by
  conv_lhs => rw [← Nat.mod_add_div n 5]
  rw [pow_add, pow_mul, five g, one_pow, mul_one]

private theorem cj_mem_N_of_pow {G : Type*} [Group G] (five : Five G) (a g : G) (n : ℕ) :
    cj a (g ^ n) ∈ Normalizer.N g a := by
  rw [cj_pow_mod_five five a g n]
  have hlt : n % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 5
  · rw [pow_zero, show cj a 1 = a by unfold cj; group]
    exact subset_closure (by simp)
  · rw [pow_one]
    exact (subset_closure (by simp) : Normalizer.b g a ∈ Normalizer.N g a)
  · exact (subset_closure (by simp) : Normalizer.c g a ∈ Normalizer.N g a)
  · exact (subset_closure (by simp) : Normalizer.f g a ∈ Normalizer.N g a)
  · exact (subset_closure (by simp) : Normalizer.e g a ∈ Normalizer.N g a)

private theorem N_shift_step_eq {G : Type*} [Group G] (five : Five G) (P g : G)
    (j : ℕ) {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    Normalizer.N (g ^ d) (cj P (g ^ j)) = Normalizer.N g P := by
  let P_j := cj P (g ^ j)
  have hstep (m : ℕ) : cj P_j ((g ^ d) ^ m) ∈ Normalizer.N g P := by
    have heq : cj P_j ((g ^ d) ^ m) = cj P (g ^ (j + d * m)) := by
      dsimp [P_j]; rw [← pow_mul, pow_add]; unfold cj; group
    rw [heq]
    exact cj_mem_N_of_pow five P g (j + d * m)
  apply le_antisymm
  · apply (closure_le _).mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · have h0 := hstep 0
      rwa [pow_zero, show cj P_j 1 = P_j by unfold cj; group] at h0
    · have h1 := hstep 1
      rwa [pow_one] at h1
    · exact hstep 2
    · exact hstep 3
    · exact hstep 4
  · obtain ⟨d_inv, hd_inv⟩ : ∃ d_inv : ℕ, (d * d_inv) % 5 = 1 := by
      interval_cases d
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
    have hreach (i : ℕ) (hi : i < 5) : cj P (g ^ i) ∈ Normalizer.N (g ^ d) P_j := by
      let m := ((i + 5 - j % 5) * d_inv) % 5
      have hm_lt : m < 5 := Nat.mod_lt _ (by decide)
      have hmod : (j + d * m) % 5 = i := by
        dsimp [m]
        have hj_lt : j % 5 < 5 := Nat.mod_lt _ (by decide)
        rw [Nat.add_mod, Nat.mul_mod d, Nat.mod_mod, ← Nat.mul_mod,
          show d * ((i + 5 - j % 5) * d_inv) = (i + 5 - j % 5) * (d * d_inv) by ring,
          Nat.mul_mod (i + 5 - j % 5), hd_inv, mul_one]
        omega
      have heq : cj P (g ^ i) = cj P_j ((g ^ d) ^ m) := by
        calc
          cj P (g ^ i) = cj P (g ^ ((j + d * m) % 5)) := by rw [hmod]
          _ = cj P (g ^ (j + d * m)) := (cj_pow_mod_five five P g (j + d * m)).symm
          _ = cj P_j ((g ^ d) ^ m) := by
            dsimp [P_j]; rw [← pow_mul, pow_add]; unfold cj; group
      rw [heq]
      exact cj_mem_N_of_pow five P_j (g ^ d) m
    apply (closure_le _).mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h | h | h <;> rw [h]
    · have h0 := hreach 0 (by decide)
      rwa [pow_zero, show cj P 1 = P by unfold cj; group] at h0
    · have h1 := hreach 1 (by decide)
      rwa [pow_one] at h1
    · exact hreach 2 (by decide)
    · exact hreach 3 (by decide)
    · exact hreach 4 (by decide)

/-- **`Burnside-Range` p. 3, Lemma 1 (`two_matches_recover_LF`).** Let `P = cj E V`,
`Y = ⟨P, g⟩`, `C = [P, P^g]`, and `Z = ⟨P, C⟩ ≤ Y`. In any exponent-five group `G`, for any
`T : G`, any `h, l ∈ Z`, and any two distinct columns `j ≠ k : Fin 5`, agreement of
`J E V (h * T * (g ^ j)⁻¹)` with `J E V (l * T * (g ^ j)⁻¹)` and at `k` implies that `P^h` and
`P^l` have the same image in `Y ⧸ LF.radical Y`. -/
theorem two_matches_recover_LF {G : Type} [Group G] (five : Five G) (E V g T : G)
    {h l : G} (hh : h ∈ closure ({cj E V, cm (cj E V) (cj (cj E V) g)} : Set G))
    (hl : l ∈ closure ({cj E V, cm (cj E V) (cj (cj E V) g)} : Set G))
    {j k : Fin 5} (hjk : j ≠ k)
    (hej : J E V (h * T * (g ^ j.val)⁻¹) = J E V (l * T * (g ^ j.val)⁻¹))
    (hek : J E V (h * T * (g ^ k.val)⁻¹) = J E V (l * T * (g ^ k.val)⁻¹)) :
    let P := cj E V
    let Y := closure ({P, g} : Set G)
    ∃ (hPh : cj P h ∈ Y) (hPl : cj P l ∈ Y),
      QuotientGroup.mk' (LF.radical Y) ⟨cj P h, hPh⟩ =
        QuotientGroup.mk' (LF.radical Y) ⟨cj P l, hPl⟩ := by
  intro P Y
  let C := cm P (cj P g)
  let Z := closure ({P, C} : Set G)
  let H := Normalizer.N g P
  let D := H.lowerCentralSeries 2
  have hPY : P ∈ Y := subset_closure (by simp)
  have hgY : g ∈ Y := subset_closure (by simp)
  have hHY : H ≤ Y := by
    apply (closure_le _).mpr
    intro z hz
    have hpow (m : ℕ) : cj P (g ^ m) ∈ Y :=
      Y.mul_mem (Y.mul_mem (Y.inv_mem (Y.pow_mem hgY m)) hPY) (Y.pow_mem hgY m)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hPY
    · have h1 := hpow 1; simpa [Normalizer.b, pow_one] using h1
    · exact hpow 2
    · exact hpow 3
    · exact hpow 4
  have hPH : P ∈ H := subset_closure (by simp)
  have hPgH : cj P g ∈ H := (subset_closure (by simp) : Normalizer.b g P ∈ H)
  have hClcs1 : C ∈ H.lowerCentralSeries 1 := lcs_cm_mem H 0 hPH hPgH
  have hCH : C ∈ H :=
    H.mul_mem (H.inv_mem hPH) (H.mul_mem (H.mul_mem (H.inv_mem hPgH) hPH) hPgH)
  have hZH : Z ≤ H := (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hPH, hCH⟩)
  have hZY : Z ≤ Y := le_trans hZH hHY
  have hPhY : cj P h ∈ Y := Y.mul_mem (Y.mul_mem (Y.inv_mem (hZY hh)) hPY) (hZY hh)
  have hPlY : cj P l ∈ Y := Y.mul_mem (Y.mul_mem (Y.inv_mem (hZY hl)) hPY) (hZY hl)
  refine ⟨hPhY, hPlY, ?_⟩
  have hDH : D ≤ H := by
    have h1 : H.lowerCentralSeries 1 ≤ H := by
      rw [lowerCentralSeries_succ]
      apply commutator_le.mpr
      intro a ha b hb
      exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
    rw [show D = H.lowerCentralSeries 2 from rfl, lowerCentralSeries_succ]
    apply commutator_le.mpr
    intro a ha b hb
    exact H.mul_mem (H.mul_mem (H.mul_mem (h1 ha) hb) (H.inv_mem (h1 ha))) (H.inv_mem hb)
  have hDY : D ≤ Y := le_trans hDH hHY
  have hD_conj_H : ∀ u ∈ D, ∀ m ∈ H, cj u m ∈ D := fun u hu m hm ↦ lcs_conj_mem H 2 hu hm
  let S : Subgroup H :=
    { carrier := {z : H | cj P z.val * P⁻¹ ∈ D}
      one_mem' := by simp [cj]
      mul_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
        change cj P (z₁.val * z₂.val) * P⁻¹ ∈ D
        have hid : cj P (z₁.val * z₂.val) * P⁻¹ =
            cj (cj P z₁.val * P⁻¹) z₂.val * (cj P z₂.val * P⁻¹) := by
          unfold cj; group
        rw [hid]
        exact D.mul_mem (hD_conj_H _ hz₁ _ z₂.property) hz₂
      inv_mem' := fun {z} hz ↦ by
        change cj P z.val⁻¹ * P⁻¹ ∈ D
        have hid : cj P z.val⁻¹ * P⁻¹ = (cj (cj P z.val * P⁻¹) z.val⁻¹)⁻¹ := by
          unfold cj; group
        rw [hid]
        exact D.inv_mem (hD_conj_H _ hz _ (H.inv_mem z.property)) }
  have hZS : Z ≤ S.map H.subtype := by
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    refine ⟨⟨⟨P, hPH⟩, ?_, rfl⟩, ⟨⟨C, hCH⟩, ?_, rfl⟩⟩
    · change cj P P * P⁻¹ ∈ D
      have hid : cj P P * P⁻¹ = 1 := by unfold cj; group
      rw [hid]; exact D.one_mem
    · change cj P C * P⁻¹ ∈ D
      have hcmCP : cm C P ∈ D := lcs_cm_mem H 1 hClcs1 hPH
      have hid : cj P C * P⁻¹ = cj (cm C P)⁻¹ P⁻¹ := by unfold cm cj; group
      rw [hid]
      exact hD_conj_H _ (D.inv_mem hcmCP) _ (H.inv_mem hPH)
  have hdiff_in_D (z : G) (hz : z ∈ Z) : cj P z * P⁻¹ ∈ D := by
    obtain ⟨s, hs, rfl⟩ := mem_map.mp (hZS hz)
    exact hs
  let w := cj P h * (cj P l)⁻¹
  have hwD : w ∈ D := by
    have hid : w = (cj P h * P⁻¹) * (cj P l * P⁻¹)⁻¹ := by dsimp [w]; group
    rw [hid]
    exact D.mul_mem (hdiff_in_D h hh) (D.inv_mem (hdiff_in_D l hl))
  have hcomm_col (m : ℕ)
      (heq : J E V (h * T * (g ^ m)⁻¹) = J E V (l * T * (g ^ m)⁻¹)) :
      Commute (cj w T) (cj P (g ^ m)) := by
    have hE := congrArg (E * ·) heq
    rw [J_cancellation, J_cancellation] at hE
    let a₁ := cj P (h * T * (g ^ m)⁻¹)
    let a₂ := cj P (l * T * (g ^ m)⁻¹)
    have hab : Commute (a₁ * a₂⁻¹) P := by
      change (a₁ * a₂⁻¹) * P = P * (a₁ * a₂⁻¹)
      calc
        (a₁ * a₂⁻¹) * P = a₁ * cj P a₂ * a₂⁻¹ := by unfold P cj; group
        _ = a₁ * cj P a₁ * a₂⁻¹ := by rw [← hE]
        _ = P * (a₁ * a₂⁻¹) := by unfold P cj; group
    have hconj := Triangle.cj_comm hab (g ^ m)
    have ha12 : cj (a₁ * a₂⁻¹) (g ^ m) = cj w T := by
      dsimp [a₁, a₂, w]; unfold cj; group
    rwa [ha12] at hconj
  have hcj : Commute (cj w T) (cj P (g ^ j.val)) := hcomm_col j.val hej
  have hck : Commute (cj w T) (cj P (g ^ k.val)) := hcomm_col k.val hek
  let d := (k.val + 5 - j.val) % 5
  have hd_bounds : 1 ≤ d ∧ d ≤ 4 := by
    have hj5 := j.isLt
    have hk5 := k.isLt
    have hne : j.val ≠ k.val := fun e ↦ hjk (Fin.ext e)
    dsimp [d]
    omega
  have hPk_eq : cj P (g ^ k.val) = cj (cj P (g ^ j.val)) (g ^ d) := by
    have hmod : (j.val + d) % 5 = k.val := by
      have hj5 := j.isLt
      have hk5 := k.isLt
      dsimp [d]
      omega
    calc
      cj P (g ^ k.val) = cj P (g ^ ((j.val + d) % 5)) := by rw [hmod]
      _ = cj P (g ^ (j.val + d)) := (cj_pow_mod_five five P g (j.val + d)).symm
      _ = cj (cj P (g ^ j.val)) (g ^ d) := by rw [pow_add]; unfold cj; group
  have hcent_D : ∀ u ∈ D, Commute (cj w T) u := by
    have hcent' := external_centralizer_gamma3 five (cj P (g ^ j.val)) (g ^ d) (cj w T)
      hcj (hPk_eq ▸ hck)
    rwa [N_shift_step_eq five P g j.val hd_bounds.1 hd_bounds.2] at hcent'
  have hw_rad_D : (⟨w, hwD⟩ : D) ∈ LF.radical D :=
    commuting_shift_mem_LF five D hwD hcent_D
  have hg_norm_H : ∀ u ∈ H, cj u g ∈ H ∧ cj u g⁻¹ ∈ H := by
    have hforw : ∀ n : ℕ, ∀ u ∈ H, cj u (g ^ n) ∈ H := by
      intro n u hu
      let ψ := (MulAut.conj ((g ^ n)⁻¹)).toMonoidHom
      have hle : H ≤ H.comap ψ := by
        apply (closure_le _).mpr
        intro z hz
        change (g ^ n)⁻¹ * z * ((g ^ n)⁻¹)⁻¹ ∈ H
        rw [inv_inv]
        have hstep (m : ℕ) : (g ^ n)⁻¹ * cj P (g ^ m) * g ^ n ∈ H := by
          rw [show (g ^ n)⁻¹ * cj P (g ^ m) * g ^ n = cj P (g ^ (m + n)) by
            rw [pow_add]; unfold cj; group]
          exact cj_mem_N_of_pow five P g (m + n)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · have h0 := hstep 0; simpa [cj] using h0
        · have h1 := hstep 1; simpa [Normalizer.b, pow_one] using h1
        · exact hstep 2
        · exact hstep 3
        · exact hstep 4
      have hm : (g ^ n)⁻¹ * u * ((g ^ n)⁻¹)⁻¹ ∈ H := hle hu
      rwa [inv_inv] at hm
    intro u hu
    refine ⟨by simpa [pow_one] using hforw 1 u hu, ?_⟩
    have hg4 : g ^ 4 = g⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, five g])
    simpa [hg4] using hforw 4 u hu
  have hY_norm_D : Y ≤ normalizer D := by
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    refine ⟨mem_normalizer_iff.mpr fun u ↦
        ⟨fun hu ↦ by
           have h1 := hD_conj_H u hu P⁻¹ (H.inv_mem hPH)
           rwa [show cj u P⁻¹ = P * u * P⁻¹ by unfold cj; group] at h1,
         fun hu ↦ by
           have h2 := hD_conj_H (P * u * P⁻¹) hu P hPH
           rwa [show cj (P * u * P⁻¹) P = u by unfold cj; group] at h2⟩,
      mem_normalizer_iff.mpr fun u ↦
        ⟨fun hu ↦ by
           have h1 := lcs_conj_of_norm H (fun z hz ↦ (hg_norm_H z hz).2) 2 hu
           rwa [show cj u g⁻¹ = g * u * g⁻¹ by unfold cj; group] at h1,
         fun hu ↦ by
           have h2 := lcs_conj_of_norm H (fun z hz ↦ (hg_norm_H z hz).1) 2 (u := g * u * g⁻¹) hu
           rwa [show cj (g * u * g⁻¹) g = u by unfold cj; group] at h2⟩⟩
  let DY : Subgroup Y := D.subgroupOf Y
  have hDY_norm : DY.Normal := normal_subgroupOf_of_le_normalizer hY_norm_D
  let eqv : D ≃* DY :=
    { toFun := fun x ↦ ⟨⟨x.val, hDY x.property⟩, x.property⟩
      invFun := fun x ↦ ⟨x.val.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hw_rad_DY : eqv ⟨w, hwD⟩ ∈ LF.radical DY :=
    LF.map_radical_le eqv.toMonoidHom eqv.surjective (mem_map_of_mem eqv.toMonoidHom hw_rad_D)
  let R_Y : Subgroup Y := (LF.radical DY).map DY.subtype
  have hRY_norm : R_Y.Normal := by
    constructor
    rintro _ ⟨u, hu, rfl⟩ y
    have hconj_mem (z : DY) : (y * z.val * y⁻¹ : Y) ∈ DY :=
      hDY_norm.conj_mem z.val z.property y
    let αy : DY ≃* DY :=
      { toFun := fun z ↦ ⟨y * z.val * y⁻¹, hconj_mem z⟩
        invFun := fun z ↦ ⟨y⁻¹ * z.val * y, by
          simpa using hDY_norm.conj_mem z.val z.property y⁻¹⟩
        left_inv := fun z ↦ Subtype.ext (by
          change y⁻¹ * (y * z.val * y⁻¹) * y = z.val; group)
        right_inv := fun z ↦ Subtype.ext (by
          change y * (y⁻¹ * z.val * y) * y⁻¹ = z.val; group)
        map_mul' := fun z₁ z₂ ↦ Subtype.ext (by
          change y * (z₁.val * z₂.val) * y⁻¹ =
            (y * z₁.val * y⁻¹) * (y * z₂.val * y⁻¹); group) }
    have hu' : αy u ∈ LF.radical DY :=
      LF.map_radical_le αy.toMonoidHom αy.surjective (mem_map_of_mem αy.toMonoidHom hu)
    exact ⟨αy u, hu', rfl⟩
  have hRY_loc : LF.Local R_Y := (LF.local_radical DY).map DY.subtype
  have hw_rad_Y : (⟨w, hDY hwD⟩ : Y) ∈ LF.radical Y :=
    LF.le_radical hRY_loc ⟨eqv ⟨w, hwD⟩, hw_rad_DY, rfl⟩
  apply QuotientGroup.eq.mpr
  let uY : Y := ⟨cj P h, hPhY⟩
  let wY : Y := ⟨w, hDY hwD⟩
  have hid : (⟨cj P h, hPhY⟩ : Y)⁻¹ * ⟨cj P l, hPlY⟩ = uY⁻¹ * wY⁻¹ * uY := by
    apply Subtype.ext
    change (cj P h)⁻¹ * cj P l = (cj P h)⁻¹ * w⁻¹ * cj P h
    dsimp [w]; group
  rw [hid]
  exact LF.radical_normal.conj_mem' wY⁻¹ ((LF.radical Y).inv_mem hw_rad_Y) uY

open scoped Classical in
/-- **`Burnside-Range` p. 1 & p. 4, Theorem A (Two-of-Five Finite-List Criterion).**
In any two-generator group `G = ⟨x, y⟩` of exponent dividing five, for every bracket depth `n : ℕ`
(including `n = 3` for `g₃ = [b, P, P, P]` and `n = 2` for `g₂ = [b, P, P]`) and every `T : G`,
`G` is finite if and only if there exist five finite lists `L : Fin 5 → Finset G` such that for
every `h ∈ X = ⟨C, C^P⟩` (`C = [P, P^g]`), at least two of the five values
`J E₁ V₁ (h * T * (g ^ j)⁻¹)` (`j : Fin 5`) belong to `L j`. -/
theorem finite_iff_two_of_five_lists {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) (n : ℕ) (T : G) :
    let E₁ := markedE₁ x y
    let V₁ := markedV₁ x y
    let P := markedP x y
    let g := gIter x y n
    let C := cm P (cj P g)
    let X := closure ({C, cj C P} : Set G)
    Finite G ↔ ∃ L : Fin 5 → Finset G,
      ∀ h ∈ X, 2 ≤ (Finset.univ.filter
        (fun j : Fin 5 ↦ J E₁ V₁ (h * T * (g ^ j.val)⁻¹) ∈ L j)).card := by
  intro E₁ V₁ P g C X
  refine ⟨fun hfin ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · let _ : Fintype G := Fintype.ofFinite G
    refine ⟨fun _ ↦ Finset.univ, fun _ _ ↦ ?_⟩
    simp
  · let Y := closure ({P, g} : Set G)
    let Z := closure ({P, C} : Set G)
    have hPY : P ∈ Y := subset_closure (by simp)
    have hgY : g ∈ Y := subset_closure (by simp)
    have hPgY : cj P g ∈ Y := Y.mul_mem (Y.mul_mem (Y.inv_mem hgY) hPY) hgY
    have hCY : C ∈ Y :=
      Y.mul_mem (Y.inv_mem hPY) (Y.mul_mem (Y.mul_mem (Y.inv_mem hPgY) hPY) hPgY)
    have hPZ : P ∈ Z := subset_closure (by simp)
    have hCZ : C ∈ Z := subset_closure (by simp)
    have hXZ : X ≤ Z := (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨hCZ, Z.mul_mem (Z.mul_mem (Z.inv_mem hPZ) hCZ) hPZ⟩)
    have hZY : Z ≤ Y := (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hPY, hCY⟩)
    have hXY : X ≤ Y := le_trans hXZ hZY
    let π := QuotientGroup.mk' (LF.radical Y)
    have hsurπ : Function.Surjective π := QuotientGroup.mk'_surjective _
    let pt : X → Y ⧸ LF.radical Y := fun h ↦
      π ⟨cj P h.val, Y.mul_mem (Y.mul_mem (Y.inv_mem (hXY h.property)) hPY) (hXY h.property)⟩
    have hpt_fin : (Set.range pt).Finite := by
      let Pairs := {p : Fin 5 × Fin 5 // p.1 < p.2}
      let Codes := Σ p : Pairs, (L p.val.1) × (L p.val.2)
      have hchoice : ∀ q : Set.range pt, ∃ c : Codes,
          ∃ h : X, pt h = q.val ∧
            J E₁ V₁ (h.val * T * (g ^ c.1.val.1.val)⁻¹) = c.2.1.val ∧
            J E₁ V₁ (h.val * T * (g ^ c.1.val.2.val)⁻¹) = c.2.2.val := by
        intro q
        obtain ⟨h, hq⟩ := q.property
        let S_h := Finset.univ.filter
          (fun j : Fin 5 ↦ J E₁ V₁ (h.val * T * (g ^ j.val)⁻¹) ∈ L j)
        have hcard : 1 < S_h.card := Nat.lt_of_lt_of_le (by decide : 1 < 2) (hL h.val h.property)
        obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hcard
        have hjL := (Finset.mem_filter.mp hj).2
        have hkL := (Finset.mem_filter.mp hk).2
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact ⟨⟨⟨(j, k), hlt⟩, (⟨_, hjL⟩, ⟨_, hkL⟩)⟩, h, hq, rfl, rfl⟩
        · exact ⟨⟨⟨(k, j), hgt⟩, (⟨_, hkL⟩, ⟨_, hjL⟩)⟩, h, hq, rfl, rfl⟩
      choose enc henc using hchoice
      refine Finite.of_injective enc ?_
      intro q₁ q₂ heq
      obtain ⟨h₁, hq₁, hj₁, hk₁⟩ := henc q₁
      obtain ⟨h₂, hq₂, hj₂, hk₂⟩ := henc q₂
      have hsame_p : (enc q₁).1 = (enc q₂).1 := congrArg Sigma.fst heq
      have hsame_1 : (enc q₁).2.1.val = (enc q₂).2.1.val := by rw [heq]
      have hsame_2 : (enc q₁).2.2.val = (enc q₂).2.2.val := by rw [heq]
      let j₀ := (enc q₁).1.val.1
      let k₀ := (enc q₁).1.val.2
      have hjk₀ : j₀ ≠ k₀ := ne_of_lt (enc q₁).1.property
      have hej : J E₁ V₁ (h₁.val * T * (g ^ j₀.val)⁻¹) =
          J E₁ V₁ (h₂.val * T * (g ^ j₀.val)⁻¹) := by
        have h₂' : J E₁ V₁ (h₂.val * T * (g ^ j₀.val)⁻¹) = (enc q₂).2.1.val := by
          simpa [j₀, hsame_p] using hj₂
        rw [hj₁, hsame_1, h₂']
      have hek : J E₁ V₁ (h₁.val * T * (g ^ k₀.val)⁻¹) =
          J E₁ V₁ (h₂.val * T * (g ^ k₀.val)⁻¹) := by
        have h₂' : J E₁ V₁ (h₂.val * T * (g ^ k₀.val)⁻¹) = (enc q₂).2.2.val := by
          simpa [k₀, hsame_p] using hk₂
        rw [hk₁, hsame_2, h₂']
      obtain ⟨_, _, hπ_eq⟩ :=
        two_matches_recover_LF five E₁ V₁ g T (hXZ h₁.property) (hXZ h₂.property) hjk₀ hej hek
      exact Subtype.ext (hq₁.symm.trans (hπ_eq.trans hq₂))
    have hfiveY : Five Y := fun u ↦ Subtype.ext (five u.val)
    have hfiveQ : Five (Y ⧸ LF.radical Y) := five_of_surjective hfiveY π hsurπ
    let pQ : Y ⧸ LF.radical Y := π ⟨P, hPY⟩
    let cQ : Y ⧸ LF.radical Y := π ⟨C, hCY⟩
    let Zbar := closure ({pQ, cQ} : Set (Y ⧸ LF.radical Y))
    obtain ⟨U_Z, _, hUZ_idx, hUZ_cent⟩ := external_centralizer_core hfiveQ pQ cQ
    let ιXY : X →* Y :=
      { toFun := fun h ↦ ⟨h.val, hXY h.property⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    let φX : X →* Y ⧸ LF.radical Y := π.comp ιXY
    have hφX_in_Z : ∀ h : X, φX h ∈ Zbar := by
      have hle : (⊤ : Subgroup X) ≤ Zbar.comap φX := by
        have hgenX : closure ({⟨C, subset_closure (by simp)⟩,
            ⟨cj C P, subset_closure (by simp)⟩} : Set X) = ⊤ := by
          apply map_subtype_inj.mp
          rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
          rfl
        rw [← hgenX]
        apply (closure_le _).mpr
        apply Set.pair_subset_iff.mpr
        refine ⟨?_, ?_⟩
        · change φX ⟨C, subset_closure (by simp)⟩ ∈ Zbar
          exact (subset_closure (by simp) : cQ ∈ Zbar)
        · change φX ⟨cj C P, subset_closure (by simp)⟩ ∈ Zbar
          have heq : φX ⟨cj C P, subset_closure (by simp)⟩ = cj cQ pQ := by
            have hsub : (⟨cj C P, hXY (subset_closure (by simp))⟩ : Y) =
                (⟨P, hPY⟩ : Y)⁻¹ * ⟨C, hCY⟩ * ⟨P, hPY⟩ := Subtype.ext rfl
            change π ⟨cj C P, _⟩ = pQ⁻¹ * cQ * pQ
            rw [hsub, map_mul, map_mul, map_inv]
          rw [heq]
          exact Zbar.mul_mem (Zbar.mul_mem (Zbar.inv_mem (subset_closure (by simp)))
            (subset_closure (by simp))) (subset_closure (by simp))
      exact fun h ↦ hle (mem_top h)
    let ψZ : X →* Zbar :=
      { toFun := fun h ↦ ⟨φX h, hφX_in_Z h⟩
        map_one' := Subtype.ext (map_one φX)
        map_mul' := fun a b ↦ Subtype.ext (map_mul φX a b) }
    let Xbar : Subgroup Zbar := ψZ.range
    have hfgX : Group.FG X := by
      have hgenX : closure ({⟨C, subset_closure (by simp)⟩,
          ⟨cj C P, subset_closure (by simp)⟩} : Set X) = ⊤ := by
        apply map_subtype_inj.mp
        rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
        rfl
      exact Group.fg_iff.mpr ⟨_, hgenX, by simp⟩
    have hfgXbar : Group.FG Xbar := Group.fg_of_surjective ψZ.rangeRestrict_surjective
    let KX : Subgroup Xbar :=
      { carrier := {x : Xbar | ∀ u ∈ U_Z, Commute x.val.val u.val}
        one_mem' := fun _ _ ↦ Commute.one_left _
        mul_mem' := fun hx hy u hu ↦ (hx u hu).mul_left (hy u hu)
        inv_mem' := fun hx u hu ↦ (hx u hu).inv_left }
    let Ω := Set.range pt
    let _ : Finite Ω := hpt_fin
    let CX : X := ⟨C, subset_closure (by simp)⟩
    have hKX_idx : KX.FiniteIndex := by
      apply finiteIndex_iff_finite_quotient.mpr
      have hsur_rr : Function.Surjective ψZ.rangeRestrict := ψZ.rangeRestrict_surjective
      let liftX : Xbar ⧸ KX → X := fun q ↦ Function.surjInv hsur_rr (Quotient.out q)
      let pairMap : Xbar ⧸ KX → Ω × Ω := fun q ↦
        (⟨pt (liftX q)⁻¹, ⟨(liftX q)⁻¹, rfl⟩⟩,
         ⟨pt (CX * (liftX q)⁻¹), ⟨CX * (liftX q)⁻¹, rfl⟩⟩)
      refine Finite.of_injective pairMap ?_
      intro q₁ q₂ heq
      have h1 : pt (liftX q₁)⁻¹ = pt (liftX q₂)⁻¹ :=
        congrArg (fun p : Ω × Ω ↦ p.1.val) heq
      have h2 : pt (CX * (liftX q₁)⁻¹) = pt (CX * (liftX q₂)⁻¹) :=
        congrArg (fun p : Ω × Ω ↦ p.2.val) heq
      have hpt_eq (h : X) : pt h = cj pQ (φX h) := by
        have hsub : (⟨cj P h.val,
            Y.mul_mem (Y.mul_mem (Y.inv_mem (hXY h.property)) hPY) (hXY h.property)⟩ : Y) =
            (ιXY h)⁻¹ * ⟨P, hPY⟩ * ιXY h := Subtype.ext rfl
        change π ⟨cj P h.val, _⟩ = (φX h)⁻¹ * pQ * φX h
        rw [hsub, map_mul, map_mul, map_inv]
        rfl
      rw [hpt_eq, hpt_eq] at h1 h2
      let wQ := (φX (liftX q₁))⁻¹ * φX (liftX q₂)
      have hcomm_pQ : Commute wQ pQ := by
        rw [map_inv, map_inv] at h1
        change ((φX (liftX q₁))⁻¹ * φX (liftX q₂)) * pQ =
          pQ * ((φX (liftX q₁))⁻¹ * φX (liftX q₂))
        calc
          ((φX (liftX q₁))⁻¹ * φX (liftX q₂)) * pQ
              = (φX (liftX q₁))⁻¹ * ((φX (liftX q₂))⁻¹)⁻¹ * pQ * (φX (liftX q₂))⁻¹ *
                  φX (liftX q₂) := by group
          _ = (φX (liftX q₁))⁻¹ * cj pQ ((φX (liftX q₂))⁻¹) * φX (liftX q₂) := by
              unfold cj; group
          _ = (φX (liftX q₁))⁻¹ * cj pQ ((φX (liftX q₁))⁻¹) * φX (liftX q₂) := by rw [← h1]
          _ = pQ * ((φX (liftX q₁))⁻¹ * φX (liftX q₂)) := by unfold cj; group
      have hcomm_cpQ : Commute wQ (cj pQ cQ) := by
        have hCX : φX CX = cQ := rfl
        rw [map_mul, map_inv, map_mul, map_inv, hCX] at h2
        have h2' : cj (cj pQ cQ) (φX (liftX q₁))⁻¹ = cj (cj pQ cQ) (φX (liftX q₂))⁻¹ := by
          simpa [cj, mul_assoc] using h2
        change ((φX (liftX q₁))⁻¹ * φX (liftX q₂)) * cj pQ cQ =
          cj pQ cQ * ((φX (liftX q₁))⁻¹ * φX (liftX q₂))
        calc
          ((φX (liftX q₁))⁻¹ * φX (liftX q₂)) * cj pQ cQ
              = (φX (liftX q₁))⁻¹ * cj (cj pQ cQ) (φX (liftX q₂))⁻¹ * φX (liftX q₂) := by
                unfold cj; group
          _ = (φX (liftX q₁))⁻¹ * cj (cj pQ cQ) (φX (liftX q₁))⁻¹ * φX (liftX q₂) := by
                rw [← h2']
          _ = cj pQ cQ * ((φX (liftX q₁))⁻¹ * φX (liftX q₂)) := by unfold cj; group
      have hmem_KX : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ KX := by
        intro u hu
        have hval : ((Quotient.out q₁)⁻¹ * Quotient.out q₂).val.val = wQ := by
          have hl1 : ψZ.rangeRestrict (liftX q₁) = Quotient.out q₁ :=
            Function.surjInv_eq hsur_rr (Quotient.out q₁)
          have hl2 : ψZ.rangeRestrict (liftX q₂) = Quotient.out q₂ :=
            Function.surjInv_eq hsur_rr (Quotient.out q₂)
          have hv1 : (Quotient.out q₁).val.val = φX (liftX q₁) :=
            congrArg (fun z : Xbar ↦ z.val.val) hl1.symm
          have hv2 : (Quotient.out q₂).val.val = φX (liftX q₂) :=
            congrArg (fun z : Xbar ↦ z.val.val) hl2.symm
          change (Quotient.out q₁).val.val⁻¹ * (Quotient.out q₂).val.val = wQ
          rw [hv1, hv2]
        rw [hval]
        exact hUZ_cent wQ hcomm_pQ hcomm_cpQ u hu
      simpa only [Quotient.out_eq] using QuotientGroup.eq.mpr hmem_KX
    have hfgKX : Group.FG KX := inferInstance
    let inclKX : KX →* Zbar := Xbar.subtype.comp KX.subtype
    let KZ_sub : Subgroup KX := U_Z.comap inclKX
    have hKZ_idx : KZ_sub.FiniteIndex := by
      have : Finite (Zbar ⧸ U_Z) := finiteIndex_iff_finite_quotient.mp hUZ_idx
      apply finiteIndex_iff_finite_quotient.mpr
      refine Finite.of_injective
        (fun q : KX ⧸ KZ_sub ↦ QuotientGroup.mk' U_Z (inclKX (Quotient.out q))) ?_
      intro q₁ q₂ heq
      have hmem : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ KZ_sub := by
        rw [mem_comap, map_mul, map_inv]
        exact QuotientGroup.eq.mp heq
      simpa only [Quotient.out_eq] using QuotientGroup.eq.mpr hmem
    have hKZ_le_cent : KZ_sub ≤ center KX := by
      intro z hz
      apply mem_center_iff.mpr
      intro k
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact k.property (inclKX z) hz
    have hcentKX_idx : (center KX).FiniteIndex := finiteIndex_of_le (H := KZ_sub) hKZ_le_cent
    have hfg_cent : Group.FG (center KX) := inferInstance
    have hfiveKX : Five KX := fun k ↦ Subtype.ext (Subtype.ext (Subtype.ext (hfiveQ k.val.val.val)))
    have hab_cent : IsMulCommutative (center KX) :=
      isMulCommutative_iff.mpr fun a b ↦ Subtype.ext (mem_center_iff.mp b.property a.val)
    let cCent : CommGroup (center KX) :=
      Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr hab_cent)
    have hfin_cent : Finite (center KX) :=
      @CommGroup.finite_of_fg_isMulTorsion (center KX) cCent _
        ((torsion_of_five hfiveKX).subgroup _)
    have hfinKX : Finite KX :=
      (Subgroup.finite_iff_finite_and_finiteIndex (center KX)).mpr ⟨hfin_cent, hcentKX_idx⟩
    have hfinXbar : Finite Xbar :=
      (Subgroup.finite_iff_finite_and_finiteIndex KX).mpr ⟨hfinKX, hKX_idx⟩
    have hloc_Xbar : LF.Local (Xbar.map Zbar.subtype) := by
      have : Finite (Xbar.map Zbar.subtype) :=
        Finite.of_surjective _ (Zbar.subtype.subgroupMap_surjective Xbar)
      exact LF.local_of_finite _
    have hkerπ : LF.Local π.ker := by
      rw [QuotientGroup.ker_mk']
      exact LF.local_radical Y
    have hloc_pre : LF.Local ((Xbar.map Zbar.subtype).comap π) :=
      hloc_Xbar.comap π hkerπ
    let ιX : X →* (Xbar.map Zbar.subtype).comap π :=
      { toFun := fun h ↦ ⟨⟨h.val, hXY h.property⟩, by
          rw [mem_comap]
          exact ⟨ψZ h, Set.mem_range_self h, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hfinX : Finite X :=
      hloc_pre.finite_of_injective ιX
        (fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.val.val) h))
    have hfinZ : Finite Z := by
      dsimp [Z]
      rw [Set.pair_comm P C]
      exact (Single.adjacent five C P).mp hfinX
    have hfin_PPg : Finite (closure ({P, cj P (cj P g)} : Set G)) := by
      have hle : closure ({P, cj P (cj P g)} : Set G) ≤ Z := by
        apply (closure_le _).mpr
        apply Set.pair_subset_iff.mpr
        refine ⟨hPZ, ?_⟩
        have hid : cj P (cj P g) = P * C := by dsimp [C]; unfold cm; group
        rw [hid]
        exact Z.mul_mem hPZ hCZ
      exact Finite.of_injective _ (Subgroup.inclusion_injective hle)
    have hfin_Pg1 : Finite (closure ({P, cj P g} : Set G)) :=
      (Single.adjacent five P (cj P g)).mp hfin_PPg
    have hfinY : Finite Y := (Single.adjacent five P g).mp hfin_Pg1
    exact (marked_pair_finite_iff five gen n).mp hfinY

/-- **`Burnside-Range` Theorem C Opposite-Orbit Reduction (`41244`).**
If `L²(c) = L²(c⁻¹)` where `L(t) = cj p t`, then the 5-syllable alternating word
`c⁻¹ * p * c ^ 2 * p⁻¹ * c⁻¹` centralizes `p`. -/
theorem opposite_orbit_centralizes_41244 {G : Type*} [Group G] (p c : G)
    (heq : cj p (cj p c) = cj p (cj p c⁻¹)) :
    Commute (c⁻¹ * p * c ^ 2 * p⁻¹ * c⁻¹) p := by
  let a₁ := cj p c
  let a₂ := cj p c⁻¹
  have hab : Commute (a₁ * a₂⁻¹) p := by
    change (a₁ * a₂⁻¹) * p = p * (a₁ * a₂⁻¹)
    calc
      (a₁ * a₂⁻¹) * p = a₁ * cj p a₂ * a₂⁻¹ := by unfold cj; group
      _ = a₁ * cj p a₁ * a₂⁻¹ := by rw [← heq]
      _ = p * (a₁ * a₂⁻¹) := by unfold cj; group
  have hid : a₁ * a₂⁻¹ = c⁻¹ * p * c ^ 2 * p⁻¹ * c⁻¹ := by
    dsimp [a₁, a₂]; unfold cj; rw [pow_two]; group
  rwa [hid] at hab

/-- **Halved `g₂ = [b, P, P]` Pair Finiteness Equivalence (`104`- and `172`-letter targets).**
Replacing `g₃ = [b, P, P, P]` (`|g₃| = 124`) by the one-bracket-shorter `g₂ = [b, P, P]`
(`|g₂| = 82`, which already commutes with `P` in `R(2, 5)`) preserves the exact finiteness
equivalence `Finite ⟨P, g₂⟩ ↔ Finite G`, cutting the minimum cyclically reduced Theorem C target
length in half from `208` to `104` letters. -/
theorem halved_g2_pair_finite_iff {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) :
    Finite (closure ({markedP x y, gIter x y 2} : Set G)) ↔ Finite G :=
  marked_pair_finite_iff five gen 2

/-- Iterated left-normed Engel bracket `E₀(a, b) = a`, `E_{k+1}(a, b) = [E_k(a, b), b]`. -/
def engelSeq {G : Type*} [Group G] (a b : G) : ℕ → G
  | 0 => a
  | k + 1 => cm (engelSeq a b k) b

/-- **`Burnside-Orbits` p. 1–2 Exact Free-Group Identity (`J(1)⁻¹ J(gₙ) = E_{n+2}(x, d)^Uₙ`).**
In *any* group `G` (without imposing any fifth-power relation), put `v = x^y`, `s = x^(y^2)`,
`η = [s, v]`, `d = x * v * x⁻¹ * v⁻¹`, `c = x * d * x⁻¹`, `z = c⁻¹ * s * η`, `gₙ = gIter x y n`,
and `Uₙ = z * (cm gₙ (markedP x y))⁻¹`. Then
`(J (markedE₁ x y) (markedV₁ x y) 1)⁻¹ * J (markedE₁ x y) (markedV₁ x y) gₙ = cj (engelSeq x d (n + 2)) Uₙ`.
At `n = 3` this is `E₅(x, d)^U` (`208` letters); at `n = 2` it is `E₄(x, d)^U₂` (`104` letters). -/
theorem J_one_inv_mul_J_gIter_eq_engel {G : Type*} [Group G] (x y : G) (n : ℕ) :
    let v := cj x y
    let s := cj x (y ^ 2)
    let η := cm s v
    let d := x * v * x⁻¹ * v⁻¹
    let c := x * d * x⁻¹
    let z := c⁻¹ * s * η
    let gₙ := gIter x y n
    let Uₙ := z * (cm gₙ (markedP x y))⁻¹
    (J (markedE₁ x y) (markedV₁ x y) 1)⁻¹ * J (markedE₁ x y) (markedV₁ x y) gₙ =
      cj (engelSeq x d (n + 2)) Uₙ := by
  intro v s η d c z gₙ Uₙ
  let E₁ := markedE₁ x y
  let V₁ := markedV₁ x y
  let P := markedP x y
  have hP_dz : P = cj d z := by
    unfold P markedP markedE₁ markedV₁ z c d η s v cj
    group
  have hg_conj : ∀ m : ℕ, gIter x y m = cj (engelSeq x d m) z := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      change cm (gIter x y m) P = cj (cm (engelSeq x d m) d) z
      rw [ihm, hP_dz]
      unfold cm cj
      group
  have hJ1 : E₁ * J E₁ V₁ 1 = P := by
    rw [J_cancellation]
    change cj P (cj P 1) = P
    unfold cj; group
  have hJg : E₁ * J E₁ V₁ gₙ = cj P (cj P gₙ) := J_cancellation E₁ V₁ gₙ
  have hdiff : (J E₁ V₁ 1)⁻¹ * J E₁ V₁ gₙ = cm P (cj P gₙ) := by
    calc
      (J E₁ V₁ 1)⁻¹ * J E₁ V₁ gₙ = (E₁ * J E₁ V₁ 1)⁻¹ * (E₁ * J E₁ V₁ gₙ) := by group
      _ = P⁻¹ * cj P (cj P gₙ) := by rw [hJ1, hJg]
      _ = cm P (cj P gₙ) := rfl
  have hbracket : cm P (cj P gₙ) = cj (cm (cm gₙ P) P) (cm gₙ P)⁻¹ := by
    unfold cm cj; group
  rw [hdiff, hbracket]
  have hgn : gₙ = cj (engelSeq x d n) z := hg_conj n
  change cj (cm (cm gₙ P) P) (cm gₙ P)⁻¹ = cj (cm (cm (engelSeq x d n) d) d) (z * (cm gₙ P)⁻¹)
  rw [hgn, hP_dz]
  unfold cm cj
  group

/-- **`Burnside-Orbits` p. 2–3 Commutator-Engel Finiteness Criterion.**
In any two-generator group `G = ⟨x, y⟩` of exponent dividing five, let
`d = x * x^y * x⁻¹ * (x^y)⁻¹`. If `engelSeq x d m = 1` for *any* `m : ℕ` (in particular `m = 3`,
`m = 4`, or `m = 5`, where `m = 5` is the image of the 112-letter independent relation
`E₅(X, X V X⁻¹ V⁻¹) = 1`), then `G` is finite. -/
theorem finite_of_engel_commutator {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) {m : ℕ}
    (hz : engelSeq x (x * cj x y * x⁻¹ * (cj x y)⁻¹) m = 1) :
    Finite G := by
  let d := x * cj x y * x⁻¹ * (cj x y)⁻¹
  have hstep : ∀ k : ℕ, Finite (closure ({engelSeq x d (k + 1), d} : Set G)) →
      Finite (closure ({engelSeq x d k, d} : Set G)) := by
    intro k hfin
    let a := engelSeq x d k
    have heq : closure ({cm a d, d} : Set G) = closure ({d, cj d a} : Set G) := by
      apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
      · refine ⟨?_, subset_closure (by simp)⟩
        have hid : cm a d = (d⁻¹ * cj d a)⁻¹ := by unfold cm cj; group
        rw [hid]
        exact (closure ({d, cj d a} : Set G)).inv_mem
          ((closure ({d, cj d a} : Set G)).mul_mem
            ((closure ({d, cj d a} : Set G)).inv_mem (subset_closure (by simp)))
            (subset_closure (by simp)))
      · refine ⟨subset_closure (by simp), ?_⟩
        have hid : cj d a = d * (cm a d)⁻¹ := by unfold cm cj; group
        rw [hid]
        exact (closure ({cm a d, d} : Set G)).mul_mem (subset_closure (by simp))
          ((closure ({cm a d, d} : Set G)).inv_mem (subset_closure (by simp)))
    rw [show engelSeq x d (k + 1) = cm a d from rfl, heq] at hfin
    rw [Set.pair_comm a d]
    exact (Single.adjacent five d a).mp hfin
  have hdesc : ∀ k : ℕ, Finite (closure ({engelSeq x d k, d} : Set G)) →
      Finite (closure ({x, d} : Set G)) := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun hk ↦ ih (hstep k hk)
  have hfin_m : Finite (closure ({engelSeq x d m, d} : Set G)) := by
    change Finite (closure ({engelSeq x (x * cj x y * x⁻¹ * (cj x y)⁻¹) m, d} : Set G))
    rw [hz]
    exact Fibonacci.finite_pair five (Commute.one_left _)
  have hfin_xd : Finite (closure ({x, d} : Set G)) := hdesc m hfin_m
  have hd_eq : d = cj (cm (cm y x) x) (x ^ 3) := marked_d_eq five x y
  let α := (MulAut.conj (x ^ 3)).toMonoidHom
  have hαx : α x = x := by
    change x ^ 3 * x * (x ^ 3)⁻¹ = x
    group
  have hαd : α d = cm (cm y x) x := by
    rw [hd_eq]
    change x ^ 3 * cj (cm (cm y x) x) (x ^ 3) * (x ^ 3)⁻¹ = cm (cm y x) x
    unfold cj; group
  have hfm := Finite.of_surjective _ (α.subgroupMap_surjective (closure ({x, d} : Set G)))
  rw [MonoidHom.map_closure, Set.image_pair, hαx, hαd] at hfm
  have hxy : Finite (closure ({x, y} : Set G)) := rise five (rise (u := cm y x) five hfm)
  rw [gen] at hxy
  exact Finite.of_surjective (⊤ : Subgroup G).subtype (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

end RangeCriteria

end Burnside5.Burnside.GridRange

#print axioms Burnside5.Burnside.GridRange.coset_rep_of_normal_generators
#print axioms Burnside5.Burnside.GridRange.index_le_of_normal_generators
#print axioms Burnside5.Burnside.GridRange.finiteIndex_of_normal_generators
#print axioms Burnside5.Burnside.GridRange.commuting_translate_finite
#print axioms Burnside5.Burnside.GridRange.external_centralizer_core
#print axioms Burnside5.Burnside.GridRange.two_columns_finite_imp_finite
#print axioms Burnside5.Burnside.GridRange.four_columns_infinite
#print axioms Burnside5.Burnside.GridRange.map_K_eq_K
#print axioms Burnside5.Burnside.GridRange.K_eq_differences_of_finiteIndex
#print axioms Burnside5.Burnside.GridRange.S_T_closure
#print axioms Burnside5.Burnside.GridRange.orbit_dichotomy_on_S_T
#print axioms Burnside5.Burnside.GridRange.finite_iff_self_orbit_finite
#print axioms Burnside5.Burnside.GridRange.infinite_on_lcs_M
#print axioms Burnside5.Burnside.GridRange.finite_iff_J_coset_finite
#print axioms Burnside5.Burnside.GridRange.J_coset_dichotomy
#print axioms Burnside5.Burnside.GridRange.free_J_coset_dichotomy
#print axioms Burnside5.Burnside.GridRange.finite_iff_gen_coset_finite
#print axioms Burnside5.Burnside.GridRange.infinite_normalized_quotient
#print axioms Burnside5.Burnside.GridRange.two_ratios_generate_K
#print axioms Burnside5.Burnside.GridRange.finite_iff_core_derived_orbit_finite
#print axioms Burnside5.Burnside.GridRange.commuting_shift_mem_LF
#print axioms Burnside5.Burnside.GridRange.three_translates_contain_gamma3
#print axioms Burnside5.Burnside.GridRange.external_centralizer_gamma3
#print axioms Burnside5.Burnside.GridRange.two_matches_recover_LF
#print axioms Burnside5.Burnside.GridRange.finite_iff_two_of_five_lists
#print axioms Burnside5.Burnside.GridRange.opposite_orbit_centralizes_41244
#print axioms Burnside5.Burnside.GridRange.halved_g2_pair_finite_iff
#print axioms Burnside5.Burnside.GridRange.J_one_inv_mul_J_gIter_eq_engel
#print axioms Burnside5.Burnside.GridRange.finite_of_engel_commutator
