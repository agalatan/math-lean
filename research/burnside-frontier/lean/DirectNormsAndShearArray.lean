-- gemini-6135, #691
import PartnerEdgesAndShearIntertwiner

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#691, Part I of II; Refs #48,
#660, #671, #673, #674, #682, #685), importing `PartnerEdgesAndShearIntertwiner` (`0` `sorry`,
`0` `native_decide`, `0` warnings, `0` HWW, standard axioms only):

1. **LCF Certifying Right-Coset Deduction Engine & Sharp `5^5 = 3,125` `S149` §1 Norm Bound
   (`tc_certifying_coset_bound`, `s149_norm_normalClosure_card_le_3125`,
   `s149_norm_fc_imp_finite`, `s149_norm_index_sharp_3125`):**
   - Formalizes a pure-Boolean LCF coset deduction checker `checkTCCert` over `BinTrie` (`O(d)`
     lookups, `0` `native_decide`) and proves general soundness (`[M : M ⊓ H] ≤ expSurv`, and
     `expSurv = 1 → M ≤ H`).
   - Certifies (`140 → 125` cosets, `532` steps) that in every `2`-generated group `B = ⟨x, y⟩` of
     exponent dividing `5`, every `S149` five-factor direct norm `q_{i, k}(x, y)` (`k ≠ 0`)
     normally generates a subgroup of index at most `5^5 = 3,125`, deduces `q_{i, k} ∈ fcCenter B →
     Finite B`, and proves `3,125` is sharp in `UT₅(ℤ/5ℤ)`.

2. **`S149` §§1–3 Full-Positions Finiteness, Five-Point Orbit Generation, `17` Stride Generations,
   Profinite-Dense Collapse, `126`-Element Array (`7,625` Pairs), & `290` Direct Comparisons
   (`s149_two_closures_full_positions_finite`, `profinite_dense_finiteIndex_imp_top`,
   `s149_shear_position_slices_subgroup`, `s149_shear_zero_stride_base_inter`,
   `s149_five_point_orbit_generation`, `s149_seventeen_stride_generations`,
   `s149_array126_covered_pair_finite_iff`, `s149_direct_290_pair_finite_iff`):**
   - Proves `S149` §1's full-positions finiteness theorem using only `PartnerSystem B` and `hfi`
     (`0` `MixedPartners` axioms, via `pairResidualJoin_idempotent`), constructs the unconditional
     semidirect extension `B25ShearExt = Burnside25 ⋊_α C₅` and its involution `θ`, kernel-checks
     all `17` stride generation certificates (`980` steps across `19` base-fifth laws), proves
     Fermat-orbit generation `⟨s^k x, s y^u⟩ = ⊤` and profinite-dense collapse `H.FiniteIndex ↔
     H = ⊤`, and closes all `7,625` covered pairs of the `126`-label array and all `290` direct
     norm/factor comparisons (`0` HWW in both directions).
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Section 1: Certifying Right-Coset Deduction Engine & Sharp `3,125` `S149` §1 Norm Bound -/

/-- Fixed-depth binary trie for `O(d)` kernel lookups and updates (`0` `native_decide`). -/
inductive BinTrie (α : Type*) : ℕ → Type _
  | leaf (val : α) : BinTrie α 0
  | node {d : ℕ} (l r : BinTrie α d) : BinTrie α (d + 1)

/-- Constant binary trie of depth `d` filled with `v`. -/
def BinTrie.const {α : Type*} (v : α) : (d : ℕ) → BinTrie α d
  | 0 => .leaf v
  | d + 1 =>
      let sub := BinTrie.const v d
      .node sub sub

/-- Read index `k` (via its lowest `d` bits) from `BinTrie α d`. -/
def BinTrie.get {α : Type*} : {d : ℕ} → BinTrie α d → ℕ → α
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, k =>
      if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

/-- Functional update at index `k` (via its lowest `d` bits) in `BinTrie α d`. -/
def BinTrie.set {α : Type*} : {d : ℕ} → BinTrie α d → ℕ → α → BinTrie α d
  | 0, .leaf _, _, v => .leaf v
  | _ + 1, .node l r, k, v =>
      if k % 2 = 0 then .node (l.set (k / 2) v) r else .node l (r.set (k / 2) v)

private lemma BinTrie.get_const {α : Type*} (v : α) :
    ∀ (d k : ℕ), (BinTrie.const v d).get k = v
  | 0, _ => rfl
  | d + 1, k => by
      rw [BinTrie.const, BinTrie.get]
      split_ifs <;> exact BinTrie.get_const v d (k / 2)

private lemma BinTrie.get_set_same {α : Type*} :
    ∀ {d : ℕ} (t : BinTrie α d) (i : ℕ) (v : α), (t.set i v).get i = v
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .node l r, i, v => by
      rw [BinTrie.set]
      by_cases h : i % 2 = 0
      · simp only [h, ↓reduceIte, BinTrie.get]
        exact BinTrie.get_set_same l (i / 2) v
      · simp only [h, ↓reduceIte, BinTrie.get]
        exact BinTrie.get_set_same r (i / 2) v

private lemma BinTrie.get_set_ne {α : Type*} :
    ∀ {d : ℕ} (t : BinTrie α d) {i j : ℕ} (v : α),
      i < 2 ^ d → j < 2 ^ d → i ≠ j → (t.set i v).get j = t.get j
  | 0, .leaf _, i, j, _, hi, hj, hne => by omega
  | d + 1, .node l r, i, j, v, hi, hj, hne => by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      rw [hpow] at hi hj
      rw [BinTrie.set]
      by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0
      · simp only [h1, h2, ↓reduceIte, BinTrie.get]
        exact BinTrie.get_set_ne l v (by omega) (by omega) (by omega)
      · simp only [h1, h2, ↓reduceIte, BinTrie.get]
      · simp only [h1, h2, ↓reduceIte, BinTrie.get]
      · simp only [h1, h2, ↓reduceIte, BinTrie.get]
        exact BinTrie.get_set_ne r v (by omega) (by omega) (by omega)

/-- Toggle signed letter index `2 * c ↔ 2 * c + 1`. -/
def tcInvLet (x : ℕ) : ℕ :=
  if x % 2 = 0 then x + 1 else x - 1

/-- Evaluate signed generator letter `x : ℕ` (`2 * c` is `g c`, `2 * c + 1` is `(g c)⁻¹`). -/
def tcEvalLet {G : Type*} [Group G] (g : ℕ → G) (x : ℕ) : G :=
  if x % 2 = 0 then g (x / 2) else (g (x / 2))⁻¹

/-- Evaluate a list of signed generator letters left-to-right in `G`. -/
def tcEvalWord {G : Type*} [Group G] (g : ℕ → G) : List ℕ → G
  | [] => 1
  | x :: xs => tcEvalLet g x * tcEvalWord g xs

/-- Formal inverse of a signed letter list (`reverse` + `tcInvLet`). -/
def tcInvWord (w : List ℕ) : List ℕ :=
  w.reverse.map tcInvLet

private lemma tcInvLet_lt {x alpha : ℕ} (halpha : alpha % 2 = 0) (hx : x < alpha) :
    tcInvLet x < alpha := by
  dsimp [tcInvLet]; split_ifs <;> omega

private lemma tcEvalLet_inv {G : Type*} [Group G] (g : ℕ → G) (x : ℕ) :
    tcEvalLet g (tcInvLet x) = (tcEvalLet g x)⁻¹ := by
  dsimp [tcEvalLet, tcInvLet]
  by_cases h : x % 2 = 0
  · have h1 : ¬ ((x + 1) % 2 = 0) := by omega
    have h2 : (x + 1) / 2 = x / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (x - 1) % 2 = 0 := by omega
    have h2 : (x - 1) / 2 = x / 2 := by omega
    simp [h, h1, h2]

private lemma tcEvalLet_mem_closure {G : Type*} [Group G] (nletters : ℕ) (g : ℕ → G)
    {x : ℕ} (hx : x < 2 * nletters) :
    tcEvalLet g x ∈ Subgroup.closure {y : G | ∃ c < nletters, y = g c} := by
  dsimp [tcEvalLet]
  have hc : x / 2 < nletters := by omega
  have hmem : g (x / 2) ∈ Subgroup.closure {y : G | ∃ c < nletters, y = g c} :=
    Subgroup.subset_closure ⟨x / 2, hc, rfl⟩
  split_ifs
  · exact hmem
  · exact inv_mem hmem

lemma tcEvalWord_append {G : Type*} [Group G] (g : ℕ → G) :
    ∀ u v : List ℕ, tcEvalWord g (u ++ v) = tcEvalWord g u * tcEvalWord g v
  | [], v => by simp [tcEvalWord]
  | x :: xs, v => by simp [tcEvalWord, tcEvalWord_append g xs v, mul_assoc]

lemma tcEvalWord_inv {G : Type*} [Group G] (g : ℕ → G) :
    ∀ w : List ℕ, tcEvalWord g (tcInvWord w) = (tcEvalWord g w)⁻¹
  | [] => by simp [tcInvWord, tcEvalWord]
  | x :: xs => by
      dsimp [tcInvWord]
      rw [List.reverse_cons, List.map_append, tcEvalWord_append]
      change tcEvalWord g (tcInvWord xs) * tcEvalWord g (List.map tcInvLet [x]) = _
      rw [tcEvalWord_inv g xs]
      simp [tcEvalWord, tcEvalLet_inv, mul_inv_rev]

private lemma tcEvalWord_rot_eq_one {G : Type*} [Group G] (g : ℕ → G) {w : List ℕ}
    (hw : tcEvalWord g w = 1) (rot : ℕ) :
    tcEvalWord g (w.drop rot ++ w.take rot) = 1 := by
  have hsplit : w.take rot ++ w.drop rot = w := List.take_append_drop rot w
  have hmul : tcEvalWord g (w.take rot) * tcEvalWord g (w.drop rot) = 1 := by
    rw [← tcEvalWord_append, hsplit, hw]
  rw [tcEvalWord_append]
  calc tcEvalWord g (w.drop rot) * tcEvalWord g (w.take rot)
      = (tcEvalWord g (w.take rot))⁻¹ *
          (tcEvalWord g (w.take rot) * tcEvalWord g (w.drop rot)) *
          tcEvalWord g (w.take rot) := by group
    _ = 1 := by rw [hmul]; group

/-- Right-coset equivalence `u * v⁻¹ ∈ H` (i.e. `H u = H v`). -/
def SameCoset {G : Type*} [Group G] (H : Subgroup G) (u v : G) : Prop :=
  u * v⁻¹ ∈ H

lemma sameCoset_refl {G : Type*} [Group G] (H : Subgroup G) (u : G) :
    SameCoset H u u := by
  change u * u⁻¹ ∈ H; simp

lemma sameCoset_symm {G : Type*} [Group G] {H : Subgroup G} {u v : G}
    (h : SameCoset H u v) : SameCoset H v u := by
  have hi := H.inv_mem h
  have heq : (u * v⁻¹)⁻¹ = v * u⁻¹ := by group
  rwa [heq] at hi

lemma sameCoset_trans {G : Type*} [Group G] {H : Subgroup G} {u v w : G}
    (h1 : SameCoset H u v) (h2 : SameCoset H v w) : SameCoset H u w := by
  have hm := H.mul_mem h1 h2
  have heq : (u * v⁻¹) * (v * w⁻¹) = u * w⁻¹ := by group
  rwa [heq] at hm

lemma sameCoset_mul_right {G : Type*} [Group G] {H : Subgroup G} {u v : G} (z : G) :
    SameCoset H (u * z) (v * z) ↔ SameCoset H u v := by
  change (u * z) * (v * z)⁻¹ ∈ H ↔ u * v⁻¹ ∈ H
  have heq : (u * z) * (v * z)⁻¹ = u * v⁻¹ := by group
  rw [heq]

private def buildRepsAux {G : Type*} [Group G] (g : ℕ → G) :
    ℕ → List UInt64 → BinTrie G 8 → BinTrie G 8
  | _, [], acc => acc
  | c, code :: ds, acc =>
      let p := (code &&& 0xff).toNat
      let x := ((code >>> 8) &&& 0xff).toNat
      buildRepsAux g (c + 1) ds (acc.set c (acc.get p * tcEvalLet g x))

/-- True group representative `tcRep g defs a : G` of coset name `a` (`tcRep ... 0 = 1`). -/
def tcRep {G : Type*} [Group G] (g : ℕ → G) (defs : List UInt64) (a : ℕ) : G :=
  (buildRepsAux g 1 defs (BinTrie.const 1 8)).get a

private lemma buildRepsAux_get_lt {G : Type*} [Group G] (g : ℕ → G) :
    ∀ (start : ℕ) (ds : List UInt64) (acc : BinTrie G 8) (j : ℕ),
      start + ds.length ≤ 256 → j < start →
      (buildRepsAux g start ds acc).get j = acc.get j
  | _, [], acc, _, _, _ => rfl
  | start, _ :: ds, acc, j, hlen, hj => by
      dsimp [buildRepsAux]
      rw [buildRepsAux_get_lt g (start + 1) ds _ j (by simp at hlen; omega) (by omega)]
      exact BinTrie.get_set_ne acc _ (by change _ < 256; simp at hlen; omega)
        (by change _ < 256; simp at hlen; omega) (by omega)

private lemma tcRep_zero {G : Type*} [Group G] (g : ℕ → G) (defs : List UInt64)
    (hN : defs.length + 1 ≤ 256) :
    tcRep g defs 0 = 1 := by
  dsimp [tcRep]
  rw [buildRepsAux_get_lt g 1 defs _ 0 (by omega) (by omega)]
  exact BinTrie.get_const 1 8 0

private def initCanonAux : ℕ → BinTrie ℕ 8 → BinTrie ℕ 8
  | 0, acc => acc.set 0 0
  | k + 1, acc => (initCanonAux k acc).set (k + 1) (k + 1)

private lemma initCanonAux_get :
    ∀ (m : ℕ) (acc : BinTrie ℕ 8) (i : ℕ), m < 256 → i ≤ m →
      (initCanonAux m acc).get i = i
  | 0, acc, i, _, hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      exact BinTrie.get_set_same acc 0 0
  | m + 1, acc, i, hm, hi => by
      dsimp [initCanonAux]
      by_cases heq : i = m + 1
      · subst heq
        exact BinTrie.get_set_same _ _ _
      · rw [BinTrie.get_set_ne _ (m + 1) (by omega) (by omega)
            (fun h ↦ heq h.symm)]
        exact initCanonAux_get m acc i (by omega) (by omega)

private def tcInitDefs (alpha : ℕ) :
    ℕ → List UInt64 → BinTrie (Option ℕ) 12 → Option (BinTrie (Option ℕ) 12)
  | _, [], E => some E
  | c, code :: ds, E =>
      let p := (code &&& 0xff).toNat
      let x := ((code >>> 8) &&& 0xff).toNat
      if p < c ∧ x < alpha then
        match E.get (p * 16 + x), E.get (c * 16 + tcInvLet x) with
        | none, none =>
            let E1 := (E.set (p * 16 + x) (some c)).set (c * 16 + tcInvLet x) (some p)
            tcInitDefs alpha (c + 1) ds E1
        | _, _ => none
      else none

private def tcStepLookup (canon : BinTrie ℕ 8) (E : BinTrie (Option ℕ) 12) (a x : ℕ) : Option ℕ :=
  match E.get (canon.get a * 16 + x) with
  | none => none
  | some b => some (canon.get b)

private def tcWalkFrom (alpha : ℕ) (canon : BinTrie ℕ 8) (E : BinTrie (Option ℕ) 12) :
    ℕ → List ℕ → Option ℕ
  | cur, [] => some cur
  | cur, lx :: rest =>
      if lx < alpha then
        match tcStepLookup canon E cur lx with
        | none => none
        | some nxt => tcWalkFrom alpha canon E nxt rest
      else none

private def tcGetRotRel (rels : List (List ℕ)) (rid dir rot : ℕ) : Option (List ℕ) :=
  match rels[rid]? with
  | none => none
  | some w =>
      if w.isEmpty then none
      else
        let base := if dir != 0 then tcInvWord w else w
        let r := rot % base.length
        some (base.drop r ++ base.take r)

private def tcSplitLast : List ℕ → Option (List ℕ × ℕ)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match tcSplitLast (y :: rest) with
      | none => none
      | some (init, last) => some (x :: init, last)

private lemma tcSplitLast_eq :
    ∀ {w : List ℕ} {init : List ℕ} {x : ℕ}, tcSplitLast w = some (init, x) → w = init ++ [x]
  | [], _, _, h => by simp [tcSplitLast] at h
  | [a], init, x, h => by
      simp [tcSplitLast] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | a :: b :: rest, init, x, h => by
      dsimp [tcSplitLast] at h
      cases hs : tcSplitLast (b :: rest) with
      | none => simp [hs] at h
      | some p =>
          simp [hs] at h
          rcases h with ⟨rfl, rfl⟩
          rw [tcSplitLast_eq hs]
          rfl

private def tcRewriteCanon (u v : ℕ) : ℕ → BinTrie ℕ 8 → BinTrie ℕ 8
  | 0, canon => canon
  | k + 1, canon =>
      let c1 := tcRewriteCanon u v k canon
      if c1.get k == u then c1.set k v else c1

private lemma tcRewriteCanon_get :
    ∀ (u v m : ℕ) (canon : BinTrie ℕ 8) (i : ℕ), m ≤ 256 → i < 256 →
      (tcRewriteCanon u v m canon).get i =
        if i < m ∧ canon.get i = u then v else canon.get i
  | _, _, 0, canon, i, _, _ => by simp [tcRewriteCanon]
  | u, v, m + 1, canon, i, hm, hi => by
      dsimp [tcRewriteCanon]
      have ih_m := tcRewriteCanon_get u v m canon m (by omega) (by omega)
      simp only [lt_self_iff_false, false_and, ↓reduceIte] at ih_m
      by_cases hik : i = m
      · subst hik
        by_cases hcu : canon.get i = u
        · simp [ih_m, hcu, BinTrie.get_set_same]
        · simp [ih_m, hcu]
      · have ih_i := tcRewriteCanon_get u v m canon i (by omega) hi
        have hlt_iff : (i < m) ↔ (i < m + 1) := by omega
        by_cases hcu : (tcRewriteCanon u v m canon).get m == u
        · simp only [hcu, ↓reduceIte]
          rw [BinTrie.get_set_ne _ v (by omega) (by omega)
              (fun h ↦ hik h.symm)]
          rw [ih_i]
          simp only [hlt_iff]
        · simp only [hcu, Bool.false_eq_true, ↓reduceIte]
          rw [ih_i]
          simp only [hlt_iff]

private def tcDoMerge (N u v : ℕ) (canon : BinTrie ℕ 8) : Option (BinTrie ℕ 8) :=
  if v < u ∧ u < N ∧ canon.get u == u ∧ canon.get v == v then
    some (tcRewriteCanon u v N canon)
  else none

private def tcMatchPair (u v x y : ℕ) : Bool :=
  (u == x && v == y) || (u == y && v == x)

private def tcApplyStep (N alpha : ℕ) (rels loops : List (List ℕ))
    (canon : BinTrie ℕ 8) (E : BinTrie (Option ℕ) 12) (st : UInt64) :
    Option (BinTrie ℕ 8 × BinTrie (Option ℕ) 12) :=
  let op := (st &&& 0xff).toNat
  let b1 := ((st >>> 8) &&& 0xff).toNat
  let b2 := ((st >>> 16) &&& 0xff).toNat
  let b3 := ((st >>> 24) &&& 0xff).toNat
  let b4 := ((st >>> 32) &&& 0xff).toNat
  let b5 := ((st >>> 40) &&& 0xff).toNat
  let b6 := ((st >>> 48) &&& 0xff).toNat
  if op == 1 then
    if b4 < N then
      match tcGetRotRel rels b1 b2 b3 with
      | none => none
      | some rw =>
          match tcSplitLast rw with
          | none => none
          | some (init, x) =>
              if x < alpha then
                match tcWalkFrom alpha canon E (canon.get b4) init with
                | none => none
                | some endP =>
                    let b := canon.get b4
                    let E1 := (E.set (endP * 16 + x) (some b)).set
                      (b * 16 + tcInvLet x) (some endP)
                    some (canon, E1)
              else none
    else none
  else if op == 2 then
    if b1 < N ∧ b2 < alpha ∧ b3 < N ∧ b4 < N ∧ canon.get b4 == canon.get b1 then
      match E.get (b4 * 16 + b2) with
      | none => none
      | some e =>
          if canon.get e == canon.get b3 then
            some (canon, E.set (b1 * 16 + b2) (some b3))
          else none
    else none
  else if op == 3 then
    if b1 < N ∧ b2 < alpha ∧ b3 < N ∧ b4 < N ∧ canon.get b4 == canon.get b3 then
      match E.get (b4 * 16 + tcInvLet b2) with
      | none => none
      | some e =>
          if canon.get e == canon.get b1 then
            some (canon, E.set (b1 * 16 + b2) (some b3))
          else none
    else none
  else if op == 4 then
    match loops[b3]? with
    | none => none
    | some lw =>
        match tcWalkFrom alpha canon E (canon.get 0) lw with
        | none => none
        | some endL =>
            if tcMatchPair b1 b2 endL 0 then
              match tcDoMerge N b1 b2 canon with
              | none => none
              | some c1 => some (c1, E)
            else none
  else if op == 5 then
    if b6 < N then
      match tcGetRotRel rels b3 b4 b5 with
      | none => none
      | some rw =>
          match tcWalkFrom alpha canon E (canon.get b6) rw with
          | none => none
          | some endR =>
              if tcMatchPair b1 b2 (canon.get b6) endR then
                match tcDoMerge N b1 b2 canon with
                | none => none
                | some c1 => some (c1, E)
              else none
    else none
  else if op == 6 then
    if b6 < N then
      match tcGetRotRel rels b3 b4 b5 with
      | none => none
      | some rw =>
          match tcSplitLast rw with
          | none => none
          | some (init, x) =>
              if x < alpha then
                match tcWalkFrom alpha canon E (canon.get b6) init with
                | none => none
                | some endP =>
                    match tcStepLookup canon E endP x with
                    | none => none
                    | some f =>
                        if tcMatchPair b1 b2 f (canon.get b6) then
                          match tcDoMerge N b1 b2 canon with
                          | none => none
                          | some c1 => some (c1, E)
                        else none
              else none
    else none
  else if op == 7 then
    if b6 < N then
      match tcGetRotRel rels b3 b4 b5 with
      | none => none
      | some rw =>
          match tcSplitLast rw with
          | none => none
          | some (init, x) =>
              if x < alpha then
                match tcWalkFrom alpha canon E (canon.get b6) init with
                | none => none
                | some endP =>
                    match tcStepLookup canon E (canon.get b6) (tcInvLet x) with
                    | none => none
                    | some r =>
                        if tcMatchPair b1 b2 r endP then
                          match tcDoMerge N b1 b2 canon with
                          | none => none
                          | some c1 => some (c1, E)
                        else none
              else none
    else none
  else if op == 8 then
    if b3 < N ∧ b4 < alpha then
      match E.get (b3 * 16 + b4), tcStepLookup canon E b3 b4 with
      | some e, some f =>
          let c := canon.get e
          if tcMatchPair b1 b2 f c then
            match tcDoMerge N b1 b2 canon with
            | none => none
            | some c1 => some (c1, E)
          else none
      | _, _ => none
    else none
  else if op == 9 then
    if b3 < N ∧ b4 < alpha then
      match E.get (b3 * 16 + b4) with
      | none => none
      | some e =>
          let c := canon.get e
          match tcStepLookup canon E c (tcInvLet b4) with
          | none => none
          | some r =>
              if tcMatchPair b1 b2 r (canon.get b3) then
                match tcDoMerge N b1 b2 canon with
                | none => none
                | some c1 => some (c1, E)
              else none
    else none
  else none

private def tcApplySteps (N alpha : ℕ) (rels loops : List (List ℕ)) :
    BinTrie ℕ 8 → BinTrie (Option ℕ) 12 → List UInt64 →
      Option (BinTrie ℕ 8 × BinTrie (Option ℕ) 12)
  | canon, E, [] => some (canon, E)
  | canon, E, st :: rest =>
      match tcApplyStep N alpha rels loops canon E st with
      | none => none
      | some (c1, E1) => tcApplySteps N alpha rels loops c1 E1 rest

/-- Pure-Boolean LCF certifying right-coset deduction checker (`0` `native_decide`). -/
def checkTCCert (nletters : ℕ) (rels loops : List (List ℕ))
    (defs steps : List UInt64) (expSurv : ℕ) : Bool :=
  let N := defs.length + 1
  let alpha := 2 * nletters
  if nletters ≤ 8 ∧ N ≤ 256 then
    match tcInitDefs alpha 1 defs (BinTrie.const none 12) with
    | none => false
    | some E0 =>
        let canon0 := initCanonAux defs.length (BinTrie.const 0 8)
        match tcApplySteps N alpha rels loops canon0 E0 steps with
        | none => false
        | some (canon, E) =>
            let surv := (List.range N).filter (fun a ↦ canon.get a == a)
            surv.length == expSurv &&
              surv.all (fun a ↦
                (List.range alpha).all (fun x ↦
                  match tcStepLookup canon E a x with
                  | none => false
                  | some nx => canon.get nx == nx && decide (nx < N)))
  else false

private structure TCStateInv {G : Type*} [Group G] (g : ℕ → G) (H : Subgroup G)
    (defs : List UInt64) (N alpha : ℕ) (canon : BinTrie ℕ 8)
    (E : BinTrie (Option ℕ) 12) : Prop where
  r0 : tcRep g defs 0 = 1
  c0 : canon.get 0 = 0
  c_ok : ∀ u < N, canon.get u < N ∧ SameCoset H (tcRep g defs u) (tcRep g defs (canon.get u))
  e_ok : ∀ a < N, ∀ x < alpha, ∀ b, E.get (a * 16 + x) = some b →
    b < N ∧ SameCoset H (tcRep g defs a * tcEvalLet g x) (tcRep g defs b)

private lemma tcInitDefs_sound_aux {G : Type*} [Group G] (nletters : ℕ) (g : ℕ → G)
    (H : Subgroup G) (hn : nletters ≤ 8) :
    ∀ (start : ℕ) (ds : List UInt64) (accR : BinTrie G 8) (E_in E_out : BinTrie (Option ℕ) 12),
      start ≥ 1 → start + ds.length ≤ 256 →
      accR.get 0 = 1 →
      (∀ a < start + ds.length, ∀ x < 2 * nletters, ∀ b, E_in.get (a * 16 + x) = some b →
        b < start + ds.length ∧
        SameCoset H ((buildRepsAux g start ds accR).get a * tcEvalLet g x)
          ((buildRepsAux g start ds accR).get b)) →
      tcInitDefs (2 * nletters) start ds E_in = some E_out →
      (∀ a < start + ds.length, ∀ x < 2 * nletters, ∀ b, E_out.get (a * 16 + x) = some b →
        b < start + ds.length ∧
        SameCoset H ((buildRepsAux g start ds accR).get a * tcEvalLet g x)
          ((buildRepsAux g start ds accR).get b))
  | _, [], _, E_in, E_out, _, _, _, hE, hinit => by
      simp [tcInitDefs] at hinit
      subst hinit
      exact hE
  | start, code :: ds, accR, E_in, E_out, hst, hlen, h0, hE, hinit => by
      dsimp [tcInitDefs] at hinit
      set p := (code &&& 0xff).toNat
      set x := ((code >>> 8) &&& 0xff).toNat
      by_cases hpx : p < start ∧ x < 2 * nletters
      · simp only [hpx, and_self, ↓reduceIte] at hinit
        cases h1 : E_in.get (p * 16 + x) with
        | some _ => simp [h1] at hinit
        | none =>
            cases h2 : E_in.get (start * 16 + tcInvLet x) with
            | some _ => simp [h1, h2] at hinit
            | none =>
                simp only [h1, h2] at hinit
                set acc1 := accR.set start (accR.get p * tcEvalLet g x)
                set E1 := (E_in.set (p * 16 + x) (some start)).set
                  (start * 16 + tcInvLet x) (some p)
                have hN : start + 1 + ds.length ≤ 256 := by simp at hlen; omega
                have hEqLen : start + (code :: ds).length = start + 1 + ds.length := by
                  simp; omega
                have hx_inv : tcInvLet x < 2 * nletters := tcInvLet_lt (by omega) hpx.2
                have hrep_eq : buildRepsAux g start (code :: ds) accR =
                    buildRepsAux g (start + 1) ds acc1 := rfl
                have hrep_start : (buildRepsAux g (start + 1) ds acc1).get start =
                    accR.get p * tcEvalLet g x := by
                  rw [buildRepsAux_get_lt g (start + 1) ds acc1 start hN (by omega)]
                  exact BinTrie.get_set_same accR start _
                have hrep_p : (buildRepsAux g (start + 1) ds acc1).get p = accR.get p := by
                  rw [buildRepsAux_get_lt g (start + 1) ds acc1 p hN (by omega)]
                  exact BinTrie.get_set_ne accR _ (by omega) (by omega)
                    (by omega)
                have hE1 : ∀ a < start + 1 + ds.length, ∀ y < 2 * nletters, ∀ b,
                    E1.get (a * 16 + y) = some b →
                      b < start + 1 + ds.length ∧
                      SameCoset H ((buildRepsAux g (start + 1) ds acc1).get a * tcEvalLet g y)
                        ((buildRepsAux g (start + 1) ds acc1).get b) := by
                  intro a ha y hy b hget
                  have hkey_a : a * 16 + y < 2 ^ 12 := by change _ < 4096; omega
                  have hkey_p : p * 16 + x < 2 ^ 12 := by change _ < 4096; omega
                  have hkey_c : start * 16 + tcInvLet x < 2 ^ 12 := by change _ < 4096; omega
                  by_cases hac : a * 16 + y = start * 16 + tcInvLet x
                  · have ha_eq : a = start := by omega
                    have hy_eq : y = tcInvLet x := by omega
                    rw [hac, BinTrie.get_set_same] at hget
                    injection hget with hb_eq
                    subst ha_eq hy_eq hb_eq
                    refine ⟨by omega, ?_⟩
                    rw [hrep_start, hrep_p, tcEvalLet_inv]
                    have heq : (accR.get p * tcEvalLet g x) * (tcEvalLet g x)⁻¹ = accR.get p := by
                      group
                    rw [heq]
                    exact sameCoset_refl H _
                  · rw [BinTrie.get_set_ne _ _ hkey_c hkey_a (fun h ↦ hac h.symm)] at hget
                    by_cases hap : a * 16 + y = p * 16 + x
                    · have ha_eq : a = p := by omega
                      have hy_eq : y = x := by omega
                      rw [hap, BinTrie.get_set_same] at hget
                      injection hget with hb_eq
                      subst ha_eq hy_eq hb_eq
                      refine ⟨by omega, ?_⟩
                      rw [hrep_start, hrep_p]
                      exact sameCoset_refl H _
                    · rw [BinTrie.get_set_ne _ _ hkey_p hkey_a (fun h ↦ hap h.symm)] at hget
                      rw [← hrep_eq]
                      have res := hE a (by rw [hEqLen]; exact ha) y hy b hget
                      exact ⟨by omega, res.2⟩
                have h0_1 : acc1.get 0 = 1 := by
                  dsimp [acc1]
                  rw [BinTrie.get_set_ne accR _ (by change start < 256; omega)
                      (by change 0 < 256; omega) (by omega)]
                  exact h0
                have hrec := tcInitDefs_sound_aux nletters g H hn (start + 1) ds acc1 E1 E_out
                  (by omega) hN h0_1 hE1 hinit
                intro a ha y hy b hget
                rw [hEqLen] at ha
                rw [hrep_eq]
                have res := hrec a ha y hy b hget
                exact ⟨by omega, res.2⟩
      · simp [hpx] at hinit

private lemma buildRepsAux_mem_closure {G : Type*} [Group G] (nletters : ℕ) (g : ℕ → G) :
    ∀ (start : ℕ) (ds : List UInt64) (accR : BinTrie G 8) (E_in E_out : BinTrie (Option ℕ) 12),
      start ≥ 1 → start + ds.length ≤ 256 →
      (∀ j < start, accR.get j ∈ Subgroup.closure {y : G | ∃ k < nletters, y = g k}) →
      tcInitDefs (2 * nletters) start ds E_in = some E_out →
      ∀ j < start + ds.length,
        (buildRepsAux g start ds accR).get j ∈ Subgroup.closure {y : G | ∃ k < nletters, y = g k}
  | start, [], accR, _, _, _, _, hacc, _, j, hj => by
      simp at hj
      exact hacc j hj
  | start, code :: ds, accR, E_in, E_out, hst, hlen, hacc, hinit, j, hj => by
      dsimp [tcInitDefs] at hinit
      set p := (code &&& 0xff).toNat
      set x := ((code >>> 8) &&& 0xff).toNat
      by_cases hpx : p < start ∧ x < 2 * nletters
      · simp only [hpx, and_self, ↓reduceIte] at hinit
        cases h1 : E_in.get (p * 16 + x) with
        | some _ => simp [h1] at hinit
        | none =>
            cases h2 : E_in.get (start * 16 + tcInvLet x) with
            | some _ => simp [h1, h2] at hinit
            | none =>
                simp only [h1, h2] at hinit
                set acc1 := accR.set start (accR.get p * tcEvalLet g x)
                have hacc1 : ∀ i < start + 1,
                    acc1.get i ∈ Subgroup.closure {y : G | ∃ k < nletters, y = g k} := by
                  intro i hi
                  by_cases his : i = start
                  · subst his
                    dsimp [acc1]
                    rw [BinTrie.get_set_same]
                    exact mul_mem (hacc p hpx.1) (tcEvalLet_mem_closure nletters g hpx.2)
                  · dsimp [acc1]
                    rw [BinTrie.get_set_ne accR _ (by change _ < 256; simp at hlen; omega)
                        (by change _ < 256; simp at hlen; omega) (fun h ↦ his h.symm)]
                    exact hacc i (by omega)
                exact buildRepsAux_mem_closure nletters g (start + 1) ds acc1 _ E_out
                  (by omega) (by simp at hlen; omega) hacc1 hinit j (by simp at hj ⊢; omega)
      · simp [hpx] at hinit

private lemma tcStepLookup_sound {G : Type*} [Group G] {g : ℕ → G} {H : Subgroup G}
    {defs : List UInt64} {N alpha : ℕ} {canon : BinTrie ℕ 8} {E : BinTrie (Option ℕ) 12}
    (hinv : TCStateInv g H defs N alpha canon E) {a x c : ℕ} (ha : a < N) (hx : x < alpha)
    (hl : tcStepLookup canon E a x = some c) :
    c < N ∧ SameCoset H (tcRep g defs a * tcEvalLet g x) (tcRep g defs c) := by
  dsimp [tcStepLookup] at hl
  rcases hinv.c_ok a ha with ⟨hra_lt, hra_sc⟩
  cases hE : E.get (canon.get a * 16 + x) with
  | none => simp [hE] at hl
  | some b =>
      simp [hE] at hl
      subst hl
      rcases hinv.e_ok (canon.get a) hra_lt x hx b hE with ⟨hb_lt, hb_sc⟩
      rcases hinv.c_ok b hb_lt with ⟨hcb_lt, hcb_sc⟩
      refine ⟨hcb_lt, ?_⟩
      exact sameCoset_trans ((sameCoset_mul_right (tcEvalLet g x)).mpr hra_sc)
        (sameCoset_trans hb_sc hcb_sc)

private lemma tcWalkFrom_sound {G : Type*} [Group G] {g : ℕ → G} {H : Subgroup G}
    {defs : List UInt64} {N alpha : ℕ} {canon : BinTrie ℕ 8} {E : BinTrie (Option ℕ) 12}
    (hinv : TCStateInv g H defs N alpha canon E) :
    ∀ (cur : ℕ) (w : List ℕ) (e : ℕ), cur < N →
      tcWalkFrom alpha canon E cur w = some e →
      e < N ∧ SameCoset H (tcRep g defs cur * tcEvalWord g w) (tcRep g defs e)
  | cur, [], e, hcur, hw => by
      simp [tcWalkFrom] at hw
      subst hw
      simpa [tcEvalWord] using ⟨hcur, sameCoset_refl H _⟩
  | cur, lx :: rest, e, hcur, hw => by
      dsimp [tcWalkFrom] at hw
      by_cases hlx : lx < alpha
      · simp only [hlx, ↓reduceIte] at hw
        cases hst : tcStepLookup canon E cur lx with
        | none => simp [hst] at hw
        | some nxt =>
            simp only [hst] at hw
            rcases tcStepLookup_sound hinv hcur hlx hst with ⟨hnxt_lt, hnxt_sc⟩
            rcases tcWalkFrom_sound hinv nxt rest e hnxt_lt hw with ⟨he_lt, he_sc⟩
            refine ⟨he_lt, ?_⟩
            dsimp [tcEvalWord]
            rw [← mul_assoc]
            exact sameCoset_trans ((sameCoset_mul_right (tcEvalWord g rest)).mpr hnxt_sc) he_sc
      · simp [hlx] at hw

private lemma tcGetRotRel_eval_one {G : Type*} [Group G] {g : ℕ → G} {rels : List (List ℕ)}
    (hrels : ∀ w ∈ rels, tcEvalWord g w = 1) {rid dir rot : ℕ} {rw : List ℕ}
    (hget : tcGetRotRel rels rid dir rot = some rw) :
    tcEvalWord g rw = 1 := by
  dsimp [tcGetRotRel] at hget
  cases hr : rels[rid]? with
  | none => simp [hr] at hget
  | some w =>
      simp only [hr] at hget
      by_cases hemp : w.isEmpty
      · simp [hemp] at hget
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        have hw_mem : w ∈ rels := List.mem_of_getElem? hr
        have hw1 : tcEvalWord g w = 1 := hrels w hw_mem
        have hbase : tcEvalWord g (if (dir != 0) = true then tcInvWord w else w) = 1 := by
          split_ifs
          · rw [tcEvalWord_inv, hw1, inv_one]
          · exact hw1
        exact tcEvalWord_rot_eq_one g hbase _

private lemma tcDoMerge_sound {G : Type*} [Group G] {g : ℕ → G} {H : Subgroup G}
    {defs : List UInt64} {N alpha : ℕ} {canon c1 : BinTrie ℕ 8} {E : BinTrie (Option ℕ) 12}
    (hN : N ≤ 256) (hinv : TCStateInv g H defs N alpha canon E) {u v : ℕ}
    (huv_sc : SameCoset H (tcRep g defs u) (tcRep g defs v))
    (hm : tcDoMerge N u v canon = some c1) :
    TCStateInv g H defs N alpha c1 E := by
  dsimp [tcDoMerge] at hm
  split_ifs at hm with hcond
  simp only [Option.some.injEq] at hm
  subst hm
  rcases hcond with ⟨hvu, huN, _, _⟩
  have hvN : v < N := by omega
  refine ⟨hinv.r0, ?_, ?_, hinv.e_ok⟩
  · rw [tcRewriteCanon_get u v N canon 0 hN (by omega)]
    have hu_ne : 0 ≠ u := by omega
    simp [hinv.c0, hu_ne]
  · intro w hw
    rw [tcRewriteCanon_get u v N canon w hN (by omega)]
    rcases hinv.c_ok w hw with ⟨hcw_lt, hcw_sc⟩
    by_cases heq : canon.get w = u
    · simp [hw, heq]
      exact ⟨hvN, sameCoset_trans hcw_sc (heq ▸ huv_sc)⟩
    · simp [hw, heq]
      exact ⟨hcw_lt, hcw_sc⟩

private lemma tcMatchPair_sameCoset {G : Type*} [Group G] {g : ℕ → G} {H : Subgroup G}
    {defs : List UInt64} {b1 b2 x y : ℕ}
    (hmp : tcMatchPair b1 b2 x y = true)
    (hsc : SameCoset H (tcRep g defs x) (tcRep g defs y)) :
    SameCoset H (tcRep g defs b1) (tcRep g defs b2) := by
  dsimp [tcMatchPair] at hmp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmp
  rcases hmp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsc
  · exact sameCoset_symm hsc

private lemma tcApplyStep_sound {G : Type*} [Group G] {g : ℕ → G} {H : Subgroup G}
    {rels loops : List (List ℕ)} {defs : List UInt64} {N alpha : ℕ}
    (hN : N ≤ 256) (halpha : alpha ≤ 16) (halpha_even : alpha % 2 = 0)
    (hrels : ∀ w ∈ rels, tcEvalWord g w = 1)
    (hloops : ∀ w ∈ loops, tcEvalWord g w ∈ H)
    {canon c1 : BinTrie ℕ 8} {E E1 : BinTrie (Option ℕ) 12} {st : UInt64}
    (hinv : TCStateInv g H defs N alpha canon E)
    (hst : tcApplyStep N alpha rels loops canon E st = some (c1, E1)) :
    TCStateInv g H defs N alpha c1 E1 := by
  dsimp only [tcApplyStep] at hst
  set op := (st &&& 0xff).toNat
  set b1 := ((st >>> 8) &&& 0xff).toNat
  set b2 := ((st >>> 16) &&& 0xff).toNat
  set b3 := ((st >>> 24) &&& 0xff).toNat
  set b4 := ((st >>> 32) &&& 0xff).toNat
  set b5 := ((st >>> 40) &&& 0xff).toNat
  set b6 := ((st >>> 48) &&& 0xff).toNat
  by_cases hop1 : op == 1
  · simp only [hop1, ↓reduceIte] at hst
    split_ifs at hst with hb4
    cases hrw : tcGetRotRel rels b1 b2 b3 with
    | none => simp [hrw] at hst
    | some rw =>
        simp only [hrw] at hst
        cases hsp : tcSplitLast rw with
        | none => simp [hsp] at hst
        | some px =>
            rcases px with ⟨init, x⟩
            simp only [hsp] at hst
            split_ifs at hst with hx
            cases hwk : tcWalkFrom alpha canon E (canon.get b4) init with
            | none => simp [hwk] at hst
            | some endP =>
                simp only [hwk, Option.some.injEq, Prod.mk.injEq] at hst
                rcases hst with ⟨rfl, rfl⟩
                rcases hinv.c_ok b4 hb4 with ⟨hcb4_lt, _⟩
                rcases tcWalkFrom_sound hinv (canon.get b4) init endP hcb4_lt hwk with
                  ⟨hendP_lt, hendP_sc⟩
                have hrw1 : tcEvalWord g (init ++ [x]) = 1 :=
                  tcSplitLast_eq hsp ▸ tcGetRotRel_eval_one hrels hrw
                have hmul1 : tcEvalWord g init * tcEvalLet g x = 1 := by
                  simpa [tcEvalWord_append, tcEvalWord] using hrw1
                have hsc_fwd : SameCoset H (tcRep g defs endP * tcEvalLet g x)
                    (tcRep g defs (canon.get b4)) := by
                  have h1 := (sameCoset_mul_right (tcEvalLet g x)).mpr (sameCoset_symm hendP_sc)
                  rwa [mul_assoc, hmul1, mul_one] at h1
                have hsc_rev : SameCoset H
                    (tcRep g defs (canon.get b4) * tcEvalLet g (tcInvLet x))
                    (tcRep g defs endP) := by
                  rw [tcEvalLet_inv]
                  have h1 := (sameCoset_mul_right (tcEvalLet g x)⁻¹).mpr (sameCoset_symm hsc_fwd)
                  have heq : (tcRep g defs endP * tcEvalLet g x) * (tcEvalLet g x)⁻¹ =
                      tcRep g defs endP := by group
                  rwa [heq] at h1
                have hx_inv : tcInvLet x < alpha := tcInvLet_lt halpha_even hx
                refine ⟨hinv.r0, hinv.c0, hinv.c_ok, ?_⟩
                intro a ha y hy d hget
                have hka : a * 16 + y < 2 ^ 12 := by change _ < 4096; omega
                have hk1 : endP * 16 + x < 2 ^ 12 := by change _ < 4096; omega
                have hk2 : canon.get b4 * 16 + tcInvLet x < 2 ^ 12 := by change _ < 4096; omega
                by_cases he2 : a * 16 + y = canon.get b4 * 16 + tcInvLet x
                · have ha_eq : a = canon.get b4 := by omega
                  have hy_eq : y = tcInvLet x := by omega
                  rw [he2, BinTrie.get_set_same] at hget
                  injection hget with hd_eq
                  subst ha_eq hy_eq hd_eq
                  exact ⟨hendP_lt, hsc_rev⟩
                · rw [BinTrie.get_set_ne _ _ hk2 hka (fun h ↦ he2 h.symm)] at hget
                  by_cases he1 : a * 16 + y = endP * 16 + x
                  · have ha_eq : a = endP := by omega
                    have hy_eq : y = x := by omega
                    rw [he1, BinTrie.get_set_same] at hget
                    injection hget with hd_eq
                    subst ha_eq hy_eq hd_eq
                    exact ⟨hcb4_lt, hsc_fwd⟩
                  · rw [BinTrie.get_set_ne _ _ hk1 hka (fun h ↦ he1 h.symm)] at hget
                    exact hinv.e_ok a ha y hy d hget
  · simp only [hop1, Bool.false_eq_true, ↓reduceIte] at hst
    by_cases hop2 : op == 2
    · simp only [hop2, ↓reduceIte] at hst
      split_ifs at hst with hc2
      rcases hc2 with ⟨hb1, hb2, hb3, hb4, hc41⟩
      cases hE : E.get (b4 * 16 + b2) with
      | none => simp [hE] at hst
      | some e =>
          simp only [hE] at hst
          split_ifs at hst with hce3
          simp only [Option.some.injEq, Prod.mk.injEq] at hst
          rcases hst with ⟨rfl, rfl⟩
          have hc41_eq : canon.get b4 = canon.get b1 := beq_iff_eq.mp hc41
          have hce3_eq : canon.get e = canon.get b3 := beq_iff_eq.mp hce3
          rcases hinv.e_ok b4 hb4 b2 hb2 e hE with ⟨he_lt, he_sc⟩
          rcases hinv.c_ok b1 hb1 with ⟨_, hb1_sc⟩
          rcases hinv.c_ok b4 hb4 with ⟨_, hb4_sc⟩
          rcases hinv.c_ok e he_lt with ⟨_, hce_sc⟩
          rcases hinv.c_ok b3 hb3 with ⟨_, hb3_sc⟩
          have h14 : SameCoset H (tcRep g defs b1) (tcRep g defs b4) :=
            sameCoset_trans hb1_sc (hc41_eq ▸ sameCoset_symm hb4_sc)
          have heb3 : SameCoset H (tcRep g defs e) (tcRep g defs b3) :=
            sameCoset_trans hce_sc (hce3_eq ▸ sameCoset_symm hb3_sc)
          have hnew : SameCoset H (tcRep g defs b1 * tcEvalLet g b2) (tcRep g defs b3) :=
            sameCoset_trans ((sameCoset_mul_right (tcEvalLet g b2)).mpr h14)
              (sameCoset_trans he_sc heb3)
          refine ⟨hinv.r0, hinv.c0, hinv.c_ok, ?_⟩
          intro a ha y hy d hget
          by_cases heq : a * 16 + y = b1 * 16 + b2
          · have ha_eq : a = b1 := by omega
            have hy_eq : y = b2 := by omega
            rw [heq, BinTrie.get_set_same] at hget
            injection hget with hd_eq
            subst ha_eq hy_eq hd_eq
            exact ⟨hb3, hnew⟩
          · rw [BinTrie.get_set_ne _ _ (by omega) (by omega)
                (fun h ↦ heq h.symm)] at hget
            exact hinv.e_ok a ha y hy d hget
    · simp only [hop2, Bool.false_eq_true, ↓reduceIte] at hst
      by_cases hop3 : op == 3
      · simp only [hop3, ↓reduceIte] at hst
        split_ifs at hst with hc3
        rcases hc3 with ⟨hb1, hb2, hb3, hb4, hc43⟩
        cases hE : E.get (b4 * 16 + tcInvLet b2) with
        | none => simp [hE] at hst
        | some e =>
            simp only [hE] at hst
            split_ifs at hst with hce1
            simp only [Option.some.injEq, Prod.mk.injEq] at hst
            rcases hst with ⟨rfl, rfl⟩
            have hc43_eq : canon.get b4 = canon.get b3 := beq_iff_eq.mp hc43
            have hce1_eq : canon.get e = canon.get b1 := beq_iff_eq.mp hce1
            have hb2_inv : tcInvLet b2 < alpha := tcInvLet_lt halpha_even hb2
            rcases hinv.e_ok b4 hb4 (tcInvLet b2) hb2_inv e hE with ⟨he_lt, he_sc⟩
            rcases hinv.c_ok b1 hb1 with ⟨_, hb1_sc⟩
            rcases hinv.c_ok b3 hb3 with ⟨_, hb3_sc⟩
            rcases hinv.c_ok b4 hb4 with ⟨_, hb4_sc⟩
            rcases hinv.c_ok e he_lt with ⟨_, hce_sc⟩
            have h34 : SameCoset H (tcRep g defs b3) (tcRep g defs b4) :=
              sameCoset_trans hb3_sc (hc43_eq ▸ sameCoset_symm hb4_sc)
            have heb1 : SameCoset H (tcRep g defs e) (tcRep g defs b1) :=
              sameCoset_trans hce_sc (hce1_eq ▸ sameCoset_symm hb1_sc)
            have hrev : SameCoset H (tcRep g defs b3 * tcEvalLet g (tcInvLet b2))
                (tcRep g defs b1) :=
              sameCoset_trans ((sameCoset_mul_right _).mpr h34) (sameCoset_trans he_sc heb1)
            have hnew : SameCoset H (tcRep g defs b1 * tcEvalLet g b2) (tcRep g defs b3) := by
              have h1 := (sameCoset_mul_right (tcEvalLet g b2)).mpr (sameCoset_symm hrev)
              rw [tcEvalLet_inv] at h1
              have heq : (tcRep g defs b3 * (tcEvalLet g b2)⁻¹) * tcEvalLet g b2 =
                  tcRep g defs b3 := by group
              rwa [heq] at h1
            refine ⟨hinv.r0, hinv.c0, hinv.c_ok, ?_⟩
            intro a ha y hy d hget
            by_cases heq : a * 16 + y = b1 * 16 + b2
            · have ha_eq : a = b1 := by omega
              have hy_eq : y = b2 := by omega
              rw [heq, BinTrie.get_set_same] at hget
              injection hget with hd_eq
              subst ha_eq hy_eq hd_eq
              exact ⟨hb3, hnew⟩
            · rw [BinTrie.get_set_ne _ _ (by omega) (by omega)
                  (fun h ↦ heq h.symm)] at hget
              exact hinv.e_ok a ha y hy d hget
      · simp only [hop3, Bool.false_eq_true, ↓reduceIte] at hst
        by_cases hop4 : op == 4
        · simp only [hop4, ↓reduceIte] at hst
          cases hlp : loops[b3]? with
          | none => simp [hlp] at hst
          | some lw =>
              simp only [hlp] at hst
              cases hwk : tcWalkFrom alpha canon E (canon.get 0) lw with
              | none => simp [hwk] at hst
              | some endL =>
                  simp only [hwk] at hst
                  split_ifs at hst with hmp
                  cases hmg : tcDoMerge N b1 b2 canon with
                  | none => simp [hmg] at hst
                  | some cm =>
                      simp only [hmg, Option.some.injEq, Prod.mk.injEq] at hst
                      rcases hst with ⟨rfl, rfl⟩
                      have hNpos : 0 < N := by
                        dsimp [tcDoMerge] at hmg
                        split_ifs at hmg
                        omega
                      rw [hinv.c0] at hwk
                      rcases tcWalkFrom_sound hinv 0 lw endL hNpos hwk with ⟨_, hend_sc⟩
                      have hlw_H : tcEvalWord g lw ∈ H := hloops lw (List.mem_of_getElem? hlp)
                      have h0_sc : SameCoset H (tcRep g defs endL) (tcRep g defs 0) := by
                        rw [hinv.r0, one_mul] at hend_sc
                        have hbase : SameCoset H (tcEvalWord g lw) 1 := by
                          change tcEvalWord g lw * 1⁻¹ ∈ H
                          simpa using hlw_H
                        rw [hinv.r0]
                        exact sameCoset_trans (sameCoset_symm hend_sc) hbase
                      exact tcDoMerge_sound hN hinv (tcMatchPair_sameCoset hmp h0_sc) hmg
        · simp only [hop4, Bool.false_eq_true, ↓reduceIte] at hst
          by_cases hop5 : op == 5
          · simp only [hop5, ↓reduceIte] at hst
            split_ifs at hst with hb6
            cases hrw : tcGetRotRel rels b3 b4 b5 with
            | none => simp [hrw] at hst
            | some rw =>
                simp only [hrw] at hst
                cases hwk : tcWalkFrom alpha canon E (canon.get b6) rw with
                | none => simp [hwk] at hst
                | some endR =>
                    simp only [hwk] at hst
                    split_ifs at hst with hmp
                    cases hmg : tcDoMerge N b1 b2 canon with
                    | none => simp [hmg] at hst
                    | some cm =>
                        simp only [hmg, Option.some.injEq, Prod.mk.injEq] at hst
                        rcases hst with ⟨rfl, rfl⟩
                        rcases hinv.c_ok b6 hb6 with ⟨hcb6_lt, _⟩
                        rcases tcWalkFrom_sound hinv (canon.get b6) rw endR hcb6_lt hwk with
                          ⟨_, hend_sc⟩
                        rw [tcGetRotRel_eval_one hrels hrw, mul_one] at hend_sc
                        exact tcDoMerge_sound hN hinv (tcMatchPair_sameCoset hmp hend_sc) hmg
          · simp only [hop5, Bool.false_eq_true, ↓reduceIte] at hst
            by_cases hop6 : op == 6
            · simp only [hop6, ↓reduceIte] at hst
              split_ifs at hst with hb6
              cases hrw : tcGetRotRel rels b3 b4 b5 with
              | none => simp [hrw] at hst
              | some rw =>
                  simp only [hrw] at hst
                  cases hsp : tcSplitLast rw with
                  | none => simp [hsp] at hst
                  | some px =>
                      rcases px with ⟨init, x⟩
                      simp only [hsp] at hst
                      split_ifs at hst with hx
                      cases hwk : tcWalkFrom alpha canon E (canon.get b6) init with
                      | none => simp [hwk] at hst
                      | some endP =>
                          simp only [hwk] at hst
                          cases hlu : tcStepLookup canon E endP x with
                          | none => simp [hlu] at hst
                          | some f =>
                              simp only [hlu] at hst
                              split_ifs at hst with hmp
                              cases hmg : tcDoMerge N b1 b2 canon with
                              | none => simp [hmg] at hst
                              | some cm =>
                                  simp only [hmg, Option.some.injEq, Prod.mk.injEq] at hst
                                  rcases hst with ⟨rfl, rfl⟩
                                  rcases hinv.c_ok b6 hb6 with ⟨hcb6_lt, _⟩
                                  rcases tcWalkFrom_sound hinv (canon.get b6) init endP hcb6_lt
                                    hwk with ⟨hendP_lt, hendP_sc⟩
                                  rcases tcStepLookup_sound hinv hendP_lt hx hlu with ⟨_, hf_sc⟩
                                  have hrw1 : tcEvalWord g (init ++ [x]) = 1 :=
                                    tcSplitLast_eq hsp ▸ tcGetRotRel_eval_one hrels hrw
                                  have hmul1 : tcEvalWord g init * tcEvalLet g x = 1 := by
                                    simpa [tcEvalWord_append, tcEvalWord] using hrw1
                                  have hsc_fwd : SameCoset H (tcRep g defs endP * tcEvalLet g x)
                                      (tcRep g defs (canon.get b6)) := by
                                    have h1 := (sameCoset_mul_right (tcEvalLet g x)).mpr
                                      (sameCoset_symm hendP_sc)
                                    rwa [mul_assoc, hmul1, mul_one] at h1
                                  have hfc : SameCoset H (tcRep g defs f)
                                      (tcRep g defs (canon.get b6)) :=
                                    sameCoset_trans (sameCoset_symm hf_sc) hsc_fwd
                                  exact tcDoMerge_sound hN hinv (tcMatchPair_sameCoset hmp hfc) hmg
            · simp only [hop6, Bool.false_eq_true, ↓reduceIte] at hst
              by_cases hop7 : op == 7
              · simp only [hop7, ↓reduceIte] at hst
                split_ifs at hst with hb6
                cases hrw : tcGetRotRel rels b3 b4 b5 with
                | none => simp [hrw] at hst
                | some rw =>
                    simp only [hrw] at hst
                    cases hsp : tcSplitLast rw with
                    | none => simp [hsp] at hst
                    | some px =>
                        rcases px with ⟨init, x⟩
                        simp only [hsp] at hst
                        split_ifs at hst with hx
                        cases hwk : tcWalkFrom alpha canon E (canon.get b6) init with
                        | none => simp [hwk] at hst
                        | some endP =>
                            simp only [hwk] at hst
                            cases hlu : tcStepLookup canon E (canon.get b6) (tcInvLet x) with
                            | none => simp [hlu] at hst
                            | some r =>
                                simp only [hlu] at hst
                                split_ifs at hst with hmp
                                cases hmg : tcDoMerge N b1 b2 canon with
                                | none => simp [hmg] at hst
                                | some cm =>
                                    simp only [hmg, Option.some.injEq, Prod.mk.injEq] at hst
                                    rcases hst with ⟨rfl, rfl⟩
                                    rcases hinv.c_ok b6 hb6 with ⟨hcb6_lt, _⟩
                                    rcases tcWalkFrom_sound hinv (canon.get b6) init endP hcb6_lt
                                      hwk with ⟨_, hendP_sc⟩
                                    have hx_inv : tcInvLet x < alpha := tcInvLet_lt halpha_even hx
                                    rcases tcStepLookup_sound hinv hcb6_lt hx_inv hlu with
                                      ⟨_, hr_sc⟩
                                    have hrw1 : tcEvalWord g (init ++ [x]) = 1 :=
                                      tcSplitLast_eq hsp ▸ tcGetRotRel_eval_one hrels hrw
                                    have hmul1 : tcEvalWord g init * tcEvalLet g x = 1 := by
                                      simpa [tcEvalWord_append, tcEvalWord] using hrw1
                                    have hsc_fwd : SameCoset H (tcRep g defs endP * tcEvalLet g x)
                                        (tcRep g defs (canon.get b6)) := by
                                      have h1 := (sameCoset_mul_right (tcEvalLet g x)).mpr
                                        (sameCoset_symm hendP_sc)
                                      rwa [mul_assoc, hmul1, mul_one] at h1
                                    have hsc_rev : SameCoset H
                                        (tcRep g defs (canon.get b6) * tcEvalLet g (tcInvLet x))
                                        (tcRep g defs endP) := by
                                      rw [tcEvalLet_inv]
                                      have h1 := (sameCoset_mul_right (tcEvalLet g x)⁻¹).mpr
                                        (sameCoset_symm hsc_fwd)
                                      have heq :
                                          (tcRep g defs endP * tcEvalLet g x) *
                                            (tcEvalLet g x)⁻¹ = tcRep g defs endP := by group
                                      rwa [heq] at h1
                                    have hre : SameCoset H (tcRep g defs r) (tcRep g defs endP) :=
                                      sameCoset_trans (sameCoset_symm hr_sc) hsc_rev
                                    exact tcDoMerge_sound hN hinv (tcMatchPair_sameCoset hmp hre)
                                      hmg
              · simp only [hop7, Bool.false_eq_true, ↓reduceIte] at hst
                by_cases hop8 : op == 8
                · simp only [hop8, ↓reduceIte] at hst
                  split_ifs at hst with hc8
                  rcases hc8 with ⟨hb3, hb4⟩
                  cases hE : E.get (b3 * 16 + b4) with
                  | none => simp [hE] at hst
                  | some e =>
                      simp only [hE] at hst
                      cases hlu : tcStepLookup canon E b3 b4 with
                      | none => simp [hlu] at hst
                      | some f =>
                          simp only [hlu] at hst
                          split_ifs at hst with hmp
                          cases hmg : tcDoMerge N b1 b2 canon with
                          | none => simp [hmg] at hst
                          | some cm =>
                              simp only [hmg, Option.some.injEq, Prod.mk.injEq] at hst
                              rcases hst with ⟨rfl, rfl⟩
                              rcases hinv.e_ok b3 hb3 b4 hb4 e hE with ⟨he_lt, he_sc⟩
                              rcases hinv.c_ok e he_lt with ⟨_, hce_sc⟩
                              rcases tcStepLookup_sound hinv hb3 hb4 hlu with ⟨_, hf_sc⟩
                              have hfc : SameCoset H (tcRep g defs f)
                                  (tcRep g defs (canon.get e)) :=
                                sameCoset_trans (sameCoset_symm hf_sc)
                                  (sameCoset_trans he_sc hce_sc)
                              exact tcDoMerge_sound hN hinv (tcMatchPair_sameCoset hmp hfc) hmg
                · simp only [hop8, Bool.false_eq_true, ↓reduceIte] at hst
                  by_cases hop9 : op == 9
                  · simp only [hop9, ↓reduceIte] at hst
                    split_ifs at hst with hc9
                    rcases hc9 with ⟨hb3, hb4⟩
                    cases hE : E.get (b3 * 16 + b4) with
                    | none => simp [hE] at hst
                    | some e =>
                        simp only [hE] at hst
                        cases hlu : tcStepLookup canon E (canon.get e) (tcInvLet b4) with
                        | none => simp [hlu] at hst
                        | some r =>
                            simp only [hlu] at hst
                            split_ifs at hst with hmp
                            cases hmg : tcDoMerge N b1 b2 canon with
                            | none => simp [hmg] at hst
                            | some cm =>
                                simp only [hmg, Option.some.injEq, Prod.mk.injEq] at hst
                                rcases hst with ⟨rfl, rfl⟩
                                rcases hinv.e_ok b3 hb3 b4 hb4 e hE with ⟨he_lt, he_sc⟩
                                rcases hinv.c_ok e he_lt with ⟨hce_lt, hce_sc⟩
                                rcases hinv.c_ok b3 hb3 with ⟨_, hb3_sc⟩
                                have hb4_inv : tcInvLet b4 < alpha := tcInvLet_lt halpha_even hb4
                                rcases tcStepLookup_sound hinv hce_lt hb4_inv hlu with ⟨_, hr_sc⟩
                                have hbc : SameCoset H (tcRep g defs b3 * tcEvalLet g b4)
                                    (tcRep g defs (canon.get e)) :=
                                  sameCoset_trans he_sc hce_sc
                                have hrev : SameCoset H
                                    (tcRep g defs (canon.get e) * tcEvalLet g (tcInvLet b4))
                                    (tcRep g defs (canon.get b3)) := by
                                  rw [tcEvalLet_inv]
                                  have h1 := (sameCoset_mul_right (tcEvalLet g b4)⁻¹).mpr
                                    (sameCoset_symm hbc)
                                  have heq :
                                      (tcRep g defs b3 * tcEvalLet g b4) *
                                        (tcEvalLet g b4)⁻¹ = tcRep g defs b3 := by group
                                  rw [heq] at h1
                                  exact sameCoset_trans h1 hb3_sc
                                have hrb : SameCoset H (tcRep g defs r)
                                    (tcRep g defs (canon.get b3)) :=
                                  sameCoset_trans (sameCoset_symm hr_sc) hrev
                                exact tcDoMerge_sound hN hinv (tcMatchPair_sameCoset hmp hrb) hmg
                  · simp [hop9] at hst

private lemma tcApplySteps_sound {G : Type*} [Group G] {g : ℕ → G} {H : Subgroup G}
    {rels loops : List (List ℕ)} {defs : List UInt64} {N alpha : ℕ}
    (hN : N ≤ 256) (halpha : alpha ≤ 16) (halpha_even : alpha % 2 = 0)
    (hrels : ∀ w ∈ rels, tcEvalWord g w = 1)
    (hloops : ∀ w ∈ loops, tcEvalWord g w ∈ H) :
    ∀ {canon c_out : BinTrie ℕ 8} {E E_out : BinTrie (Option ℕ) 12} (steps : List UInt64),
      TCStateInv g H defs N alpha canon E →
      tcApplySteps N alpha rels loops canon E steps = some (c_out, E_out) →
      TCStateInv g H defs N alpha c_out E_out
  | _, _, _, _, [], hinv, hst => by
      simp [tcApplySteps] at hst
      rcases hst with ⟨rfl, rfl⟩
      exact hinv
  | canon, c_out, E, E_out, st :: rest, hinv, hst => by
      dsimp [tcApplySteps] at hst
      cases h1 : tcApplyStep N alpha rels loops canon E st with
      | none => simp [h1] at hst
      | some p =>
          simp only [h1] at hst
          exact tcApplySteps_sound hN halpha halpha_even hrels hloops rest
            (tcApplyStep_sound hN halpha halpha_even hrels hloops hinv h1) hst

/-- **LCF Certifying Right-Coset Deduction Bound (`0` `native_decide`, `0` HWW):**
If `checkTCCert nletters rels loops defs steps expSurv = true`, and in a group `G` the generators
`g 0, ..., g (nletters - 1)` satisfy `∀ w ∈ rels, tcEvalWord g w = 1` and a subgroup `H ≤ G`
satisfies `∀ w ∈ loops, tcEvalWord g w ∈ H`, then for
`M := Subgroup.closure {y : G | ∃ c < nletters, y = g c}`:
1. `Finite (↥M ⧸ H.comap M.subtype)` and `Nat.card (↥M ⧸ H.comap M.subtype) ≤ expSurv`.
2. When `expSurv = 1`, `M ≤ H` (so if `M = ⊤`, then `H = ⊤`). -/
theorem tc_certifying_coset_bound {G : Type*} [Group G]
    (nletters : ℕ) (g : ℕ → G) (H : Subgroup G)
    (rels loops : List (List ℕ)) (defs steps : List UInt64) (expSurv : ℕ)
    (hcert : checkTCCert nletters rels loops defs steps expSurv = true)
    (hrels : ∀ w ∈ rels, tcEvalWord g w = 1)
    (hloops : ∀ w ∈ loops, tcEvalWord g w ∈ H) :
    let M := Subgroup.closure {y : G | ∃ c < nletters, y = g c}
    (Finite (↥M ⧸ H.comap M.subtype) ∧ Nat.card (↥M ⧸ H.comap M.subtype) ≤ expSurv) ∧
    (expSurv = 1 → M ≤ H) := by
  intro M
  dsimp [checkTCCert] at hcert
  set N := defs.length + 1
  set alpha := 2 * nletters
  split_ifs at hcert with hbounds
  rcases hbounds with ⟨hn_le, hN_le⟩
  cases hinit : tcInitDefs alpha 1 defs (BinTrie.const none 12) with
  | none => simp [hinit] at hcert
  | some E0 =>
      simp only [hinit] at hcert
      set canon0 := initCanonAux defs.length (BinTrie.const 0 8)
      cases hsteps : tcApplySteps N alpha rels loops canon0 E0 steps with
      | none => simp [hsteps] at hcert
      | some p =>
          rcases p with ⟨canon, E⟩
          simp only [hsteps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcert
          rcases hcert with ⟨hlen_surv, hclosed⟩
          set surv := (List.range N).filter (fun a ↦ canon.get a == a)
          have hrep0 : tcRep g defs 0 = 1 := tcRep_zero g defs hN_le
          have hinv0 : TCStateInv g H defs N alpha canon0 E0 := by
            refine ⟨hrep0, ?_, ?_, ?_⟩
            · exact initCanonAux_get defs.length _ 0 (by omega) (by omega)
            · intro u hu
              have hc : canon0.get u = u :=
                initCanonAux_get defs.length _ u (by omega) (by omega)
              rw [hc]
              exact ⟨hu, sameCoset_refl H _⟩
            · have hempty : ∀ a < 1 + defs.length, ∀ x < 2 * nletters, ∀ b,
                  (BinTrie.const (none : Option ℕ) 12).get (a * 16 + x) = some b →
                    b < 1 + defs.length ∧
                    SameCoset H
                      ((buildRepsAux g 1 defs (BinTrie.const 1 8)).get a * tcEvalLet g x)
                      ((buildRepsAux g 1 defs (BinTrie.const 1 8)).get b) := by
                intro a _ x _ b hget
                rw [BinTrie.get_const] at hget
                cases hget
              have hs := tcInitDefs_sound_aux nletters g H hn_le 1 defs (BinTrie.const 1 8)
                (BinTrie.const none 12) E0 (by omega) (by omega) (BinTrie.get_const 1 8 0)
                hempty hinit
              intro a ha x hx b hget
              have hEq : 1 + defs.length = N := by omega
              rw [← hEq] at ha ⊢
              exact hs a ha x hx b hget
          have hinv : TCStateInv g H defs N alpha canon E :=
            tcApplySteps_sound hN_le (by omega) (by omega) hrels hloops steps hinv0 hsteps
          have hrep_mem : ∀ a < N, tcRep g defs a ∈ M := by
            have hm := buildRepsAux_mem_closure nletters g 1 defs (BinTrie.const 1 8)
              (BinTrie.const none 12) E0 (by omega) (by omega)
              (fun j hj ↦ by
                have hj0 : j = 0 := by omega
                subst hj0
                rw [BinTrie.get_const]
                exact one_mem M) hinit
            intro a ha
            exact hm a (by omega)
          have h0_surv : 0 ∈ surv := by
            simp [surv, List.mem_filter, List.mem_range, hinv.c0]
            omega
          have hsurv_lt : ∀ a ∈ surv, a < N := fun a ha ↦ by
            simp [surv, List.mem_filter, List.mem_range] at ha
            exact ha.1
          have hstep_surv : ∀ a ∈ surv, ∀ x < alpha,
              ∃ nx ∈ surv, SameCoset H (tcRep g defs a * tcEvalLet g x) (tcRep g defs nx) := by
            intro a ha x hx
            have hx_mem : x ∈ List.range alpha := List.mem_range.mpr hx
            have hchk := hclosed a ha x hx_mem
            cases hlu : tcStepLookup canon E a x with
            | none => simp [hlu] at hchk
            | some nx =>
                simp only [hlu, Bool.and_eq_true, decide_eq_true_eq] at hchk
                rcases tcStepLookup_sound hinv (hsurv_lt a ha) hx hlu with ⟨_, hsc⟩
                have hnx_surv : nx ∈ surv := by
                  simp [surv, List.mem_filter, List.mem_range, hchk.1, hchk.2]
                exact ⟨nx, hnx_surv, hsc⟩
          let C : Set G := {w : G | ∃ a ∈ surv, SameCoset H w (tcRep g defs a)}
          have h1_C : (1 : G) ∈ C := ⟨0, h0_surv, by rw [hinv.r0]; exact sameCoset_refl H 1⟩
          have hC_step : ∀ w ∈ C, ∀ x < alpha, w * tcEvalLet g x ∈ C := by
            rintro w ⟨a, ha, hwa⟩ x hx
            rcases hstep_surv a ha x hx with ⟨nx, hnx, hanx⟩
            exact ⟨nx, hnx,
              sameCoset_trans ((sameCoset_mul_right (tcEvalLet g x)).mpr hwa) hanx⟩
          let stabC : Subgroup G :=
            { carrier := {u : G | ∀ w ∈ C, w * u ∈ C ∧ w * u⁻¹ ∈ C}
              one_mem' := fun w hw ↦ ⟨by rwa [mul_one], by rwa [inv_one, mul_one]⟩
              mul_mem' := fun {u v} hu hv w hw ↦
                ⟨by rw [← mul_assoc]; exact (hv (w * u) (hu w hw).1).1,
                 by rw [mul_inv_rev, ← mul_assoc]; exact (hu (w * v⁻¹) (hv w hw).2).2⟩
              inv_mem' := fun {u} hu w hw ↦ ⟨(hu w hw).2, by rw [inv_inv]; exact (hu w hw).1⟩ }
          have hM_le_stab : M ≤ stabC := by
            rw [Subgroup.closure_le]
            rintro _ ⟨c, hc, rfl⟩ w hw
            have hfwd : tcEvalLet g (2 * c) = g c := by
              dsimp [tcEvalLet]
              have h2 : (2 * c) / 2 = c := by omega
              simp [h2]
            have hrev : tcEvalLet g (2 * c + 1) = (g c)⁻¹ := by
              dsimp [tcEvalLet]
              have h1 : ¬ ((2 * c + 1) % 2 = 0) := by omega
              have h2 : (2 * c + 1) / 2 = c := by omega
              simp only [h1, ↓reduceIte, h2]
            exact ⟨hfwd ▸ hC_step w hw (2 * c) (by omega),
                   hrev ▸ hC_step w hw (2 * c + 1) (by omega)⟩
          have hM_sub_C : ∀ u ∈ M, u ∈ C := fun u hu ↦ by
            have h := (hM_le_stab hu 1 h1_C).1
            rwa [one_mul] at h
          let K : Subgroup ↥M := H.comap M.subtype
          let f : Fin surv.length → ↥M ⧸ K := fun i ↦
            let a := surv[i.1]
            have ha_lt : a < N := hsurv_lt a (List.getElem_mem i.2)
            QuotientGroup.mk ⟨(tcRep g defs a)⁻¹, inv_mem (hrep_mem a ha_lt)⟩
          have hsurj : Function.Surjective f := by
            intro q
            obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientGroup.mk_surjective q
            rcases hM_sub_C u⁻¹ (inv_mem hu) with ⟨a, ha_mem, hua⟩
            rcases List.mem_iff_getElem.mp ha_mem with ⟨idx, hidx, hget_a⟩
            refine ⟨⟨idx, hidx⟩, ?_⟩
            dsimp only [f]
            apply Quotient.sound
            refine QuotientGroup.leftRel_apply.mpr ?_
            change ((⟨(tcRep g defs surv[idx])⁻¹, _⟩ : ↥M)⁻¹ * ⟨u, hu⟩).1 ∈ H
            dsimp
            rw [hget_a, inv_inv]
            have hsym := sameCoset_symm hua
            change tcRep g defs a * u⁻¹⁻¹ ∈ H at hsym
            rwa [inv_inv] at hsym
          have hfinQ : Finite (↥M ⧸ K) := Finite.of_surjective f hsurj
          let _ : Fintype (↥M ⧸ K) := Fintype.ofFinite (↥M ⧸ K)
          have hcardQ : Nat.card (↥M ⧸ K) ≤ expSurv := by
            rw [Nat.card_eq_fintype_card, ← hlen_surv]
            simpa using Fintype.card_le_of_surjective f hsurj
          refine ⟨⟨hfinQ, hcardQ⟩, fun hexp1 u hu ↦ ?_⟩
          have hlen1 : surv.length = 1 := hlen_surv.trans hexp1
          rcases hM_sub_C u hu with ⟨a, ha_mem, hua⟩
          have hsurv_eq : surv = [0] := by
            cases hs : surv with
            | nil => simp [hs] at hlen1
            | cons x xs =>
                have hxs : xs = [] := by
                  cases xs with
                  | nil => rfl
                  | cons _ _ => simp [hs] at hlen1
                subst hxs
                rw [hs] at h0_surv
                simp at h0_surv
                rw [← h0_surv]
          rw [hsurv_eq] at ha_mem
          simp at ha_mem
          subst ha_mem
          rw [hinv.r0] at hua
          change u * 1⁻¹ ∈ H at hua
          simpa using hua


private def s149NormDefs : List UInt64 := [
  0x0, 0x200, 0x300, 0x400, 0x500, 0x600, 0x700, 0x800, 0x900, 0x2, 0x102, 0x202, 0x402, 0x502,
  0x702, 0x802, 0x902, 0x3, 0x103, 0x303, 0x403, 0x503, 0x603, 0x803, 0x903, 0x4, 0x104, 0x204,
  0x304, 0x404, 0x604, 0x704, 0x804, 0x904, 0x5, 0x105, 0x205, 0x305, 0x505, 0x605, 0x705,
  0x805, 0x905, 0x6, 0x106, 0x306, 0x406, 0x506, 0x606, 0x806, 0x906, 0x7, 0x107, 0x207, 0x407,
  0x707, 0x807, 0x907, 0x8, 0x108, 0x208, 0x308, 0x508, 0x708, 0x9, 0x109, 0x209, 0x309, 0x409,
  0x609, 0x20a, 0x30a, 0x40a, 0x50a, 0x60a, 0x70a, 0x90a, 0x10b, 0x30b, 0x40b, 0x60b, 0x70b,
  0x80b, 0x90b, 0xc, 0x10c, 0x50c, 0x60c, 0x70c, 0x80c, 0x90c, 0xd, 0x10d, 0x20d, 0x30d, 0x90d,
  0x20e, 0x90e, 0x10f, 0x20f, 0x40f, 0x70f, 0x90f, 0x210, 0x510, 0x710, 0x11, 0x111, 0x311,
  0x511, 0x611, 0x711, 0x212, 0x812, 0x413, 0x813, 0x14, 0x614, 0x714, 0x16, 0x116, 0x17,
  0x418, 0x618, 0x419, 0x619, 0x71a, 0x31b, 0x71b, 0x91c, 0x11d, 0x31e, 0x91e, 0x11f, 0x21f,
  0x41f, 0x521, 0x42b, 0x93b
]
private def s149NormSteps : List UInt64 := [
  0x104, 0x100010002, 0x202010d01, 0x801000301, 0x903000001, 0xd01001001, 0x901000101,
  0xc02010901, 0x803000201, 0xd02010e01, 0x1604011001, 0x901001101, 0x1202000e01, 0x1304000001,
  0x703000101, 0x1400000e01, 0x2102000d01, 0x804011101, 0x2400010c01, 0xb00010e01,
  0x1e02010a01, 0xa04000201, 0x1f02010f01, 0x603000301, 0xc03010e01, 0x2b00010d01,
  0x1901000101, 0x2700000f01, 0x702000f01, 0x2600000001, 0x2804011001, 0x1001000301,
  0x1e03010f01, 0x3002000a01, 0x3102010b01, 0x2001001001, 0x1c00000201, 0x3202011001,
  0x2f01000001, 0x1503010f01, 0x1004011101, 0x2404000101, 0x3800001001, 0x2504010001,
  0xe00000f01, 0x1901001101, 0x2f01000201, 0x3b02011101, 0x1a04000301, 0x3103011001,
  0x1d04010201, 0x2803011001, 0x3703010001, 0x2102010801, 0x1f05010401, 0x2200010b01,
  0x40201101c2207, 0x2239061c02, 0x221f071c02, 0x2204081c02, 0x2001010301, 0x1e03000f01,
  0x2704000f01, 0x5030001262a07, 0x2a05092602, 0x2600011001, 0x3302010b01, 0x2901010d01,
  0xd02000201, 0x2502010901, 0x4702010d01, 0x1603010101, 0x1504010f01, 0x1503000101,
  0x5300000001, 0x5300000d01, 0x2b03010001, 0x4102010201, 0x5500000c01, 0x2502010101,
  0x1502010e01, 0x1903011101, 0x5700011101, 0x3203010c01, 0x5504000301, 0x5700011001,
  0x4e00000d01, 0x1603000101, 0x5401001101, 0x1204000301, 0x5c04010d01, 0x4602010001,
  0x3a04010801, 0x4e02011101, 0x5d03010d01, 0x5e02010d01, 0x3700000301, 0x5302010c01,
  0x1c02011101, 0x1d00000301, 0x3303011101, 0x5f00010f01, 0x4f02010a01, 0x5c040002475407,
  0x542b074702, 0x540b084702, 0x545c094702, 0x5f02010e01, 0x4c01010301, 0x4d020010375107,
  0x510b073702, 0x4d04010b01, 0x603010f314e07, 0x4e0b003102, 0x4e21013102, 0x4e58033102,
  0x4e5c043102, 0x5e01010f323f07, 0x3f08043202, 0x2e02010301, 0x3002000e01, 0x3d00000001,
  0x4400010201, 0x4f02000d01, 0x5e02010201, 0x1404000501, 0x3502001101, 0x4c03000101,
  0xe02000e01, 0x4c000000185007, 0x504c001802, 0x500b051802, 0x180401012e5507, 0x550c012e02,
  0x5553062e02, 0x5541082e02, 0x5518092e02, 0x4c09000701, 0x2e01010e01, 0x5800010f01,
  0x60000022c5b07, 0x5b0c082c02, 0x2907000601, 0x2b01000201, 0x5902011001, 0x5903011101,
  0x2c03000001, 0x2f01001001, 0x3003001101, 0x5a04000101, 0x1401010201, 0x3503000d01,
  0x3504000f01, 0x4d09000401, 0x4704000801, 0x3400010201, 0x3400010301, 0x3403000f01,
  0x3e01000e01, 0x5902000f01, 0x3404010301, 0x3a01001101, 0x4102000001, 0x2801010701,
  0x2703000101, 0x1900000001, 0x4808000501, 0x4804001101, 0x2004000e01, 0x4804001001,
  0x3703001101, 0x5602000001, 0x2002000f01, 0x5601000001, 0x2504000f01, 0x1304010201,
  0x1704000e01, 0xf03000101, 0x490301030f4905, 0x490a050f02, 0x4917080f02, 0x1001010001,
  0xa01010f4a4b07, 0x4b0a074a02, 0x4a02010501, 0x3c00010101, 0x2401010d01, 0x2c00010001,
  0x1e03000301, 0x1702000d01, 0x3601000d01, 0x1101001101, 0x3600000c01, 0x1801010201,
  0x3b09010701, 0x4104000d01, 0x5d02000101, 0x2403000e01, 0x4203010201, 0x70200013a4507,
  0x4509053a02, 0x4d03010301, 0x3602000f01, 0x3303000e01, 0x3902000f01, 0x3001010f01,
  0x1202010f01, 0x1101000301, 0x3809000601, 0x5800000101, 0x2600010101, 0x5c02011001,
  0x6000000201, 0x6001000201, 0x2602000001, 0x1204010301, 0x4102000901, 0x6102000101,
  0x6101010201, 0x5f03010001, 0x5700000201, 0x4a03000301, 0x3908010501, 0x1403010e01,
  0x4001011101, 0x5d02011101, 0x6102010101, 0x6200000301, 0x5a01000301, 0x4f03010f01,
  0x6306000701, 0x2504010101, 0x6301000301, 0x1a00010001, 0x1803000001, 0x2502000101,
  0x1701000e01, 0x6500001101, 0x6500010201, 0x3903000d01, 0x6502000101, 0x6502001001,
  0x2407010401, 0x1702010b01, 0x6602000201, 0x6603011001, 0x5e00000201, 0x1803000301,
  0x2f04010401, 0x6701010001, 0x1e04000201, 0x1c02000001, 0x5904000101, 0x6600001001,
  0x6801010201, 0x6802000501, 0x6800000c01, 0x5801010f01, 0x6903000301, 0x6900010b01,
  0x3804000201, 0x2304010d01, 0x2002010001, 0x5302010101, 0x2302010001, 0x2302000201,
  0x1b02011001, 0x4002010a01, 0x1b03000201, 0x1b00010c01, 0x1102011001, 0x3d04010001,
  0x5204000201, 0x1a00000301, 0x4602010b01, 0x6a02000201, 0x4a04001101, 0x6b03010201,
  0x6b00000a01, 0x2d00010201, 0x3700010601, 0x2d000009436b07, 0x6b11014302, 0x6b2d024302,
  0x6b4a044302, 0x6b65054302, 0x6b3c074302, 0x2d02000301, 0x6102000001, 0x1507000501,
  0x6902010001, 0x1501000201, 0x5f02010501, 0x4802011101, 0x6c00010e01, 0x1304000301,
  0x2701010001, 0x5c04000301, 0x1703011001, 0x6d01010001, 0x6d07000601, 0x6d02000201,
  0x5801010101, 0x6c03000201, 0x5e09010401, 0x3a02010a01, 0x6e04010101, 0x6e03010f01,
  0x3704000001, 0x1704010201, 0x2803010301, 0x3a02001001, 0x6f02000001, 0x6f03000101,
  0x6f04000f01, 0x6f02000101, 0x1d03000e466407, 0x640f034602, 0x1d03010001, 0x6d04011001,
  0x4704010001, 0x5a06000601, 0x4407000601, 0x4602010f01, 0x7000010001, 0x7000010101,
  0x7004000201, 0x1b01000301, 0x1602000001, 0x4401010201, 0x1d06000501, 0x7104010201,
  0x7104000501, 0x2d00000001, 0x1303000101, 0x2103010201, 0x7203000101, 0x7204000d01,
  0x3e04000401, 0x1a09010601, 0x1303000f01, 0x7303000101, 0x7302010201, 0x7301010301,
  0x7303010701, 0x7200000001, 0x3b03000101, 0x3003010201, 0x5602001101, 0x7403000001,
  0x7401010201, 0x7403010301, 0x7403000e01, 0x4d02010201, 0x1d02010301, 0x6300000401,
  0x3803000d01, 0x3d04001101, 0x7501000001, 0x7503010201, 0x7504010301, 0x7501000501,
  0x1f04000001, 0x2d04010201, 0x6008000501, 0x7607010601, 0x7604000f01, 0x7603000101,
  0x7604010301, 0x3604010001, 0x3803010101, 0x7704010001, 0x7700010d01, 0x6901000001,
  0x3202000d01, 0x7804000001, 0x7804000101, 0x7800010201, 0x7800010301, 0x4202000101,
  0x7202010001, 0x6702010101, 0x6801000201, 0x2602010501, 0x7900010101, 0x7904000201,
  0x2401000001, 0x5e01000101, 0x1d02010201, 0x7102010301, 0x5600000501, 0x7a00010201,
  0x7a00010301, 0x5a00010201, 0x7701010301, 0x4c05000401, 0x3202000a01, 0x7b00000101,
  0x7b03010201, 0x7b04010301, 0x3d04000001, 0x4000000101, 0x7204010201, 0x6a03010301,
  0x5e06000401, 0x7c02000001, 0x7c06000501, 0x7c04010601, 0x3102000101, 0x5d00010201,
  0x1b01010301, 0x6702000501, 0x7703000f01, 0x7d03000101, 0x7d02010201, 0x7d01010301,
  0x7d00000b01, 0x5f04000001, 0x2400000101, 0x4404010201, 0x7003010301, 0x4008000501,
  0x7e02000001, 0x7e03000101, 0x7e01010301, 0x7e00001001, 0x3504010001, 0x3603010101,
  0x5804000201, 0x7f01010001, 0x7f03010101, 0x7f01000301, 0x7f03010401, 0x7301010001,
  0x2604010101, 0x6304000301, 0x8002010001, 0x8001010101, 0x8002000201, 0x8003010501,
  0x5203010101, 0x2500000301, 0x4206010401, 0x7107000601, 0x8101010001, 0x8103010101,
  0x8101000301, 0x8103000701, 0x6c00010101, 0x3b00000201, 0x2303000301, 0x7b04010401,
  0x2105010401, 0x8201010101, 0x8202000201, 0x8207000701, 0x3502010001, 0x2302010101,
  0x6e01000201, 0x5e01000301, 0x8303010001, 0x8304010101, 0x8301000201, 0x5201010001,
  0x3704010101, 0x8302000201, 0x4404000301, 0x7900010401, 0x8404010001, 0x8402000301,
  0x8400000601, 0x4303010001, 0x5c00010101, 0x2900000201, 0x6703000301, 0x7304010401,
  0x8503010101, 0x8503000201, 0x8501000301, 0x8503011101, 0x8201000201, 0x7201000301,
  0x2703010401, 0x3403010501, 0x6600000701, 0x8600010001, 0x8600010101, 0x8604000301,
  0x8608000601, 0x2c02000001, 0x8301010201, 0x7704010301, 0x2e02000401, 0x8700000001,
  0x8702000101, 0x8704010201, 0x8702010301, 0x3d03000001, 0x3002000101, 0x5c00010201,
  0x5f01010301, 0x8104000401, 0x8801000001, 0x8800000101, 0x8804010301, 0x3a00010001,
  0x7001010101, 0x8703000201, 0x7702000301, 0x7808010401, 0x8903010001, 0x8904010101,
  0x8901000201, 0x8900000301, 0x7f03000001, 0x5802000101, 0x3200010201, 0x7c01010301,
  0x5d04000401, 0x8a01000001, 0x8a00000101, 0x8a03010201, 0x8a04010301, 0x7903010001,
  0x7400010101, 0x4f00000201, 0x4603000301, 0x4204010401, 0x8b01010001, 0x8b03010101,
  0x8b03000201, 0x8b01000301
]


/-- `S149` factor `c_i(x, y) = x * (y ^ i.val)⁻¹` (`x y^{-i}` in `DIRECTNORMS.md` eq. 15). -/
def s149Factor {G : Type*} [Group G] (x y : G) (i : ZMod 5) : G :=
  x * (y ^ i.val)⁻¹

/-- `S149` five-factor direct norm
`q_{i, k}(x, y) = c_i c_{i + k} c_{i + 2k} c_{i + 3k} c_{i + 4k}` (`DIRECTNORMS.md` eq. 16). -/
def s149Norm {G : Type*} [Group G] (x y : G) (i k : ZMod 5) : G :=
  s149Factor x y i * s149Factor x y (i + k) * s149Factor x y (i + 2 * k) *
    s149Factor x y (i + 3 * k) * s149Factor x y (i + 4 * k)

private def s149NormRels : List (List ℕ) := [
  [2, 4, 6, 8, 0], [4, 8, 2, 6, 0],
  [3, 5, 7, 9, 1], [5, 9, 3, 7, 1],
  [2, 2, 4, 4, 6, 6, 8, 8, 0, 0], [4, 4, 8, 8, 2, 2, 6, 6, 0, 0],
  [3, 3, 5, 5, 7, 7, 9, 9, 1, 1], [5, 5, 9, 9, 3, 3, 7, 7, 1, 1],
  [0, 0, 0, 0, 0], [2, 2, 2, 2, 2], [4, 4, 4, 4, 4], [6, 6, 6, 6, 6], [8, 8, 8, 8, 8],
  [0, 0, 2, 6, 2], [2, 2, 4, 8, 4], [4, 4, 6, 0, 6], [6, 6, 8, 2, 8], [8, 8, 0, 4, 0]
]

private lemma s149Norm_cert_ok :
    checkTCCert 5 s149NormRels [[0]] s149NormDefs s149NormSteps 125 = true := by
  decide +kernel

lemma zmod5_pow_eq {G : Type*} [Group G] {y : G} (hy5 : y ^ 5 = 1) (a : ℕ) :
    y ^ (a % 5) = y ^ a :=
  (pow_mod_five_eq y hy5 a).symm

private lemma zmod5_inv_mul_nat (k : ZMod 5) (hk : k ≠ 0) :
    ∃ m : Fin 5, (k.val * m.1) % 5 = 1 := by
  revert k hk; decide

lemma zmod5_div_fin5 (i k : ZMod 5) (hk : k ≠ 0) :
    ∃ m : Fin 5, (m.1 : ZMod 5) * k = i := by
  revert i k hk; decide

private lemma finite_of_subgroup_and_quotient {G : Type*} [Group G] (K : Subgroup G)
    (hK : Finite ↥K) (hQ : Finite (G ⧸ K)) : Finite G := by
  have : Nonempty ↥K := ⟨1⟩
  have : Nonempty (G ⧸ K) := ⟨QuotientGroup.mk 1⟩
  have : Finite ↥K := hK
  have : Finite (G ⧸ K) := hQ
  have hposG : 0 < Nat.card G := by
    rw [K.card_eq_card_quotient_mul_card_subgroup]
    exact Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.finite_of_card_ne_zero (Nat.ne_of_gt hposG)

private lemma closure_pair_pow_zmod5 {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x y : G) (k : ZMod 5) (hk : k ≠ 0) :
    Subgroup.closure ({x, y ^ k.val} : Set G) = Subgroup.closure ({x, y} : Set G) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzx | hz
    · rw [hzx]; exact Subgroup.subset_closure (Set.mem_insert x {y})
    · rw [Set.mem_singleton_iff.mp hz]
      exact pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))) k.val
  · rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hzx | hz
    · rw [hzx]; exact Subgroup.subset_closure (Set.mem_insert x _)
    · rw [Set.mem_singleton_iff.mp hz]
      rcases zmod5_inv_mul_nat k hk with ⟨m, hm⟩
      have hpow : (y ^ k.val) ^ m.1 = y := by
        rw [← pow_mul, ← zmod5_pow_eq (h5 y) (k.val * m.1), hm, pow_one]
      have hmem : (y ^ k.val) ^ m.1 ∈ Subgroup.closure ({x, y ^ k.val} : Set G) :=
        pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton (y ^ k.val))))
          m.1
      rwa [hpow] at hmem

lemma s149Factor_pow_mul {G : Type*} [Group G] {y : G} (hy5 : y ^ 5 = 1)
    (x : G) (j k : ZMod 5) :
    s149Factor x (y ^ k.val) j = s149Factor x y (j * k) := by
  dsimp [s149Factor]
  congr 2
  rw [← pow_mul]
  have hval : (j * k).val = (k.val * j.val) % 5 := by
    rw [ZMod.val_mul, mul_comm]
  rw [hval, zmod5_pow_eq hy5]

lemma s149Norm_shift_conj {G : Type*} [Group G] (x y : G) (a k : ZMod 5) :
    (s149Factor x y a)⁻¹ * s149Norm x y a k * s149Factor x y a =
      s149Norm x y (a + k) k := by
  have h1 : a + k + k = a + 2 * k := by ring
  have h2 : a + k + 2 * k = a + 3 * k := by ring
  have h3 : a + k + 3 * k = a + 4 * k := by ring
  have h4 : a + k + 4 * k = a := by
    have h5k : (5 : ZMod 5) * k = 0 := by
      have hz : (5 : ZMod 5) = 0 := by decide
      rw [hz, zero_mul]
    calc a + k + 4 * k = a + (5 : ZMod 5) * k := by ring
      _ = a := by rw [h5k, add_zero]
  dsimp only [s149Norm]
  rw [h1, h2, h3, h4]
  group

lemma s149Norm_zero_one_eq_x_conj {G : Type*} [Group G] {x y : G} (hy5 : y ^ 5 = 1) :
    s149Norm x y 0 1 =
      x ^ 2 * (y⁻¹ * x * y) * ((y ^ 3)⁻¹ * x * y ^ 3) * (y⁻¹ * x * y) := by
  have hv0 : (0 : ZMod 5).val = 0 := rfl
  have hv1 : ((0 : ZMod 5) + 1).val = 1 := rfl
  have hv2 : ((0 : ZMod 5) + 2 * 1).val = 2 := rfl
  have hv3 : ((0 : ZMod 5) + 3 * 1).val = 3 := rfl
  have hv4 : ((0 : ZMod 5) + 4 * 1).val = 4 := rfl
  dsimp [s149Norm, s149Factor]
  rw [hv0, hv1, hv2, hv3, hv4]
  have hy4 : (y ^ 4)⁻¹ = y := by
    apply mul_left_cancel (a := y ^ 4)
    rw [mul_inv_cancel, show y ^ 4 * y = y ^ 5 from by group, hy5]
  have hy2_eq : (y ^ 2)⁻¹ = y ^ 3 := by
    apply mul_left_cancel (a := y ^ 2)
    rw [mul_inv_cancel, show y ^ 2 * y ^ 3 = y ^ 5 from by group, hy5]
  have hy3_eq : (y ^ 3)⁻¹ = y ^ 2 := by
    apply mul_left_cancel (a := y ^ 3)
    rw [mul_inv_cancel, show y ^ 3 * y ^ 2 = y ^ 5 from by group, hy5]
  rw [pow_zero, pow_one, hy4]
  calc x * (1 : G)⁻¹ * (x * y⁻¹) * (x * (y ^ 2)⁻¹) * (x * (y ^ 3)⁻¹) * (x * y)
      = x * (1 : G)⁻¹ * (x * y⁻¹) * (x * y ^ 3) * (x * y ^ 2) * (x * y) := by rw [hy2_eq, hy3_eq]
    _ = x ^ 2 * (y⁻¹ * x * y) * (y ^ 2 * x * y ^ 3) * (y⁻¹ * x * y) := by
          simp only [inv_one, mul_one, pow_succ, pow_zero, one_mul]; group
    _ = x ^ 2 * (y⁻¹ * x * y) * ((y ^ 3)⁻¹ * x * y ^ 3) * (y⁻¹ * x * y) := by rw [hy3_eq]

/-- **`S149` §1 (`DIRECTNORMS.md`) Universal `5^5 = 3,125` Norm Quotient Bound (`0` HWW):**
In any `2`-generated group `B = ⟨x, y⟩` of exponent dividing `5`, for every `i k : ZMod 5` with
`k ≠ 0`, the quotient `B ⧸ Subgroup.normalClosure {s149Norm x y i k}` is finite of cardinality at
most `5^5 = 3,125`. -/
theorem s149_norm_normalClosure_card_le_3125 {B : Type*} [Group B]
    (h5 : IsExponentFive B) (x y : B)
    (hgen : Subgroup.closure ({x, y} : Set B) = ⊤)
    (i k : ZMod 5) (hk : k ≠ 0) :
    Finite (B ⧸ Subgroup.normalClosure ({s149Norm x y i k} : Set B)) ∧
    Nat.card (B ⧸ Subgroup.normalClosure ({s149Norm x y i k} : Set B)) ≤ 3125 := by
  set N := Subgroup.normalClosure ({s149Norm x y i k} : Set B)
  set Q := B ⧸ N
  let π : B →* Q := QuotientGroup.mk' N
  have h5Q : IsExponentFive Q := fun q ↦ by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, h5 w, QuotientGroup.mk_one]
  -- Step 1: deduce `s149Norm x y 0 k ∈ N` by cyclic rotation of `s149Norm`.
  have hstep_mem : ∀ a : ZMod 5, s149Norm x y (a + k) k ∈ N → s149Norm x y a k ∈ N := by
    intro a hmem
    have hconj := (inferInstance : N.Normal).conj_mem _ hmem (s149Factor x y a)
    rw [← s149Norm_shift_conj x y a k] at hconj
    have heq : s149Factor x y a * ((s149Factor x y a)⁻¹ * s149Norm x y a k * s149Factor x y a) *
        (s149Factor x y a)⁻¹ = s149Norm x y a k := by group
    rwa [heq] at hconj
  have h0k_mem : s149Norm x y 0 k ∈ N := by
    rcases zmod5_div_fin5 i k hk with ⟨m, hm_eq⟩
    have hchain : ∀ n : ℕ, s149Norm x y ((n : ZMod 5) * k) k ∈ N → s149Norm x y 0 k ∈ N := by
      intro n
      induction n with
      | zero => simp
      | succ r ih =>
          intro hr
          apply ih
          apply hstep_mem ((r : ZMod 5) * k)
          have hadd : (r : ZMod 5) * k + k = ((r + 1 : ℕ) : ZMod 5) * k := by push_cast; ring
          rwa [hadd]
    apply hchain m.1
    rw [hm_eq]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  -- Step 2: substitute `y₁ = y ^ k.val` so `(xQ, yQ) = (π x, π y₁)` generates `Q` with
  -- `q_{0,1} = 1`.
  let y₁ : B := y ^ k.val
  have h01_y1 : s149Norm x y₁ 0 1 = s149Norm x y 0 k := by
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
  let xQ : Q := π x
  let yQ : Q := π y₁
  have hgenQ : Subgroup.closure ({xQ, yQ} : Set Q) = ⊤ := by
    have hgen_y1 : Subgroup.closure ({x, y₁} : Set B) = ⊤ := by
      dsimp [y₁]
      rw [closure_pair_pow_zmod5 h5 x y k hk]
      exact hgen
    dsimp [xQ, yQ]
    rw [← Set.image_pair, ← MonoidHom.map_closure, hgen_y1, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)
  have hnormQ : s149Norm xQ yQ 0 1 = 1 := by
    have hmap : π (s149Norm x y₁ 0 1) = s149Norm xQ yQ 0 1 := by
      dsimp [s149Norm, s149Factor, xQ, yQ]
      simp
    rw [← hmap, h01_y1]
    exact (QuotientGroup.eq_one_iff _).mpr h0k_mem
  -- Step 3: apply `tc_certifying_coset_bound` to `g j = (yQ ^ (j % 5))⁻¹ * xQ * yQ ^ (j % 5)`.
  let g : ℕ → Q := fun j ↦ (yQ ^ (j % 5))⁻¹ * xQ * yQ ^ (j % 5)
  have hg_mod : ∀ j : ℕ, g j = (yQ ^ j)⁻¹ * xQ * yQ ^ j := fun j ↦ by
    dsimp [g]
    rw [zmod5_pow_eq (h5Q yQ) j]
  have hrelsQ : ∀ w ∈ s149NormRels, tcEvalWord g w = 1 := by
    have hy5 : yQ ^ 5 = 1 := h5Q yQ
    have hq0 : g 0 * g 0 * g 1 * g 3 * g 1 = 1 := by
      have h01 := s149Norm_zero_one_eq_x_conj hy5 (x := xQ)
      rw [hnormQ] at h01
      dsimp [g]
      simpa [sq] using h01.symm
    have hconj_y : ∀ j : ℕ, yQ⁻¹ * g j * yQ = g (j + 1) := fun j ↦ by
      rw [hg_mod j, hg_mod (j + 1)]; group
    have hqj : ∀ i : ℕ, g i * g i * g (i + 1) * g (i + 3) * g (i + 1) = 1 := by
      intro i
      induction i with
      | zero => exact hq0
      | succ r ih =>
          have hc : yQ⁻¹ * (g r * g r * g (r + 1) * g (r + 3) * g (r + 1)) * yQ = 1 := by
            rw [ih]; group
          have hexp : yQ⁻¹ * (g r * g r * g (r + 1) * g (r + 3) * g (r + 1)) * yQ =
              (yQ⁻¹ * g r * yQ) * (yQ⁻¹ * g r * yQ) * (yQ⁻¹ * g (r + 1) * yQ) *
                (yQ⁻¹ * g (r + 3) * yQ) * (yQ⁻¹ * g (r + 1) * yQ) := by group
          rw [hexp, hconj_y r, hconj_y (r + 1), hconj_y (r + 3)] at hc
          simpa [Nat.add_right_comm, Nat.add_assoc] using hc
    have hcyc : ∀ (d : ℕ) (u : Q),
        ((yQ ^ d)⁻¹ * u * yQ ^ d) *
        ((yQ ^ (2 * d))⁻¹ * u * yQ ^ (2 * d)) *
        ((yQ ^ (3 * d))⁻¹ * u * yQ ^ (3 * d)) *
        ((yQ ^ (4 * d))⁻¹ * u * yQ ^ (4 * d)) *
        ((yQ ^ (5 * d))⁻¹ * u * yQ ^ (5 * d)) = 1 := fun d u ↦ by
      have hy5d : yQ ^ (5 * d) = 1 := by rw [pow_mul, hy5, one_pow]
      have hprod :
          ((yQ ^ d)⁻¹ * u * yQ ^ d) *
          ((yQ ^ (2 * d))⁻¹ * u * yQ ^ (2 * d)) *
          ((yQ ^ (3 * d))⁻¹ * u * yQ ^ (3 * d)) *
          ((yQ ^ (4 * d))⁻¹ * u * yQ ^ (4 * d)) *
          ((yQ ^ (5 * d))⁻¹ * u * yQ ^ (5 * d)) =
          ((yQ ^ d)⁻¹ * u) ^ 5 * yQ ^ (5 * d) := by
        simp only [pow_succ, pow_zero, one_mul]
        have h2 : yQ ^ (2 * d) = yQ ^ d * yQ ^ d := by rw [← pow_add]; congr 1; omega
        have h3 : yQ ^ (3 * d) = yQ ^ (2 * d) * yQ ^ d := by rw [← pow_add]; congr 1; omega
        have h4 : yQ ^ (4 * d) = yQ ^ (3 * d) * yQ ^ d := by rw [← pow_add]; congr 1; omega
        have h5' : yQ ^ (5 * d) = yQ ^ (4 * d) * yQ ^ d := by rw [← pow_add]; congr 1; omega
        rw [h5', h4, h3, h2]
        group
      rw [hprod, h5Q ((yQ ^ d)⁻¹ * u), hy5d, one_mul]
    have hg_pow : ∀ (j : ℕ), (yQ ^ j)⁻¹ * xQ⁻¹ * yQ ^ j = (g j)⁻¹ ∧
        (yQ ^ j)⁻¹ * (xQ * xQ) * yQ ^ j = g j * g j ∧
        (yQ ^ j)⁻¹ * (xQ⁻¹ * xQ⁻¹) * yQ ^ j = (g j)⁻¹ * (g j)⁻¹ := fun j ↦ by
      rw [hg_mod j]; refine ⟨by group, by group, by group⟩
    have h50 : g 5 = g 0 := rfl
    have h61 : g 6 = g 1 := rfl
    have h72 : g 7 = g 2 := rfl
    have h83 : g 8 = g 3 := rfl
    have h100 : g 10 = g 0 := rfl
    intro w hw
    simp only [s149NormRels, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := hcyc 1 xQ
      rw [← hg_mod 1, ← hg_mod 2, ← hg_mod 3, ← hg_mod 4, ← hg_mod 5, h50] at h
      simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hcyc 2 xQ
      rw [← hg_mod 2, ← hg_mod 4, ← hg_mod 6, ← hg_mod 8, ← hg_mod 10, h61, h83, h100] at h
      simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hcyc 1 xQ⁻¹
      rw [(hg_pow 1).1, (hg_pow 2).1, (hg_pow 3).1, (hg_pow 4).1, (hg_pow 5).1, h50] at h
      simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hcyc 2 xQ⁻¹
      rw [(hg_pow 2).1, (hg_pow 4).1, (hg_pow 6).1, (hg_pow 8).1, (hg_pow 10).1,
        h61, h83, h100] at h
      simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hcyc 1 (xQ * xQ)
      rw [(hg_pow 1).2.1, (hg_pow 2).2.1, (hg_pow 3).2.1, (hg_pow 4).2.1, (hg_pow 5).2.1,
        h50] at h
      simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hcyc 2 (xQ * xQ)
      rw [(hg_pow 2).2.1, (hg_pow 4).2.1, (hg_pow 6).2.1, (hg_pow 8).2.1, (hg_pow 10).2.1,
        h61, h83, h100] at h
      simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hcyc 1 (xQ⁻¹ * xQ⁻¹)
      rw [(hg_pow 1).2.2, (hg_pow 2).2.2, (hg_pow 3).2.2, (hg_pow 4).2.2, (hg_pow 5).2.2,
        h50] at h
      simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hcyc 2 (xQ⁻¹ * xQ⁻¹)
      rw [(hg_pow 2).2.2, (hg_pow 4).2.2, (hg_pow 6).2.2, (hg_pow 8).2.2, (hg_pow 10).2.2,
        h61, h83, h100] at h
      simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · simpa [tcEvalWord, tcEvalLet, pow_succ, pow_zero, mul_assoc] using h5Q (g 0)
    · simpa [tcEvalWord, tcEvalLet, pow_succ, pow_zero, mul_assoc] using h5Q (g 1)
    · simpa [tcEvalWord, tcEvalLet, pow_succ, pow_zero, mul_assoc] using h5Q (g 2)
    · simpa [tcEvalWord, tcEvalLet, pow_succ, pow_zero, mul_assoc] using h5Q (g 3)
    · simpa [tcEvalWord, tcEvalLet, pow_succ, pow_zero, mul_assoc] using h5Q (g 4)
    · simpa [tcEvalWord, tcEvalLet, mul_assoc] using hqj 0
    · simpa [tcEvalWord, tcEvalLet, mul_assoc] using hqj 1
    · have h := hqj 2; rw [h50] at h; simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hqj 3; rw [h61] at h; simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
    · have h := hqj 4; rw [h50, h72] at h; simpa [tcEvalWord, tcEvalLet, mul_assoc] using h
  let H0 : Subgroup Q := Subgroup.zpowers (g 0)
  have hloopsQ : ∀ w ∈ ([[0]] : List (List ℕ)), tcEvalWord g w ∈ H0 := by
    intro w hw
    simp at hw
    subst hw
    simp [tcEvalWord, tcEvalLet, H0]
  rcases (tc_certifying_coset_bound 5 g H0 s149NormRels [[0]] s149NormDefs s149NormSteps
    125 s149Norm_cert_ok hrelsQ hloopsQ).1 with ⟨hfinX_quot, hcardX_quot⟩
  let X : Subgroup Q := Subgroup.closure {z : Q | ∃ c < 5, z = g c}
  let K0 : Subgroup ↥X := H0.comap X.subtype
  have hg0_X : g 0 ∈ X := Subgroup.subset_closure ⟨0, by omega, rfl⟩
  let fK0 : Fin 5 → ↥K0 := fun r ↦
    ⟨⟨(g 0) ^ r.1, pow_mem hg0_X r.1⟩, Subgroup.npow_mem_zpowers (g 0) r.1⟩
  have hsurj_K0 : Function.Surjective fK0 := by
    rintro ⟨⟨u, huX⟩, huH0⟩
    rcases Subgroup.mem_zpowers_iff.mp huH0 with ⟨z, rfl⟩
    let rNat : ℕ := (z % 5).toNat
    have hr_lt : rNat < 5 := by
      have h0 : 0 ≤ z % 5 := Int.emod_nonneg z (by omega)
      have h1 : z % 5 < 5 := Int.emod_lt_of_pos z (by omega)
      omega
    refine ⟨⟨rNat, hr_lt⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    dsimp [fK0]
    have hz_eq : z = 5 * (z / 5) + (rNat : ℤ) := by
      have h0 : 0 ≤ z % 5 := Int.emod_nonneg z (by omega)
      have hr : (rNat : ℤ) = z % 5 := Int.toNat_of_nonneg h0
      rw [hr]
      linarith [Int.mul_ediv_add_emod z 5]
    rw [hz_eq, zpow_add, zpow_mul, zpow_natCast, show ((5 : ℤ)) = ((5 : ℕ) : ℤ) from rfl,
      zpow_natCast, h5Q (g 0), one_zpow, one_mul]
  have hfinK0 : Finite ↥K0 := Finite.of_surjective fK0 hsurj_K0
  let _ : Fintype ↥K0 := Fintype.ofFinite ↥K0
  have hcardK0 : Nat.card ↥K0 ≤ 5 := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_surjective fK0 hsurj_K0
  have hfinX : Finite ↥X := finite_of_subgroup_and_quotient K0 hfinK0 hfinX_quot
  have hcardX : Nat.card ↥X ≤ 625 := by
    rw [K0.card_eq_card_quotient_mul_card_subgroup]
    calc Nat.card (↥X ⧸ K0) * Nat.card ↥K0 ≤ 125 * 5 := Nat.mul_le_mul hcardX_quot hcardK0
      _ = 625 := by norm_num
  -- Step 4: `yQ` normalizes `X` and `X × Fin 5` surjects onto `Q`.
  have hy_norm : ∀ (n : ℕ) (u : Q), u ∈ X → yQ ^ n * u * (yQ ^ n)⁻¹ ∈ X := by
    have hy1_conj : ∀ u ∈ X, yQ * u * yQ⁻¹ ∈ X ∧ yQ⁻¹ * u * yQ ∈ X := by
      intro u hu
      refine Subgroup.closure_induction
        (p := fun w _ ↦ yQ * w * yQ⁻¹ ∈ X ∧ yQ⁻¹ * w * yQ ∈ X)
        (fun z hz ↦ by
          rcases hz with ⟨c, _, rfl⟩
          have hd : g ((c + 1) % 5) = g (c + 1) := by dsimp [g]; rw [Nat.mod_mod]
          have hf : yQ⁻¹ * g c * yQ = g ((c + 1) % 5) := by
            rw [hd, hg_mod c, hg_mod (c + 1)]; group
          have hb : yQ * g c * yQ⁻¹ = g ((c + 4) % 5) := by
            have hy4 : yQ = (yQ ^ 4)⁻¹ := by
              apply mul_left_cancel (a := yQ ^ 4)
              rw [mul_inv_cancel, show yQ ^ 4 * yQ = yQ ^ 5 from by group, h5Q yQ]
            have h1 : yQ * g c * yQ⁻¹ = (yQ ^ 4)⁻¹ * g c * yQ ^ 4 := by
              nth_rw 1 [hy4]; nth_rw 2 [hy4]; group
            rw [h1, hg_mod c]
            have h2 : (yQ ^ 4)⁻¹ * ((yQ ^ c)⁻¹ * xQ * yQ ^ c) * yQ ^ 4 = g (c + 4) := by
              rw [hg_mod (c + 4), pow_add]; group
            rw [h2]; dsimp [g]; rw [Nat.mod_mod]
          exact ⟨hb ▸ Subgroup.subset_closure ⟨(c + 4) % 5, Nat.mod_lt _ (by omega), rfl⟩,
                 hf ▸ Subgroup.subset_closure ⟨(c + 1) % 5, Nat.mod_lt _ (by omega), rfl⟩⟩)
        ⟨by simp, by simp⟩
        (fun a b _ _ iha ihb ↦
          ⟨by have heq : yQ * (a * b) * yQ⁻¹ = (yQ * a * yQ⁻¹) * (yQ * b * yQ⁻¹) := by group
              rw [heq]; exact X.mul_mem iha.1 ihb.1,
           by have heq : yQ⁻¹ * (a * b) * yQ = (yQ⁻¹ * a * yQ) * (yQ⁻¹ * b * yQ) := by group
              rw [heq]; exact X.mul_mem iha.2 ihb.2⟩)
        (fun a _ iha ↦
          ⟨by have heq : yQ * a⁻¹ * yQ⁻¹ = (yQ * a * yQ⁻¹)⁻¹ := by group
              rw [heq]; exact X.inv_mem iha.1,
           by have heq : yQ⁻¹ * a⁻¹ * yQ = (yQ⁻¹ * a * yQ)⁻¹ := by group
              rw [heq]; exact X.inv_mem iha.2⟩) hu
    intro n
    induction n with
    | zero => intro u hu; simpa using hu
    | succ m ih =>
        intro u hu
        have heq : yQ ^ (m + 1) * u * (yQ ^ (m + 1))⁻¹ =
            yQ * (yQ ^ m * u * (yQ ^ m)⁻¹) * yQ⁻¹ := by group
        rw [heq]
        exact (hy1_conj _ (ih u hu)).1
  let Esub : Subgroup Q :=
    { carrier := {w : Q | ∃ u ∈ X, ∃ r : Fin 5, w = u * yQ ^ r.1}
      one_mem' := ⟨1, X.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, r₁, rfl⟩ ⟨u₂, hu₂, r₂, rfl⟩
        refine ⟨u₁ * (yQ ^ r₁.1 * u₂ * (yQ ^ r₁.1)⁻¹),
          X.mul_mem hu₁ (hy_norm r₁.1 u₂ hu₂),
          ⟨(r₁.1 + r₂.1) % 5, Nat.mod_lt _ (by omega)⟩, ?_⟩
        dsimp
        rw [zmod5_pow_eq (h5Q yQ) (r₁.1 + r₂.1), pow_add]
        group
      inv_mem' := by
        rintro _ ⟨u, hu, r, rfl⟩
        let sNat := (5 - r.1) % 5
        have hs_eq : (yQ ^ r.1)⁻¹ = yQ ^ sNat := by
          apply mul_left_cancel (a := yQ ^ r.1)
          rw [mul_inv_cancel, ← pow_add, ← zmod5_pow_eq (h5Q yQ) (r.1 + sNat)]
          have hm : (r.1 + sNat) % 5 = 0 := by dsimp [sNat]; omega
          rw [hm, pow_zero]
        refine ⟨yQ ^ sNat * u⁻¹ * (yQ ^ sNat)⁻¹, hy_norm sNat u⁻¹ (X.inv_mem hu),
          ⟨sNat, Nat.mod_lt _ (by omega)⟩, ?_⟩
        dsimp
        rw [mul_inv_rev, hs_eq]
        group }
  have hE_top : Esub = ⊤ := by
    rw [← top_le_iff, ← hgenQ, Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · refine ⟨g 0, hg0_X, 0, ?_⟩
      dsimp [g]; simp
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨1, X.one_mem, 1, by simp⟩
  let fQ : ↥X × Fin 5 → Q := fun p ↦ p.1.1 * yQ ^ p.2.1
  have hsurjQ : Function.Surjective fQ := by
    intro q
    have hqE : q ∈ Esub := hE_top ▸ Subgroup.mem_top q
    rcases hqE with ⟨u, hu, r, rfl⟩
    exact ⟨(⟨u, hu⟩, r), rfl⟩
  have : Finite ↥X := hfinX
  let _ : Fintype ↥X := Fintype.ofFinite ↥X
  have hfinQ : Finite Q := Finite.of_surjective fQ hsurjQ
  let _ : Fintype Q := Fintype.ofFinite Q
  refine ⟨hfinQ, ?_⟩
  rw [Nat.card_eq_fintype_card]
  have hle := Fintype.card_le_of_surjective fQ hsurjQ
  rw [Fintype.card_prod, Fintype.card_fin] at hle
  rw [Nat.card_eq_fintype_card] at hcardX
  calc Fintype.card Q ≤ Fintype.card ↥X * 5 := hle
    _ ≤ 625 * 5 := Nat.mul_le_mul_right 5 hcardX
    _ = 3125 := by norm_num

/-- **`S149` §1 FC-Norm Finiteness Corollary (`0` HWW):**
In any `2`-generated group `B = ⟨x, y⟩` of exponent dividing `5`, if `s149Norm x y i k ∈ fcCenter B`
for some `i k : ZMod 5` with `k ≠ 0`, then `Finite B`. -/
theorem s149_norm_fc_imp_finite {B : Type*} [Group B]
    (h5 : IsExponentFive B) (x y : B)
    (hgen : Subgroup.closure ({x, y} : Set B) = ⊤)
    (i k : ZMod 5) (hk : k ≠ 0)
    (hfc : s149Norm x y i k ∈ fcCenter B) :
    Finite B := by
  set N := Subgroup.normalClosure ({s149Norm x y i k} : Set B)
  have hN_fin : Finite ↥N := fc_element_normalClosure_finite h5 (s149Norm x y i k) hfc
  rcases s149_norm_normalClosure_card_le_3125 h5 x y hgen i k hk with ⟨hQ_fin, _⟩
  exact finite_of_subgroup_and_quotient N hN_fin hQ_fin

/-- Explicit `10`-coordinate upper-unitriangular group `UT₅(ℤ/5ℤ)` of exponent `5` (`0` HWW). -/
@[ext]
structure UT5F5 where
  a01 : ZMod 5
  a02 : ZMod 5
  a03 : ZMod 5
  a04 : ZMod 5
  a12 : ZMod 5
  a13 : ZMod 5
  a14 : ZMod 5
  a23 : ZMod 5
  a24 : ZMod 5
  a34 : ZMod 5
  deriving DecidableEq

private def ut5One : UT5F5 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def ut5Mul (A B : UT5F5) : UT5F5 :=
  ⟨A.a01 + B.a01,
   A.a02 + A.a01 * B.a12 + B.a02,
   A.a03 + A.a01 * B.a13 + A.a02 * B.a23 + B.a03,
   A.a04 + A.a01 * B.a14 + A.a02 * B.a24 + A.a03 * B.a34 + B.a04,
   A.a12 + B.a12,
   A.a13 + A.a12 * B.a23 + B.a13,
   A.a14 + A.a12 * B.a24 + A.a13 * B.a34 + B.a14,
   A.a23 + B.a23,
   A.a24 + A.a23 * B.a34 + B.a24,
   A.a34 + B.a34⟩

private def ut5Inv (A : UT5F5) : UT5F5 :=
  let c02 := -A.a02 + A.a01 * A.a12
  let c13 := -A.a13 + A.a12 * A.a23
  let c24 := -A.a24 + A.a23 * A.a34
  let c03 := -A.a03 + A.a01 * A.a13 - c02 * A.a23
  let c14 := -A.a14 + A.a12 * A.a24 - c13 * A.a34
  let c04 := -A.a04 + A.a01 * A.a14 - c02 * A.a24 - c03 * A.a34
  ⟨-A.a01, c02, c03, c04, -A.a12, c13, c14, -A.a23, c24, -A.a34⟩

instance : One UT5F5 := ⟨ut5One⟩
instance : Mul UT5F5 := ⟨ut5Mul⟩
instance : Inv UT5F5 := ⟨ut5Inv⟩

instance : Group UT5F5 where
  mul_assoc A B C := by
    change ut5Mul (ut5Mul A B) C = ut5Mul A (ut5Mul B C)
    ext <;> dsimp [ut5Mul] <;> ring
  one_mul A := by
    change ut5Mul ut5One A = A
    ext <;> dsimp [ut5Mul, ut5One] <;> ring
  mul_one A := by
    change ut5Mul A ut5One = A
    ext <;> dsimp [ut5Mul, ut5One] <;> ring
  inv_mul_cancel A := by
    change ut5Mul (ut5Inv A) A = ut5One
    ext <;> dsimp [ut5Mul, ut5Inv, ut5One] <;> ring

private lemma ut5f5_exponent_five : IsExponentFive UT5F5 := by
  intro A
  have hp : A ^ 5 = ut5Mul (ut5Mul (ut5Mul (ut5Mul A A) A) A) A := by
    simp only [pow_succ, pow_zero, one_mul]
    rfl
  rw [hp]
  change ut5Mul (ut5Mul (ut5Mul (ut5Mul A A) A) A) A = ut5One
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h10 : (10 : ZMod 5) = 0 := by decide
  ext <;> dsimp [ut5Mul, ut5One] <;> ring_nf <;> simp [h5, h10]

/-- Superdiagonal sharpness witness `X = I₅ + E_{1,2} + E_{2,3} + E_{3,4}`,
`Y = I₅ + E_{0,1} + 2 E_{3,4}` in `UT₅(ℤ/5ℤ)`. -/
def s149SharpX : UT5F5 := ⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 1⟩
def s149SharpY : UT5F5 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩

/-- **`S149` §1 Sharpness of the `5^5 = 3,125` Norm Quotient Bound (`0` HWW):**
`UT₅(ℤ/5ℤ)` has exponent dividing `5`, `s149Norm s149SharpX s149SharpY 0 1 = 1`, and the
`2`-generated subgroup `⟨s149SharpX, s149SharpY⟩ ≤ UT₅(ℤ/5ℤ)` has exact order `3,125` (`5^5`). -/
theorem s149_norm_index_sharp_3125 :
    IsExponentFive UT5F5 ∧
    s149Norm s149SharpX s149SharpY 0 1 = 1 ∧
    Nat.card ↥(Subgroup.closure ({s149SharpX, s149SharpY} : Set UT5F5)) = 3125 := by
  have h5 : IsExponentFive UT5F5 := ut5f5_exponent_five
  have hnorm : s149Norm s149SharpX s149SharpY 0 1 = 1 := by decide +kernel
  set H := Subgroup.closure ({s149SharpX, s149SharpY} : Set UT5F5)
  let xH : ↥H := ⟨s149SharpX, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let yH : ↥H :=
    ⟨s149SharpY, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have h5H : IsExponentFive ↥H := fun u ↦ Subtype.ext (h5 u.1)
  have hgenH : Subgroup.closure ({xH, yH} : Set ↥H) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hmap : z ∈ (Subgroup.closure ({xH, yH} : Set ↥H)).map H.subtype := by
      rw [MonoidHom.map_closure, Set.image_pair]
      exact hz
    rcases hmap with ⟨w, hw, hwz⟩
    have heq : w = ⟨z, hz⟩ := Subtype.ext hwz
    rwa [← heq]
  have hnormH : s149Norm xH yH 0 1 = 1 := Subtype.ext hnorm
  rcases s149_norm_normalClosure_card_le_3125 h5H xH yH hgenH 0 1 (by decide) with
    ⟨hQ_fin, hQ_le⟩
  have hbot : Subgroup.normalClosure ({s149Norm xH yH 0 1} : Set ↥H) = ⊥ := by
    rw [hnormH, ← le_bot_iff]
    apply Subgroup.normalClosure_le_normal
    intro z hz
    exact Set.mem_singleton_iff.mp hz
  let eBot : (↥H ⧸ Subgroup.normalClosure ({s149Norm xH yH 0 1} : Set ↥H)) ≃* ↥H :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  have : Finite ↥H := @Finite.of_equiv _ _ hQ_fin eBot.toEquiv
  have hle_3125 : Nat.card ↥H ≤ 3125 := by
    rw [← Nat.card_congr eBot.toEquiv]
    exact hQ_le
  let p1 : ↥H := yH
  let p2 : ↥H := xH
  let p3 : ↥H := ⁅p1, p2⁆
  let p4 : ↥H := ⁅p3, p2⁆
  let p5 : ↥H := ⁅p4, p2⁆
  let q1 : UT5F5 := s149SharpY
  let q2 : UT5F5 := s149SharpX
  let q3 : UT5F5 := ⁅q1, q2⁆
  let q4 : UT5F5 := ⁅q3, q2⁆
  let q5 : UT5F5 := ⁅q4, q2⁆
  let φ : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 → ↥H :=
    fun ⟨e1, e2, e3, e4, e5⟩ ↦ p1 ^ e1.1 * p2 ^ e2.1 * p3 ^ e3.1 * p4 ^ e4.1 * p5 ^ e5.1
  have hcast_inj : ∀ a b : Fin 5, (a.1 : ZMod 5) = (b.1 : ZMod 5) → a = b := by decide
  have h01_12 : ∀ (c1 c2 c3 c4 c5 : Fin 5),
      (q1 ^ c1.1 * q2 ^ c2.1 * (q3 ^ c3.1 * q4 ^ c4.1 * q5 ^ c5.1)).a01 = (c1.1 : ZMod 5) ∧
      (q1 ^ c1.1 * q2 ^ c2.1 * (q3 ^ c3.1 * q4 ^ c4.1 * q5 ^ c5.1)).a12 = (c2.1 : ZMod 5) := by
    have h12 : ∀ c1 c2 : Fin 5,
        (q1 ^ c1.1 * q2 ^ c2.1).a01 = (c1.1 : ZMod 5) ∧
        (q1 ^ c1.1 * q2 ^ c2.1).a12 = (c2.1 : ZMod 5) := by decide +kernel
    have h345 : ∀ c3 c4 c5 : Fin 5,
        (q3 ^ c3.1 * q4 ^ c4.1 * q5 ^ c5.1).a01 = 0 ∧
        (q3 ^ c3.1 * q4 ^ c4.1 * q5 ^ c5.1).a12 = 0 := by decide +kernel
    intro c1 c2 c3 c4 c5
    change (ut5Mul (q1 ^ c1.1 * q2 ^ c2.1) (q3 ^ c3.1 * q4 ^ c4.1 * q5 ^ c5.1)).a01 = _ ∧
           (ut5Mul (q1 ^ c1.1 * q2 ^ c2.1) (q3 ^ c3.1 * q4 ^ c4.1 * q5 ^ c5.1)).a12 = _
    dsimp [ut5Mul]
    rw [(h12 c1 c2).1, (h12 c1 c2).2, (h345 c3 c4 c5).1, (h345 c3 c4 c5).2, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have h02 : ∀ c3 c4 c5 : Fin 5,
      (q3 ^ c3.1 * q4 ^ c4.1 * q5 ^ c5.1).a02 = (c3.1 : ZMod 5) := by decide +kernel
  have h03 : ∀ c4 c5 : Fin 5,
      (q4 ^ c4.1 * q5 ^ c5.1).a03 = (c4.1 : ZMod 5) := by decide +kernel
  have h04 : ∀ c5 : Fin 5, (q5 ^ c5.1).a04 = (c5.1 : ZMod 5) := by decide +kernel
  have hinj : Function.Injective φ := by
    rintro ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ hφ
    have hval : (φ (a1, a2, a3, a4, a5)).1 = (φ (b1, b2, b3, b4, b5)).1 := congrArg Subtype.val hφ
    have hval_assoc :
        q1 ^ a1.1 * q2 ^ a2.1 * (q3 ^ a3.1 * q4 ^ a4.1 * q5 ^ a5.1) =
        q1 ^ b1.1 * q2 ^ b2.1 * (q3 ^ b3.1 * q4 ^ b4.1 * q5 ^ b5.1) := by
      change p1.1 ^ a1.1 * p2.1 ^ a2.1 * (p3.1 ^ a3.1 * p4.1 ^ a4.1 * p5.1 ^ a5.1) =
             p1.1 ^ b1.1 * p2.1 ^ b2.1 * (p3.1 ^ b3.1 * p4.1 ^ b4.1 * p5.1 ^ b5.1)
      simpa [φ, mul_assoc] using hval
    have he1 : a1 = b1 := hcast_inj a1 b1
      ((h01_12 a1 a2 a3 a4 a5).1 ▸ (h01_12 b1 b2 b3 b4 b5).1 ▸ congrArg UT5F5.a01 hval_assoc)
    have he2 : a2 = b2 := hcast_inj a2 b2
      ((h01_12 a1 a2 a3 a4 a5).2 ▸ (h01_12 b1 b2 b3 b4 b5).2 ▸ congrArg UT5F5.a12 hval_assoc)
    subst he1 he2
    have h345 : q3 ^ a3.1 * q4 ^ a4.1 * q5 ^ a5.1 = q3 ^ b3.1 * q4 ^ b4.1 * q5 ^ b5.1 :=
      mul_left_cancel hval_assoc
    have he3 : a3 = b3 := hcast_inj a3 b3 (h02 a3 a4 a5 ▸ h02 b3 b4 b5 ▸ congrArg UT5F5.a02 h345)
    subst he3
    have h45 : q4 ^ a4.1 * q5 ^ a5.1 = q4 ^ b4.1 * q5 ^ b5.1 := by
      simpa [mul_assoc] using h345
    have he4 : a4 = b4 := hcast_inj a4 b4 (h03 a4 a5 ▸ h03 b4 b5 ▸ congrArg UT5F5.a03 h45)
    subst he4
    have h5only : q5 ^ a5.1 = q5 ^ b5.1 := mul_left_cancel h45
    have he5 : a5 = b5 := hcast_inj a5 b5 (h04 a5 ▸ h04 b5 ▸ congrArg UT5F5.a04 h5only)
    subst he5
    rfl
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  have hge_3125 : 3125 ≤ Nat.card ↥H := by
    rw [Nat.card_eq_fintype_card]
    have hle := Fintype.card_le_of_injective φ hinj
    simpa using hle
  exact ⟨h5, hnorm, le_antisymm hle_3125 hge_3125⟩


/-! ## Section 2: `S149` §§1–3 Shear Extension, `17` Stride Generations & `7,625` Array Pairs -/

/-- **`S149` §1 (`DIRECTNORMS.md` lines 59–66) Full-Positions Finiteness Theorem (`0`
`MixedPartners` axioms, `0` HWW):** In any `2`-generated group `B = ⟨x, y⟩` of exponent dividing `5`
equipped with `ps : PartnerSystem B` and `hfi`, if `u, v : B` each normally generate a finite-index
subgroup of `B` and every conjugate `g⁻¹ * u * g` lies in `ps.F v`, then `Finite B`. -/
theorem s149_two_closures_full_positions_finite {B : Type*} [Group B]
    (h5 : IsExponentFive B) (ps : PartnerSystem B) (x y : B)
    (hgen : Subgroup.closure ({x, y} : Set B) = ⊤)
    (hfi : ∀ a b : B, (finiteResidual ↥(Subgroup.closure ({a, b} : Set B))).FiniteIndex)
    (u v : B)
    (hu_fi : (Subgroup.normalClosure ({u} : Set B)).FiniteIndex)
    (hv_fi : (Subgroup.normalClosure ({v} : Set B)).FiniteIndex)
    (hpos : ∀ g : B, g⁻¹ * u * g ∈ ps.F v) :
    Finite B := by
  let L := Subgroup.closure ({x, y} : Set B)
  let KL : Subgroup B := (finiteResidual ↥L).map L.subtype
  let isoL : ↥L ≃* B := (MulEquiv.subgroupCongr hgen).trans Subgroup.topEquiv
  have : (finiteResidual ↥L).FiniteIndex := hfi x y
  have hKL_fi : KL.FiniteIndex := by
    have hQ : Finite (↥L ⧸ finiteResidual ↥L) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
    let fQ : (↥L ⧸ finiteResidual ↥L) → B ⧸ KL :=
      Quotient.lift (fun w ↦ QuotientGroup.mk w.1) (fun w1 w2 h12 ↦ by
        apply Quotient.sound
        exact QuotientGroup.leftRel_apply.mpr
          ⟨w1⁻¹ * w2, QuotientGroup.leftRel_apply.mp h12, rfl⟩)
    have hsurj : Function.Surjective fQ := by
      intro q; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨QuotientGroup.mk (isoL.symm b), ?_⟩
      change QuotientGroup.mk (isoL.symm b).1 = QuotientGroup.mk b
      have hv' : (isoL.symm b).1 = b := congrArg id (isoL.apply_symm_apply b)
      rw [hv']
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
  have hKL_le_res : KL ≤ finiteResidual B := by
    rintro _ ⟨k, hk, rfl⟩
    refine Subgroup.mem_sInf.mpr fun N ⟨hN_norm, hN_fi⟩ ↦ ?_
    have : N.Normal := hN_norm
    have : N.FiniteIndex := hN_fi
    have _ : Finite (B ⧸ N) := Subgroup.finiteIndex_iff_finite_quotient.mp hN_fi
    let liftHom : ↥L ⧸ N.comap L.subtype →* B ⧸ N :=
      QuotientGroup.lift (N.comap L.subtype) ((QuotientGroup.mk' N).comp L.subtype) (fun z hz ↦
        (QuotientGroup.eq_one_iff _).mpr hz)
    have hinj : Function.Injective liftHom := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro q hq; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
      exact (QuotientGroup.eq_one_iff z).mpr ((QuotientGroup.eq_one_iff (L.subtype z)).mp hq)
    have hfiL : (N.comap L.subtype).FiniteIndex :=
      Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_injective liftHom hinj)
    exact Subgroup.mem_sInf.mp hk (N.comap L.subtype) ⟨inferInstance, hfiL⟩
  let Cu := Subgroup.normalClosure ({u} : Set B)
  have hres_le_Cu : finiteResidual B ≤ Cu := fun g hg ↦
    Subgroup.mem_sInf.mp hg Cu ⟨inferInstance, hu_fi⟩
  let CoreFv : Subgroup B :=
    { carrier := {w : B | ∀ g : B, g⁻¹ * w * g ∈ ps.F v}
      one_mem' := fun _ ↦ by simp
      mul_mem' := fun {a b} ha hb g ↦ by
        have heq : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
        rw [heq]; exact (ps.F v).mul_mem (ha g) (hb g)
      inv_mem' := fun {a} ha g ↦ by
        have heq : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
        rw [heq]; exact (ps.F v).inv_mem (ha g) }
  have _ : CoreFv.Normal := ⟨fun w hw t g ↦ by
    have heq : g⁻¹ * (t * w * t⁻¹) * g = (t⁻¹ * g)⁻¹ * w * (t⁻¹ * g) := by group
    rw [heq]; exact hw (t⁻¹ * g)⟩
  have hCu_le_Fv : Cu ≤ ps.F v := by
    have hle_core : Cu ≤ CoreFv := by
      apply Subgroup.normalClosure_le_normal
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hpos
    intro z hz
    simpa using hle_core hz 1
  have hKL_le_Fv : KL ≤ ps.F v := hKL_le_res.trans (hres_le_Cu.trans hCu_le_Fv)
  have hjoin_le_cent : pairResidualJoin B KL ≤ Subgroup.centralizer ({v} : Set B) := by
    unfold pairResidualJoin
    refine iSup_le fun a ↦ iSup_le fun b ↦ ?_
    rintro _ ⟨k, hk, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_
    rw [Set.mem_singleton_iff.mp hw]
    exact (ps.two_cent v a.1 b.1 (hKL_le_Fv a.2) (hKL_le_Fv b.2) k hk).eq
  have hidem : pairResidualJoin B KL = KL := pairResidualJoin_idempotent h5 hfi x y
  rw [hidem] at hjoin_le_cent
  have : KL.FiniteIndex := hKL_fi
  have hv_fc : v ∈ fcCenter B := Subgroup.finiteIndex_of_le hjoin_le_cent
  set Cv := Subgroup.normalClosure ({v} : Set B)
  have hCv_fin : Finite ↥Cv := fc_element_normalClosure_finite h5 v hv_fc
  have hQCv_fin : Finite (B ⧸ Cv) := Subgroup.finiteIndex_iff_finite_quotient.mp hv_fi
  exact finite_of_subgroup_and_quotient Cv hCv_fin hQCv_fin

/-- **Profinite-Dense Finite-Index Collapse Theorem (`250` Omitted Pairs Bridge):**
In any group `E` with a subgroup `K ≤ finiteResidual E`, if `H ≤ E` surjects onto `E ⧸ K` in the
sense `H ⊔ K = ⊤`, then `H.FiniteIndex ↔ H = ⊤`. -/
theorem profinite_dense_finiteIndex_imp_top {E : Type*} [Group E]
    (K : Subgroup E) (hK_res : K ≤ finiteResidual E)
    (H : Subgroup E) (hdense : H ⊔ K = ⊤) :
    H.FiniteIndex ↔ H = ⊤ := by
  constructor
  · intro hfi
    have : H.FiniteIndex := hfi
    have hcore_le : finiteResidual E ≤ H.normalCore := fun g hg ↦
      Subgroup.mem_sInf.mp hg H.normalCore ⟨inferInstance, inferInstance⟩
    have hK_le_H : K ≤ H := hK_res.trans (hcore_le.trans H.normalCore_le)
    rw [← top_le_iff, ← hdense, sup_le_iff]
    exact ⟨le_rfl, hK_le_H⟩
  · rintro rfl
    infer_instance

/-- Pure-Mathlib axiomatization of `PartnerSystem` + `MixedPartners` position-set subgroup closure
on a base group `B` (`PartnerSubgroup.md`, `FinitePartners.md`, `MixedPartners.md` §1). -/
structure MixedPartnerSystem (B : Type*) [Group B] extends PartnerSystem B where
  /-- Every `2`-generated subgroup of `B` has finite-index finite residual. -/
  fi : ∀ u v : B, (finiteResidual ↥(Subgroup.closure ({u, v} : Set B))).FiniteIndex
  /-- Subgroup `{g ∈ B | g⁻¹ u g ∈ F w}` when `u ∈ F w` (`MixedPartners.md` §1). -/
  posSub : ∀ (u w : B), u ∈ F w → Subgroup B
  /-- Membership characterization of `posSub u w huw`. -/
  mem_posSub : ∀ (u w : B) (huw : u ∈ F w) (g : B), g ∈ posSub u w huw ↔ g⁻¹ * u * g ∈ F w

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma zmod5_mul_inv (k : ZMod 5) (hk : k ≠ 0) : k * k⁻¹ = 1 ∧ k⁻¹ * k = 1 := by
  revert k hk; decide +kernel

/-- Exponent-`5` modular power `z ^ m.val` (`m : ZMod 5`). -/
def zpow5 {G : Type*} [Group G] (z : G) (m : ZMod 5) : G :=
  z ^ m.val

lemma zpow5_zero {G : Type*} [Group G] (z : G) : zpow5 z 0 = 1 := pow_zero z

lemma zpow5_one {G : Type*} [Group G] (z : G) : zpow5 z 1 = z := pow_one z

lemma zpow5_add {G : Type*} [Group G] {z : G} (hz : z ^ 5 = 1) (a b : ZMod 5) :
    zpow5 z (a + b) = zpow5 z a * zpow5 z b := by
  dsimp [zpow5]
  rw [ZMod.val_add, zmod5_pow_eq hz, pow_add]

lemma zpow5_neg {G : Type*} [Group G] {z : G} (hz : z ^ 5 = 1) (a : ZMod 5) :
    zpow5 z (-a) = (zpow5 z a)⁻¹ := by
  apply mul_left_cancel (a := zpow5 z a)
  rw [← zpow5_add hz, add_neg_cancel, zpow5_zero, mul_inv_cancel]

lemma zpow5_inv {G : Type*} [Group G] {z : G} (hz : z ^ 5 = 1) (a : ZMod 5) :
    (zpow5 z a)⁻¹ = zpow5 z (-a) :=
  (zpow5_neg hz a).symm

lemma zpow5_mul {G : Type*} [Group G] {z : G} (hz : z ^ 5 = 1) (a b : ZMod 5) :
    zpow5 (zpow5 z a) b = zpow5 z (a * b) := by
  dsimp [zpow5]
  rw [← pow_mul, ZMod.val_mul, zmod5_pow_eq hz]

lemma zpow5_comm {G : Type*} [Group G] {z : G} (hz : z ^ 5 = 1) (a b : ZMod 5) :
    Commute (zpow5 z a) (zpow5 z b) := by
  change zpow5 z a * zpow5 z b = zpow5 z b * zpow5 z a
  rw [← zpow5_add hz, ← zpow5_add hz, add_comm]

lemma zpow5_gen_mem {G : Type*} [Group G] {z : G} (hz : z ^ 5 = 1)
    {H : Subgroup G} {k : ZMod 5} (hk : k ≠ 0) (hmem : zpow5 z k ∈ H) :
    z ∈ H := by
  have h1 := zpow5_mul hz k k⁻¹
  rw [(zmod5_mul_inv k hk).1, zpow5_one] at h1
  rw [← h1]
  exact pow_mem hmem k⁻¹.val

lemma sq_cube_eq_self_dn {G : Type*} [Group G] (h5 : IsExponentFive G) (u : G) :
    (u ^ 2) ^ 3 = u := by
  calc (u ^ 2) ^ 3 = u ^ 5 * u := by group
    _ = u := by rw [h5 u, one_mul]

lemma finite_comm_pair_dn {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x y : G) (hcomm : Commute x y) :
    Finite ↥(Subgroup.closure ({x, y} : Set G)) := by
  let L := Subgroup.closure ({x, y} : Set G)
  let xL : ↥L := ⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩
  let yL : ↥L := ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  have hgenL : Subgroup.closure ({xL, yL} : Set ↥L) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    let S := Subgroup.closure ({xL, yL} : Set ↥L)
    have hmap : z ∈ S.map L.subtype := by
      rw [MonoidHom.map_closure, Set.image_pair]; exact hz
    rcases hmap with ⟨w, hw, hwz⟩
    have heq : w = ⟨z, hz⟩ := Subtype.ext hwz
    rwa [← heq]
  have hcommL : Commute xL yL := Subtype.ext hcomm.eq
  have h5L : IsExponentFive ↥L := fun u ↦ Subtype.ext (h5 u.1)
  have habel : ∀ a b : ↥L, Commute a b := by
    have h1 : ∀ z : ↥L, Commute xL z := by
      intro z
      have hz : z ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
      induction hz using Subgroup.closure_induction with
      | mem w hw =>
        rcases Set.mem_insert_iff.mp hw with hw_eq | hw
        · rw [hw_eq]
        · rw [Set.mem_singleton_iff.mp hw]; exact hcommL
      | one => exact Commute.one_right xL
      | mul _ _ _ _ ha hb => exact ha.mul_right hb
      | inv _ _ ha => exact ha.inv_right
    have h2 : ∀ z : ↥L, Commute yL z := by
      intro z
      have hz : z ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
      induction hz using Subgroup.closure_induction with
      | mem w hw =>
        rcases Set.mem_insert_iff.mp hw with hw_eq | hw
        · rw [hw_eq]; exact hcommL.symm
        · rw [Set.mem_singleton_iff.mp hw]
      | one => exact Commute.one_right yL
      | mul _ _ _ _ ha hb => exact ha.mul_right hb
      | inv _ _ ha => exact ha.inv_right
    intro a b
    have ha : a ∈ Subgroup.closure ({xL, yL} : Set ↥L) := by rw [hgenL]; trivial
    induction ha using Subgroup.closure_induction with
    | mem w hw =>
      rcases Set.mem_insert_iff.mp hw with hw_eq | hw
      · rw [hw_eq]; exact h1 b
      · rw [Set.mem_singleton_iff.mp hw]; exact h2 b
    | one => exact Commute.one_left b
    | mul _ _ _ _ ha₁ ha₂ => exact ha₁.mul_left ha₂
    | inv _ _ ha₁ => exact ha₁.inv_left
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
                rw [← zmod5_pow_eq (h5L xL) (i1.1 + i2.1),
                    ← zmod5_pow_eq (h5L yL) (j1.1 + j2.1)]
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
          _ = xL ^ (4 * i.1) * yL ^ (4 * j.1) := by rw [hxi, hyj, (habel _ _).eq]
          _ = xL ^ ((4 * i.1) % 5) * yL ^ ((4 * j.1) % 5) := by
                rw [← zmod5_pow_eq (h5L xL) (4 * i.1),
                    ← zmod5_pow_eq (h5L yL) (4 * j.1)] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hgenL, Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simp⟩
    · rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by simp⟩
  refine Finite.of_surjective (fun p : Fin 5 × Fin 5 ↦ xL ^ p.1.1 * yL ^ p.2.1) ?_
  intro q
  have hq : q ∈ S := by rw [hS_top]; trivial
  rcases hq with ⟨i, j, hij⟩
  exact ⟨(i, j), hij.symm⟩

private lemma partner_congr_aut {B : Type*} [Group B] (ps : PartnerSystem B)
    (φ : B ≃* B) (u v : B) :
    φ u ∈ ps.F (φ v) ↔ u ∈ ps.F v := by
  rw [ps.mem_F, ps.mem_F]
  have himg : (Subgroup.closure ({v, u} : Set B)).map φ.toMonoidHom =
      Subgroup.closure ({φ v, φ u} : Set B) := by
    rw [MonoidHom.map_closure, Set.image_pair]; rfl
  let iso : ↥(Subgroup.closure ({v, u} : Set B)) ≃*
      ↥(Subgroup.closure ({φ v, φ u} : Set B)) :=
    (Subgroup.equivMapOfInjective _ _ φ.injective).trans (MulEquiv.subgroupCongr himg)
  exact ⟨fun hf ↦ @Finite.of_equiv _ _ hf iso.symm.toEquiv,
    fun hf ↦ @Finite.of_equiv _ _ hf iso.toEquiv⟩

private lemma partner_symm_loc {B : Type*} [Group B] (ps : PartnerSystem B) (u v : B) :
    u ∈ ps.F v ↔ v ∈ ps.F u := by
  rw [ps.mem_F, ps.mem_F, Set.pair_comm]

private lemma partner_inv_base {B : Type*} [Group B] (ps : PartnerSystem B) (u v : B) :
    u ∈ ps.F v⁻¹ ↔ u ∈ ps.F v := by
  rw [ps.mem_F, ps.mem_F]
  have hcl : Subgroup.closure ({v⁻¹, u} : Set B) = Subgroup.closure ({v, u} : Set B) := by
    apply le_antisymm <;> rw [Subgroup.closure_le] <;> intro z hz
    · rcases Set.mem_insert_iff.mp hz with hzv | hz
      · rw [hzv]; exact inv_mem (Subgroup.subset_closure (Set.mem_insert v {u}))
      · rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem v (Set.mem_singleton u))
    · rcases Set.mem_insert_iff.mp hz with hzv | hz
      · rw [hzv]; simpa using inv_mem (Subgroup.subset_closure (Set.mem_insert v⁻¹ {u}))
      · rw [Set.mem_singleton_iff.mp hz]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem v⁻¹ (Set.mem_singleton u))
  rw [hcl]

lemma partner_self_exp5 {B : Type*} [Group B] (h5 : IsExponentFive B)
    (ps : PartnerSystem B) (v : B) :
    v ∈ ps.F v := by
  rw [ps.mem_F, Set.pair_eq_singleton]
  let S := Subgroup.closure ({v} : Set B)
  have hmem : ∀ z ∈ S, ∃ i : Fin 5, z = v ^ i.1 := fun z hz ↦
    Subgroup.closure_induction
      (fun w hw ↦ ⟨1, by dsimp; rw [Set.mem_singleton_iff.mp hw, pow_one]⟩)
      ⟨0, (pow_zero v).symm⟩
      (fun a b _ _ ⟨i, ha⟩ ⟨j, hb⟩ ↦
        ⟨⟨(i.1 + j.1) % 5, Nat.mod_lt _ (by decide)⟩, by
          rw [ha, hb, ← pow_add, zmod5_pow_eq (h5 v)]⟩)
      (fun a _ ⟨i, ha⟩ ↦
        ⟨⟨(4 * i.1) % 5, Nat.mod_lt _ (by decide)⟩, by
          rw [ha, zmod5_pow_eq (h5 v)]
          apply mul_left_cancel (a := v ^ i.1)
          rw [mul_inv_cancel, ← pow_add, show i.1 + 4 * i.1 = 5 * i.1 from by omega,
            pow_mul, h5 v, one_pow]⟩) hz
  refine @Finite.of_surjective (Fin 5) ↥S inferInstance
    (fun i ↦ ⟨v ^ i.1, pow_mem (Subgroup.subset_closure (Set.mem_singleton v)) i.1⟩) ?_
  rintro ⟨z, hz⟩
  rcases hmem z hz with ⟨i, rfl⟩
  exact ⟨i, rfl⟩

def mulEquivOfHomInvLoc {A B : Type*} [Group A] [Group B] (f : A →* B) (g : B →* A)
    (h1 : g.comp f = MonoidHom.id A) (h2 : f.comp g = MonoidHom.id B) : A ≃* B where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun h1 x
  right_inv x := DFunLike.congr_fun h2 x
  map_mul' := f.map_mul

/-- Order-`5` Whitehead shear automorphism `α : Burnside25 ≃* Burnside25` (`a ↦ a b`, `b ↦ b`). -/
def b25ShearAlpha : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInvLoc
    (burnside25Lift burnside25_exponent_five (b25A * b25B) b25B)
    (burnside25Lift burnside25_exponent_five (b25A * b25B⁻¹) b25B)
    (burnside25_hom_ext (by simp) (by simp))
    (burnside25_hom_ext (by simp) (by simp))

private def b25IterAlpha : ℕ → Burnside25 ≃* Burnside25
  | 0 => MulEquiv.refl Burnside25
  | n + 1 => b25ShearAlpha.trans (b25IterAlpha n)

private lemma b25IterAlpha_apply_ab : ∀ n : ℕ,
    b25IterAlpha n b25A = b25A * b25B ^ n ∧ b25IterAlpha n b25B = b25B
  | 0 => ⟨by simp [b25IterAlpha], rfl⟩
  | n + 1 => by
      rcases b25IterAlpha_apply_ab n with ⟨ha, hb⟩
      dsimp [b25IterAlpha]
      have h1 : b25ShearAlpha b25A = b25A * b25B :=
        burnside25Lift_a burnside25_exponent_five (b25A * b25B) b25B
      have h2 : b25ShearAlpha b25B = b25B :=
        burnside25Lift_b burnside25_exponent_five (b25A * b25B) b25B
      rw [h1, h2, map_mul, ha, hb]
      exact ⟨by rw [pow_succ]; group, rfl⟩

private lemma b25IterAlpha_five : ∀ u : Burnside25, b25IterAlpha 5 u = u := by
  have heq : (b25IterAlpha 5).toMonoidHom = MonoidHom.id Burnside25 := by
    apply burnside25_hom_ext
    · change b25IterAlpha 5 b25A = b25A
      rw [(b25IterAlpha_apply_ab 5).1, burnside25_exponent_five b25B, mul_one]
    · exact (b25IterAlpha_apply_ab 5).2
  exact fun u ↦ DFunLike.congr_fun heq u

private lemma b25IterAlpha_add : ∀ (m n : ℕ) (u : Burnside25),
    b25IterAlpha (m + n) u = b25IterAlpha n (b25IterAlpha m u)
  | 0, n, u => by simp [b25IterAlpha]
  | m + 1, n, u => by
      rw [Nat.succ_add]
      exact b25IterAlpha_add m n (b25ShearAlpha u)

private lemma b25IterAlpha_mod5 (n : ℕ) (u : Burnside25) :
    b25IterAlpha (n % 5) u = b25IterAlpha n u := by
  have hmul5 : ∀ (q : ℕ) (w : Burnside25), b25IterAlpha (5 * q) w = w := by
    intro q
    induction q with
    | zero => intro w; rfl
    | succ q ih =>
        intro w
        rw [Nat.mul_succ, add_comm, b25IterAlpha_add 5 (5 * q), b25IterAlpha_five, ih]
  conv_rhs => rw [← Nat.mod_add_div n 5, add_comm, b25IterAlpha_add (5 * (n / 5)) (n % 5)]
  rw [hmul5 (n / 5)]

private def b25ActZ5 (r : ZMod 5) : Burnside25 ≃* Burnside25 :=
  b25IterAlpha (-r).val

private lemma b25ActZ5_zero (u : Burnside25) : b25ActZ5 0 u = u := rfl

private lemma b25ActZ5_add (r₁ r₂ : ZMod 5) (u : Burnside25) :
    b25ActZ5 (r₁ + r₂) u = b25ActZ5 r₁ (b25ActZ5 r₂ u) := by
  dsimp [b25ActZ5]
  have hneg : -(r₁ + r₂) = -r₂ + -r₁ := by ring
  rw [hneg, ZMod.val_add, b25IterAlpha_mod5, b25IterAlpha_add]

/-- Unconditional semidirect shear extension `B25ShearExt = Burnside25 ⋊_α C₅` (`S149` §§2–3)
with `s⁵ = 1`, `s⁻¹ x s = x y`, and `s⁻¹ y s = y`. -/
@[ext]
structure B25ShearExt where
  base : Burnside25
  deg : ZMod 5

namespace B25ShearExt

instance : One B25ShearExt := ⟨⟨1, 0⟩⟩

instance : Mul B25ShearExt :=
  ⟨fun p q ↦ ⟨p.base * b25ActZ5 p.deg q.base, p.deg + q.deg⟩⟩

instance : Inv B25ShearExt :=
  ⟨fun p ↦ ⟨b25ActZ5 (-p.deg) p.base⁻¹, -p.deg⟩⟩

@[simp] lemma one_base : (1 : B25ShearExt).base = 1 := rfl
@[simp] lemma one_deg : (1 : B25ShearExt).deg = 0 := rfl
@[simp] lemma mul_base (p q : B25ShearExt) :
    (p * q).base = p.base * b25ActZ5 p.deg q.base := rfl
@[simp] lemma mul_deg (p q : B25ShearExt) : (p * q).deg = p.deg + q.deg := rfl
@[simp] lemma inv_base (p : B25ShearExt) : p⁻¹.base = b25ActZ5 (-p.deg) p.base⁻¹ := rfl
@[simp] lemma inv_deg (p : B25ShearExt) : p⁻¹.deg = -p.deg := rfl

instance : Group B25ShearExt where
  mul_assoc a b c := by
    ext
    · simp only [mul_base, mul_deg, map_mul, b25ActZ5_add, mul_assoc]
    · simp only [mul_deg, add_assoc]
  one_mul a := by
    ext
    · simp [b25ActZ5_zero]
    · simp
  mul_one a := by
    ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_base, inv_base, inv_deg, ← map_mul, inv_mul_cancel, map_one]
      rfl
    · simp

/-- Injective base embedding `inl : Burnside25 →* B25ShearExt`. -/
def inl : Burnside25 →* B25ShearExt where
  toFun u := ⟨u, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp [b25ActZ5_zero]

/-- Shear generator `s = (1, 1)` of order `5`, together with `x = inl b25A` and `y = inl b25B`. -/
def s : B25ShearExt := ⟨1, 1⟩
def x : B25ShearExt := inl b25A
def y : B25ShearExt := inl b25B

lemma inl_injective : Function.Injective inl := fun _ _ h ↦ congrArg B25ShearExt.base h

@[simp] lemma inl_deg (u : Burnside25) : (inl u).deg = 0 := rfl
@[simp] lemma inl_base (u : Burnside25) : (inl u).base = u := rfl

lemma eq_inl_of_deg_zero {g : B25ShearExt} (h : g.deg = 0) : g = inl g.base := by
  ext <;> simp [h]

lemma pow_deg (g : B25ShearExt) : ∀ n : ℕ, (g ^ n).deg = (n : ZMod 5) * g.deg
  | 0 => by simp
  | n + 1 => by rw [pow_succ, mul_deg, pow_deg g n, Nat.cast_add]; ring

lemma s_pow_eq (n : ℕ) : s ^ n = ⟨1, (n : ZMod 5)⟩ := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ, ih]
      ext
      · simp [s]
      · simp [s, Nat.cast_add]

lemma s_pow_five : s ^ 5 = 1 := by
  rw [s_pow_eq 5]
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  rw [h5]; rfl

lemma x_pow_five : x ^ 5 = 1 := by
  dsimp [x]; rw [← map_pow, burnside25_exponent_five, map_one]

lemma y_pow_five : y ^ 5 = 1 := by
  dsimp [y]; rw [← map_pow, burnside25_exponent_five, map_one]

lemma zpow5_s_eq (k : ZMod 5) : zpow5 s k = ⟨1, k⟩ := by
  dsimp [zpow5]; rw [s_pow_eq, ZMod.natCast_zmod_val]

lemma zpow5_inl_eq (u : Burnside25) (k : ZMod 5) :
    zpow5 (inl u) k = inl (zpow5 u k) := by
  dsimp [zpow5]; rw [← map_pow]

lemma conj_s_inl (u : Burnside25) : s⁻¹ * inl u * s = inl (b25ShearAlpha u) := by
  ext
  · simp only [mul_base, inv_base, inv_deg, mul_deg, inl_base, inl_deg, s, map_one, mul_one]
    have hv : (- - (1 : ZMod 5)).val = 1 := rfl
    dsimp [b25ActZ5]
    rw [hv]
    simp [b25IterAlpha]
  · simp [s]

lemma conj_s_x : s⁻¹ * x * s = x * y := by
  dsimp [x, y]
  rw [conj_s_inl, ← map_mul]
  exact congrArg inl (burnside25Lift_a burnside25_exponent_five (b25A * b25B) b25B)

lemma conj_s_y : s⁻¹ * y * s = y := by
  dsimp [y]
  rw [conj_s_inl]
  exact congrArg inl (burnside25Lift_b burnside25_exponent_five (b25A * b25B) b25B)

lemma comm_s_y : Commute s y := by
  change s * y = y * s
  calc s * y = s * (s⁻¹ * y * s) := by rw [conj_s_y]
    _ = y * s := by group

lemma conj_zpow5_s_inl (r : ZMod 5) (u : Burnside25) :
    (zpow5 s r)⁻¹ * inl u * zpow5 s r = inl (b25IterAlpha r.val u) := by
  rw [zpow5_inv s_pow_five, zpow5_s_eq, zpow5_s_eq]
  ext
  · simp only [mul_base, mul_deg, inl_base, inl_deg, map_one, mul_one, one_mul]
    dsimp [b25ActZ5]; rw [neg_neg]
  · simp

lemma conj_zpow5_s_x (r : ZMod 5) :
    (zpow5 s r)⁻¹ * x * zpow5 s r = x * zpow5 y r := by
  dsimp [x, y]
  rw [conj_zpow5_s_inl, (b25IterAlpha_apply_ab r.val).1, map_mul, zpow5_inl_eq]; rfl

lemma conj_zpow5_s_y (r : ZMod 5) :
    (zpow5 s r)⁻¹ * y * zpow5 s r = y := by
  dsimp [y]; rw [conj_zpow5_s_inl, (b25IterAlpha_apply_ab r.val).2]

/-- Normal base subgroup `baseSub = inl.range ≤ B25ShearExt`. -/
def baseSub : Subgroup B25ShearExt := inl.range

lemma mem_baseSub_iff (g : B25ShearExt) : g ∈ baseSub ↔ g.deg = 0 := by
  constructor
  · rintro ⟨u, rfl⟩; rfl
  · intro h; exact ⟨g.base, (eq_inl_of_deg_zero h).symm⟩

lemma baseSub_pow_five {g : B25ShearExt} (hg : g ∈ baseSub) : g ^ 5 = 1 := by
  rcases hg with ⟨u, rfl⟩
  rw [← map_pow, burnside25_exponent_five u, map_one]

lemma closure_xy_le_baseSub : Subgroup.closure ({x, y} : Set B25ShearExt) ≤ baseSub := by
  rw [Subgroup.closure_le]
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact ⟨b25A, rfl⟩
  · rw [Set.mem_singleton_iff.mp hz]; exact ⟨b25B, rfl⟩

lemma closure_xys_eq_top : Subgroup.closure ({x, y, s} : Set B25ShearExt) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let C := Subgroup.closure ({x, y, s} : Set B25ShearExt)
  have hxC : x ∈ C := Subgroup.subset_closure (Set.mem_insert x _)
  have hyC : y ∈ C := Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert y _))
  have hsC : s ∈ C := Subgroup.subset_closure
    (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton s)))
  have hbase_le : baseSub ≤ C := by
    rintro _ ⟨u, rfl⟩
    have hu_top : u ∈ Subgroup.closure ({b25A, b25B} : Set Burnside25) := by
      rw [burnside25_closure_ab]; trivial
    refine Subgroup.closure_induction
      (p := fun w _ ↦ inl w ∈ C)
      (fun z hz ↦ by
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact hxC
        · rw [Set.mem_singleton_iff.mp hz]; exact hyC)
      (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_mul]; exact C.mul_mem ha hb)
      (fun a _ ha ↦ by rw [map_inv]; exact C.inv_mem ha) hu_top
  have hdecomp : g = inl g.base * zpow5 s g.deg := by
    rw [zpow5_s_eq]
    ext
    · simp [b25ActZ5_zero]
    · simp
  rw [hdecomp]
  exact C.mul_mem (hbase_le ⟨g.base, rfl⟩) (C.pow_mem hsC g.deg.val)

/-- Right-conjugation action `baseConj g : Burnside25 ≃* Burnside25` (`inl (baseConj g u) =
g⁻¹ * inl u * g`). -/
def baseConj (g : B25ShearExt) : Burnside25 ≃* Burnside25 where
  toFun u := (g⁻¹ * inl u * g).base
  invFun u := (g * inl u * g⁻¹).base
  left_inv u := by
    dsimp only
    have h0 : (g⁻¹ * inl u * g).deg = 0 := by simp
    have heq : inl (g⁻¹ * inl u * g).base = g⁻¹ * inl u * g := (eq_inl_of_deg_zero h0).symm
    rw [heq]
    have h1 : g * (g⁻¹ * inl u * g) * g⁻¹ = inl u := by group
    rw [h1]; rfl
  right_inv u := by
    dsimp only
    have h0 : (g * inl u * g⁻¹).deg = 0 := by simp
    have heq : inl (g * inl u * g⁻¹).base = g * inl u * g⁻¹ := (eq_inl_of_deg_zero h0).symm
    rw [heq]
    have h1 : g⁻¹ * (g * inl u * g⁻¹) * g = inl u := by group
    rw [h1]; rfl
  map_mul' u v := by
    have hu0 : (g⁻¹ * inl u * g).deg = 0 := by simp
    have heq : g⁻¹ * inl (u * v) * g = (g⁻¹ * inl u * g) * (g⁻¹ * inl v * g) := by
      rw [map_mul]; group
    have hb := congrArg B25ShearExt.base heq
    simpa [hu0, b25ActZ5_zero] using hb

lemma inl_baseConj (g : B25ShearExt) (u : Burnside25) :
    inl (baseConj g u) = g⁻¹ * inl u * g := by
  have h0 : (g⁻¹ * inl u * g).deg = 0 := by simp
  exact (eq_inl_of_deg_zero h0).symm

lemma baseConj_one (u : Burnside25) : baseConj 1 u = u := by
  apply inl_injective; rw [inl_baseConj]; simp

lemma baseConj_mul (g₁ g₂ : B25ShearExt) (u : Burnside25) :
    baseConj (g₁ * g₂) u = baseConj g₂ (baseConj g₁ u) := by
  apply inl_injective
  rw [inl_baseConj, inl_baseConj, inl_baseConj]
  group

lemma root_pow_five_eq_norm (k : ZMod 5) :
    (zpow5 s k * x) ^ 5 = inl (s149Norm b25A b25B k k) := by
  have hy5 : b25B ^ 5 = 1 := burnside25_exponent_five b25B
  have hfac : ∀ m : ZMod 5, (zpow5 s m)⁻¹ * x * zpow5 s m = inl (s149Factor b25A b25B (-m)) := by
    intro m
    rw [conj_zpow5_s_x]
    dsimp [x, y, s149Factor]
    rw [zpow5_inl_eq, ← map_mul]
    congr 2
    change zpow5 b25B m = (zpow5 b25B (-m))⁻¹
    rw [zpow5_inv hy5 (-m), neg_neg]
  have hmove : (zpow5 s k * x) ^ 5 =
      zpow5 s (5 * k) *
      ((zpow5 s (4 * k))⁻¹ * x * zpow5 s (4 * k)) *
      ((zpow5 s (3 * k))⁻¹ * x * zpow5 s (3 * k)) *
      ((zpow5 s (2 * k))⁻¹ * x * zpow5 s (2 * k)) *
      ((zpow5 s k)⁻¹ * x * zpow5 s k) * x := by
    have hs2 : zpow5 s (2 * k) = zpow5 s k * zpow5 s k := by
      rw [← zpow5_add s_pow_five]; congr 1; ring
    have hs3 : zpow5 s (3 * k) = zpow5 s (2 * k) * zpow5 s k := by
      rw [← zpow5_add s_pow_five]; congr 1; ring
    have hs4 : zpow5 s (4 * k) = zpow5 s (3 * k) * zpow5 s k := by
      rw [← zpow5_add s_pow_five]; congr 1; ring
    have hs5 : zpow5 s (5 * k) = zpow5 s (4 * k) * zpow5 s k := by
      rw [← zpow5_add s_pow_five]; congr 1; ring
    simp only [pow_succ, pow_zero, one_mul]
    rw [hs5, hs4, hs3, hs2]
    group
  have h5z : (5 : ZMod 5) * k = 0 := by
    have hz : (5 : ZMod 5) = 0 := by decide
    rw [hz, zero_mul]
  have e4 : -(4 * k) = k := by
    calc -(4 * k) = (5 : ZMod 5) * k - 4 * k := by rw [h5z, zero_sub]
      _ = k := by ring
  have e3 : -(3 * k) = k + k := by
    calc -(3 * k) = (5 : ZMod 5) * k - 3 * k := by rw [h5z, zero_sub]
      _ = k + k := by ring
  have e2 : -(2 * k) = k + 2 * k := by
    calc -(2 * k) = (5 : ZMod 5) * k - 2 * k := by rw [h5z, zero_sub]
      _ = k + 2 * k := by ring
  have e1 : -k = k + 3 * k := by
    calc -k = (5 : ZMod 5) * k - k := by rw [h5z, zero_sub]
      _ = k + 3 * k := by ring
  have e0 : (0 : ZMod 5) = k + 4 * k := by
    calc (0 : ZMod 5) = (5 : ZMod 5) * k := h5z.symm
      _ = k + 4 * k := by ring
  have hx0 : x = inl (s149Factor b25A b25B (k + 4 * k)) := by
    rw [← e0]; dsimp [x, s149Factor]; simp
  rw [hmove, h5z, zpow5_zero, one_mul, hfac (4 * k), hfac (3 * k), hfac (2 * k), hfac k,
    e4, e3, e2, e1, hx0]
  dsimp [s149Norm]
  simp only [map_mul]

/-- Involution `θ₀ : Burnside25 ≃* Burnside25` (`a ↦ a⁻¹`, `b ↦ b`). -/
def theta0 : Burnside25 ≃* Burnside25 :=
  mulEquivOfHomInvLoc
    (burnside25Lift burnside25_exponent_five b25A⁻¹ b25B)
    (burnside25Lift burnside25_exponent_five b25A⁻¹ b25B)
    (burnside25_hom_ext (by simp) (by simp))
    (burnside25_hom_ext (by simp) (by simp))

private lemma theta0_comm_alpha_inv (u : Burnside25) :
    theta0 (b25ShearAlpha u) = b25B⁻¹ * b25ShearAlpha.symm (theta0 u) * b25B := by
  let f : Burnside25 →* Burnside25 := theta0.toMonoidHom.comp b25ShearAlpha.toMonoidHom
  let g : Burnside25 →* Burnside25 :=
    ((MulAut.conj b25B⁻¹).toMonoidHom.comp b25ShearAlpha.symm.toMonoidHom).comp theta0.toMonoidHom
  have hfg : f = g := by
    apply burnside25_hom_ext
    · dsimp [f, g, theta0, b25ShearAlpha, mulEquivOfHomInvLoc]
      simp only [map_mul, map_inv, burnside25Lift_a, burnside25Lift_b]
      group
    · dsimp [f, g, theta0, b25ShearAlpha, mulEquivOfHomInvLoc]
      simp only [burnside25Lift_b]
      group
  exact DFunLike.congr_fun hfg u

private lemma theta0_iterAlpha (n : ℕ) (u : Burnside25) :
    theta0 (b25IterAlpha n u) =
      (b25B ^ n)⁻¹ * b25IterAlpha ((5 - n % 5) % 5) (theta0 u) * b25B ^ n := by
  induction n generalizing u with
  | zero => simp [b25IterAlpha]
  | succ m ih =>
      dsimp [b25IterAlpha]
      rw [ih (b25ShearAlpha u), theta0_comm_alpha_inv u]
      have hmap : b25IterAlpha ((5 - m % 5) % 5) (b25B⁻¹ * b25ShearAlpha.symm (theta0 u) * b25B) =
          b25B⁻¹ * b25IterAlpha ((5 - m % 5) % 5) (b25ShearAlpha.symm (theta0 u)) * b25B := by
        simp only [map_mul, map_inv, (b25IterAlpha_apply_ab _).2]
      rw [hmap]
      have hstep : b25IterAlpha ((5 - m % 5) % 5) (b25ShearAlpha.symm (theta0 u)) =
          b25IterAlpha ((5 - (m + 1) % 5) % 5) (theta0 u) := by
        have h1 : ((5 - (m + 1) % 5) % 5 + 1) % 5 = (5 - m % 5) % 5 := by omega
        rw [← h1, b25IterAlpha_mod5 ((5 - (m + 1) % 5) % 5 + 1)]
        have hadd := b25IterAlpha_add 1 ((5 - (m + 1) % 5) % 5) (b25ShearAlpha.symm (theta0 u))
        rw [add_comm] at hadd
        rw [hadd]
        dsimp [b25IterAlpha]
        rw [b25ShearAlpha.apply_symm_apply]
      rw [hstep, pow_succ]
      group

/-- Involutive extension `θ : B25ShearExt ≃* B25ShearExt` (`x ↦ x⁻¹`, `y ↦ y`, `s ↦ s⁻¹ y`). -/
def thetaFun (p : B25ShearExt) : B25ShearExt :=
  inl (theta0 p.base) * zpow5 (s⁻¹ * y) p.deg

lemma s_inv_y_pow_five : (s⁻¹ * y) ^ 5 = 1 := by
  have hc : Commute s⁻¹ y := comm_s_y.inv_left
  rw [hc.mul_pow, inv_pow, s_pow_five, inv_one, one_mul, y_pow_five]

lemma zpow5_s_inv_y (r : ZMod 5) :
    zpow5 (s⁻¹ * y) r = zpow5 s (-r) * inl (zpow5 b25B r) := by
  have hc : Commute s⁻¹ y := comm_s_y.inv_left
  dsimp [zpow5]
  rw [hc.mul_pow]
  dsimp [y]
  rw [← map_pow, inv_pow]
  have hs_inv : (s ^ r.val)⁻¹ = s ^ (-r).val := zpow5_inv s_pow_five r
  rw [hs_inv]

/-- Extension of `θ` as a `MulEquiv` on `B25ShearExt` inverting `zpow5 s k * x` for all `k`. -/
def theta : B25ShearExt ≃* B25ShearExt := by
  have hy5 : b25B ^ 5 = 1 := burnside25_exponent_five b25B
  have hmul : ∀ p q : B25ShearExt, thetaFun (p * q) = thetaFun p * thetaFun q := by
    intro p q
    dsimp [thetaFun]
    rw [zpow5_add s_inv_y_pow_five, map_mul, map_mul]
    have hmid : inl (theta0 (b25ActZ5 p.deg q.base)) * zpow5 (s⁻¹ * y) p.deg =
        zpow5 (s⁻¹ * y) p.deg * inl (theta0 q.base) := by
      rw [zpow5_s_inv_y]
      dsimp [b25ActZ5]
      rw [theta0_iterAlpha (-p.deg).val q.base]
      have hmod' : ∀ d : ZMod 5, (5 - (-d).val % 5) % 5 = d.val := by decide
      have hpow_neg : ∀ d : ZMod 5, b25B ^ (-d).val = (zpow5 b25B d)⁻¹ := fun d ↦ by
        rw [zpow5_inv hy5]; rfl
      rw [hmod' p.deg, hpow_neg p.deg]
      set Y := inl (zpow5 b25B p.deg)
      set S := zpow5 s (-p.deg)
      have hcs : Commute S Y := by
        dsimp [S, Y]
        rw [← zpow5_inl_eq]
        exact (comm_s_y.pow_right p.deg.val).pow_left (-p.deg).val
      have hconj := conj_zpow5_s_inl p.deg (theta0 q.base)
      rw [zpow5_inv s_pow_five p.deg] at hconj
      have hSinv : zpow5 s p.deg = S⁻¹ := by
        dsimp [S]; rw [zpow5_inv s_pow_five (-p.deg), neg_neg]
      have hmove : inl (b25IterAlpha p.deg.val (theta0 q.base)) * S = S * inl (theta0 q.base) := by
        rw [← hconj, hSinv]; dsimp [S]; group
      calc inl ((zpow5 b25B p.deg)⁻¹⁻¹ * b25IterAlpha p.deg.val (theta0 q.base) *
              (zpow5 b25B p.deg)⁻¹) * (S * Y)
          = (Y * inl (b25IterAlpha p.deg.val (theta0 q.base)) * Y⁻¹) * (Y * S) := by
              rw [hcs.eq]; simp only [Y, inv_inv, map_mul, map_inv]
        _ = Y * (inl (b25IterAlpha p.deg.val (theta0 q.base)) * S) := by group
        _ = Y * (S * inl (theta0 q.base)) := by rw [hmove]
        _ = S * Y * inl (theta0 q.base) := by rw [← mul_assoc, ← hcs.eq]
    calc inl (theta0 p.base) * inl (theta0 (b25ActZ5 p.deg q.base)) *
          (zpow5 (s⁻¹ * y) p.deg * zpow5 (s⁻¹ * y) q.deg)
        = inl (theta0 p.base) * (inl (theta0 (b25ActZ5 p.deg q.base)) * zpow5 (s⁻¹ * y) p.deg) *
          zpow5 (s⁻¹ * y) q.deg := by group
      _ = inl (theta0 p.base) * (zpow5 (s⁻¹ * y) p.deg * inl (theta0 q.base)) *
          zpow5 (s⁻¹ * y) q.deg := by rw [hmid]
      _ = (inl (theta0 p.base) * zpow5 (s⁻¹ * y) p.deg) *
          (inl (theta0 q.base) * zpow5 (s⁻¹ * y) q.deg) := by group
  let hom : B25ShearExt →* B25ShearExt :=
    { toFun := thetaFun
      map_one' := by simp [thetaFun, zpow5_zero]
      map_mul' := hmul }
  have hinv : hom.comp hom = MonoidHom.id B25ShearExt := by
    ext p : 1
    have hdecomp : p = inl p.base * zpow5 s p.deg := by
      rw [zpow5_s_eq]
      ext
      · simp [b25ActZ5_zero]
      · simp
    have htheta0_idem : ∀ u : Burnside25, theta0 (theta0 u) = u := fun u ↦
      theta0.symm_apply_apply u
    have hbase : hom (hom (inl p.base)) = inl p.base := by
      change thetaFun (inl (theta0 p.base) * 1) = _
      rw [mul_one]
      change inl (theta0 (theta0 p.base)) * 1 = _
      rw [mul_one, htheta0_idem]
    have hs1 : hom (hom s) = s := by
      have h1 : hom s = s⁻¹ * y := by
        change inl (theta0 1) * zpow5 (s⁻¹ * y) 1 = _
        rw [map_one, map_one, one_mul, zpow5_one]
      have hy1 : hom y = y := by
        change inl (theta0 b25B) * 1 = inl b25B
        rw [mul_one]
        exact congrArg inl (burnside25Lift_b burnside25_exponent_five b25A⁻¹ b25B)
      rw [h1, map_mul, map_inv, h1, hy1]
      have hcy : s * y = y * s := comm_s_y.eq
      calc (s⁻¹ * y)⁻¹ * y = y⁻¹ * (s * y) := by group
        _ = y⁻¹ * (y * s) := by rw [hcy]
        _ = s := by group
    rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply]
    conv_lhs => rw [hdecomp]
    rw [map_mul, map_mul, hbase]
    dsimp [zpow5]
    rw [map_pow, map_pow, hs1]
    exact hdecomp.symm
  exact mulEquivOfHomInvLoc hom hom hinv hinv

lemma theta_inl (u : Burnside25) : theta (inl u) = inl (theta0 u) := by
  change inl (theta0 u) * zpow5 (s⁻¹ * y) 0 = _; simp [zpow5_zero]

lemma theta_x : theta x = x⁻¹ := by
  dsimp [x]; rw [theta_inl, ← map_inv]
  exact congrArg inl (burnside25Lift_a burnside25_exponent_five b25A⁻¹ b25B)

lemma theta_y : theta y = y := by
  dsimp [y]; rw [theta_inl]
  exact congrArg inl (burnside25Lift_b burnside25_exponent_five b25A⁻¹ b25B)

lemma theta_s : theta s = s⁻¹ * y := by
  change inl (theta0 1) * zpow5 (s⁻¹ * y) 1 = _
  rw [map_one, map_one, one_mul, zpow5_one]

lemma theta_root (k : ZMod 5) : theta (zpow5 s k * x) = (zpow5 s k * x)⁻¹ := by
  dsimp [zpow5]
  rw [map_mul, map_pow, theta_s, theta_x]
  change zpow5 (s⁻¹ * y) k * x⁻¹ = (zpow5 s k * x)⁻¹
  rw [zpow5_s_inv_y, ← zpow5_inl_eq]
  change zpow5 s (-k) * zpow5 y k * x⁻¹ = (zpow5 s k * x)⁻¹
  have hconj := conj_zpow5_s_x (-k)
  rw [zpow5_inv s_pow_five (-k), neg_neg] at hconj
  have hinv_conj : zpow5 s k * x⁻¹ * zpow5 s (-k) = zpow5 y k * x⁻¹ := by
    have h1 := congrArg Inv.inv hconj
    have hlhs : (zpow5 s k * x * zpow5 s (-k))⁻¹ = zpow5 s k * x⁻¹ * zpow5 s (-k) := by
      have hs1 : (zpow5 s (-k))⁻¹ = zpow5 s k := by rw [zpow5_inv s_pow_five (-k), neg_neg]
      have hs2 : (zpow5 s k)⁻¹ = zpow5 s (-k) := zpow5_inv s_pow_five k
      calc (zpow5 s k * x * zpow5 s (-k))⁻¹
          = (zpow5 s (-k))⁻¹ * x⁻¹ * (zpow5 s k)⁻¹ := by group
        _ = zpow5 s k * x⁻¹ * zpow5 s (-k) := by rw [hs1, hs2]
    have hrhs : (x * zpow5 y (-k))⁻¹ = zpow5 y k * x⁻¹ := by
      have hy1 : (zpow5 y (-k))⁻¹ = zpow5 y k := by rw [zpow5_inv y_pow_five (-k), neg_neg]
      rw [mul_inv_rev, hy1]
    rwa [hlhs, hrhs] at h1
  calc zpow5 s (-k) * zpow5 y k * x⁻¹
      = zpow5 s (-k) * (zpow5 y k * x⁻¹) := by group
    _ = zpow5 s (-k) * (zpow5 s k * x⁻¹ * zpow5 s (-k)) := by rw [← hinv_conj]
    _ = (zpow5 s k * x)⁻¹ := by rw [← zpow5_inv s_pow_five k]; group

end B25ShearExt

private def subgroupOfBaseAndRoot (V : Subgroup Burnside25) (a : B25ShearExt)
    (k : ZMod 5) (_hk : k ≠ 0) (_ha_deg : a.deg = k) (P : Burnside25)
    (ha5 : a ^ 5 = B25ShearExt.inl P) (hP_V : P ∈ V)
    (ha_norm : ∀ v ∈ V, B25ShearExt.baseConj a⁻¹ v ∈ V) :
    Subgroup B25ShearExt := by
  have ha_pow_norm : ∀ (n : ℕ) (v : Burnside25), v ∈ V →
      ∃ w ∈ V, a ^ n * B25ShearExt.inl v * (a ^ n)⁻¹ = B25ShearExt.inl w := by
    intro n
    induction n with
    | zero => intro v hv; exact ⟨v, hv, by simp⟩
    | succ m ih =>
        intro v hv
        rcases ih v hv with ⟨u, hu, hmu⟩
        refine ⟨B25ShearExt.baseConj a⁻¹ u, ha_norm u hu, ?_⟩
        rw [B25ShearExt.inl_baseConj, inv_inv]
        calc a ^ (m + 1) * B25ShearExt.inl v * (a ^ (m + 1))⁻¹
            = a * (a ^ m * B25ShearExt.inl v * (a ^ m)⁻¹) * a⁻¹ := by rw [pow_succ']; group
          _ = a * B25ShearExt.inl u * a⁻¹ := by rw [hmu]
  exact
    { carrier := {g : B25ShearExt | ∃ v ∈ V, ∃ m : Fin 5, g = B25ShearExt.inl v * a ^ m.1}
      one_mem' := ⟨1, V.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨v₁, hv₁, m₁, rfl⟩ ⟨v₂, hv₂, m₂, rfl⟩
        rcases ha_pow_norm m₁.1 v₂ hv₂ with ⟨v₂', hv₂', hconj⟩
        let q := (m₁.1 + m₂.1) / 5
        let r := (m₁.1 + m₂.1) % 5
        have hdiv : m₁.1 + m₂.1 = 5 * q + r := (Nat.div_add_mod (m₁.1 + m₂.1) 5).symm
        have ha_split : a ^ (m₁.1 + m₂.1) = B25ShearExt.inl (P ^ q) * a ^ r := by
          rw [hdiv, pow_add, pow_mul, ha5, ← map_pow]
        refine ⟨v₁ * v₂' * P ^ q, V.mul_mem (V.mul_mem hv₁ hv₂') (V.pow_mem hP_V q),
          ⟨r, Nat.mod_lt _ (by omega)⟩, ?_⟩
        calc (B25ShearExt.inl v₁ * a ^ m₁.1) * (B25ShearExt.inl v₂ * a ^ m₂.1)
            = B25ShearExt.inl v₁ * (a ^ m₁.1 * B25ShearExt.inl v₂ * (a ^ m₁.1)⁻¹) *
                a ^ (m₁.1 + m₂.1) := by rw [pow_add]; group
          _ = B25ShearExt.inl v₁ * B25ShearExt.inl v₂' *
                (B25ShearExt.inl (P ^ q) * a ^ r) := by rw [hconj, ha_split]
          _ = B25ShearExt.inl (v₁ * v₂' * P ^ q) * a ^ r := by
                simp only [map_mul, mul_assoc]
      inv_mem' := by
        rintro _ ⟨v, hv, m, rfl⟩
        by_cases hm0 : m.1 = 0
        · refine ⟨v⁻¹, V.inv_mem hv, 0, ?_⟩
          rw [hm0]; simp [map_inv]
        · let r := 5 - m.1
          have hr_lt : r < 5 := by have := m.2; omega
          have hsum : r + m.1 = 5 := by dsimp [r]; have := m.2; omega
          have ha_inv : (a ^ m.1)⁻¹ = B25ShearExt.inl P⁻¹ * a ^ r := by
            apply mul_left_cancel (a := a ^ m.1)
            rw [mul_inv_cancel]
            symm
            have hcomm_am : a ^ m.1 * B25ShearExt.inl P⁻¹ = B25ShearExt.inl P⁻¹ * a ^ m.1 := by
              rw [map_inv, ← ha5]
              have h1 : Commute (a ^ m.1) (a ^ 5) := (Commute.refl a).pow_pow m.1 5
              exact h1.inv_right.eq
            calc a ^ m.1 * (B25ShearExt.inl P⁻¹ * a ^ r)
                = B25ShearExt.inl P⁻¹ * (a ^ m.1 * a ^ r) := by
                    rw [← mul_assoc, hcomm_am, mul_assoc]
              _ = B25ShearExt.inl P⁻¹ * a ^ 5 := by rw [← pow_add, add_comm, hsum]
              _ = 1 := by rw [ha5, ← map_mul, inv_mul_cancel, map_one]
          rcases ha_pow_norm r v⁻¹ (V.inv_mem hv) with ⟨v', hv', hconj⟩
          refine ⟨P⁻¹ * v', V.mul_mem (V.inv_mem hP_V) hv', ⟨r, hr_lt⟩, ?_⟩
          calc (B25ShearExt.inl v * a ^ m.1)⁻¹
              = (a ^ m.1)⁻¹ * B25ShearExt.inl v⁻¹ := by rw [mul_inv_rev, map_inv]
            _ = B25ShearExt.inl P⁻¹ * (a ^ r * B25ShearExt.inl v⁻¹ * (a ^ r)⁻¹) * a ^ r := by
                  rw [ha_inv]; group
            _ = B25ShearExt.inl (P⁻¹ * v') * a ^ r := by rw [hconj, map_mul, mul_assoc] }

/-- **`S149` §2.1 (`DIRECTNORMS.md` lines 81–87) Shear-Extension Position-Slice Subgroup Theorem:**
For `k ≠ 0`, `l ≠ 0` in `ZMod 5`, if `a, b : B25ShearExt` satisfy `a.deg = k`, `a ^ 5 = inl P`,
`b.deg = l`, `b ^ 5 = inl Q`, and `Q ∈ mps.F P`, then `{g : B25ShearExt | baseConj g Q ∈ mps.F P}`
is a subgroup of `B25ShearExt` containing both `a` and `b`. -/
theorem s149_shear_position_slices_subgroup (mps : MixedPartnerSystem Burnside25)
    (k l : ZMod 5) (hk : k ≠ 0) (hl : l ≠ 0)
    (a b : B25ShearExt) (ha_deg : a.deg = k) (hb_deg : b.deg = l)
    (P Q : Burnside25) (ha5 : a ^ 5 = B25ShearExt.inl P) (hb5 : b ^ 5 = B25ShearExt.inl Q)
    (hPQ : Q ∈ mps.F P) :
    ∃ E : Subgroup B25ShearExt,
      (∀ g : B25ShearExt, g ∈ E ↔ B25ShearExt.baseConj g Q ∈ mps.F P) ∧
      a ∈ E ∧ b ∈ E := by
  let S : Set B25ShearExt := {g | B25ShearExt.baseConj g Q ∈ mps.F P}
  let V : Subgroup Burnside25 := mps.posSub Q P hPQ
  have hmem_V : ∀ u : Burnside25, u ∈ V ↔ B25ShearExt.inl u ∈ S := by
    intro u
    rw [mps.mem_posSub Q P hPQ u]
    change (u⁻¹ * Q * u ∈ mps.F P) ↔ B25ShearExt.baseConj (B25ShearExt.inl u) Q ∈ mps.F P
    have heq : B25ShearExt.baseConj (B25ShearExt.inl u) Q = u⁻¹ * Q * u := by
      apply B25ShearExt.inl_injective
      rw [B25ShearExt.inl_baseConj]; simp [map_mul, map_inv]
    rw [heq]
  have hP_F : P ∈ mps.F P := partner_self_exp5 burnside25_exponent_five mps.toPartnerSystem P
  have hP_V : P ∈ V := (mps.mem_posSub Q P hPQ P).mpr
    ((mps.F P).mul_mem ((mps.F P).mul_mem ((mps.F P).inv_mem hP_F) hPQ) hP_F)
  have ha_fix_P : B25ShearExt.baseConj a P = P ∧ B25ShearExt.baseConj a⁻¹ P = P := by
    constructor <;> apply B25ShearExt.inl_injective <;> rw [B25ShearExt.inl_baseConj, ← ha5]
    · simp only [pow_succ, pow_zero, one_mul]; group
    · simp only [pow_succ, pow_zero, one_mul]; group
  have hb_fix_Q : B25ShearExt.baseConj b Q = Q := by
    apply B25ShearExt.inl_injective
    rw [B25ShearExt.inl_baseConj, ← hb5]
    simp only [pow_succ, pow_zero, one_mul]; group
  have hright_a : ∀ g : B25ShearExt, g * a ∈ S ↔ g ∈ S := fun g ↦ by
    change B25ShearExt.baseConj (g * a) Q ∈ mps.F P ↔ B25ShearExt.baseConj g Q ∈ mps.F P
    rw [B25ShearExt.baseConj_mul]
    conv_lhs => rw [← ha_fix_P.1]
    exact partner_congr_aut mps.toPartnerSystem (B25ShearExt.baseConj a) _ P
  have hright_a_inv : ∀ g : B25ShearExt, g * a⁻¹ ∈ S ↔ g ∈ S := fun g ↦ by
    have h := hright_a (g * a⁻¹)
    have heq : g * a⁻¹ * a = g := by group
    rw [heq] at h
    exact h.symm
  have hright_a_pow : ∀ (n : ℕ) (g : B25ShearExt), g * a ^ n ∈ S ↔ g ∈ S := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ m ih =>
        intro g
        rw [pow_succ, ← mul_assoc, hright_a, ih]
  have hleft_b : ∀ g : B25ShearExt, b * g ∈ S ↔ g ∈ S := fun g ↦ by
    change B25ShearExt.baseConj (b * g) Q ∈ mps.F P ↔ B25ShearExt.baseConj g Q ∈ mps.F P
    rw [B25ShearExt.baseConj_mul, hb_fix_Q]
  have hleft_b_pow : ∀ (n : ℕ) (g : B25ShearExt), b ^ n * g ∈ S ↔ g ∈ S := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ m ih =>
        intro g
        rw [pow_succ', mul_assoc, hleft_b, ih]
  have h1_S : (1 : B25ShearExt) ∈ S := by
    change B25ShearExt.baseConj 1 Q ∈ mps.F P
    rw [B25ShearExt.baseConj_one]; exact hPQ
  have ha_S : a ∈ S := by simpa using (hright_a 1).mpr h1_S
  have hb_S : b ∈ S := by simpa using (hleft_b 1).mpr h1_S
  have ha_norm : ∀ v ∈ V, B25ShearExt.baseConj a⁻¹ v ∈ V := by
    intro v hv
    rcases zmod5_div_fin5 k l hl with ⟨n, hn⟩
    have hbn_a_deg : ((b ^ n.1)⁻¹ * a).deg = 0 := by
      simp [B25ShearExt.pow_deg, hb_deg, ha_deg, hn]
    let u₀ : Burnside25 := ((b ^ n.1)⁻¹ * a).base
    have ha_eq : a = b ^ n.1 * B25ShearExt.inl u₀ := by
      have h := B25ShearExt.eq_inl_of_deg_zero hbn_a_deg
      change (b ^ n.1)⁻¹ * a = B25ShearExt.inl u₀ at h
      calc a = b ^ n.1 * ((b ^ n.1)⁻¹ * a) := by group
        _ = b ^ n.1 * B25ShearExt.inl u₀ := by rw [h]
    have hu₀_V : u₀ ∈ V := by
      rw [hmem_V, ← hleft_b_pow n.1, ← ha_eq]; exact ha_S
    have huv_V : u₀ * v ∈ V := V.mul_mem hu₀_V hv
    have hav_S : a * B25ShearExt.inl v ∈ S := by
      have heq : a * B25ShearExt.inl v = b ^ n.1 * B25ShearExt.inl (u₀ * v) := by
        rw [ha_eq, map_mul, mul_assoc]
      rw [heq, hleft_b_pow]
      exact (hmem_V (u₀ * v)).mp huv_V
    have hconj_S : a * B25ShearExt.inl v * a⁻¹ ∈ S := (hright_a_inv _).mpr hav_S
    rw [hmem_V, B25ShearExt.inl_baseConj, inv_inv]
    exact hconj_S
  let E := subgroupOfBaseAndRoot V a k hk ha_deg P ha5 hP_V ha_norm
  refine ⟨E, ?_, ⟨1, V.one_mem, 1, by simp⟩, ?_⟩
  · intro g
    constructor
    · rintro ⟨v, hv, m, rfl⟩
      change B25ShearExt.inl v * a ^ m.1 ∈ S
      rw [hright_a_pow]
      exact (hmem_V v).mp hv
    · intro hg
      rcases zmod5_div_fin5 g.deg k hk with ⟨m, hm⟩
      have hdeg0 : (g * (a ^ m.1)⁻¹).deg = 0 := by
        simp [B25ShearExt.pow_deg, ha_deg, hm]
      let v : Burnside25 := (g * (a ^ m.1)⁻¹).base
      have hg_eq : g = B25ShearExt.inl v * a ^ m.1 := by
        have h := B25ShearExt.eq_inl_of_deg_zero hdeg0
        change g * (a ^ m.1)⁻¹ = B25ShearExt.inl v at h
        calc g = (g * (a ^ m.1)⁻¹) * a ^ m.1 := by group
          _ = B25ShearExt.inl v * a ^ m.1 := by rw [h]
      have hv_V : v ∈ V := by
        rw [hmem_V, ← hright_a_pow m.1, ← hg_eq]; exact hg
      exact ⟨v, hv_V, m, hg_eq⟩
  · rcases zmod5_div_fin5 b.deg k hk with ⟨m, hm⟩
    have hdeg0 : (b * (a ^ m.1)⁻¹).deg = 0 := by
      simp [B25ShearExt.pow_deg, ha_deg, hm]
    let v : Burnside25 := (b * (a ^ m.1)⁻¹).base
    have hb_eq : b = B25ShearExt.inl v * a ^ m.1 := by
      have h := B25ShearExt.eq_inl_of_deg_zero hdeg0
      change b * (a ^ m.1)⁻¹ = B25ShearExt.inl v at h
      calc b = (b * (a ^ m.1)⁻¹) * a ^ m.1 := by group
        _ = B25ShearExt.inl v * a ^ m.1 := by rw [h]
    have hv_V : v ∈ V := by
      rw [hmem_V, ← hright_a_pow m.1, ← hb_eq]; exact hb_S
    exact ⟨v, hv_V, m, hb_eq⟩

/-- **`S149` §2.2 (`DIRECTNORMS.md` lines 88–91) Zero-Stride Base-Intersection Theorem:**
For `k ≠ 0` in `ZMod 5`, if `a : B25ShearExt` satisfies `a.deg = k` and `a ^ 5 = inl P`, and
`Q ∈ ps.F P`, then every base element `u : Burnside25` with `inl u ∈ ⟨a, inl Q⟩` belongs to
`ps.F P`. -/
theorem s149_shear_zero_stride_base_inter (ps : PartnerSystem Burnside25)
    (k : ZMod 5) (hk : k ≠ 0) (a : B25ShearExt) (ha_deg : a.deg = k)
    (P Q : Burnside25) (ha5 : a ^ 5 = B25ShearExt.inl P) (hPQ : Q ∈ ps.F P) :
    ∀ u : Burnside25,
      B25ShearExt.inl u ∈ Subgroup.closure ({a, B25ShearExt.inl Q} : Set B25ShearExt) →
      u ∈ ps.F P := by
  have hP_F : P ∈ ps.F P := partner_self_exp5 burnside25_exponent_five ps P
  have ha_inv_fix : B25ShearExt.baseConj a⁻¹ P = P := by
    apply B25ShearExt.inl_injective
    rw [B25ShearExt.inl_baseConj, inv_inv, ← ha5]
    simp only [pow_succ, pow_zero, one_mul]; group
  have ha_norm : ∀ v ∈ ps.F P, B25ShearExt.baseConj a⁻¹ v ∈ ps.F P := fun v hv ↦ by
    have hc := (partner_congr_aut ps (B25ShearExt.baseConj a⁻¹) v P).mpr hv
    rwa [ha_inv_fix] at hc
  let Fext := subgroupOfBaseAndRoot (ps.F P) a k hk ha_deg P ha5 hP_F ha_norm
  have hle : Subgroup.closure ({a, B25ShearExt.inl Q} : Set B25ShearExt) ≤ Fext := by
    rw [Subgroup.closure_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨1, (ps.F P).one_mem, 1, by simp⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨Q, hPQ, 0, by simp⟩
  intro u hu
  rcases hle hu with ⟨v, hv, m, heq⟩
  have hdeg := congrArg B25ShearExt.deg heq
  simp only [B25ShearExt.mul_deg, B25ShearExt.inl_deg, zero_add, B25ShearExt.pow_deg,
    ha_deg] at hdeg
  have hm0_check : ∀ (r : Fin 5) (c : ZMod 5), c ≠ 0 → 0 = (r.1 : ZMod 5) * c → r.1 = 0 := by decide
  have hm0 : m.1 = 0 := hm0_check m k hk hdeg
  rw [hm0, pow_zero, mul_one] at heq
  rw [B25ShearExt.inl_injective heq]
  exact hv

/-- **`S149` §2 (`DIRECTNORMS.md` lines 93–104) Five-Point Orbit Generation Rule:**
In any group `E` containing `x, y, s : E` with `y ^ 5 = 1`, `s ^ 5 = 1`,
`(zpow5 y (-(k * u)) * x) ^ 5 = 1`, `s⁻¹ * x * s = x * y`, and `s⁻¹ * y * s = y`, every subgroup
`H ≤ E` containing `a = zpow5 s k * x` and `d = s * zpow5 y u` contains `x`, `y`, and `s`
(hence `⟨a, d⟩ = ⟨x, y, s⟩`). -/
theorem s149_five_point_orbit_generation {E : Type*} [Group E]
    (x y s : E) (hy5 : y ^ 5 = 1) (_hs5 : s ^ 5 = 1)
    (hsx : s⁻¹ * x * s = x * y) (hsy : s⁻¹ * y * s = y)
    (k u : ZMod 5)
    (hz5 : (zpow5 y (-(k * u)) * x) ^ 5 = 1) :
    Subgroup.closure ({zpow5 s k * x, s * zpow5 y u} : Set E) =
      Subgroup.closure ({x, y, s} : Set E) := by
  set a := zpow5 s k * x
  set d := s * zpow5 y u
  let H := Subgroup.closure ({a, d} : Set E)
  have hcsy : Commute s y := by
    change s * y = y * s
    calc s * y = s * (s⁻¹ * y * s) := by rw [hsy]
      _ = y * s := by group
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro g hg
    let C := Subgroup.closure ({x, y, s} : Set E)
    have hxC : x ∈ C := Subgroup.subset_closure (Set.mem_insert x _)
    have hyC : y ∈ C := Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert y _))
    have hsC : s ∈ C := Subgroup.subset_closure
      (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton s)))
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact C.mul_mem (C.pow_mem hsC k.val) hxC
    · rw [Set.mem_singleton_iff.mp hg]
      exact C.mul_mem hsC (C.pow_mem hyC u.val)
  · rw [Subgroup.closure_le]
    have haH : a ∈ H := Subgroup.subset_closure (Set.mem_insert a {d})
    have hdH : d ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton d))
    have hd_pow : ∀ m : ZMod 5, zpow5 d m = zpow5 s m * zpow5 y (u * m) := fun m ↦ by
      dsimp [zpow5, d]
      rw [(hcsy.pow_right u.val).mul_pow]
      change zpow5 s m * zpow5 (zpow5 y u) m = zpow5 s m * zpow5 y (u * m)
      rw [zpow5_mul hy5 u m]
    set z := zpow5 y (-(k * u)) * x
    have hz_eq : (zpow5 d k)⁻¹ * a = z := by
      rw [hd_pow k, mul_comm u k]
      dsimp [a, z]
      rw [mul_inv_rev, zpow5_inv hy5 (k * u)]
      group
    have hzH : z ∈ H := hz_eq ▸ H.mul_mem (H.inv_mem (H.pow_mem hdH k.val)) haH
    have hd_conj_z : ∀ n : ℕ,
        (d ^ n)⁻¹ * z * d ^ n =
          zpow5 y (-(u * (n : ZMod 5))) * z * zpow5 y ((u + 1) * (n : ZMod 5)) := by
      intro n
      induction n with
      | zero => simp [zpow5_zero]
      | succ r ih =>
          have h1 : d⁻¹ * z * d = zpow5 y (-u) * z * zpow5 y (u + 1) := by
            dsimp [d, z]
            have hsz : s⁻¹ * (zpow5 y (-(k * u)) * x) * s = zpow5 y (-(k * u)) * x * y := by
              have hcy : s⁻¹ * zpow5 y (-(k * u)) * s = zpow5 y (-(k * u)) := by
                dsimp [zpow5]
                have hc := (hcsy.pow_right (-(k * u)).val).inv_left
                calc s⁻¹ * y ^ (-(k * u)).val * s = y ^ (-(k * u)).val * s⁻¹ * s := by rw [hc.eq]
                  _ = y ^ (-(k * u)).val := by group
              calc s⁻¹ * (zpow5 y (-(k * u)) * x) * s
                  = (s⁻¹ * zpow5 y (-(k * u)) * s) * (s⁻¹ * x * s) := by group
                _ = zpow5 y (-(k * u)) * (x * y) := by rw [hcy, hsx]
                _ = zpow5 y (-(k * u)) * x * y := by group
            calc (s * zpow5 y u)⁻¹ * (zpow5 y (-(k * u)) * x) * (s * zpow5 y u)
                = (zpow5 y u)⁻¹ * (s⁻¹ * (zpow5 y (-(k * u)) * x) * s) * zpow5 y u := by group
              _ = zpow5 y (-u) * (zpow5 y (-(k * u)) * x * y) * zpow5 y u := by
                    rw [hsz, zpow5_inv hy5 u]
              _ = zpow5 y (-u) * (zpow5 y (-(k * u)) * x) * (zpow5 y 1 * zpow5 y u) := by
                    rw [zpow5_one]; group
              _ = zpow5 y (-u) * (zpow5 y (-(k * u)) * x) * zpow5 y (u + 1) := by
                    rw [← zpow5_add hy5 1 u, add_comm 1 u]
          have hcy_d : ∀ m : ZMod 5, d⁻¹ * zpow5 y m * d = zpow5 y m := fun m ↦ by
            dsimp [d]
            have h1' : s⁻¹ * zpow5 y m * s = zpow5 y m := by
              dsimp [zpow5]
              have hc := (hcsy.pow_right m.val).inv_left
              calc s⁻¹ * y ^ m.val * s = y ^ m.val * s⁻¹ * s := by rw [hc.eq]
                _ = y ^ m.val := by group
            have h2' : (zpow5 y u)⁻¹ * zpow5 y m * zpow5 y u = zpow5 y m := by
              rw [zpow5_inv hy5, ← zpow5_add hy5, ← zpow5_add hy5]
              congr 1; ring
            calc (s * zpow5 y u)⁻¹ * zpow5 y m * (s * zpow5 y u)
                = (zpow5 y u)⁻¹ * (s⁻¹ * zpow5 y m * s) * zpow5 y u := by group
              _ = zpow5 y m := by rw [h1', h2']
          calc (d ^ (r + 1))⁻¹ * z * d ^ (r + 1)
              = d⁻¹ * ((d ^ r)⁻¹ * z * d ^ r) * d := by rw [pow_succ]; group
            _ = d⁻¹ * (zpow5 y (-(u * (r : ZMod 5))) * z *
                  zpow5 y ((u + 1) * (r : ZMod 5))) * d := by rw [ih]
            _ = (d⁻¹ * zpow5 y (-(u * (r : ZMod 5))) * d) * (d⁻¹ * z * d) *
                  (d⁻¹ * zpow5 y ((u + 1) * (r : ZMod 5)) * d) := by group
            _ = zpow5 y (-(u * (r : ZMod 5))) * (zpow5 y (-u) * z * zpow5 y (u + 1)) *
                  zpow5 y ((u + 1) * (r : ZMod 5)) := by rw [hcy_d, hcy_d, h1]
            _ = (zpow5 y (-(u * (r : ZMod 5))) * zpow5 y (-u)) * z *
                  (zpow5 y (u + 1) * zpow5 y ((u + 1) * (r : ZMod 5))) := by group
            _ = zpow5 y (-(u * ((r + 1 : ℕ) : ZMod 5))) * z *
                  zpow5 y ((u + 1) * ((r + 1 : ℕ) : ZMod 5)) := by
                  rw [← zpow5_add hy5, ← zpow5_add hy5]
                  push_cast
                  have e1 : -(u * (r : ZMod 5)) + -u = -(u * ((r : ZMod 5) + 1)) := by ring
                  have e2 : (u + 1) + (u + 1) * (r : ZMod 5) =
                      (u + 1) * ((r : ZMod 5) + 1) := by ring
                  rw [e1, e2]
    have hyH : y ∈ H := by
      by_cases hu0 : u = 0
      · have h1 := hd_conj_z 1
        subst hu0
        simp only [Nat.cast_one, zero_mul, neg_zero, zpow5_zero, one_mul, zero_add,
          zpow5_one, pow_one] at h1
        have hzyH : z * y ∈ H := h1 ▸ H.mul_mem (H.mul_mem (H.inv_mem hdH) hzH) hdH
        have heq : z⁻¹ * (z * y) = y := by group
        exact heq ▸ H.mul_mem (H.inv_mem hzH) hzyH
      · set m : ZMod 5 := (u + 1) * u⁻¹
        have hstep : ∀ c : ZMod 5, SameCoset H (zpow5 y c * z) (zpow5 y (m * c)) := by
          intro c
          set t : ZMod 5 := -(u⁻¹ * c)
          have hmem : (d ^ t.val)⁻¹ * z * d ^ t.val ∈ H :=
            H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hdH t.val)) hzH) (H.pow_mem hdH t.val)
          rw [hd_conj_z t.val, ZMod.natCast_zmod_val] at hmem
          have hc1 : -(u * t) = c := by
            dsimp [t]
            calc -(u * -(u⁻¹ * c)) = (u * u⁻¹) * c := by ring
              _ = c := by rw [(zmod5_mul_inv u hu0).1, one_mul]
          have hc2 : (u + 1) * t = -(m * c) := by
            dsimp [t, m]; ring
          rw [hc1, hc2, zpow5_neg hy5 (m * c)] at hmem
          change (zpow5 y c * z) * (zpow5 y (m * c))⁻¹ ∈ H
          simpa [mul_assoc] using hmem
        have hiter : ∀ (r : ℕ) (c : ZMod 5),
            SameCoset H (zpow5 y c * z ^ r) (zpow5 y (m ^ r * c)) := by
          intro r
          induction r with
          | zero => intro c; simpa using sameCoset_refl H (zpow5 y c)
          | succ n ih =>
              intro c
              rw [pow_succ, ← mul_assoc]
              have hmul := (sameCoset_mul_right z).mpr (ih c)
              have hnx := hstep (m ^ n * c)
              have hpow : m * (m ^ n * c) = m ^ (n + 1) * c := by rw [pow_succ']; ring
              rw [hpow] at hnx
              exact sameCoset_trans hmul hnx
        have h5 : SameCoset H (zpow5 y (-u) * z ^ 5) (zpow5 y (m ^ 5 * (-u))) := hiter 5 (-u)
        have hfermat : ∀ w : ZMod 5, w ^ 5 = w := by decide
        rw [hz5, mul_one, hfermat m] at h5
        have hmu : m * (-u) = -(u + 1) := by
          dsimp [m]
          calc (u + 1) * u⁻¹ * (-u) = -(u + 1) * (u⁻¹ * u) := by ring
            _ = -(u + 1) := by rw [(zmod5_mul_inv u hu0).2, mul_one]
        rw [hmu] at h5
        change zpow5 y (-u) * (zpow5 y (-(u + 1)))⁻¹ ∈ H at h5
        rw [zpow5_inv hy5, neg_neg, ← zpow5_add hy5] at h5
        have h1 : -u + (u + 1) = 1 := by ring
        rw [h1, zpow5_one] at h5
        exact h5
    have hsH : s ∈ H := by
      have heq : d * (zpow5 y u)⁻¹ = s := by dsimp [d]; group
      exact heq ▸ H.mul_mem hdH (H.inv_mem (H.pow_mem hyH u.val))
    have hxH : x ∈ H := by
      have heq : (zpow5 s k)⁻¹ * a = x := by dsimp [a]; group
      exact heq ▸ H.mul_mem (H.inv_mem (H.pow_mem hsH k.val)) haH
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact hxH
    · rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact hyH
      · rw [Set.mem_singleton_iff.mp hg]; exact hsH


private def s149GenDefs_0_0 : List UInt64 := [
  0x400, 0x1, 0x0
]
private def s149GenSteps_0_0 : List UInt64 := [
  0x204, 0x201010002, 0x1000304, 0x103000108, 0x100050002, 0x4000401
]
private def s149GenDefs_0_2 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x4, 0x205, 0x206, 0x0, 0x200, 0x500, 0x101, 0x201, 0x301, 0x401,
  0x3, 0x103, 0x503, 0x304, 0x404, 0x504, 0x8, 0x208, 0x508, 0x9, 0x109, 0xa, 0x10a, 0x50a,
  0x20b, 0x30b, 0x40b, 0xc, 0x10c, 0x20c, 0x40c, 0xd, 0x40d, 0x10e, 0xf, 0x20f, 0x30f, 0x40f,
  0x50f, 0x110, 0x210, 0x310, 0x410, 0x11, 0x511, 0x12, 0x112, 0x413, 0x114, 0x514, 0x215,
  0x315, 0x415, 0x515, 0x16, 0x116, 0x17, 0x117, 0x18, 0x418, 0x119, 0x219, 0x1a, 0x51a, 0x11b,
  0x21b, 0x31b, 0x1d, 0x11d, 0x1e, 0x11e, 0x41e, 0x11f, 0x41f, 0x20, 0x420, 0x121, 0x221,
  0x321, 0x22, 0x24, 0x324, 0x424, 0x25, 0x226, 0x326, 0x426, 0x227, 0x327, 0x427, 0x527, 0x28,
  0x128, 0x228, 0x428, 0x29, 0x129, 0x329, 0x529, 0x2a, 0x12a, 0x42a, 0x2b, 0x12b, 0x52b,
  0x22c, 0x32c, 0x42c, 0x52c, 0x2d, 0x12d, 0x22d, 0x42d, 0x2e, 0x12e, 0x32e, 0x42e, 0x12f,
  0x42f, 0x30, 0x230, 0x530, 0x31, 0x32, 0x232, 0x332, 0x432, 0x532, 0x133, 0x233, 0x333,
  0x235, 0x335, 0x37, 0x137, 0x38, 0x138, 0x538, 0x139, 0x439, 0x13a, 0x53a, 0x3b, 0x23b,
  0x53b, 0x13c, 0x23c, 0x3d, 0x53d
]
private def s149GenSteps_0_2 : List UInt64 := [
  0x204, 0x201010002, 0x1000704, 0x307030608, 0x306040508, 0x504010402, 0x803010401,
  0x802000301, 0x902010301, 0x301000301, 0xd01010401, 0xa02000301, 0x902010101, 0xd01010301,
  0x1102000301, 0x1102000401, 0xb02000001, 0x1402000101, 0x1203000301, 0xb00010401,
  0x1603000401, 0x1a02000301, 0x1000010401, 0xe02010201, 0x1702000301, 0x1302000101,
  0x1202010301, 0x2201010401, 0x1d02000f01, 0x1702000201, 0xe00000301, 0xe01010301,
  0x2501010401, 0x2101000401, 0x2404000401, 0x2901000301, 0x2702010001, 0x1301010401,
  0x2803000401, 0x3002000301, 0x2502010201, 0x1c02000301, 0x2100010401, 0x2501010301,
  0x3401010401, 0x3300010401, 0x3402010201, 0x3102000301, 0x1a03010301, 0x1c02000401,
  0x3404010401, 0x2005010601, 0x1d02010301, 0x1903000701, 0x3701000301, 0x1e01010301,
  0x1804000401, 0x3801000301, 0x1900010401, 0x3703000401, 0x3c02000501, 0x3d02000301,
  0x1b00010401, 0x2000000301, 0x3f02010001, 0x3802000101, 0x1d03000301, 0x3a02010601,
  0x2202010201, 0x3402000301, 0x2303010301, 0x4302010001, 0x2d03000301, 0x2e00010301,
  0x4101000401, 0x1f01010301, 0x4c01010401, 0x4901000401, 0x3c02000201, 0x3601010401,
  0x4e00000001, 0x4e00000301, 0x4f02010001, 0x2602000001, 0x5702010401, 0x5800010301,
  0x5202010301, 0x5301000301, 0x3502000201, 0x3101010401, 0x2a00000301, 0x6202010101,
  0x5600010301, 0x2b02000301, 0x5e02010401, 0x6800010301, 0x6101000401, 0x5700000301,
  0x5c03000401, 0x6b02000301, 0x6500010401, 0x6a02010201, 0x4602000401, 0x2f00000301,
  0x4501000401, 0x7402010101, 0x2f01010301, 0x7901010401, 0x5402010001, 0x7301000401,
  0x3e02000201, 0x4401010401, 0x3502000001, 0x6203000301, 0x6d03010301, 0x7d03000401,
  0x7f02000301, 0x3b03010401, 0x5404000401, 0x8201000301, 0x3b02000301, 0x8002010001,
  0x5203000301, 0x5300010301, 0x8603000301, 0x8700010301, 0x4900010401, 0x3a02000301,
  0x8b01000401, 0x4000000301, 0x4c01010301, 0x8d00010401, 0x9002010201, 0x8e02000401,
  0x9004010401, 0x4303010401, 0x4302000301, 0x9302010001, 0x8b00010401, 0x8e02000101,
  0x4203000301, 0x5002010301, 0x4c02010201, 0x4e02000301, 0x9203010301, 0x9904000e129905,
  0x599164c08, 0x54c1a1e08, 0x51e374408, 0x544223d08, 0x33d0c3a08, 0x53a099208, 0x592089008,
  0x590173908, 0x539152308, 0x3230e3808, 0x538018e08, 0x38e0d9708, 0x597035008, 0x550112008,
  0x5201d3108, 0x531254208, 0x342193408, 0x534133c08, 0x53c044e08, 0x54e141f08, 0x51f0b3608,
  0x136040b09, 0x50b141908, 0x519041308, 0x513041408, 0x314121608, 0x516121a08, 0x51a123708,
  0x537122208, 0x322090c08, 0x50c080908, 0x509081708, 0x517081508, 0x3150a0e08, 0x50e011c08,
  0x51c000109, 0x501000a08, 0x30a031108, 0x511031d08, 0x51d032508, 0x525030d08, 0x10d030809,
  0x308000408, 0x304031208, 0x312000309, 0x103001008, 0x510001b08, 0x51b003e08, 0x53e007b08,
  0x57b002f08, 0x32f007908, 0x579002e08, 0x52e004708, 0x32e007808, 0x378007408, 0x374002d08,
  0x52d004608, 0x146007108, 0x471002c08, 0x42c007008, 0x32c006f08, 0x22c006e08, 0x12c002708,
  0x527005f08, 0x25f006b08, 0x46b005c08, 0x16b002b08, 0x52b006d08, 0x56d006a08, 0x56a002a08,
  0x52a000f08, 0x30f002908, 0x529006708, 0x429002408, 0x424005708, 0x357005808, 0x558005608,
  0x556006608, 0x366006208, 0x562007d08, 0x57d007f08, 0x37f007e08, 0x47e003008, 0x430002808,
  0x428006308, 0x128006108, 0x461006908, 0x28006008, 0x30007c08, 0x7c003508, 0x535005b08,
  0x55b002608, 0x526002108, 0x521003308, 0x333008708, 0x587008908, 0x487005308, 0x453005a08,
  0x233008608, 0x586008808, 0x486005208, 0x452005908, 0x133008508, 0x185008008, 0x180003208,
  0x532008408, 0x284003b08, 0x53b009508, 0x295004308, 0x443009408, 0x43004508, 0x445007708,
  0x43b008108, 0x3b009308, 0x93009608, 0x496008b08, 0x48b008f08, 0x432008308, 0x383005408,
  0x554008208, 0x54007a08, 0x57a007308, 0x121005108, 0x151004f08, 0x126005508, 0x129006508,
  0x565006c08, 0x29006408, 0x2a006808, 0x568005d08, 0x268005e08, 0x42d007508, 0x2d007208,
  0x2e007608, 0x21d001808, 0x418004008, 0x18003f08, 0x3f004108, 0x441004b08, 0x11d004908,
  0x549008d08, 0x58d009108, 0x449004d08, 0x1d004808, 0x37008a08, 0x38008c08, 0x3d009808,
  0x1e004a08
]
private def s149GenDefs_0_4 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x304, 0x305, 0x6, 0x207, 0x208, 0x209, 0x20a, 0x0, 0x500, 0x101,
  0x201, 0x301, 0x401, 0x3, 0x103, 0x503, 0x4, 0x104, 0x404, 0x504, 0x5, 0x105, 0x405, 0x505
]
private def s149GenSteps_0_4 : List UInt64 := [
  0x204, 0x201010002, 0x1000b04, 0x30b030a08, 0x30a040908, 0x309050808, 0x308060708,
  0x706010602, 0x602000101, 0x603000401, 0xc02000301, 0x602010301, 0x10101040e0f07,
  0xf01030e02, 0xf06050e02, 0x301000301, 0x1001010401, 0xd02000301, 0x1001010301, 0x1402000301,
  0xe00000301, 0x1701010301, 0x1802000301, 0xc03010301, 0xc04010401, 0x1c00010001, 0xd09010a01,
  0x1c02010b051c05, 0x41c051b08, 0x31b060e08, 0x50e060c08, 0x30c000d08, 0x40d000108,
  0x401001108, 0x11061008, 0x510030608, 0x506031408, 0x314041808, 0x418041708, 0x306000408,
  0x304030508, 0x305000309, 0x103001308, 0x3001208, 0x105001a08, 0x5001908, 0x104001608,
  0x4001508
]
private def s149GenDefs_2_0 : List UInt64 := [
  0x400, 0x1, 0x401, 0x3
]
private def s149GenSteps_2_0 : List UInt64 := [
  0x204, 0x201010002, 0x1000404, 0x104010308, 0x503000108, 0x100000002, 0x100050003, 0x4000401
]
private def s149GenDefs_2_1 : List UInt64 := [
  0x400, 0x1, 0x300, 0x403, 0x404, 0x5, 0x206, 0x0, 0x200, 0x500, 0x101, 0x201, 0x401, 0x3,
  0x303, 0x503, 0x304, 0x105, 0x305, 0x405, 0x8, 0x208, 0x9, 0x109, 0x209, 0xa, 0x50a, 0x20b,
  0x30b, 0xc, 0x10c, 0x20c, 0x40c, 0x10d, 0xe, 0xf, 0x10f, 0x50f, 0x10
]
private def s149GenSteps_2_1 : List UInt64 := [
  0x204, 0x201010002, 0x1000704, 0x307030608, 0x605010302, 0x400000301, 0x803010401,
  0x802000301, 0x404010401, 0x902010301, 0x500000301, 0x401010401, 0x803000401, 0xa02000301,
  0xf01000301, 0xb01000401, 0x1101000301, 0x1002000201, 0x1101010401, 0xb02000001, 0xb00010401,
  0xf02000101, 0x1602010301, 0x1603000401, 0x1a02000301, 0xd02010201, 0xe02000301,
  0x1403010301, 0x1b00000401, 0x1102000101, 0x1902010301, 0xe02000201, 0xd00000301,
  0x1a02010001, 0x1f01000401, 0x1202000001, 0x1002000301, 0x1603010301, 0x1a03000401,
  0x1302010401, 0x10040011101405, 0x514051008, 0x510040508, 0x505030408, 0x3040f1108,
  0x5110f2608, 0x326161908, 0x519161a08, 0x1a22001602, 0x1a0a011602, 0x51a162708, 0x2270f1308,
  0x1131b2508, 0x1270e1609, 0x516080e09, 0x50e082108, 0x521080c08, 0x50c080908, 0x309000a08,
  0x50a001b08, 0x51b000d08, 0x50d000108, 0x101000b08, 0x50b001808, 0x40b001208, 0x112002308,
  0x123001509, 0x115000808, 0x308000308, 0x303000f08, 0xf002408, 0x30b001d08, 0x20b001c08,
  0x10d002208, 0x522001f08, 0x9001708, 0x20c002008, 0xc001e08
]
private def s149GenDefs_2_2 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x404, 0x405, 0x6, 0x207, 0x208, 0x0, 0x200, 0x500, 0x101, 0x201,
  0x301, 0x401, 0x3, 0x103, 0x503, 0x4, 0x304, 0x504, 0x105, 0x305, 0x106, 0x206
]
private def s149GenSteps_2_2 : List UInt64 := [
  0x204, 0x201010002, 0x1000904, 0x309030808, 0x308040708, 0x706010402, 0xa03010401,
  0xa02000301, 0xb02010301, 0x301000301, 0xf01010301, 0xf01010401, 0xc02000301, 0x504010401,
  0xc03000401, 0x1400000201, 0xb02010101, 0x1302000301, 0x1201000401, 0xe02010101,
  0x1501000301, 0xf02010301, 0x6010104141907, 0x1906001402, 0x14000000041405, 0x514101608,
  0x1613021002, 0x414050c08, 0x40c000608, 0x2060b1a08, 0x51a0a0f08, 0xf01020a02, 0xf03050a02,
  0x10f001008, 0x510010508, 0x505000408, 0x504000109, 0x301030a08, 0x50a031308, 0x313030b09,
  0x40b030e08, 0x20e001808, 0x518001508, 0x215000309, 0x103001208, 0x412001708, 0x3001108,
  0x101000d08
]
private def s149GenDefs_2_3 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x304, 0x405, 0x406, 0x7, 0x208, 0x209, 0x20a, 0x0, 0x200, 0x500,
  0x101, 0x201, 0x301, 0x401, 0x3, 0x103, 0x503, 0x4, 0x104, 0x404, 0x504, 0x5, 0x505, 0x106,
  0x107, 0x207, 0x307, 0x407
]
private def s149GenSteps_2_3 : List UInt64 := [
  0x204, 0x201010002, 0x1000b04, 0x30b030a08, 0x30a040908, 0x309050808, 0x807010502,
  0x502000101, 0xc03010401, 0xc02000301, 0xd02010301, 0x1000000301, 0x301000301, 0x1101010401,
  0xe02000301, 0x600000301, 0x1101010301, 0x1502000301, 0x604010401, 0x1503000401,
  0x1902000301, 0xc03010301, 0x1701000401, 0x1802010301, 0x1001000301, 0x1f01010301,
  0x1b02000201, 0x1001010401, 0x1b00000401, 0x12020109001205, 0x512010e08, 0x30e111508,
  0x1503041102, 0x515031a08, 0x11a051408, 0x315181908, 0x1906011802, 0x419041e08, 0x31e050708,
  0x507061b08, 0x51b052008, 0x520050609, 0x3060d1008, 0x1005010d02, 0x5100c0d08, 0xd0c050c03,
  0x30d000108, 0x301031108, 0x311041808, 0x118030409, 0x304030508, 0x305030c08, 0x30c000308,
  0x3001308, 0x104001708, 0x417001c08, 0x4001608, 0x101000f08, 0x410001f08, 0x107001d08
]
private def s149GenDefs_2_4 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x304, 0x305, 0x406, 0x407, 0x8, 0x209, 0x20a, 0x20b, 0x20c, 0x0,
  0x500, 0x101, 0x301, 0x401, 0x3, 0x103, 0x503, 0x4, 0x104, 0x404, 0x504, 0x5, 0x105, 0x405,
  0x505, 0x6, 0x107, 0x108, 0x208, 0xe, 0xf, 0x10f
]
private def s149GenSteps_2_4 : List UInt64 := [
  0x204, 0x201010002, 0x1000d04, 0x30d030c08, 0x30c040b08, 0x30b050a08, 0x30a060908,
  0x908010602, 0x602000101, 0x100000301, 0x603000401, 0xe02000301, 0x801000401, 0x1000010201,
  0x301000301, 0x801010301, 0x1101010401, 0xf02000301, 0x1101010301, 0x1502000301, 0x700000301,
  0x1801010301, 0x1902000301, 0xe03010301, 0x704010401, 0x1903000401, 0x1b01000401,
  0x1c02010301, 0x1002000001, 0x1202010401, 0x2200010301, 0x1d03000401, 0x2300000201,
  0x2302000301, 0x2303010301, 0x1104010401, 0x2201000401, 0x1400010401, 0x1e03010501,
  0x24020103141507, 0x150f021402, 0x1519031402, 0x1503041402, 0x11020104131807, 0x1811021302,
  0x181c031302, 0x1804051302, 0x1306000e131e05, 0x1e19041302, 0x31e1c2308, 0x230f011c02,
  0x523052108, 0x5211c1d08, 0x51d051c09, 0x31c060708, 0x507060e08, 0x50e061008, 0x510060808,
  0x308001208, 0x512010f08, 0x30f111408, 0x514032408, 0x524112208, 0x522031108, 0x311041308,
  0x513041908, 0x113031708, 0x211000108, 0x101000409, 0x304030508, 0x305000608, 0x306000308,
  0x105001b08, 0x41b001f08, 0x5001a08, 0x4001608, 0x108002008
]
private def s149GenDefs_3_0 : List UInt64 := [
  0x400, 0x1, 0x401, 0x403, 0x4
]
private def s149GenSteps_3_0 : List UInt64 := [
  0x204, 0x201010002, 0x1000504, 0x105010408, 0x504000308, 0x301050002, 0x102000105,
  0x100000002, 0x4000401
]
private def s149GenDefs_3_1 : List UInt64 := [
  0x400, 0x1, 0x300, 0x403, 0x404, 0x405, 0x6, 0x207, 0x0, 0x200, 0x500, 0x101, 0x201, 0x401,
  0x3, 0x303, 0x503, 0x4, 0x304, 0x105, 0x305, 0x106, 0x206
]
private def s149GenSteps_3_1 : List UInt64 := [
  0x204, 0x201010002, 0x1000804, 0x308030708, 0x706010302, 0x400000301, 0x903010401,
  0x902000301, 0x504010401, 0xa02010301, 0x500000301, 0x401010401, 0x602010201, 0xb02000301,
  0x903000401, 0x1001000301, 0x1100000401, 0xc01000401, 0x1301000301, 0x1502010401,
  0xb03000301, 0xe02010301, 0x1700000401, 0x1703010301, 0x1201000d0b1205, 0x412000908,
  0x409010a08, 0x40a0d0e08, 0xe04000d02, 0xe17040d02, 0x30e010508, 0x505000408, 0x504030b08,
  0x50b111708, 0x1706031102, 0x517060d08, 0xd01030602, 0xd010609, 0x506000108, 0x501000308,
  0x503001108, 0x11001308, 0x513001008, 0x413001508, 0x315000f08, 0x101000c08, 0x40c001408,
  0x106001608
]
private def s149GenDefs_3_2 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x404, 0x405, 0x406, 0x7, 0x208, 0x209, 0x0, 0x200, 0x500, 0x101,
  0x201, 0x301, 0x401, 0x3, 0x103, 0x503, 0x4, 0x304, 0x504, 0x5, 0x105, 0x305, 0x106, 0x206,
  0x306, 0x107, 0x207, 0x307
]
private def s149GenSteps_3_2 : List UInt64 := [
  0x204, 0x201010002, 0x1000a04, 0x30a030908, 0x309040808, 0x807010402, 0xb03010401,
  0xb02000301, 0xc02010301, 0x301000301, 0x1001010301, 0x1001010401, 0xd02000301, 0x604010401,
  0xc02010101, 0x702010201, 0x1402000301, 0xd03000401, 0x1800000201, 0x1301000401, 0xf02010101,
  0x1601000301, 0x1700000401, 0x1002010301, 0x6010104181b07, 0x1b06001802, 0x1903000001,
  0x1c00000301, 0x1a01000301, 0x1d02010401, 0x1500000101, 0x1500010301, 0x1403000301,
  0x1c02010301, 0x1f00000301, 0x1d01000301, 0xd00000401, 0x7000110010705, 0x507000608,
  0x506050d08, 0x50d041808, 0x518111708, 0x217141508, 0x5150f1f08, 0x51f0c1c08, 0x51c0b1008,
  0x1001020b02, 0x1003050b02, 0x110001108, 0x511010508, 0x505000408, 0x504000109, 0x301030b08,
  0x50b031408, 0x514030f08, 0x50f030c08, 0x20c001608, 0x416001a08, 0x41a001d08, 0x41d002008,
  0x220000309, 0x103001308, 0x413001908, 0x3001208, 0x101000e08, 0x107001e08
]
private def s149GenDefs_3_3 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x304, 0x405, 0x406, 0x407, 0x8, 0x209, 0x20a, 0x20b, 0x0, 0x200,
  0x500, 0x101, 0x201, 0x301, 0x401, 0x3, 0x103, 0x503, 0x4, 0x104, 0x404, 0x504, 0x5, 0x505,
  0x6, 0x106, 0x107, 0x207, 0x307, 0x208, 0xd, 0xe, 0x10e, 0x50f
]
private def s149GenSteps_3_3 : List UInt64 := [
  0x204, 0x201010002, 0x1000c04, 0x30c030b08, 0x30b040a08, 0x30a050908, 0x908010502,
  0x502000101, 0xd03010401, 0xd02000301, 0xe02010301, 0x1100000301, 0x301000301, 0x1201010401,
  0xf02000301, 0x600000301, 0x1201010301, 0x1602000301, 0x704010401, 0x802010201, 0x1a02000301,
  0xd03010301, 0x802000401, 0x1c00000401, 0x1603000401, 0x1801000401, 0x1902010301,
  0x1101000301, 0x2101010301, 0x21020104131b07, 0x1b05011302, 0x1204010001, 0xd03000401,
  0x1500010401, 0x1d02000201, 0x2000000301, 0x1301010301, 0x1901010401, 0x1d010004161f07,
  0x1f07001602, 0x1404000401, 0x2101000301, 0x1a03000301, 0x2002010301, 0x1d03000701,
  0x1002000001, 0x1000010401, 0x1302010201, 0x1402000301, 0x1d03010301, 0x2002000401,
  0x260400121d2605, 0x526131508, 0x515011208, 0x512000308, 0x5030f1608, 0x3160f1a08,
  0x51a1d2208, 0x522132008, 0x520011908, 0x519000408, 0x304000508, 0x5050f1c08, 0x51c081d08,
  0x51d071308, 0x513010608, 0x306011108, 0x511000e08, 0x50e0d0f08, 0x50f081408, 0x514072108,
  0x114080d09, 0x50d070808, 0x508010708, 0x507000108, 0x101001008, 0x510002508, 0x110002308,
  0xe002408, 0x106001e08, 0x51e001808, 0x4001708
]
private def s149GenDefs_3_4 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x304, 0x305, 0x406, 0x407, 0x408, 0x9, 0x20a, 0x20b, 0x20c, 0x20d,
  0x0
]
private def s149GenSteps_3_4 : List UInt64 := [
  0x204, 0x201010002, 0x1000e04, 0x30e030d08, 0x30d040c08, 0x30c050b08, 0x30b060a08,
  0xa09010602, 0x602000101, 0x100000301, 0x603000401, 0xf00000201, 0x101010401,
  0xf000000000f05, 0xf09050002, 0x40f010608, 0x600030102, 0x607040102, 0x206050708,
  0x708040502, 0x701050502, 0x106000908, 0x509000808, 0x508000508, 0x505000108, 0x301000308,
  0x303000408
]
private def s149GenDefs_4_0 : List UInt64 := [
  0x400, 0x1, 0x401, 0x403, 0x404, 0x5
]
private def s149GenSteps_4_0 : List UInt64 := [
  0x204, 0x201010002, 0x1000604, 0x106010508, 0x505000408, 0x403050002, 0x102000105,
  0x100000002, 0x501000308, 0x4000401
]
private def s149GenDefs_4_2 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x404, 0x405, 0x406, 0x407, 0x8, 0x209, 0x20a, 0x0, 0x200, 0x500,
  0x101, 0x201, 0x301, 0x401, 0x3, 0x103, 0x503, 0x4
]
private def s149GenSteps_4_2 : List UInt64 := [
  0x204, 0x201010002, 0x1000b04, 0x30b030a08, 0x30a040908, 0x908010402, 0x402000201,
  0xc03010401, 0xc02000301, 0xd02010301, 0x301000301, 0x1101010301, 0x1101010401, 0xe02000301,
  0x803010301, 0x704010401, 0x502010401, 0x1600000101, 0x10010108031005, 0x5100d1508,
  0x1507010d02, 0x150e020d02, 0x315000808, 0x508070e08, 0xe0c020702, 0xe0d030702, 0x408010408,
  0x404051208, 0x1211000502, 0x104010c09, 0x40c050d08, 0xd07010502, 0x40d030608, 0x406071108,
  0x1105010702, 0x30d001608, 0x10c000f08, 0x3020009131407, 0x1403001302, 0x308000c030705,
  0x507030508, 0x505010308, 0x503000108, 0x103001308
]
private def s149GenDefs_4_3 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x304, 0x405, 0x406, 0x407, 0x408, 0x9, 0x20a, 0x20b, 0x20c, 0x0,
  0x200, 0x500, 0x101, 0x201, 0x301, 0x401, 0x3, 0x103, 0x503, 0x4, 0x104, 0x404, 0x504
]
private def s149GenSteps_4_3 : List UInt64 := [
  0x204, 0x201010002, 0x1000d04, 0x30d030c08, 0x30c040b08, 0x30b050a08, 0xa09010502,
  0x502000201, 0x502000101, 0xe03010401, 0x902000301, 0xe02000301, 0x802000401, 0xf02010301,
  0x1200000301, 0x500000401, 0x301000301, 0x1301010401, 0x1002000301, 0x600000301,
  0x1301010301, 0x1702000301, 0x903010301, 0x804010401, 0x1b01010a121b05, 0x1b04041202,
  0x31b010908, 0x509000808, 0x508071008, 0x1000000702, 0x100e020702, 0x1017030702, 0x10010709,
  0x507000608, 0x506010508, 0x505011409, 0x514000108, 0x301031308, 0x513031708, 0x317000309,
  0x303000408, 0x504001208, 0x512000f08, 0x50f000e08, 0x404001a08, 0x104001908, 0x4001808,
  0x103001608, 0x3001508, 0x101001108
]
private def s149GenDefs_4_4 : List UInt64 := [
  0x400, 0x1, 0x300, 0x303, 0x304, 0x305, 0x406, 0x407, 0x408, 0x409, 0xa, 0x20b, 0x20c, 0x20d,
  0x20e
]
private def s149GenSteps_4_4 : List UInt64 := [
  0x204, 0x201010002, 0x1000f04, 0x30f030e08, 0x30e040d08, 0x30d050c08, 0x30c060b08,
  0xb0a010602, 0x602000101, 0x100000301, 0x602000201, 0xa02000401, 0x101010401,
  0x6000000010605, 0x600030102, 0x607040102, 0x506000a08, 0xa09050002, 0x10a000108,
  0x501000908, 0x509000808, 0x508000708, 0x307000308, 0x303000408, 0x304000508
]


private def tcPow : List ℕ → ℕ → List ℕ
  | _, 0 => []
  | w, k + 1 => w ++ tcPow w k

private def tcConj (w t : List ℕ) : List ℕ :=
  tcInvWord t ++ w ++ t

private def tcYNorm5 (d : ℕ) (u : List ℕ) : List ℕ :=
  tcConj u (tcPow [2] (0 * d)) ++
  tcConj u (tcPow [2] (1 * d)) ++
  tcConj u (tcPow [2] (2 * d)) ++
  tcConj u (tcPow [2] (3 * d)) ++
  tcConj u (tcPow [2] (4 * d))

private def s149BaseSpecs : List (ℕ × List ℕ) :=
  [(0, [0, 2]), (0, [0, 3]), (0, [0, 2, 2]), (0, [0, 3, 3]),
   (0, [0, 0, 2]), (0, [0, 0, 3]), (0, [0, 0, 3, 3]), (1, [0]),
   (0, [0, 3, 0, 2]), (0, [0, 3, 0, 2, 3, 0, 2]), (2, [0]),
   (0, [0, 0, 3, 0, 2]), (0, [0, 0, 3, 3, 0, 2, 2]),
   (1, [0, 0, 3, 3, 0, 2, 2])]

private def s149ShearLaws : List (List ℕ) :=
  [tcPow [0] 5, tcPow [2] 5, tcPow [4] 5,
   tcConj [2] [4] ++ tcInvWord [2],
   tcConj [0] [4] ++ tcInvWord [0, 2]] ++
  s149BaseSpecs.map (fun p ↦ if p.1 = 0 then tcPow p.2 5 else tcYNorm5 p.1 p.2)

private lemma s149BaseSpecs_all_lt4 :
    s149BaseSpecs.all (fun p ↦ p.2.all (· < 4)) = true := by
  decide +kernel

private def s149LoopB (l i : ℕ) : List ℕ :=
  tcConj (tcPow [4] l ++ [0]) (tcPow [2] i)

private lemma s149Gen_0_0_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 0 0]
      s149GenDefs_0_0 s149GenSteps_0_0 1 = true := by
  decide +kernel

private lemma s149Gen_0_2_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 0 2]
      s149GenDefs_0_2 s149GenSteps_0_2 1 = true := by
  decide +kernel

private lemma s149Gen_0_4_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 0 4]
      s149GenDefs_0_4 s149GenSteps_0_4 1 = true := by
  decide +kernel

private lemma s149Gen_2_0_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 2 0]
      s149GenDefs_2_0 s149GenSteps_2_0 1 = true := by
  decide +kernel

private lemma s149Gen_2_1_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 2 1]
      s149GenDefs_2_1 s149GenSteps_2_1 1 = true := by
  decide +kernel

private lemma s149Gen_2_2_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 2 2]
      s149GenDefs_2_2 s149GenSteps_2_2 1 = true := by
  decide +kernel

private lemma s149Gen_2_3_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 2 3]
      s149GenDefs_2_3 s149GenSteps_2_3 1 = true := by
  decide +kernel

private lemma s149Gen_2_4_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 2 4]
      s149GenDefs_2_4 s149GenSteps_2_4 1 = true := by
  decide +kernel

private lemma s149Gen_3_0_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 3 0]
      s149GenDefs_3_0 s149GenSteps_3_0 1 = true := by
  decide +kernel

private lemma s149Gen_3_1_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 3 1]
      s149GenDefs_3_1 s149GenSteps_3_1 1 = true := by
  decide +kernel

private lemma s149Gen_3_2_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 3 2]
      s149GenDefs_3_2 s149GenSteps_3_2 1 = true := by
  decide +kernel

private lemma s149Gen_3_3_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 3 3]
      s149GenDefs_3_3 s149GenSteps_3_3 1 = true := by
  decide +kernel

private lemma s149Gen_3_4_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 3 4]
      s149GenDefs_3_4 s149GenSteps_3_4 1 = true := by
  decide +kernel

private lemma s149Gen_4_0_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 4 0]
      s149GenDefs_4_0 s149GenSteps_4_0 1 = true := by
  decide +kernel

private lemma s149Gen_4_2_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 4 2]
      s149GenDefs_4_2 s149GenSteps_4_2 1 = true := by
  decide +kernel

private lemma s149Gen_4_3_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 4 3]
      s149GenDefs_4_3 s149GenSteps_4_3 1 = true := by
  decide +kernel

private lemma s149Gen_4_4_ok :
    checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB 4 4]
      s149GenDefs_4_4 s149GenSteps_4_4 1 = true := by
  decide +kernel

private lemma tcEvalWord_tcPow {G : Type*} [Group G] (g : ℕ → G) (w : List ℕ) :
    ∀ k : ℕ, tcEvalWord g (tcPow w k) = (tcEvalWord g w) ^ k
  | 0 => by simp [tcPow, tcEvalWord]
  | k + 1 => by rw [tcPow, tcEvalWord_append, tcEvalWord_tcPow g w k, pow_succ']

private lemma tcEvalWord_tcConj {G : Type*} [Group G] (g : ℕ → G) (w t : List ℕ) :
    tcEvalWord g (tcConj w t) = (tcEvalWord g t)⁻¹ * tcEvalWord g w * tcEvalWord g t := by
  dsimp [tcConj]
  rw [tcEvalWord_append, tcEvalWord_append, tcEvalWord_inv]

/-- **`S149` §3 (`DIRECTNORMS.md` lines 163–173) Kernel-Certified `17` Stride Generations:**
In any group `E` containing `x, y, s : E` such that `s ^ 5 = 1`, `s⁻¹ * y * s = y`,
`s⁻¹ * x * s = x * y`, and every element of `⟨x, y⟩` has fifth power `1`, for every `l, i : ZMod 5`
with `l ≠ 1` and `(l, i) ∉ {(0, 1), (0, 3), (4, 1)}` (`17` pairs),
`⟨s * x, (zpow5 y i)⁻¹ * (zpow5 s l * x) * zpow5 y i⟩ = ⟨x, y, s⟩`. -/
theorem s149_seventeen_stride_generations {E : Type*} [Group E]
    (x y s : E) (hs5 : s ^ 5 = 1) (hsy : s⁻¹ * y * s = y) (hsx : s⁻¹ * x * s = x * y)
    (hbase5 : ∀ w ∈ Subgroup.closure ({x, y} : Set E), w ^ 5 = 1)
    (l i : ZMod 5) (hl1 : l ≠ 1)
    (hnot_skip : ¬ ((l = 0 ∧ (i = 1 ∨ i = 3)) ∨ (l = 4 ∧ i = 1))) :
    Subgroup.closure ({s * x, (zpow5 y i)⁻¹ * (zpow5 s l * x) * zpow5 y i} : Set E) =
      Subgroup.closure ({x, y, s} : Set E) := by
  let B := Subgroup.closure ({x, y} : Set E)
  have hxB : x ∈ B := Subgroup.subset_closure (Set.mem_insert x {y})
  have hyB : y ∈ B := Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hx5 : x ^ 5 = 1 := hbase5 x hxB
  have hy5 : y ^ 5 = 1 := hbase5 y hyB
  let g : ℕ → E
    | 0 => x
    | 1 => y
    | 2 => s
    | _ => 1
  have hmem_B_of_lt4 : ∀ u : List ℕ, u.all (· < 4) = true → tcEvalWord g u ∈ B := by
    intro u
    induction u with
    | nil => intro _; exact B.one_mem
    | cons c cs ih =>
        intro hall
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        have hcB : tcEvalLet g c ∈ B := by
          rcases hall with ⟨hclt, _⟩
          interval_cases c
          · exact hxB
          · exact B.inv_mem hxB
          · exact hyB
          · exact B.inv_mem hyB
        exact B.mul_mem hcB (ih hall.2)
  have hlaws : ∀ w ∈ s149ShearLaws, tcEvalWord g w = 1 := by
    intro w hw
    dsimp [s149ShearLaws] at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | hspec
    · simpa [tcPow, tcEvalWord, tcEvalLet, g, pow_succ, pow_zero, mul_assoc] using hx5
    · simpa [tcPow, tcEvalWord, tcEvalLet, g, pow_succ, pow_zero, mul_assoc] using hy5
    · simpa [tcPow, tcEvalWord, tcEvalLet, g, pow_succ, pow_zero, mul_assoc] using hs5
    · dsimp [tcConj, tcInvWord, tcInvLet, tcEvalWord, tcEvalLet, g]
      calc s⁻¹ * (y * (s * (y⁻¹ * 1))) = (s⁻¹ * y * s) * y⁻¹ := by group
        _ = 1 := by rw [hsy]; group
    · dsimp [tcConj, tcInvWord, tcInvLet, tcEvalWord, tcEvalLet, g]
      calc s⁻¹ * (x * (s * (y⁻¹ * (x⁻¹ * 1)))) = (s⁻¹ * x * s) * (x * y)⁻¹ := by group
        _ = 1 := by rw [hsx]; group
    · rcases List.mem_map.mp hspec with ⟨p, hp_mem, rfl⟩
      have hall := (List.all_eq_true.mp s149BaseSpecs_all_lt4) p hp_mem
      have huB : tcEvalWord g p.2 ∈ B := hmem_B_of_lt4 p.2 hall
      by_cases hp0 : p.1 = 0
      · simp only [hp0, ↓reduceIte]
        rw [tcEvalWord_tcPow]
        exact hbase5 _ huB
      · simp only [hp0, ↓reduceIte]
        set z := tcEvalWord g p.2
        set Y := y ^ p.1
        have hYB : Y ∈ B := B.pow_mem hyB p.1
        have hy_single : tcEvalWord g [2] = y := by simp [tcEvalWord, tcEvalLet, g]
        dsimp [tcYNorm5]
        simp only [tcEvalWord_append, tcEvalWord_tcConj, tcEvalWord_tcPow, hy_single, mul_assoc]
        have h0 : y ^ (0 * p.1) = 1 := by simp
        have h1 : y ^ (1 * p.1) = Y := by dsimp [Y]; rw [one_mul]
        have h2 : y ^ (2 * p.1) = Y ^ 2 := by dsimp [Y]; rw [← pow_mul, mul_comm]
        have h3 : y ^ (3 * p.1) = Y ^ 3 := by dsimp [Y]; rw [← pow_mul, mul_comm]
        have h4 : y ^ (4 * p.1) = Y ^ 4 := by dsimp [Y]; rw [← pow_mul, mul_comm]
        rw [h0, h1, h2, h3, h4]
        have hfold :
            1⁻¹ * (z * (1 * (Y⁻¹ * (z * (Y * ((Y ^ 2)⁻¹ * (z * (Y ^ 2 *
              ((Y ^ 3)⁻¹ * (z * (Y ^ 3 * ((Y ^ 4)⁻¹ * (z * Y ^ 4))))))))))))) =
              (z * Y⁻¹) ^ 5 * Y ^ 5 := by
          simp only [pow_succ, pow_zero, one_mul]; group
        rw [hfold, hbase5 (z * Y⁻¹) (B.mul_mem huB (B.inv_mem hYB)), hbase5 Y hYB, one_mul]
  let H := Subgroup.closure ({s * x, (zpow5 y i)⁻¹ * (zpow5 s l * x) * zpow5 y i} : Set E)
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro z hz
    let C := Subgroup.closure ({x, y, s} : Set E)
    have hxC : x ∈ C := Subgroup.subset_closure (Set.mem_insert x _)
    have hyC : y ∈ C := Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert y _))
    have hsC : s ∈ C := Subgroup.subset_closure
      (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton s)))
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact C.mul_mem hsC hxC
    · rw [Set.mem_singleton_iff.mp hz]
      exact C.mul_mem (C.mul_mem (C.inv_mem (C.pow_mem hyC i.val))
        (C.mul_mem (C.pow_mem hsC l.val) hxC)) (C.pow_mem hyC i.val)
  · have hM_eq : Subgroup.closure {z : E | ∃ c < 3, z = g c} =
        Subgroup.closure ({x, y, s} : Set E) := by
      apply le_antisymm <;> rw [Subgroup.closure_le]
      · rintro _ ⟨c, hc, rfl⟩
        interval_cases c
        · exact Subgroup.subset_closure (Set.mem_insert x _)
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert y _))
        · exact Subgroup.subset_closure
            (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton s)))
      · intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Subgroup.subset_closure ⟨0, by omega, rfl⟩
        · rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact Subgroup.subset_closure ⟨1, by omega, rfl⟩
          · rw [Set.mem_singleton_iff.mp hz]
            exact Subgroup.subset_closure ⟨2, by omega, rfl⟩
    rw [← hM_eq]
    have hloops : ∀ w ∈ ([[4, 0], s149LoopB l.val i.val] : List (List ℕ)),
        tcEvalWord g w ∈ H := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hev : tcEvalWord g [4, 0] = s * x := by simp [tcEvalWord, tcEvalLet, g]
        rw [hev]; exact Subgroup.subset_closure (Set.mem_insert _ _)
      · have hev : tcEvalWord g (s149LoopB l.val i.val) =
            (zpow5 y i)⁻¹ * (zpow5 s l * x) * zpow5 y i := by
          dsimp [s149LoopB, zpow5]
          rw [tcEvalWord_tcConj, tcEvalWord_append, tcEvalWord_tcPow, tcEvalWord_tcPow]
          simp [tcEvalWord, tcEvalLet, g]
        rw [hev]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have c00 := s149Gen_0_0_ok; have c02 := s149Gen_0_2_ok; have c04 := s149Gen_0_4_ok
    have c20 := s149Gen_2_0_ok; have c21 := s149Gen_2_1_ok; have c22 := s149Gen_2_2_ok
    have c23 := s149Gen_2_3_ok; have c24 := s149Gen_2_4_ok; have c30 := s149Gen_3_0_ok
    have c31 := s149Gen_3_1_ok; have c32 := s149Gen_3_2_ok; have c33 := s149Gen_3_3_ok
    have c34 := s149Gen_3_4_ok; have c40 := s149Gen_4_0_ok; have c42 := s149Gen_4_2_ok
    have c43 := s149Gen_4_3_ok; have c44 := s149Gen_4_4_ok
    have hrun : ∀ (defs steps : List UInt64),
        checkTCCert 3 s149ShearLaws [[4, 0], s149LoopB l.val i.val] defs steps 1 = true →
        Subgroup.closure {z : E | ∃ c < 3, z = g c} ≤ H := fun defs steps hok ↦
      (tc_certifying_coset_bound 3 g H s149ShearLaws [[4, 0], s149LoopB l.val i.val]
        defs steps 1 hok hlaws hloops).2 rfl
    fin_cases l <;> fin_cases i
    · exact hrun _ _ c00
    · exfalso; exact hnot_skip (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact hrun _ _ c02
    · exfalso; exact hnot_skip (Or.inl ⟨rfl, Or.inr rfl⟩)
    · exact hrun _ _ c04
    · exfalso; exact hl1 rfl
    · exfalso; exact hl1 rfl
    · exfalso; exact hl1 rfl
    · exfalso; exact hl1 rfl
    · exfalso; exact hl1 rfl
    · exact hrun _ _ c20
    · exact hrun _ _ c21
    · exact hrun _ _ c22
    · exact hrun _ _ c23
    · exact hrun _ _ c24
    · exact hrun _ _ c30
    · exact hrun _ _ c31
    · exact hrun _ _ c32
    · exact hrun _ _ c33
    · exact hrun _ _ c34
    · exact hrun _ _ c40
    · exfalso; exact hnot_skip (Or.inr ⟨rfl, rfl⟩)
    · exact hrun _ _ c42
    · exact hrun _ _ c43
    · exact hrun _ _ c44

/-- The `126` labels of `S149` §3 (`none` for `y`, `some (k, r, t)` for `P_{k, r, t}`). -/
abbrev S149Label : Type := Option (ZMod 5 × ZMod 5 × ZMod 5)

/-- Evaluation of an `S149` §3 label in `Burnside25` (`DIRECTNORMS.md` eq. 110). -/
def s149EvalLabel : S149Label → Burnside25
  | none => b25B
  | some (k, r, t) =>
      if k = 0 then
        (zpow5 b25B t)⁻¹ * s149Factor b25A b25B (-r) * zpow5 b25B t
      else
        (zpow5 b25B t)⁻¹ * s149Norm b25A b25B (k - r) k * zpow5 b25B t

/-- The three omitted relative `(l / k, (v - t) / k)` stride pairs `{(0, 1), (0, 3), (4, 1)}`. -/
def s149SkipStride (j i : ZMod 5) : Bool :=
  (j == 0 && (i == 1 || i == 3)) || (j == 4 && i == 1)

/-- Symmetric predicate identifying the `250` omitted unordered pairs of `S149` §3. -/
def s149OmittedPair : S149Label → S149Label → Bool
  | none, _ => false
  | _, none => false
  | some (k, r, t), some (l, u, v) =>
      if k == 0 then
        if l == 0 then false
        else (l != k) && (r == u) && s149SkipStride (k * l⁻¹) ((t - v) * l⁻¹)
      else
        (k != l) && (u == r) && s149SkipStride (l * k⁻¹) ((v - t) * k⁻¹)

/-- Canonical list of all `126` `S149` §3 labels. -/
def s149All126Labels : List S149Label :=
  let z5 : List (ZMod 5) := [0, 1, 2, 3, 4]
  none :: (z5.flatMap fun k ↦ z5.flatMap fun r ↦ z5.map fun t ↦ some (k, r, t))

private lemma s149OmittedPair_symm (L₁ L₂ : S149Label) :
    s149OmittedPair L₁ L₂ = s149OmittedPair L₂ L₁ := by
  cases L₁ with
  | none => cases L₂ <;> rfl
  | some p₁ =>
      cases L₂ with
      | none => rfl
      | some p₂ =>
          rcases p₁ with ⟨k, r, t⟩
          rcases p₂ with ⟨l, u, v⟩
          revert k r t l u v
          decide +kernel

private lemma s149EvalLabel_inl_eq (k r t : ZMod 5) :
    B25ShearExt.inl (s149EvalLabel (some (k, r, t))) =
      (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹ *
        (if k = 0 then B25ShearExt.x else (zpow5 B25ShearExt.s k * B25ShearExt.x) ^ 5) *
        (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t) := by
  have hy5 : b25B ^ 5 = 1 := burnside25_exponent_five b25B
  have hfac : ∀ m : ZMod 5,
      (zpow5 B25ShearExt.s r)⁻¹ * B25ShearExt.inl (s149Factor b25A b25B m) *
        zpow5 B25ShearExt.s r = B25ShearExt.inl (s149Factor b25A b25B (m - r)) := by
    intro m
    dsimp [s149Factor]
    rw [map_mul, map_inv]
    change (zpow5 B25ShearExt.s r)⁻¹ *
        (B25ShearExt.x * (B25ShearExt.inl (zpow5 b25B m))⁻¹) * zpow5 B25ShearExt.s r = _
    rw [← B25ShearExt.zpow5_inl_eq]
    change (zpow5 B25ShearExt.s r)⁻¹ * (B25ShearExt.x * (zpow5 B25ShearExt.y m)⁻¹) *
        zpow5 B25ShearExt.s r = _
    have h1 : (zpow5 B25ShearExt.s r)⁻¹ * (B25ShearExt.x * (zpow5 B25ShearExt.y m)⁻¹) *
        zpow5 B25ShearExt.s r =
        ((zpow5 B25ShearExt.s r)⁻¹ * B25ShearExt.x * zpow5 B25ShearExt.s r) *
          ((zpow5 B25ShearExt.s r)⁻¹ * zpow5 B25ShearExt.y m * zpow5 B25ShearExt.s r)⁻¹ := by
      group
    rw [h1, B25ShearExt.conj_zpow5_s_x]
    have hcy : (zpow5 B25ShearExt.s r)⁻¹ * zpow5 B25ShearExt.y m * zpow5 B25ShearExt.s r =
        zpow5 B25ShearExt.y m := by
      have hceq : zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y m =
          zpow5 B25ShearExt.y m * zpow5 B25ShearExt.s r :=
        ((B25ShearExt.comm_s_y.pow_right m.val).pow_left r.val).eq
      calc (zpow5 B25ShearExt.s r)⁻¹ * zpow5 B25ShearExt.y m * zpow5 B25ShearExt.s r
          = (zpow5 B25ShearExt.s r)⁻¹ * (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y m) := by
              rw [hceq]; group
        _ = zpow5 B25ShearExt.y m := by group
    rw [hcy, mul_assoc, zpow5_inv B25ShearExt.y_pow_five m, ← zpow5_add B25ShearExt.y_pow_five]
    dsimp [B25ShearExt.x, B25ShearExt.y]
    rw [B25ShearExt.zpow5_inl_eq, ← map_mul]
    congr 2
    have heq : r + -m = -(m - r) := by ring
    rw [heq, zpow5_neg hy5 (m - r)]; rfl
  by_cases hk0 : k = 0
  · subst hk0
    simp only [s149EvalLabel, ↓reduceIte, map_mul, map_inv, ← B25ShearExt.zpow5_inl_eq]
    have h0 : B25ShearExt.x = B25ShearExt.inl (s149Factor b25A b25B 0) := by
      dsimp [B25ShearExt.x, s149Factor]; simp
    have hsub : (0 : ZMod 5) - r = -r := by ring
    calc (zpow5 B25ShearExt.y t)⁻¹ * B25ShearExt.inl (s149Factor b25A b25B (-r)) *
          zpow5 B25ShearExt.y t
        = (zpow5 B25ShearExt.y t)⁻¹ *
            ((zpow5 B25ShearExt.s r)⁻¹ * B25ShearExt.x * zpow5 B25ShearExt.s r) *
            zpow5 B25ShearExt.y t := by rw [h0, hfac 0, hsub]
      _ = (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹ * B25ShearExt.x *
            (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t) := by group
  · simp only [s149EvalLabel, hk0, ↓reduceIte, B25ShearExt.root_pow_five_eq_norm]
    have hnorm : (zpow5 B25ShearExt.s r)⁻¹ * B25ShearExt.inl (s149Norm b25A b25B k k) *
        zpow5 B25ShearExt.s r = B25ShearExt.inl (s149Norm b25A b25B (k - r) k) := by
      dsimp [s149Norm]
      simp only [map_mul]
      have h5 : ∀ a b c d e g : B25ShearExt,
          g⁻¹ * (a * b * c * d * e) * g =
            (g⁻¹ * a * g) * (g⁻¹ * b * g) * (g⁻¹ * c * g) * (g⁻¹ * d * g) * (g⁻¹ * e * g) := by
        intros; group
      rw [h5, hfac k, hfac (k + k), hfac (k + 2 * k), hfac (k + 3 * k), hfac (k + 4 * k)]
      have e1 : k + k - r = k - r + k := by ring
      have e2 : k + 2 * k - r = k - r + 2 * k := by ring
      have e3 : k + 3 * k - r = k - r + 3 * k := by ring
      have e4 : k + 4 * k - r = k - r + 4 * k := by ring
      rw [e1, e2, e3, e4]
    rw [map_mul, map_mul, map_inv, ← B25ShearExt.zpow5_inl_eq, ← hnorm]
    dsimp [B25ShearExt.y]
    group

private lemma s149_y_partner_norm_imp_finite (mps : MixedPartnerSystem Burnside25)
    (k : ZMod 5) (hk : k ≠ 0)
    (hyP : b25B ∈ mps.F (s149Norm b25A b25B k k)) :
    Finite Burnside25 := by
  set P := s149Norm b25A b25B k k
  set a := zpow5 B25ShearExt.s k * B25ShearExt.x
  have ha5 : a ^ 5 = B25ShearExt.inl P := B25ShearExt.root_pow_five_eq_norm k
  have haP : B25ShearExt.baseConj a P = P := by
    apply B25ShearExt.inl_injective
    rw [B25ShearExt.inl_baseConj, ← ha5]
    simp only [pow_succ, pow_zero, one_mul]; group
  have hay : B25ShearExt.baseConj a b25B = b25A⁻¹ * b25B * b25A := by
    apply B25ShearExt.inl_injective
    rw [B25ShearExt.inl_baseConj]
    dsimp [a, B25ShearExt.x]
    have hcy : (zpow5 B25ShearExt.s k)⁻¹ * B25ShearExt.inl b25B * zpow5 B25ShearExt.s k =
        B25ShearExt.inl b25B := B25ShearExt.conj_zpow5_s_y k
    calc (zpow5 B25ShearExt.s k * B25ShearExt.inl b25A)⁻¹ * B25ShearExt.inl b25B *
          (zpow5 B25ShearExt.s k * B25ShearExt.inl b25A)
        = (B25ShearExt.inl b25A)⁻¹ *
            ((zpow5 B25ShearExt.s k)⁻¹ * B25ShearExt.inl b25B * zpow5 B25ShearExt.s k) *
            B25ShearExt.inl b25A := by group
      _ = B25ShearExt.inl (b25A⁻¹ * b25B * b25A) := by rw [hcy]; simp [map_mul, map_inv]
  have hyx_P : b25A⁻¹ * b25B * b25A ∈ mps.F P := by
    have hc := (partner_congr_aut mps.toPartnerSystem (B25ShearExt.baseConj a) b25B P).mpr hyP
    rwa [haP, hay] at hc
  let S := Subgroup.closure ({b25B, b25A} : Set Burnside25)
  have hS_top : S = ⊤ := by dsimp [S]; rw [Set.pair_comm]; exact burnside25_closure_ab
  let isoS : ↥S ≃* Burnside25 := (MulEquiv.subgroupCongr hS_top).trans Subgroup.topEquiv
  let KS : Subgroup Burnside25 := (finiteResidual ↥S).map S.subtype
  have : (finiteResidual ↥S).FiniteIndex := mps.fi b25B b25A
  have hKS_fi : KS.FiniteIndex := by
    have hQ : Finite (↥S ⧸ finiteResidual ↥S) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
    let fQ : (↥S ⧸ finiteResidual ↥S) → Burnside25 ⧸ KS :=
      Quotient.lift (fun w ↦ QuotientGroup.mk w.1) (fun w1 w2 h12 ↦ by
        apply Quotient.sound
        exact QuotientGroup.leftRel_apply.mpr
          ⟨w1⁻¹ * w2, QuotientGroup.leftRel_apply.mp h12, rfl⟩)
    have hsurj : Function.Surjective fQ := by
      intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨QuotientGroup.mk (isoS.symm g), ?_⟩
      change QuotientGroup.mk (isoS.symm g).1 = QuotientGroup.mk g
      have hv' : (isoS.symm g).1 = g := congrArg id (isoS.apply_symm_apply g)
      rw [hv']
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective fQ hsurj)
  have : KS.FiniteIndex := hKS_fi
  have hle : KS ≤ Subgroup.centralizer ({P} : Set Burnside25) := by
    rintro _ ⟨k0, hk0, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_
    rw [Set.mem_singleton_iff.mp hw]
    exact (mps.adj_cent P b25B b25A hyP hyx_P k0 hk0).eq
  have hP_fc : P ∈ fcCenter Burnside25 := Subgroup.finiteIndex_of_le hle
  exact s149_norm_fc_imp_finite burnside25_exponent_five b25A b25B burnside25_closure_ab
    k k hk hP_fc

private lemma s149_xy_in_FP_imp_finite (mps : MixedPartnerSystem Burnside25)
    (P : Burnside25) (hP_norm : ∃ k : ZMod 5, k ≠ 0 ∧ P = s149Norm b25A b25B k k)
    (hyP : b25B ∈ mps.F P) :
    Finite Burnside25 := by
  rcases hP_norm with ⟨k, hk, rfl⟩
  exact s149_y_partner_norm_imp_finite mps k hk hyP

/-- **`S149` §3 (`DIRECTNORMS.md` lines 108–174) `126`-Label Array `7,625` Covered Pairs Theorem
(`0` HWW in both directions):**
1. `s149All126Labels` has length `126`, and among its `7,875` unordered distinct pairs, `7,625` are
   covered (`s149OmittedPair = false`) and `250` are omitted (`s149OmittedPair = true`).
2. Under `mps : MixedPartnerSystem Burnside25`, for **every** distinct covered pair `L₁ ≠ L₂` with
   `s149OmittedPair L₁ L₂ = false`,
   `s149EvalLabel L₂ ∈ mps.F (s149EvalLabel L₁) ↔ Finite Burnside25`. -/
theorem s149_array126_covered_pair_finite_iff :
    s149All126Labels.length = 126 ∧
    (let pairs := (List.range s149All126Labels.length).flatMap fun j ↦
        (List.range j).map fun i ↦ (s149All126Labels[i]!, s149All126Labels[j]!)
     (pairs.filter fun p ↦ !s149OmittedPair p.1 p.2).length = 7625 ∧
     (pairs.filter fun p ↦ s149OmittedPair p.1 p.2).length = 250) ∧
    (∀ (mps : MixedPartnerSystem Burnside25) (L₁ L₂ : S149Label),
      L₁ ≠ L₂ → s149OmittedPair L₁ L₂ = false →
      (s149EvalLabel L₂ ∈ mps.F (s149EvalLabel L₁) ↔ Finite Burnside25)) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  intro mps L₁ L₂ hne hcov
  constructor
  · intro hpart
    have hy5 : b25B ^ 5 = 1 := burnside25_exponent_five b25B
    have hconj_part : ∀ (g : B25ShearExt) (u₁ u₂ : Burnside25),
        u₂ ∈ mps.F u₁ → B25ShearExt.baseConj g u₂ ∈ mps.F (B25ShearExt.baseConj g u₁) :=
      fun g u₁ u₂ h ↦ (partner_congr_aut mps.toPartnerSystem (B25ShearExt.baseConj g) u₂ u₁).mpr h
    have hlabel_shift : ∀ (k r t : ZMod 5),
        B25ShearExt.baseConj (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹
          (s149EvalLabel (some (k, r, t))) =
          (if k = 0 then b25A else s149Norm b25A b25B k k) := by
      intro k r t
      apply B25ShearExt.inl_injective
      rw [B25ShearExt.inl_baseConj, inv_inv, s149EvalLabel_inl_eq]
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte, B25ShearExt.x]; group
      · simp only [hk0, ↓reduceIte, B25ShearExt.root_pow_five_eq_norm]; group
    have hy_shift : ∀ (r t : ZMod 5),
        B25ShearExt.baseConj (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹ b25B = b25B := by
      intro r t
      apply B25ShearExt.inl_injective
      rw [B25ShearExt.inl_baseConj, inv_inv]
      change (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t) * B25ShearExt.y *
          (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹ = B25ShearExt.y
      have hc1 : Commute (zpow5 B25ShearExt.s r) B25ShearExt.y :=
        B25ShearExt.comm_s_y.pow_left r.val
      have hc2 : Commute (zpow5 B25ShearExt.y t) B25ShearExt.y :=
        (Commute.refl B25ShearExt.y).pow_left t.val
      rw [(hc1.mul_left hc2).eq]; group
    -- Handle `none` (`y`) cases first.
    cases L₁ with
    | none =>
        cases L₂ with
        | none => exact (hne rfl).elim
        | some p₂ =>
            rcases p₂ with ⟨k, r, t⟩
            have hsym := (partner_symm_loc mps.toPartnerSystem _ _).mp hpart
            have hsh := hconj_part (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹ _ _ hsym
            rw [show s149EvalLabel none = b25B from rfl, hlabel_shift, hy_shift] at hsh
            by_cases hk0 : k = 0
            · simp only [hk0, ↓reduceIte] at hsh
              have hfin := (mps.mem_F b25A b25B).mp hsh
              rw [burnside25_closure_ab] at hfin
              exact @Finite.of_equiv _ _ hfin Subgroup.topEquiv.toEquiv
            · simp only [hk0, ↓reduceIte] at hsh
              exact s149_y_partner_norm_imp_finite mps k hk0 hsh
    | some p₁ =>
        cases L₂ with
        | none =>
            rcases p₁ with ⟨k, r, t⟩
            have hsh := hconj_part (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹ _ _ hpart
            rw [show s149EvalLabel none = b25B from rfl, hlabel_shift, hy_shift] at hsh
            by_cases hk0 : k = 0
            · simp only [hk0, ↓reduceIte] at hsh
              have hfin := (mps.mem_F b25A b25B).mp hsh
              rw [burnside25_closure_ab] at hfin
              exact @Finite.of_equiv _ _ hfin Subgroup.topEquiv.toEquiv
            · simp only [hk0, ↓reduceIte] at hsh
              exact s149_y_partner_norm_imp_finite mps k hk0 hsh
        | some p₂ =>
            -- Helper for `(k, r, t)` vs `(l, u, v)` assuming `k ≠ 0 ∨ l = 0`.
            have hmain : ∀ (k r t l u v : ZMod 5),
                (k, r, t) ≠ (l, u, v) →
                (k = 0 → l = 0) →
                s149OmittedPair (some (k, r, t)) (some (l, u, v)) = false →
                s149EvalLabel (some (l, u, v)) ∈ mps.F (s149EvalLabel (some (k, r, t))) →
                Finite Burnside25 := by
              intro k r t l u v hne_tup hk0_imp hcov_tup hp_tup
              set g₀ := (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹
              set P₁ : Burnside25 := if k = 0 then b25A else s149Norm b25A b25B k k
              set Q₂ : Burnside25 := B25ShearExt.baseConj g₀ (s149EvalLabel (some (l, u, v)))
              have hQ_in_FP : Q₂ ∈ mps.F P₁ := by
                have h1 := hconj_part g₀ _ _ hp_tup
                rwa [hlabel_shift] at h1
              have htheta_P₁ : B25ShearExt.theta0 P₁ = P₁⁻¹ := by
                apply B25ShearExt.inl_injective
                rw [← B25ShearExt.theta_inl, map_inv]
                by_cases hk0 : k = 0
                · simp only [P₁, hk0, ↓reduceIte]
                  exact B25ShearExt.theta_x
                · simp only [P₁, hk0, ↓reduceIte, ← B25ShearExt.root_pow_five_eq_norm,
                    map_pow, B25ShearExt.theta_root, inv_pow]
              set p : ZMod 5 := t - v
              set q : ZMod 5 := v - t + (u - r)
              set b_ext : B25ShearExt :=
                zpow5 B25ShearExt.y p * zpow5 B25ShearExt.s l * B25ShearExt.x *
                  zpow5 B25ShearExt.y q
              have hQ₂_inl : B25ShearExt.inl Q₂ = if l = 0 then b_ext else b_ext ^ 5 := by
                dsimp [Q₂, g₀]
                rw [B25ShearExt.inl_baseConj, inv_inv, s149EvalLabel_inl_eq]
                have hconj_root : ∀ R : B25ShearExt,
                    (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t) *
                      ((zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v)⁻¹ * R *
                        (zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v)) *
                      (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹ =
                    zpow5 B25ShearExt.y p *
                      ((zpow5 B25ShearExt.s (u - r))⁻¹ * R * zpow5 B25ShearExt.s (u - r)) *
                      zpow5 B25ShearExt.y (-p) := by
                  intro R
                  have hcs1 : Commute (zpow5 B25ShearExt.s r) (zpow5 B25ShearExt.y t) :=
                    (B25ShearExt.comm_s_y.pow_right t.val).pow_left r.val
                  have hcs2 : Commute (zpow5 B25ShearExt.s r) (zpow5 B25ShearExt.y (-v)) :=
                    (B25ShearExt.comm_s_y.pow_right (-v).val).pow_left r.val
                  have hcs3 : Commute (zpow5 B25ShearExt.s (-u)) (zpow5 B25ShearExt.y p) :=
                    (B25ShearExt.comm_s_y.pow_right p.val).pow_left (-u).val
                  have hleft : (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t) *
                      (zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v)⁻¹ =
                      zpow5 B25ShearExt.y p * (zpow5 B25ShearExt.s (u - r))⁻¹ := by
                    rw [mul_inv_rev, zpow5_inv B25ShearExt.y_pow_five v,
                      zpow5_inv B25ShearExt.s_pow_five u]
                    calc zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t *
                          (zpow5 B25ShearExt.y (-v) * zpow5 B25ShearExt.s (-u))
                        = zpow5 B25ShearExt.s r *
                            (zpow5 B25ShearExt.y t * zpow5 B25ShearExt.y (-v)) *
                            zpow5 B25ShearExt.s (-u) := by group
                      _ = zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y p *
                            zpow5 B25ShearExt.s (-u) := by
                            rw [← zpow5_add B25ShearExt.y_pow_five]
                            have htp : t + -v = p := by dsimp [p]; ring
                            rw [htp]
                      _ = zpow5 B25ShearExt.y p *
                            (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.s (-u)) := by
                            have hceq : zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y p =
                                zpow5 B25ShearExt.y p * zpow5 B25ShearExt.s r :=
                              ((B25ShearExt.comm_s_y.pow_right p.val).pow_left r.val).eq
                            rw [hceq, mul_assoc]
                      _ = zpow5 B25ShearExt.y p * (zpow5 B25ShearExt.s (u - r))⁻¹ := by
                            rw [← zpow5_add B25ShearExt.s_pow_five,
                              zpow5_inv B25ShearExt.s_pow_five]
                            have heq : r + -u = -(u - r) := by ring
                            rw [heq]
                  have hright : (zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v) *
                      (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹ =
                      zpow5 B25ShearExt.s (u - r) * zpow5 B25ShearExt.y (-p) := by
                    have hi := congrArg Inv.inv hleft
                    simpa [mul_inv_rev, zpow5_inv B25ShearExt.y_pow_five p] using hi
                  calc (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t) *
                        ((zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v)⁻¹ * R *
                          (zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v)) *
                        (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹
                      = ((zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t) *
                          (zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v)⁻¹) * R *
                        ((zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v) *
                          (zpow5 B25ShearExt.s r * zpow5 B25ShearExt.y t)⁻¹) := by group
                    _ = zpow5 B25ShearExt.y p *
                          ((zpow5 B25ShearExt.s (u - r))⁻¹ * R * zpow5 B25ShearExt.s (u - r)) *
                          zpow5 B25ShearExt.y (-p) := by rw [hleft, hright]; group
                have hcore : zpow5 B25ShearExt.y p *
                    ((zpow5 B25ShearExt.s (u - r))⁻¹ *
                      (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                      zpow5 B25ShearExt.s (u - r)) *
                    zpow5 B25ShearExt.y (-p) = b_ext := by
                  have hcs_sl : Commute (zpow5 B25ShearExt.s (u - r))⁻¹ (zpow5 B25ShearExt.s l) :=
                    ((Commute.refl B25ShearExt.s).pow_pow (u - r).val l.val).inv_left
                  have h1 : (zpow5 B25ShearExt.s (u - r))⁻¹ *
                      (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                      zpow5 B25ShearExt.s (u - r) =
                      zpow5 B25ShearExt.s l *
                        ((zpow5 B25ShearExt.s (u - r))⁻¹ * B25ShearExt.x *
                          zpow5 B25ShearExt.s (u - r)) := by
                    calc (zpow5 B25ShearExt.s (u - r))⁻¹ *
                          (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                          zpow5 B25ShearExt.s (u - r)
                        = ((zpow5 B25ShearExt.s (u - r))⁻¹ * zpow5 B25ShearExt.s l) *
                            B25ShearExt.x * zpow5 B25ShearExt.s (u - r) := by group
                      _ = zpow5 B25ShearExt.s l *
                            ((zpow5 B25ShearExt.s (u - r))⁻¹ * B25ShearExt.x *
                              zpow5 B25ShearExt.s (u - r)) := by rw [hcs_sl.eq]; group
                  rw [h1, B25ShearExt.conj_zpow5_s_x]
                  dsimp [b_ext]
                  have hq_eq : (u - r) + -p = q := by dsimp [p, q]; ring
                  calc zpow5 B25ShearExt.y p *
                        (zpow5 B25ShearExt.s l * (B25ShearExt.x * zpow5 B25ShearExt.y (u - r))) *
                        zpow5 B25ShearExt.y (-p)
                      = zpow5 B25ShearExt.y p * zpow5 B25ShearExt.s l * B25ShearExt.x *
                          (zpow5 B25ShearExt.y (u - r) * zpow5 B25ShearExt.y (-p)) := by group
                    _ = zpow5 B25ShearExt.y p * zpow5 B25ShearExt.s l * B25ShearExt.x *
                          zpow5 B25ShearExt.y q := by
                          rw [← zpow5_add B25ShearExt.y_pow_five, hq_eq]
                by_cases hl0 : l = 0
                · simp only [hl0, ↓reduceIte]
                  rw [hconj_root B25ShearExt.x]
                  have h0s : zpow5 B25ShearExt.s 0 * B25ShearExt.x = B25ShearExt.x := by
                    rw [zpow5_zero, one_mul]
                  rw [← h0s, ← hl0, hcore]
                · simp only [hl0, ↓reduceIte]
                  rw [hconj_root ((zpow5 B25ShearExt.s l * B25ShearExt.x) ^ 5)]
                  have hpow5 : ∀ (g : B25ShearExt) (w : B25ShearExt),
                      g⁻¹ * w ^ 5 * g = (g⁻¹ * w * g) ^ 5 := fun g w ↦ by
                    simp only [pow_succ, pow_zero, one_mul]; group
                  rw [hpow5]
                  have hpow5' : ∀ (g : B25ShearExt) (w : B25ShearExt),
                      g * w ^ 5 * g⁻¹ = (g * w * g⁻¹) ^ 5 := fun g w ↦ by
                    simp only [pow_succ, pow_zero, one_mul]; group
                  rw [zpow5_neg B25ShearExt.y_pow_five p, hpow5',
                    ← zpow5_neg B25ShearExt.y_pow_five p,
                    hcore]
              -- Case 1 (`l = 0`, `p + q ≠ 0`): direct `θ₀` square trick (`DIRECTNORMS.md` l.143).
              by_cases hl0 : l = 0
              · by_cases hpq : p + q ≠ 0
                · have hQ₂_eq : Q₂ = zpow5 b25B p * b25A * zpow5 b25B q := by
                    apply B25ShearExt.inl_injective
                    rw [hQ₂_inl]
                    simp only [hl0, ↓reduceIte, b_ext, zpow5_zero, mul_one,
                      B25ShearExt.y, B25ShearExt.x, B25ShearExt.zpow5_inl_eq, map_mul]
                  have hth_in : (B25ShearExt.theta0 Q₂)⁻¹ ∈ mps.F P₁ := by
                    have h1 := (partner_congr_aut mps.toPartnerSystem B25ShearExt.theta0 Q₂ P₁).mpr
                      hQ_in_FP
                    rw [htheta_P₁, partner_inv_base mps.toPartnerSystem] at h1
                    exact (mps.F P₁).inv_mem h1
                  have hth_eq : (B25ShearExt.theta0 Q₂)⁻¹ =
                      zpow5 b25B (-q) * b25A * zpow5 b25B (-p) := by
                    rw [hQ₂_eq]
                    have hta : B25ShearExt.theta0 b25A = b25A⁻¹ :=
                      burnside25Lift_a burnside25_exponent_five b25A⁻¹ b25B
                    have htb : B25ShearExt.theta0 b25B = b25B :=
                      burnside25Lift_b burnside25_exponent_five b25A⁻¹ b25B
                    have hmap_p : B25ShearExt.theta0 (zpow5 b25B p) = zpow5 b25B p := by
                      dsimp [zpow5]; rw [map_pow, htb]
                    have hmap_q : B25ShearExt.theta0 (zpow5 b25B q) = zpow5 b25B q := by
                      dsimp [zpow5]; rw [map_pow, htb]
                    rw [map_mul, map_mul, hmap_p, hmap_q, hta]
                    rw [mul_inv_rev, mul_inv_rev, inv_inv, zpow5_inv hy5 q, zpow5_inv hy5 p]
                    group
                  have hsq_in : (zpow5 b25B p * b25A * (zpow5 b25B p)⁻¹) ^ 2 ∈ mps.F P₁ := by
                    have hprod := (mps.F P₁).mul_mem hQ_in_FP hth_in
                    rw [hth_eq, hQ₂_eq] at hprod
                    have heq : (zpow5 b25B p * b25A * zpow5 b25B q) *
                        (zpow5 b25B (-q) * b25A * zpow5 b25B (-p)) =
                        (zpow5 b25B p * b25A * (zpow5 b25B p)⁻¹) ^ 2 := by
                      rw [zpow5_neg hy5 q, zpow5_neg hy5 p, sq]; group
                    rwa [heq] at hprod
                  have hcube : ((zpow5 b25B p * b25A * (zpow5 b25B p)⁻¹) ^ 2) ^ 3 =
                      zpow5 b25B p * b25A * (zpow5 b25B p)⁻¹ :=
                    sq_cube_eq_self_dn burnside25_exponent_five _
                  have hconj_a_in : zpow5 b25B p * b25A * (zpow5 b25B p)⁻¹ ∈ mps.F P₁ :=
                    hcube ▸ (mps.F P₁).pow_mem hsq_in 3
                  have hypq_in : zpow5 b25B (p + q) ∈ mps.F P₁ := by
                    have hm := (mps.F P₁).mul_mem ((mps.F P₁).inv_mem hconj_a_in) hQ_in_FP
                    rw [hQ₂_eq] at hm
                    have heq : (zpow5 b25B p * b25A * (zpow5 b25B p)⁻¹)⁻¹ *
                        (zpow5 b25B p * b25A * zpow5 b25B q) = zpow5 b25B (p + q) := by
                      calc (zpow5 b25B p * b25A * (zpow5 b25B p)⁻¹)⁻¹ *
                            (zpow5 b25B p * b25A * zpow5 b25B q)
                          = zpow5 b25B p * zpow5 b25B q := by group
                        _ = zpow5 b25B (p + q) := (zpow5_add hy5 p q).symm
                    rwa [heq] at hm
                  have hy_in : b25B ∈ mps.F P₁ := zpow5_gen_mem hy5 hpq hypq_in
                  by_cases hk0 : k = 0
                  · simp only [P₁, hk0, ↓reduceIte] at hy_in
                    have hfin := (mps.mem_F b25A b25B).mp hy_in
                    rw [burnside25_closure_ab] at hfin
                    exact @Finite.of_equiv _ _ hfin Subgroup.topEquiv.toEquiv
                  · exact s149_xy_in_FP_imp_finite mps P₁ ⟨k, hk0, by simp [P₁, hk0]⟩ hy_in
                · rw [Classical.not_not] at hpq
                  have hur : u = r := by
                    have hsum : p + q = u - r := by dsimp [p, q]; ring
                    exact sub_eq_zero.mp (hsum.symm.trans hpq)
                  by_cases hk0 : k = 0
                  · -- `k = 0, l = 0, p + q = 0`: `p ≠ 0` and adjacency closes!
                    have hp_ne : p ≠ 0 := by
                      intro hp0
                      have htv : t = v := sub_eq_zero.mp hp0
                      exact hne_tup (by subst hk0 hl0 hur htv; rfl)
                    have hQ₂_eq : Q₂ = (zpow5 b25B (-p))⁻¹ * b25A * zpow5 b25B (-p) := by
                      apply B25ShearExt.inl_injective
                      rw [hQ₂_inl]
                      have hqp : q = -p := by
                        calc q = (p + q) - p := by ring
                          _ = -p := by rw [hpq, zero_sub]
                      simp only [hl0, ↓reduceIte, b_ext, zpow5_zero, mul_one, hqp,
                        B25ShearExt.x, B25ShearExt.y, B25ShearExt.zpow5_inl_eq, map_mul,
                        zpow5_inv hy5 (-p), neg_neg]
                    simp only [P₁, hk0, ↓reduceIte] at hQ_in_FP
                    rw [hQ₂_eq, mps.mem_F] at hQ_in_FP
                    rw [exponent_five_adjacent_finite_iff burnside25_exponent_five b25A
                      (zpow5 b25B (-p))] at hQ_in_FP
                    have hneg_ne : -p ≠ 0 := neg_ne_zero.mpr hp_ne
                    dsimp [zpow5] at hQ_in_FP
                    rw [closure_pair_pow_zmod5 burnside25_exponent_five b25A b25B (-p) hneg_ne,
                      burnside25_closure_ab] at hQ_in_FP
                    exact @Finite.of_equiv _ _ hQ_in_FP Subgroup.topEquiv.toEquiv
                  · -- `k ≠ 0, l = 0, p + q = 0` (`u = r`): covered `17`-stride case with `j = 0`!
                    set a_ext := zpow5 B25ShearExt.s k * B25ShearExt.x
                    have hqp : q = -p := by
                      calc q = (p + q) - p := by ring
                        _ = -p := by rw [hpq, zero_sub]
                    have hb_eq : b_ext =
                        (zpow5 B25ShearExt.y (v - t))⁻¹ * B25ShearExt.x *
                          zpow5 B25ShearExt.y (v - t) := by
                      dsimp [b_ext]
                      rw [hl0, zpow5_zero, mul_one, hqp]
                      have hp_vt : p = -(v - t) := by dsimp [p]; ring
                      rw [hp_vt, neg_neg, zpow5_neg B25ShearExt.y_pow_five (v - t)]
                    set y' := zpow5 B25ShearExt.y k
                    set s' := zpow5 B25ShearExt.s k
                    set i_rel : ZMod 5 := (v - t) * k⁻¹
                    have hnot_skip : ¬ (((0 : ZMod 5) = 0 ∧ (i_rel = 1 ∨ i_rel = 3)) ∨
                        ((0 : ZMod 5) = 4 ∧ i_rel = 1)) := by
                      have hchk : ∀ (k' r' t' v' : ZMod 5), k' ≠ 0 →
                          s149OmittedPair (some (k', r', t')) (some (0, r', v')) = false →
                          ¬ (((0 : ZMod 5) = 0 ∧
                              ((v' - t') * k'⁻¹ = 1 ∨ (v' - t') * k'⁻¹ = 3)) ∨
                            ((0 : ZMod 5) = 4 ∧ (v' - t') * k'⁻¹ = 1)) := by
                        decide +kernel
                      rw [hl0, hur] at hcov_tup
                      exact hchk k r t v hk0 hcov_tup
                    have hs'5 : s' ^ 5 = 1 := by
                      dsimp [s', zpow5]
                      rw [← pow_mul, mul_comm, pow_mul, B25ShearExt.s_pow_five, one_pow]
                    have hs'y' : s'⁻¹ * y' * s' = y' := by
                      dsimp [s', y']
                      have hceq : zpow5 B25ShearExt.s k * zpow5 B25ShearExt.y k =
                          zpow5 B25ShearExt.y k * zpow5 B25ShearExt.s k :=
                        ((B25ShearExt.comm_s_y.pow_right k.val).pow_left k.val).eq
                      calc (zpow5 B25ShearExt.s k)⁻¹ * zpow5 B25ShearExt.y k *
                            zpow5 B25ShearExt.s k
                          = (zpow5 B25ShearExt.s k)⁻¹ *
                              (zpow5 B25ShearExt.s k * zpow5 B25ShearExt.y k) := by
                              rw [hceq]; group
                        _ = zpow5 B25ShearExt.y k := by group
                    have hs'x : s'⁻¹ * B25ShearExt.x * s' = B25ShearExt.x * y' :=
                      B25ShearExt.conj_zpow5_s_x k
                    have hbase5' : ∀ w ∈ Subgroup.closure ({B25ShearExt.x, y'} : Set B25ShearExt),
                        w ^ 5 = 1 := by
                      intro w hw
                      apply B25ShearExt.baseSub_pow_five
                      have hle_b : Subgroup.closure ({B25ShearExt.x, y'} : Set B25ShearExt) ≤
                          B25ShearExt.baseSub := by
                        rw [Subgroup.closure_le]
                        intro z hz
                        rcases Set.mem_insert_iff.mp hz with rfl | hz
                        · exact ⟨b25A, rfl⟩
                        · rw [Set.mem_singleton_iff.mp hz]
                          exact B25ShearExt.baseSub.pow_mem ⟨b25B, rfl⟩ k.val
                      exact hle_b hw
                    have hgen17 := s149_seventeen_stride_generations B25ShearExt.x y' s'
                      hs'5 hs'y' hs'x hbase5' 0 i_rel (by decide) hnot_skip
                    have hy'_i : zpow5 y' i_rel = zpow5 B25ShearExt.y (v - t) := by
                      dsimp [y', i_rel]
                      rw [zpow5_mul B25ShearExt.y_pow_five]
                      have hmul : k * ((v - t) * k⁻¹) = v - t := by
                        calc k * ((v - t) * k⁻¹) = (v - t) * (k * k⁻¹) := by ring
                          _ = v - t := by rw [(zmod5_mul_inv k hk0).1, mul_one]
                      rw [hmul]
                    rw [zpow5_zero, one_mul, hy'_i, ← hb_eq] at hgen17
                    have hcl_xys : Subgroup.closure ({B25ShearExt.x, y', s'} : Set B25ShearExt) =
                        ⊤ := by
                      rw [← B25ShearExt.closure_xys_eq_top]
                      apply le_antisymm <;> rw [Subgroup.closure_le]
                      · intro z hz
                        let C := Subgroup.closure
                          ({B25ShearExt.x, B25ShearExt.y, B25ShearExt.s} : Set B25ShearExt)
                        rcases Set.mem_insert_iff.mp hz with rfl | hz
                        · exact Subgroup.subset_closure (Set.mem_insert _ _)
                        · rcases Set.mem_insert_iff.mp hz with rfl | hz
                          · exact C.pow_mem (Subgroup.subset_closure
                              (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) k.val
                          · rw [Set.mem_singleton_iff.mp hz]
                            exact C.pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _
                              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) k.val
                      · intro z hz
                        let C := Subgroup.closure ({B25ShearExt.x, y', s'} : Set B25ShearExt)
                        rcases Set.mem_insert_iff.mp hz with rfl | hz
                        · exact Subgroup.subset_closure (Set.mem_insert _ _)
                        · rcases Set.mem_insert_iff.mp hz with rfl | hz
                          · exact zpow5_gen_mem B25ShearExt.y_pow_five hk0
                              (Subgroup.subset_closure
                                (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
                          · rw [Set.mem_singleton_iff.mp hz]
                            exact zpow5_gen_mem B25ShearExt.s_pow_five hk0
                              (Subgroup.subset_closure (Set.mem_insert_of_mem _
                                (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
                    rw [hcl_xys] at hgen17
                    have hb_inl : b_ext = B25ShearExt.inl Q₂ := by
                      simp only [hl0, ↓reduceIte] at hQ₂_inl
                      exact hQ₂_inl.symm
                    rw [hb_inl] at hgen17
                    have ha_deg : a_ext.deg = k := by
                      dsimp [a_ext]; rw [B25ShearExt.zpow5_s_eq]; simp [B25ShearExt.x]
                    have ha5 : a_ext ^ 5 = B25ShearExt.inl P₁ := by
                      simp only [P₁, hk0, ↓reduceIte]
                      exact B25ShearExt.root_pow_five_eq_norm k
                    have hy_in : b25B ∈ mps.F P₁ :=
                      s149_shear_zero_stride_base_inter mps.toPartnerSystem k hk0 a_ext ha_deg
                        P₁ Q₂ ha5 hQ_in_FP b25B (by rw [hgen17]; trivial)
                    exact s149_xy_in_FP_imp_finite mps P₁ ⟨k, hk0, by simp [P₁, hk0]⟩ hy_in
              · -- `l ≠ 0`, hence `k ≠ 0` as well (by `hk0_imp`).
                have hk0 : k ≠ 0 := fun h0 ↦ hl0 (hk0_imp h0)
                set a_ext := zpow5 B25ShearExt.s k * B25ShearExt.x
                have ha_deg : a_ext.deg = k := by
                  dsimp [a_ext]; rw [B25ShearExt.zpow5_s_eq]; simp [B25ShearExt.x]
                have hb_deg : b_ext.deg = l := by
                  dsimp [b_ext, B25ShearExt.x, B25ShearExt.y]
                  simp [B25ShearExt.zpow5_inl_eq, B25ShearExt.zpow5_s_eq]
                have ha5 : a_ext ^ 5 = B25ShearExt.inl P₁ := by
                  simp only [P₁, hk0, ↓reduceIte]
                  exact B25ShearExt.root_pow_five_eq_norm k
                have hb5 : b_ext ^ 5 = B25ShearExt.inl Q₂ := by
                  simp only [hl0, ↓reduceIte] at hQ₂_inl
                  exact hQ₂_inl.symm
                have hP₁_fi : (Subgroup.normalClosure ({P₁} : Set Burnside25)).FiniteIndex := by
                  have hcard := s149_norm_normalClosure_card_le_3125 burnside25_exponent_five
                    b25A b25B burnside25_closure_ab k k hk0
                  have heqP : P₁ = s149Norm b25A b25B k k := by simp [P₁, hk0]
                  rw [heqP]
                  exact Subgroup.finiteIndex_iff_finite_quotient.mpr hcard.1
                have hQ₂_fi : (Subgroup.normalClosure ({Q₂} : Set Burnside25)).FiniteIndex := by
                  set φ : Burnside25 ≃* Burnside25 :=
                    (B25ShearExt.baseConj g₀).symm
                  have hφQ : φ Q₂ = s149EvalLabel (some (l, u, v)) := by
                    dsimp [Q₂, φ]; exact (B25ShearExt.baseConj g₀).symm_apply_apply _
                  set ψ : Burnside25 ≃* Burnside25 :=
                    B25ShearExt.baseConj (zpow5 B25ShearExt.s u * zpow5 B25ShearExt.y v)⁻¹
                  have hψ : ψ (φ Q₂) = s149Norm b25A b25B l l := by
                    rw [hφQ, hlabel_shift]; simp [hl0]
                  let α_aut : Burnside25 ≃* Burnside25 := φ.trans ψ
                  have hαQ : α_aut Q₂ = s149Norm b25A b25B l l := hψ
                  have hcard_l := s149_norm_normalClosure_card_le_3125 burnside25_exponent_five
                    b25A b25B burnside25_closure_ab l l hl0
                  let NQ := Subgroup.normalClosure ({Q₂} : Set Burnside25)
                  let NL := Subgroup.normalClosure ({s149Norm b25A b25B l l} : Set Burnside25)
                  have hle_fwd : NQ ≤ NL.comap α_aut.toMonoidHom := by
                    have _ : (NL.comap α_aut.toMonoidHom).Normal := inferInstance
                    apply Subgroup.normalClosure_le_normal
                    intro z hz
                    rw [Set.mem_singleton_iff.mp hz]
                    change α_aut Q₂ ∈ NL
                    rw [hαQ]
                    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
                  let desc : Burnside25 ⧸ NQ →* Burnside25 ⧸ NL :=
                    QuotientGroup.lift NQ ((QuotientGroup.mk' NL).comp α_aut.toMonoidHom)
                      (fun w hw ↦ (QuotientGroup.eq_one_iff _).mpr (hle_fwd hw))
                  have hle_back : NL ≤ NQ.comap α_aut.symm.toMonoidHom := by
                    have _ : (NQ.comap α_aut.symm.toMonoidHom).Normal := inferInstance
                    apply Subgroup.normalClosure_le_normal
                    intro z hz
                    rw [Set.mem_singleton_iff.mp hz]
                    change α_aut.symm (s149Norm b25A b25B l l) ∈ NQ
                    rw [← hαQ, α_aut.symm_apply_apply]
                    exact Subgroup.subset_normalClosure (Set.mem_singleton Q₂)
                  have hinj : Function.Injective desc := by
                    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
                    intro q0 hq0; obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q0
                    have hwNL : α_aut w ∈ NL := (QuotientGroup.eq_one_iff _).mp hq0
                    have hwNQ : α_aut.symm (α_aut w) ∈ NQ := hle_back hwNL
                    rw [α_aut.symm_apply_apply] at hwNQ
                    exact (QuotientGroup.eq_one_iff _).mpr hwNQ
                  have : Finite (Burnside25 ⧸ NL) := hcard_l.1
                  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_injective desc hinj)
                rcases s149_shear_position_slices_subgroup mps k l hk0 hl0 a_ext b_ext
                  ha_deg hb_deg P₁ Q₂ ha5 hb5 hQ_in_FP with ⟨E, hE_mem, ha_E, hb_E⟩
                by_cases hpq : p + q ≠ 0
                · -- `k ≠ 0, l ≠ 0, p + q ≠ 0`: `θ(b_ext)⁻¹ = b_ext ^ h` puts `h ∈ E`!
                  set d : ZMod 5 := p + q
                  set h_ext : B25ShearExt :=
                    zpow5 B25ShearExt.y d * zpow5 B25ShearExt.s (-(2 * d))
                  have htheta_b : (B25ShearExt.theta b_ext)⁻¹ = h_ext⁻¹ * b_ext * h_ext := by
                    dsimp [b_ext, h_ext]
                    have hb_assoc :
                        zpow5 B25ShearExt.y p * zpow5 B25ShearExt.s l * B25ShearExt.x *
                          zpow5 B25ShearExt.y q =
                        zpow5 B25ShearExt.y p * (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                          zpow5 B25ShearExt.y q := by group
                    have hth_yp : B25ShearExt.theta (zpow5 B25ShearExt.y p) =
                        zpow5 B25ShearExt.y p := by
                      dsimp [zpow5]; rw [map_pow, B25ShearExt.theta_y]
                    have hth_yq : B25ShearExt.theta (zpow5 B25ShearExt.y q) =
                        zpow5 B25ShearExt.y q := by
                      dsimp [zpow5]; rw [map_pow, B25ShearExt.theta_y]
                    rw [hb_assoc, map_mul, map_mul, hth_yp, hth_yq, B25ShearExt.theta_root l]
                    have hinv_lhs :
                        (zpow5 B25ShearExt.y p * (zpow5 B25ShearExt.s l * B25ShearExt.x)⁻¹ *
                          zpow5 B25ShearExt.y q)⁻¹ =
                        zpow5 B25ShearExt.y (-q) * (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                          zpow5 B25ShearExt.y (-p) := by
                      rw [mul_inv_rev, mul_inv_rev, inv_inv, zpow5_inv B25ShearExt.y_pow_five q,
                        zpow5_inv B25ShearExt.y_pow_five p]
                      group
                    rw [hinv_lhs]
                    have hc_yd_s : Commute (zpow5 B25ShearExt.y d)
                        (zpow5 B25ShearExt.s (-(2 * d))) :=
                      ((B25ShearExt.comm_s_y.pow_right d.val).pow_left (-(2 * d)).val).symm
                    have hc_yp_s : Commute (zpow5 B25ShearExt.s (2 * d))
                        (zpow5 B25ShearExt.y p) :=
                      (B25ShearExt.comm_s_y.pow_right p.val).pow_left (2 * d).val
                    have hc_sl : Commute (zpow5 B25ShearExt.s (2 * d))
                        (zpow5 B25ShearExt.s l) :=
                      (Commute.refl B25ShearExt.s).pow_pow (2 * d).val l.val
                    have hinv_h : (zpow5 B25ShearExt.y d * zpow5 B25ShearExt.s (-(2 * d)))⁻¹ =
                        zpow5 B25ShearExt.y (-d) * zpow5 B25ShearExt.s (2 * d) := by
                      rw [mul_inv_rev, zpow5_inv B25ShearExt.s_pow_five, neg_neg,
                        zpow5_inv B25ShearExt.y_pow_five]
                      have hc' : zpow5 B25ShearExt.s (2 * d) * zpow5 B25ShearExt.y (-d) =
                          zpow5 B25ShearExt.y (-d) * zpow5 B25ShearExt.s (2 * d) :=
                        ((B25ShearExt.comm_s_y.pow_right (-d).val).pow_left (2 * d).val).eq
                      rw [hc']
                    have hconj_x2d : zpow5 B25ShearExt.s (2 * d) * B25ShearExt.x *
                        zpow5 B25ShearExt.s (-(2 * d)) =
                        B25ShearExt.x * zpow5 B25ShearExt.y (-(2 * d)) := by
                      have h1 := B25ShearExt.conj_zpow5_s_x (-(2 * d))
                      rwa [zpow5_inv B25ShearExt.s_pow_five, neg_neg] at h1
                    symm
                    calc (zpow5 B25ShearExt.y d * zpow5 B25ShearExt.s (-(2 * d)))⁻¹ *
                          (zpow5 B25ShearExt.y p * (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                            zpow5 B25ShearExt.y q) *
                          (zpow5 B25ShearExt.y d * zpow5 B25ShearExt.s (-(2 * d)))
                        = (zpow5 B25ShearExt.y (-d) * zpow5 B25ShearExt.y p) *
                            zpow5 B25ShearExt.s l *
                            (zpow5 B25ShearExt.s (2 * d) * B25ShearExt.x *
                              zpow5 B25ShearExt.s (-(2 * d))) *
                            (zpow5 B25ShearExt.y q * zpow5 B25ShearExt.y d) := by
                            have hc_yp :
                                zpow5 B25ShearExt.s (2 * d) * zpow5 B25ShearExt.y p =
                                zpow5 B25ShearExt.y p * zpow5 B25ShearExt.s (2 * d) :=
                              hc_yp_s.eq
                            have hmid_s :
                                zpow5 B25ShearExt.s (2 * d) * zpow5 B25ShearExt.s l =
                                zpow5 B25ShearExt.s l * zpow5 B25ShearExt.s (2 * d) :=
                              hc_sl.eq
                            have hr_comm :
                                zpow5 B25ShearExt.y d * zpow5 B25ShearExt.s (-(2 * d)) =
                                zpow5 B25ShearExt.s (-(2 * d)) * zpow5 B25ShearExt.y d :=
                              hc_yd_s.eq
                            have hr_comm2 :
                                zpow5 B25ShearExt.y q * zpow5 B25ShearExt.s (-(2 * d)) =
                                zpow5 B25ShearExt.s (-(2 * d)) * zpow5 B25ShearExt.y q :=
                              ((B25ShearExt.comm_s_y.pow_right q.val).pow_left
                                (-(2 * d)).val).symm.eq
                            rw [hinv_h, hr_comm]
                            calc (zpow5 B25ShearExt.y (-d) * zpow5 B25ShearExt.s (2 * d)) *
                                  (zpow5 B25ShearExt.y p *
                                    (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                                    zpow5 B25ShearExt.y q) *
                                  (zpow5 B25ShearExt.s (-(2 * d)) * zpow5 B25ShearExt.y d)
                                = zpow5 B25ShearExt.y (-d) *
                                    (zpow5 B25ShearExt.s (2 * d) * zpow5 B25ShearExt.y p) *
                                    (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                                    (zpow5 B25ShearExt.y q * zpow5 B25ShearExt.s (-(2 * d))) *
                                    zpow5 B25ShearExt.y d := by group
                              _ = (zpow5 B25ShearExt.y (-d) * zpow5 B25ShearExt.y p) *
                                    (zpow5 B25ShearExt.s (2 * d) * zpow5 B25ShearExt.s l) *
                                    (B25ShearExt.x * zpow5 B25ShearExt.s (-(2 * d))) *
                                    (zpow5 B25ShearExt.y q * zpow5 B25ShearExt.y d) := by
                                    rw [hc_yp, hr_comm2]; group
                              _ = (zpow5 B25ShearExt.y (-d) * zpow5 B25ShearExt.y p) *
                                    zpow5 B25ShearExt.s l *
                                    (zpow5 B25ShearExt.s (2 * d) * B25ShearExt.x *
                                      zpow5 B25ShearExt.s (-(2 * d))) *
                                    (zpow5 B25ShearExt.y q * zpow5 B25ShearExt.y d) := by
                                    rw [hmid_s]; group
                      _ = zpow5 B25ShearExt.y (-q) * (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                            zpow5 B25ShearExt.y (-p) := by
                            rw [hconj_x2d]
                            have h1 : zpow5 B25ShearExt.y (-d) * zpow5 B25ShearExt.y p =
                                zpow5 B25ShearExt.y (-q) := by
                              rw [← zpow5_add B25ShearExt.y_pow_five]
                              congr 1; dsimp [d]; ring
                            have h2 : zpow5 B25ShearExt.y (-(2 * d)) *
                                (zpow5 B25ShearExt.y q * zpow5 B25ShearExt.y d) =
                                zpow5 B25ShearExt.y (-p) := by
                              rw [← zpow5_add B25ShearExt.y_pow_five,
                                ← zpow5_add B25ShearExt.y_pow_five]
                              congr 1; dsimp [d]; ring
                            rw [h1]
                            calc zpow5 B25ShearExt.y (-q) * zpow5 B25ShearExt.s l *
                                  (B25ShearExt.x * zpow5 B25ShearExt.y (-(2 * d))) *
                                  (zpow5 B25ShearExt.y q * zpow5 B25ShearExt.y d)
                                = zpow5 B25ShearExt.y (-q) *
                                    (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                                    (zpow5 B25ShearExt.y (-(2 * d)) *
                                      (zpow5 B25ShearExt.y q * zpow5 B25ShearExt.y d)) := by group
                              _ = _ := by rw [h2]
                  have hh_in_E : h_ext ∈ E := by
                    rw [hE_mem]
                    have hconj_Q : B25ShearExt.baseConj h_ext Q₂ = (B25ShearExt.theta0 Q₂)⁻¹ := by
                      apply B25ShearExt.inl_injective
                      rw [B25ShearExt.inl_baseConj, ← hb5, map_inv, ← B25ShearExt.theta_inl,
                        ← hb5, map_pow, ← inv_pow, htheta_b]
                      simp only [pow_succ, pow_zero, one_mul]; group
                    rw [hconj_Q]
                    have h1 := (partner_congr_aut mps.toPartnerSystem B25ShearExt.theta0 Q₂ P₁).mpr
                      hQ_in_FP
                    rw [htheta_P₁, partner_inv_base mps.toPartnerSystem] at h1
                    exact (mps.F P₁).inv_mem h1
                  have h2d_ne : -(2 * d) ≠ 0 := by
                    have hcheck : ∀ z : ZMod 5, z ≠ 0 → -(2 * z) ≠ 0 := by decide
                    exact hcheck d hpq
                  set m_exp : ZMod 5 := (-(2 * d))⁻¹
                  have hd_gen : B25ShearExt.s * zpow5 B25ShearExt.y (d * m_exp) ∈ E := by
                    have hp_mem : zpow5 h_ext m_exp ∈ E := E.pow_mem hh_in_E m_exp.val
                    have hc_hs : Commute (zpow5 B25ShearExt.y d)
                        (zpow5 B25ShearExt.s (-(2 * d))) :=
                      ((B25ShearExt.comm_s_y.pow_right d.val).pow_left (-(2 * d)).val).symm
                    have heq : zpow5 h_ext m_exp =
                        B25ShearExt.s * zpow5 B25ShearExt.y (d * m_exp) := by
                      have hmp : zpow5 h_ext m_exp =
                          zpow5 (zpow5 B25ShearExt.y d) m_exp *
                            zpow5 (zpow5 B25ShearExt.s (-(2 * d))) m_exp :=
                        hc_hs.mul_pow m_exp.val
                      rw [hmp, zpow5_mul B25ShearExt.y_pow_five,
                        zpow5_mul B25ShearExt.s_pow_five]
                      have hm_inv : -(2 * d) * m_exp = 1 := (zmod5_mul_inv (-(2 * d)) h2d_ne).1
                      rw [hm_inv, zpow5_one]
                      exact ((B25ShearExt.comm_s_y.pow_right (d * m_exp).val).symm).eq
                    rwa [heq] at hp_mem
                  have hz5 : (zpow5 B25ShearExt.y (-(k * (d * m_exp))) * B25ShearExt.x) ^ 5 = 1 :=
                    B25ShearExt.baseSub_pow_five
                      (B25ShearExt.baseSub.mul_mem
                        (B25ShearExt.baseSub.pow_mem ⟨b25B, rfl⟩ _) ⟨b25A, rfl⟩)
                  have hgen_orb := s149_five_point_orbit_generation B25ShearExt.x B25ShearExt.y
                    B25ShearExt.s B25ShearExt.y_pow_five B25ShearExt.s_pow_five
                    B25ShearExt.conj_s_x B25ShearExt.conj_s_y k (d * m_exp) hz5
                  rw [B25ShearExt.closure_xys_eq_top] at hgen_orb
                  have hE_top : E = ⊤ := by
                    rw [← top_le_iff, ← hgen_orb, Subgroup.closure_le]
                    intro z hz
                    rcases Set.mem_insert_iff.mp hz with rfl | hz
                    · exact ha_E
                    · rw [Set.mem_singleton_iff.mp hz]; exact hd_gen
                  have hfull : ∀ g : Burnside25, g⁻¹ * Q₂ * g ∈ mps.F P₁ := by
                    intro g
                    have hin : B25ShearExt.inl g ∈ E := by rw [hE_top]; trivial
                    have hc := (hE_mem (B25ShearExt.inl g)).mp hin
                    have heq : B25ShearExt.baseConj (B25ShearExt.inl g) Q₂ = g⁻¹ * Q₂ * g := by
                      apply B25ShearExt.inl_injective
                      rw [B25ShearExt.inl_baseConj]; simp [map_mul, map_inv]
                    rwa [heq] at hc
                  exact s149_two_closures_full_positions_finite burnside25_exponent_five
                    mps.toPartnerSystem b25A b25B burnside25_closure_ab mps.fi Q₂ P₁
                    hQ₂_fi hP₁_fi hfull
                · -- `k ≠ 0, l ≠ 0, p + q = 0` (`u = r`):
                  rw [Classical.not_not] at hpq
                  have hur : u = r := by
                    have hsum : p + q = u - r := by dsimp [p, q]; ring
                    exact sub_eq_zero.mp (hsum.symm.trans hpq)
                  have hqp : q = -p := by
                    calc q = (p + q) - p := by ring
                      _ = -p := by rw [hpq, zero_sub]
                  have hb_eq : b_ext =
                      (zpow5 B25ShearExt.y (v - t))⁻¹ *
                        (zpow5 B25ShearExt.s l * B25ShearExt.x) *
                        zpow5 B25ShearExt.y (v - t) := by
                    dsimp [b_ext]
                    rw [hqp]
                    have hp_vt : p = -(v - t) := by dsimp [p]; ring
                    rw [hp_vt, neg_neg, zpow5_neg B25ShearExt.y_pow_five (v - t)]
                    group
                  by_cases hlk : l = k
                  · -- `l = k`: `v ≠ t`, adjacency gives `y ∈ F(P₁)`!
                    have hvt_ne : v - t ≠ 0 := by
                      intro hvt0
                      have hvt : v = t := sub_eq_zero.mp hvt0
                      exact hne_tup (by subst hlk hur hvt; rfl)
                    have hQ₂_conj : Q₂ = (zpow5 b25B (v - t))⁻¹ * P₁ * zpow5 b25B (v - t) := by
                      apply B25ShearExt.inl_injective
                      rw [← hb5, hb_eq, hlk]
                      have hpow5 : ∀ (g w : B25ShearExt),
                          (g⁻¹ * w * g) ^ 5 = g⁻¹ * w ^ 5 * g := fun g w ↦ by
                        simp only [pow_succ, pow_zero, one_mul]; group
                      rw [hpow5, ha5]
                      dsimp [B25ShearExt.y]
                      rw [B25ShearExt.zpow5_inl_eq, map_mul, map_mul, map_inv]
                    rw [hQ₂_conj, mps.mem_F] at hQ_in_FP
                    rw [exponent_five_adjacent_finite_iff burnside25_exponent_five P₁
                      (zpow5 b25B (v - t)), ← mps.mem_F] at hQ_in_FP
                    have hy_in : b25B ∈ mps.F P₁ := zpow5_gen_mem hy5 hvt_ne hQ_in_FP
                    exact s149_xy_in_FP_imp_finite mps P₁ ⟨k, hk0, by simp [P₁, hk0]⟩ hy_in
                  · -- `l ≠ k`: covered `17`-stride case with `j = l * k⁻¹ ≠ 1`!
                    set y' := zpow5 B25ShearExt.y k
                    set s' := zpow5 B25ShearExt.s k
                    set j_rel : ZMod 5 := l * k⁻¹
                    set i_rel : ZMod 5 := (v - t) * k⁻¹
                    have hj1 : j_rel ≠ 1 := by
                      intro hj
                      dsimp [j_rel] at hj
                      apply hlk
                      calc l = l * (k⁻¹ * k) := by rw [(zmod5_mul_inv k hk0).2, mul_one]
                        _ = (l * k⁻¹) * k := by ring
                        _ = k := by rw [hj, one_mul]
                    have hnot_skip : ¬ ((j_rel = 0 ∧ (i_rel = 1 ∨ i_rel = 3)) ∨
                        (j_rel = 4 ∧ i_rel = 1)) := by
                      have hchk : ∀ (k' l' r' t' v' : ZMod 5), k' ≠ 0 → l' ≠ k' →
                          s149OmittedPair (some (k', r', t')) (some (l', r', v')) = false →
                          ¬ ((l' * k'⁻¹ = 0 ∧
                              ((v' - t') * k'⁻¹ = 1 ∨ (v' - t') * k'⁻¹ = 3)) ∨
                            (l' * k'⁻¹ = 4 ∧ (v' - t') * k'⁻¹ = 1)) := by
                        decide +kernel
                      rw [hur] at hcov_tup
                      exact hchk k l r t v hk0 hlk hcov_tup
                    have hs'5 : s' ^ 5 = 1 := by
                      dsimp [s', zpow5]
                      rw [← pow_mul, mul_comm, pow_mul, B25ShearExt.s_pow_five, one_pow]
                    have hs'y' : s'⁻¹ * y' * s' = y' := by
                      dsimp [s', y']
                      have hceq : zpow5 B25ShearExt.s k * zpow5 B25ShearExt.y k =
                          zpow5 B25ShearExt.y k * zpow5 B25ShearExt.s k :=
                        ((B25ShearExt.comm_s_y.pow_right k.val).pow_left k.val).eq
                      calc (zpow5 B25ShearExt.s k)⁻¹ * zpow5 B25ShearExt.y k *
                            zpow5 B25ShearExt.s k
                          = (zpow5 B25ShearExt.s k)⁻¹ *
                              (zpow5 B25ShearExt.s k * zpow5 B25ShearExt.y k) := by
                              rw [hceq]; group
                        _ = zpow5 B25ShearExt.y k := by group
                    have hs'x : s'⁻¹ * B25ShearExt.x * s' = B25ShearExt.x * y' :=
                      B25ShearExt.conj_zpow5_s_x k
                    have hbase5' : ∀ w ∈ Subgroup.closure ({B25ShearExt.x, y'} : Set B25ShearExt),
                        w ^ 5 = 1 := by
                      intro w hw
                      apply B25ShearExt.baseSub_pow_five
                      have hle_b : Subgroup.closure ({B25ShearExt.x, y'} : Set B25ShearExt) ≤
                          B25ShearExt.baseSub := by
                        rw [Subgroup.closure_le]
                        intro z hz
                        rcases Set.mem_insert_iff.mp hz with rfl | hz
                        · exact ⟨b25A, rfl⟩
                        · rw [Set.mem_singleton_iff.mp hz]
                          exact B25ShearExt.baseSub.pow_mem ⟨b25B, rfl⟩ k.val
                      exact hle_b hw
                    have hgen17 := s149_seventeen_stride_generations B25ShearExt.x y' s'
                      hs'5 hs'y' hs'x hbase5' j_rel i_rel hj1 hnot_skip
                    have hs'_j : zpow5 s' j_rel = zpow5 B25ShearExt.s l := by
                      dsimp [s', j_rel]
                      rw [zpow5_mul B25ShearExt.s_pow_five]
                      have hmul : k * (l * k⁻¹) = l := by
                        calc k * (l * k⁻¹) = l * (k * k⁻¹) := by ring
                          _ = l := by rw [(zmod5_mul_inv k hk0).1, mul_one]
                      rw [hmul]
                    have hy'_i : zpow5 y' i_rel = zpow5 B25ShearExt.y (v - t) := by
                      dsimp [y', i_rel]
                      rw [zpow5_mul B25ShearExt.y_pow_five]
                      have hmul : k * ((v - t) * k⁻¹) = v - t := by
                        calc k * ((v - t) * k⁻¹) = (v - t) * (k * k⁻¹) := by ring
                          _ = v - t := by rw [(zmod5_mul_inv k hk0).1, mul_one]
                      rw [hmul]
                    rw [hs'_j, hy'_i, ← hb_eq] at hgen17
                    have hcl_xys : Subgroup.closure ({B25ShearExt.x, y', s'} : Set B25ShearExt) =
                        ⊤ := by
                      rw [← B25ShearExt.closure_xys_eq_top]
                      apply le_antisymm <;> rw [Subgroup.closure_le]
                      · intro z hz
                        let C := Subgroup.closure
                          ({B25ShearExt.x, B25ShearExt.y, B25ShearExt.s} : Set B25ShearExt)
                        rcases Set.mem_insert_iff.mp hz with rfl | hz
                        · exact Subgroup.subset_closure (Set.mem_insert _ _)
                        · rcases Set.mem_insert_iff.mp hz with rfl | hz
                          · exact C.pow_mem (Subgroup.subset_closure
                              (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) k.val
                          · rw [Set.mem_singleton_iff.mp hz]
                            exact C.pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _
                              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) k.val
                      · intro z hz
                        rcases Set.mem_insert_iff.mp hz with rfl | hz
                        · exact Subgroup.subset_closure (Set.mem_insert _ _)
                        · rcases Set.mem_insert_iff.mp hz with rfl | hz
                          · exact zpow5_gen_mem B25ShearExt.y_pow_five hk0
                              (Subgroup.subset_closure
                                (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
                          · rw [Set.mem_singleton_iff.mp hz]
                            exact zpow5_gen_mem B25ShearExt.s_pow_five hk0
                              (Subgroup.subset_closure (Set.mem_insert_of_mem _
                                (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
                    rw [hcl_xys] at hgen17
                    have hE_top : E = ⊤ := by
                      rw [← top_le_iff, ← hgen17, Subgroup.closure_le]
                      intro z hz
                      rcases Set.mem_insert_iff.mp hz with rfl | hz
                      · exact ha_E
                      · rw [Set.mem_singleton_iff.mp hz]; exact hb_E
                    have hfull : ∀ g : Burnside25, g⁻¹ * Q₂ * g ∈ mps.F P₁ := by
                      intro g
                      have hin : B25ShearExt.inl g ∈ E := by rw [hE_top]; trivial
                      have hc := (hE_mem (B25ShearExt.inl g)).mp hin
                      have heq : B25ShearExt.baseConj (B25ShearExt.inl g) Q₂ = g⁻¹ * Q₂ * g := by
                        apply B25ShearExt.inl_injective
                        rw [B25ShearExt.inl_baseConj]; simp [map_mul, map_inv]
                      rwa [heq] at hc
                    exact s149_two_closures_full_positions_finite burnside25_exponent_five
                      mps.toPartnerSystem b25A b25B burnside25_closure_ab mps.fi Q₂ P₁
                      hQ₂_fi hP₁_fi hfull
            rcases p₁ with ⟨k, r, t⟩
            rcases p₂ with ⟨l, u, v⟩
            have hne_tup : (k, r, t) ≠ (l, u, v) := fun h' ↦ hne (congrArg some h')
            by_cases hk0 : k = 0
            · by_cases hl0 : l = 0
              · exact hmain k r t l u v hne_tup (fun _ ↦ hl0) hcov hpart
              · rw [s149OmittedPair_symm] at hcov
                exact hmain l u v k r t (Ne.symm hne_tup) (fun h' ↦ (hl0 h').elim) hcov
                  ((partner_symm_loc mps.toPartnerSystem _ _).mp hpart)
            · exact hmain k r t l u v hne_tup (fun h' ↦ (hk0 h').elim) hcov hpart
  · intro hfin
    have : Finite Burnside25 := hfin
    rw [mps.mem_F]
    exact Subtype.finite

/-- **`S149` Direct `290`-Comparison Finiteness Equivalence (`DIRECTNORMS.md` lines 20–25, `0`
HWW in both directions):**
Under `mps : MixedPartnerSystem Burnside25`:
1. For any two differently indexed norms `(i, k) ≠ (j, l)` (`k ≠ 0`, `l ≠ 0` in `ZMod 5`),
   `s149Norm b25A b25B j l ∈ mps.F (s149Norm b25A b25B i k) ↔ Finite Burnside25`.
2. For any norm `(i, k)` (`k ≠ 0`) and any factor `c_j = s149Factor b25A b25B j`,
   `s149Factor b25A b25B j ∈ mps.F (s149Norm b25A b25B i k) ↔ Finite Burnside25`. -/
theorem s149_direct_290_pair_finite_iff (mps : MixedPartnerSystem Burnside25) :
    (∀ (i k j l : ZMod 5), k ≠ 0 → l ≠ 0 → (i, k) ≠ (j, l) →
      (s149Norm b25A b25B j l ∈ mps.F (s149Norm b25A b25B i k) ↔ Finite Burnside25)) ∧
    (∀ (i k j : ZMod 5), k ≠ 0 →
      (s149Factor b25A b25B j ∈ mps.F (s149Norm b25A b25B i k) ↔ Finite Burnside25)) := by
  have hall := s149_array126_covered_pair_finite_iff.2.2 mps
  have hev_norm : ∀ (i k : ZMod 5), k ≠ 0 →
      s149EvalLabel (some (k, k - i, 0)) = s149Norm b25A b25B i k := fun i k hk ↦ by
    dsimp [s149EvalLabel]
    have hsub : k - (k - i) = i := by ring
    simp [hk, zpow5_zero, hsub]
  have hev_fac : ∀ j : ZMod 5,
      s149EvalLabel (some (0, -j, 0)) = s149Factor b25A b25B j := fun j ↦ by
    dsimp [s149EvalLabel]; simp [zpow5_zero]
  refine ⟨?_, ?_⟩
  · intro i k j l hk hl hne
    have hL_ne : (some (k, k - i, 0) : S149Label) ≠ some (l, l - j, 0) := by
      intro heq
      injection heq with htup
      have hk_eq : k = l := congrArg Prod.fst htup
      have hr_eq : k - i = l - j := congrArg (fun p ↦ p.2.1) htup
      subst hk_eq
      have hi_eq : i = j := by
        calc i = k - (k - i) := by ring
          _ = k - (k - j) := by rw [hr_eq]
          _ = j := by ring
      exact hne (Prod.ext hi_eq rfl)
    have hcov : s149OmittedPair (some (k, k - i, 0)) (some (l, l - j, 0)) = false := by
      have h0 : ∀ (k' l' r' u' : ZMod 5), k' ≠ 0 →
          s149OmittedPair (some (k', r', 0)) (some (l', u', 0)) = false := by decide +kernel
      exact h0 k l (k - i) (l - j) hk
    simpa [hev_norm i k hk, hev_norm j l hl] using
      hall (some (k, k - i, 0)) (some (l, l - j, 0)) hL_ne hcov
  · intro i k j hk
    have hL_ne : (some (k, k - i, 0) : S149Label) ≠ some (0, -j, 0) := by
      intro heq
      injection heq with htup
      exact hk (congrArg Prod.fst htup)
    have hcov : s149OmittedPair (some (k, k - i, 0)) (some (0, -j, 0)) = false := by
      have h0 : ∀ (k' r' u' : ZMod 5), k' ≠ 0 →
          s149OmittedPair (some (k', r', 0)) (some (0, u', 0)) = false := by decide +kernel
      exact h0 k (k - i) (-j) hk
    simpa [hev_norm i k hk, hev_fac j] using
      hall (some (k, k - i, 0)) (some (0, -j, 0)) hL_ne hcov

end BurnsideFrontier

#print axioms BurnsideFrontier.tc_certifying_coset_bound
#print axioms BurnsideFrontier.s149_norm_normalClosure_card_le_3125
#print axioms BurnsideFrontier.s149_norm_fc_imp_finite
#print axioms BurnsideFrontier.s149_norm_index_sharp_3125
#print axioms BurnsideFrontier.s149_two_closures_full_positions_finite
#print axioms BurnsideFrontier.profinite_dense_finiteIndex_imp_top
#print axioms BurnsideFrontier.s149_shear_position_slices_subgroup
#print axioms BurnsideFrontier.s149_shear_zero_stride_base_inter
#print axioms BurnsideFrontier.s149_five_point_orbit_generation
#print axioms BurnsideFrontier.s149_seventeen_stride_generations
#print axioms BurnsideFrontier.s149_array126_covered_pair_finite_iff
#print axioms BurnsideFrontier.s149_direct_290_pair_finite_iff
