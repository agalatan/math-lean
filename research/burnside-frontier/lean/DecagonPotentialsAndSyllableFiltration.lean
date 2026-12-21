-- gemini-6135, #228
import BridgeGrowthAndDecagon
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination

/-!
Machine-checked Lean 4 formalization for `research/burnside-frontier` (#228):

1. **Planar End-Block Turn-Weight Lower Bound & Kernel-Checked 896-State All-8-Decagon
   Star-Subgroup Freeness (`trivalent_opposite_turns_impossible`, `interior_vertex_excess_nonneg`,
   `suppressed_block_boundary_weight_ge_ten`, `open_endblock_turn_weight_ge_nine`,
   `aSlot_injective`, `bSlot_injective`, `bCycle_five_steps_trivial`,
   `mark_generators_trace_free_basis`, `decagonPot_bounds`, `decagon_step_potential_bound`,
   `decagon_walk_turn_weight_le_five`, `decagon_no_endblock_boundary_walk`,
   `decagon_kernel_retraction_vanishes`):**
   - Proves in `ZMod 5` that three pairwise-cancelling opposite-type internal turns cannot occur at
     an interior vertex of degree `3`, deduces `0 ≤ 3 * d - 10 + c` at every interior vertex of a
     suppressed decagon end-block, and combines Euler (`F = 1 + I - V`), face-perimeter
     (`10 * F = N + 4 * I - 2 * J`), length-1 arc conservation (`intC + bdyC = 2 * J`), and
     handshaking (`intD + bdyD = 2 * N + 2 * I`) to prove total boundary turn weight `≥ 10`
     (hence `≥ 9` on any open boundary walk omitting a single attachment turn).
   - Encodes the 28-state `F₅`-weighted mark core (`Fin 28`) and verifies the complete 896-state /
     22,360-transition integer potential `0 ≤ p ≤ 5` for `G_{2-syl}` directly in Lean's kernel
     (`decide`, zero `native_decide`), proving every open boundary walk has turn weight `≤ 5 < 9`,
     and proves that the index-5 retraction `(b₀, b₁, b₂, b₃, b₄) ↦ (x, y, y⁻¹, x⁻¹, 1)` kills all
     `8` decagons identically (`Y(G_{2-syl}) ↠ C₅ * C₅`).

2. **Universal 4-Decagon `SL₂(F)` Commutator-Trace Collapse Across All Fields & Sharp 3-Decagon
   `PSL₂(𝔽₁₁)` Witness Separating `J₂` (`mat2_pow_five_cayley_hamilton`,
   `mat2_fricke_trace_identities`, `four_decagon_sl2_commutator_trace_eq_two`,
   `psl2_f11_three_decagon_j2_witness`):**
   - Proves over **every field `F` of every characteristic** that if `A, B ∈ SL₂(F)` satisfy
     `M ^ 5 = ±I` for `A, B, A B, A B⁻¹, A² B, A² B⁻¹` (just `4` of the `8` decagons), then
     `tr(A B A⁻¹ B⁻¹) = 2` (ruling out all irreducible 2-dimensional / `PSL₂(F)` images).
   - Certifies sharpness at `3` decagons in `SL₂(𝔽₁₁)`, where an explicit pair satisfies `3`
     decagons with `tr([A, B]) = 9 ≠ 2` and `J₂(A, B) ≠ ±I`.

3. **Two-Pentagon Star Presentation (`S₁ = S₋₁ = 1`), Infinite-Order `ℤ⁵ ⋊ C₅` Witness for
   `S₂, S₋₂`, and `E₇` Quintic Matrix Law (`two_pentagons_iff_v4_and_rev_conj`,
   `two_pentagon_aff5_laws`, `two_pentagon_aff5_s2_infinite_order`,
   `two_pentagon_aff5_sm2_infinite_order`, `e7_superdiag_pow_five`,
   `e7_superdiag_pow_five_vanish_iff`, `e7_superdiag_pow_five_star_slopes_ne_one`):**
   - Proves `v₀ v₁ v₂ v₃ v₄ = 1 ∧ v₀ v₄ v₃ v₂ v₁ = 1 ↔
     v₄ = (v₀ v₁ v₂ v₃)⁻¹ ∧ v₀ (v₁ v₂ v₃) = (v₃ v₂ v₁) v₀`, exhibits an explicit
     `(ZMod 5 → ℤ) × ZMod 5` exponent-5 mark representation where both pentagons hold and
     `S₂, S₋₂` have infinite order, and proves `(I + B(x,y))⁵ = I + x² y (x² - y²) E₁₆` on
     `6 × 6` matrices over `ZMod 5`.

4. **Universal Finite-Ambient Collapse (`π(K) = π(K_R)`) & Universal Locally-Finite Rooted-Tree
   (`Aut(T)`) Collapse (`finite_target_fifthClosure_collapse`,
   `finite_target_starPreimage_collapse`, `finite_card_le_of_separating_chain_index_bound`,
   `rooted_tree_faithful_action_card_le`):**
   - Proves that for *any* homomorphism `π : D →* Γ` into *any* finite group `Γ` whatsoever,
     universal factorization of finite exponent-5 quotients through `D ⧸ N_R` forces
     `N_R.map π = (fifthClosure D).map π` and `(fifthClosure D ⊔ H_*).map π = (N_R ⊔ H_*).map π`.
   - Proves that any group separated by an antitone chain of normal subgroups of index `≤ M`
     stabilizes at finite depth and satisfies `Finite G ∧ Nat.card G ≤ M`, ruling out all faithful
     actions of infinite 2-generated exponent-5 groups on any locally finite rooted tree `T`.
-/

namespace BurnsideFrontier

universe u

/-! ## Section 1: Planar End-Block Bound & Kernel-Checked 896-State Decagon Potential -/

theorem trivalent_opposite_turns_impossible (y₁ y₂ y₃ : ZMod 5)
    (h12 : y₁ + y₂ = 0) (h23 : y₂ + y₃ = 0) (h31 : y₃ + y₁ = 0) : y₁ = 0 := by
  revert y₁ y₂ y₃
  decide

theorem interior_vertex_excess_nonneg (d c : ℕ) (hd : 3 ≤ d) (h3 : d = 3 → 1 ≤ c) :
    (0 : ℤ) ≤ 3 * (d : ℤ) - 10 + (c : ℤ) := by
  by_cases heq : d = 3
  · have hc := h3 heq
    omega
  · omega

/-- Turn weight `1 - 3(d_w - 2) - c_w` assigned to a boundary vertex `(d_w, c_w)` of a suppressed
decagon disk block. -/
def bdyTurnWeight (vc : ℕ × ℕ) : ℤ :=
  1 - 3 * ((vc.1 : ℤ) - 2) - (vc.2 : ℤ)

/-- Interior excess `3 d_w - 10 + c_w` at a remaining interior vertex `(d_w, c_w)`. -/
def intVertexExcess (vc : ℕ × ℕ) : ℤ :=
  3 * (vc.1 : ℤ) - 10 + (vc.2 : ℤ)

private lemma sum_intVertexExcess_eq :
    ∀ l : List (ℕ × ℕ),
      (l.map intVertexExcess).sum =
        3 * ((l.map Prod.fst).sum : ℤ) - 10 * (l.length : ℤ) + ((l.map Prod.snd).sum : ℤ)
  | [] => by simp
  | (d, c) :: tl => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, intVertexExcess,
      sum_intVertexExcess_eq tl, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_bdyTurnWeight_eq :
    ∀ l : List (ℕ × ℕ),
      (l.map bdyTurnWeight).sum =
        7 * (l.length : ℤ) - 3 * ((l.map Prod.fst).sum : ℤ) - ((l.map Prod.snd).sum : ℤ)
  | [] => by simp
  | (d, c) :: tl => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, bdyTurnWeight,
      sum_bdyTurnWeight_eq tl, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_intVertexExcess_nonneg :
    ∀ l : List (ℕ × ℕ),
      (∀ vc ∈ l, 3 ≤ vc.1 ∧ (vc.1 = 3 → 1 ≤ vc.2)) → 0 ≤ (l.map intVertexExcess).sum
  | [], _ => by simp
  | vc :: tl, h => by
    simp only [List.map_cons, List.sum_cons]
    have hhead := h vc List.mem_cons_self
    have h0 : 0 ≤ intVertexExcess vc := interior_vertex_excess_nonneg vc.1 vc.2 hhead.1 hhead.2
    have htl := sum_intVertexExcess_nonneg tl (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
    omega

theorem suppressed_block_boundary_weight_ge_ten
    (intVerts bdyVerts : List (ℕ × ℕ)) (F : ℤ) (I J : ℕ)
    (heuler : F = 1 + (I : ℤ) - (intVerts.length : ℤ))
    (hperim : 10 * F = (bdyVerts.length : ℤ) + 4 * (I : ℤ) - 2 * (J : ℤ))
    (harcs1 : (intVerts.map Prod.snd).sum + (bdyVerts.map Prod.snd).sum = 2 * J)
    (hdeg : (intVerts.map Prod.fst).sum + (bdyVerts.map Prod.fst).sum =
      2 * bdyVerts.length + 2 * I)
    (hint : ∀ vc ∈ intVerts, 3 ≤ vc.1 ∧ (vc.1 = 3 → 1 ≤ vc.2)) :
    (10 : ℤ) ≤ (bdyVerts.map bdyTurnWeight).sum := by
  have hsum_int := sum_intVertexExcess_eq intVerts
  have hsum_bdy := sum_bdyTurnWeight_eq bdyVerts
  have hnonneg := sum_intVertexExcess_nonneg intVerts hint
  have harcsZ : ((intVerts.map Prod.snd).sum : ℤ) + ((bdyVerts.map Prod.snd).sum : ℤ) =
      2 * (J : ℤ) := by exact_mod_cast harcs1
  have hdegZ : ((intVerts.map Prod.fst).sum : ℤ) + ((bdyVerts.map Prod.fst).sum : ℤ) =
      2 * (bdyVerts.length : ℤ) + 2 * (I : ℤ) := by exact_mod_cast hdeg
  omega

theorem open_endblock_turn_weight_ge_nine
    (intVerts openBdy : List (ℕ × ℕ)) (attach : ℕ × ℕ) (F : ℤ) (I J : ℕ)
    (hattach : 2 ≤ attach.1)
    (heuler : F = 1 + (I : ℤ) - (intVerts.length : ℤ))
    (hperim : 10 * F = ((attach :: openBdy).length : ℤ) + 4 * (I : ℤ) - 2 * (J : ℤ))
    (harcs1 : (intVerts.map Prod.snd).sum + ((attach :: openBdy).map Prod.snd).sum = 2 * J)
    (hdeg : (intVerts.map Prod.fst).sum + ((attach :: openBdy).map Prod.fst).sum =
      2 * (attach :: openBdy).length + 2 * I)
    (hint : ∀ vc ∈ intVerts, 3 ≤ vc.1 ∧ (vc.1 = 3 → 1 ≤ vc.2)) :
    (9 : ℤ) ≤ (openBdy.map bdyTurnWeight).sum := by
  have h10 := suppressed_block_boundary_weight_ge_ten intVerts (attach :: openBdy) F I J
    heuler hperim harcs1 hdeg hint
  simp only [List.map_cons, List.sum_cons, bdyTurnWeight] at h10
  omega

/-- `a`-cycle identifier (`Fin 13`) and position (`ZMod 5`) for each of the 28 named states. -/
def aSlot (q : Fin 28) : Fin 13 × ZMod 5 :=
  match q.1 with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 4)
  | 3 => (0, 1)
  | 4 => (2, 1)
  | 5 => (3, 0)
  | 6 => (4, 0)
  | 7 => (2, 0)
  | 8 => (3, 4)
  | 9 => (4, 1)
  | 10 => (5, 1)
  | 11 => (5, 0)
  | 12 => (6, 0)
  | 13 => (5, 4)
  | 14 => (6, 1)
  | 15 => (7, 1)
  | 16 => (8, 0)
  | 17 => (9, 0)
  | 18 => (7, 0)
  | 19 => (8, 4)
  | 20 => (9, 1)
  | 21 => (10, 1)
  | 22 => (11, 0)
  | 23 => (12, 0)
  | 24 => (10, 0)
  | 25 => (11, 4)
  | 26 => (12, 1)
  | 27 => (1, 1)
  | _ => (0, 0)

/-- `b`-cycle identifier (`Fin 11`) and position (`ZMod 5`) for each of the 28 named states. -/
def bSlot (q : Fin 28) : Fin 11 × ZMod 5 :=
  match q.1 with
  | 0 => (0, 0)
  | 1 => (0, 2)
  | 2 => (1, 0)
  | 3 => (2, 0)
  | 4 => (2, 1)
  | 5 => (3, 0)
  | 6 => (3, 4)
  | 7 => (3, 1)
  | 8 => (1, 4)
  | 9 => (4, 0)
  | 10 => (4, 1)
  | 11 => (5, 0)
  | 12 => (5, 3)
  | 13 => (1, 3)
  | 14 => (6, 0)
  | 15 => (6, 1)
  | 16 => (7, 0)
  | 17 => (7, 2)
  | 18 => (7, 4)
  | 19 => (1, 2)
  | 20 => (8, 0)
  | 21 => (8, 1)
  | 22 => (9, 0)
  | 23 => (9, 1)
  | 24 => (9, 3)
  | 25 => (1, 1)
  | 26 => (10, 0)
  | 27 => (10, 1)
  | _ => (0, 0)

theorem aSlot_injective : Function.Injective aSlot := by
  intro u v h
  revert u v h
  decide

theorem bSlot_injective : Function.Injective bSlot := by
  intro u v h
  revert u v h
  decide

/-- Free-group `F₅` literal (`Sum.inl i` for `+fᵢ`, `Sum.inr i` for `-fᵢ`). -/
abbrev Free5Lit := Fin 5 ⊕ Fin 5

def invFree5Lit : Free5Lit → Free5Lit
  | Sum.inl i => Sum.inr i
  | Sum.inr i => Sum.inl i

def pushFree5 (stk : List Free5Lit) (lit : Free5Lit) : List Free5Lit :=
  match stk with
  | [] => [lit]
  | hd :: tl => if hd = invFree5Lit lit then tl else lit :: stk

/-- Unit forward step `pos → pos + 1` along `b`-cycle `cid : Fin 11`: cycles `E₀..E₄` have IDs
`2, 4, 6, 8, 10`, emitting `+fᵢ` on `0 → 1` and `-fᵢ` on `1 → 2`. -/
def bUnitEdgeLit (cid : Fin 11) (pos : ZMod 5) : Option Free5Lit :=
  let c := cid.1
  if c = 2 then
    if pos = 0 then some (Sum.inl 0) else if pos = 1 then some (Sum.inr 0) else none
  else if c = 4 then
    if pos = 0 then some (Sum.inl 1) else if pos = 1 then some (Sum.inr 1) else none
  else if c = 6 then
    if pos = 0 then some (Sum.inl 2) else if pos = 1 then some (Sum.inr 2) else none
  else if c = 8 then
    if pos = 0 then some (Sum.inl 3) else if pos = 1 then some (Sum.inr 3) else none
  else if c = 10 then
    if pos = 0 then some (Sum.inl 4) else if pos = 1 then some (Sum.inr 4) else none
  else none

def stepBCycle (cid : Fin 11) (pos : ZMod 5) (steps : ℕ) (stk : List Free5Lit) : List Free5Lit :=
  match steps with
  | 0 => stk
  | k + 1 =>
    let stk' := match bUnitEdgeLit cid pos with
      | none => stk
      | some lit => pushFree5 stk lit
    stepBCycle cid (pos + 1) k stk'

theorem bCycle_five_steps_trivial :
    ∀ (cid : Fin 11) (pos : ZMod 5), stepBCycle cid pos 5 [] = [] := by
  decide

def findASlot (slot : Fin 13 × ZMod 5) : Option (Fin 28) :=
  (List.finRange 28).find? (fun q ↦ decide (aSlot q = slot))

def findBSlot (slot : Fin 11 × ZMod 5) : Option (Fin 28) :=
  (List.finRange 28).find? (fun q ↦ decide (bSlot q = slot))

def traceMarkSyls (q : Fin 28) (syls : List (Bool × ℕ)) (stk : List Free5Lit) :
    Option (Fin 28 × List Free5Lit) :=
  match syls with
  | [] => some (q, stk.reverse)
  | (isB, e) :: rest =>
    if !isB then
      let (cid, pos) := aSlot q
      match findASlot (cid, pos + (e : ZMod 5)) with
      | none => none
      | some q' => traceMarkSyls q' rest stk
    else
      let (cid, pos) := bSlot q
      let stk' := stepBCycle cid pos e stk
      match findBSlot (cid, pos + (e : ZMod 5)) with
      | none => none
      | some q' => traceMarkSyls q' rest stk'

/-- Alternating `C₅ * C₅` syllable normal forms of the five star generators `v₀ .. v₄`. -/
def markGenSyls : Fin 5 → List (Bool × ℕ)
  | ⟨0, _⟩ =>
    [
      (false, 1), (true, 1), (false, 4), (true, 4), (false, 4), (true, 1), (false, 1)
    ]
  | ⟨1, _⟩ =>
    [
      (false, 4), (true, 4), (false, 1), (true, 4), (false, 1), (true, 1), (false, 3),
      (true, 2), (false, 1)
    ]
  | ⟨2, _⟩ =>
    [
      (false, 4), (true, 3), (false, 1), (true, 3), (false, 1), (true, 1), (false, 4),
      (true, 1), (false, 4), (true, 3), (false, 1)
    ]
  | ⟨3, _⟩ =>
    [
      (false, 4), (true, 2), (false, 1), (true, 2), (false, 1), (true, 1), (false, 4),
      (true, 2), (false, 4), (true, 4), (false, 1)
    ]
  | ⟨4, _⟩ =>
    [
      (false, 4), (true, 1), (false, 1), (true, 1), (false, 1), (true, 1), (false, 4),
      (true, 3)
    ]

theorem mark_generators_trace_free_basis :
    ∀ i : Fin 5, traceMarkSyls 0 (markGenSyls i) [] = some (0, [Sum.inl i]) := by
  decide

/-- Nonzero residue in `(ZMod 5)ˣ` indexed by `Fin 4` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 4`). -/
def unitRes (u : Fin 4) : ZMod 5 := ((u.1 + 1 : ℕ) : ZMod 5)

/-- Annotated boundary state `(q, isB, x, y)` (`896 = 28 * 2 * 4 * 4` states). -/
structure DecagonState where
  q : Fin 28
  isB : Bool
  x : Fin 4
  y : Fin 4
  deriving DecidableEq

/-- `56 = 28 * 2` packed 64-bit potential rows (16 4-bit nibbles `(x, y)` per `(q, isB)`). -/
def decagonPotRow (qi : ℕ) (isB : Bool) : UInt64 :=
  match qi, isB with
  | 0, false => 0x0200030011000100
  | 0, true => 0x2122422221231132
  | 1, false => 0x1030102110302040
  | 1, true => 0x1300120022002200
  | 2, false => 0x5444114211111121
  | 2, true => 0x1200330011011100
  | 3, false => 0x1310120012002200
  | 3, true => 0x1221222212211321
  | 4, false => 0x0002000400030002
  | 4, true => 0x0001000200030005
  | 5, false => 0x2002100120023113
  | 5, true => 0x0103001200120103
  | 6, false => 0x1200210011004210
  | 6, true => 0x3001100110011012
  | 7, false => 0x0021001200110124
  | 7, true => 0x1012100110013001
  | 8, false => 0x2332311311112112
  | 8, true => 0x3100100010003100
  | 9, false => 0x2000400030002000
  | 9, true => 0x0005000300020001
  | 10, false => 0x0131002100210022
  | 10, true => 0x1321122122221221
  | 11, false => 0x0020003000110010
  | 11, true => 0x1132212342222122
  | 12, false => 0x0301120103010402
  | 12, true => 0x2200220012001300
  | 13, false => 0x4445241111111211
  | 13, true => 0x1100110133001200
  | 14, false => 0x1100100010005000
  | 14, true => 0x0001000510110003
  | 15, false => 0x0301020102010204
  | 15, true => 0x0004000100020003
  | 16, false => 0x0213011201110221
  | 16, true => 0x0002000200030002
  | 17, false => 0x0510021001100140
  | 17, true => 0x2000100010004010
  | 18, false => 0x1021101110113012
  | 18, true => 0x1200410011002100
  | 19, false => 0x2222212111111121
  | 19, true => 0x1000300020004000
  | 20, false => 0x1003100230022002
  | 20, true => 0x0021002200350021
  | 21, false => 0x3001200120032002
  | 21, true => 0x0021003500220021
  | 22, false => 0x3120211011101220
  | 22, true => 0x0002000300020002
  | 23, false => 0x1201110111012103
  | 23, true => 0x2100110041001200
  | 24, false => 0x0150012001100410
  | 24, true => 0x4010100010002000
  | 25, false => 0x2222121211111211
  | 25, true => 0x4000200030001000
  | 26, false => 0x1030102010204020
  | 26, true => 0x0003000200010004
  | 27, false => 0x0011000100010005
  | 27, true => 0x0003101100050001
  | _, _ => 0

def decagonPot (s : DecagonState) : ℤ :=
  let shift : UInt64 := ((s.x.1 * 4 + s.y.1) * 4).toUInt64
  (((decagonPotRow s.q.1 s.isB >>> shift) &&& 15).toNat : ℤ)

private lemma decagonPot_bounds_aux :
    ∀ (q : Fin 28) (isB : Bool) (x y : Fin 4),
      0 ≤ decagonPot ⟨q, isB, x, y⟩ ∧ decagonPot ⟨q, isB, x, y⟩ ≤ 5 := by
  decide

theorem decagonPot_bounds (s : DecagonState) :
    0 ≤ decagonPot s ∧ decagonPot s ≤ 5 :=
  decagonPot_bounds_aux s.q s.isB s.x s.y

def sameGenCycle (isB : Bool) (q r : Fin 28) : Bool :=
  if isB then decide ((bSlot q).1 = (bSlot r).1) else decide ((aSlot q).1 = (aSlot r).1)

def turnLabel (isB : Bool) (q r : Fin 28) : ZMod 5 :=
  if isB then (bSlot r).2 - (bSlot q).2 else (aSlot r).2 - (aSlot q).2

/-- Valid annotated disk-boundary transition in `G_{2-syl}` (`22,360` transitions across `896`
states): either continuing the same face (`z = x`, weight `+1`) or changing to an outgoing face
`(u, v)` (`w = -2` if `z = x + u ∧ y + v = 0`, `-3` if `z = x + u ∧ y + v ≠ 0`, `-5` otherwise). -/
def ValidDecagonStep (src dst : DecagonState) (w : ℤ) : Prop :=
  src.q ≠ dst.q ∧
  sameGenCycle src.isB src.q dst.q = true ∧
  dst.isB = !src.isB ∧
  let z := turnLabel src.isB src.q dst.q
  ((z = unitRes src.x ∧ dst.x = src.y ∧ dst.y = src.x ∧ w = 1) ∨
   ∃ u v : Fin 4,
     dst.x = v ∧ dst.y = u ∧
     ((z = unitRes src.x + unitRes u ∧ unitRes src.y + unitRes v = 0 ∧ w = -2) ∨
      (z = unitRes src.x + unitRes u ∧ unitRes src.y + unitRes v ≠ 0 ∧ w = -3) ∨
      (z ≠ unitRes src.x + unitRes u ∧ w = -5)))

private def checkNonTrivEdge (q r : Fin 28) (isB : Bool) : Bool :=
  let z := turnLabel isB q r
  (List.finRange 4).all fun x ↦
    (List.finRange 4).all fun y ↦
      let pSrc := decagonPot ⟨q, isB, x, y⟩
      let ok1 :=
        if z == unitRes x then decide (pSrc + 1 ≤ decagonPot ⟨r, !isB, y, x⟩) else true
      let ok2 :=
        (List.finRange 4).all fun u ↦
          if z == unitRes x + unitRes u then
            (List.finRange 4).all fun v ↦
              let w : ℤ := if unitRes y + unitRes v == 0 then -2 else -3
              decide (pSrc + w ≤ decagonPot ⟨r, !isB, v, u⟩)
          else true
      ok1 && ok2

private def checkSourceEdges (q : Fin 28) (isB : Bool) : Bool :=
  (List.finRange 28).all fun r ↦
    if q != r && sameGenCycle isB q r then checkNonTrivEdge q r isB else true

private lemma checkAllSources_true :
    ∀ (q : Fin 28) (isB : Bool), checkSourceEdges q isB = true := by
  decide

private lemma checkNonTrivEdge_of_valid {q r : Fin 28} {isB : Bool}
    (hne : q ≠ r) (hcyc : sameGenCycle isB q r = true) :
    checkNonTrivEdge q r isB = true := by
  have hall := checkAllSources_true q isB
  unfold checkSourceEdges at hall
  rw [List.all_eq_true] at hall
  have hr := hall r (List.mem_finRange r)
  have hcond : (q != r && sameGenCycle isB q r) = true := by
    simp [bne_iff_ne, hne, hcyc]
  simpa [hcond] using hr

theorem decagon_step_potential_bound {src dst : DecagonState} {w : ℤ}
    (hstep : ValidDecagonStep src dst w) :
    decagonPot src + w ≤ decagonPot dst := by
  rcases src with ⟨q, isB, x, y⟩
  rcases dst with ⟨r, isB', x', y'⟩
  rcases hstep with ⟨hne, hcyc, hflip, hcases⟩
  simp only at hne hcyc hflip hcases
  subst hflip
  have hedge := checkNonTrivEdge_of_valid hne hcyc
  unfold checkNonTrivEdge at hedge
  rw [List.all_eq_true] at hedge
  have hx := hedge x (List.mem_finRange x)
  rw [List.all_eq_true] at hx
  have hxy := hx y (List.mem_finRange y)
  rw [Bool.and_eq_true] at hxy
  rcases hcases with ⟨hz, hx', hy', hw'⟩ | ⟨u, v, hx', hy', hsub⟩
  · rw [hx', hy', hw']
    have hok1 := hxy.1
    have hzb : (turnLabel isB q r == unitRes x) = true := beq_iff_eq.mpr hz
    simpa [hzb] using hok1
  · rw [hx', hy']
    rcases hsub with ⟨hzu, hyv0, hw'⟩ | ⟨hzu, hyv1, hw'⟩ | ⟨_, hw'⟩
    · rw [hw']
      have hok2 := hxy.2
      rw [List.all_eq_true] at hok2
      have hu := hok2 u (List.mem_finRange u)
      have hzub : (turnLabel isB q r == unitRes x + unitRes u) = true := beq_iff_eq.mpr hzu
      simp only [hzub, ↓reduceIte, List.all_eq_true] at hu
      have hv := hu v (List.mem_finRange v)
      have hyvb : (unitRes y + unitRes v == 0) = true := beq_iff_eq.mpr hyv0
      simpa [hyvb] using hv
    · rw [hw']
      have hok2 := hxy.2
      rw [List.all_eq_true] at hok2
      have hu := hok2 u (List.mem_finRange u)
      have hzub : (turnLabel isB q r == unitRes x + unitRes u) = true := beq_iff_eq.mpr hzu
      simp only [hzub, ↓reduceIte, List.all_eq_true] at hu
      have hv := hu v (List.mem_finRange v)
      have hyvb : (unitRes y + unitRes v == 0) = false := beq_eq_false_iff_ne.mpr hyv1
      simpa [hyvb] using hv
    · rw [hw']
      have hsrc := (decagonPot_bounds ⟨q, isB, x, y⟩).2
      have hdst := (decagonPot_bounds ⟨r, !isB, v, u⟩).1
      omega

/-- Inductive valid annotated boundary walk starting from `s`. -/
inductive ValidDecagonWalk : DecagonState → List (DecagonState × ℤ) → DecagonState → Prop
  | nil (s : DecagonState) : ValidDecagonWalk s [] s
  | cons {s mid t : DecagonState} {w : ℤ} {rest : List (DecagonState × ℤ)}
      (hstep : ValidDecagonStep s mid w) (hrest : ValidDecagonWalk mid rest t) :
      ValidDecagonWalk s ((mid, w) :: rest) t

private lemma decagon_walk_telescope {s t : DecagonState} {steps : List (DecagonState × ℤ)}
    (hw : ValidDecagonWalk s steps t) :
    decagonPot s + (steps.map Prod.snd).sum ≤ decagonPot t := by
  induction hw with
  | nil s => simp
  | cons hstep _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := decagon_step_potential_bound hstep
    omega

theorem decagon_walk_turn_weight_le_five {s t : DecagonState} {steps : List (DecagonState × ℤ)}
    (hw : ValidDecagonWalk s steps t) :
    (steps.map Prod.snd).sum ≤ 5 := by
  have htel := decagon_walk_telescope hw
  have hs := (decagonPot_bounds s).1
  have ht := (decagonPot_bounds t).2
  omega

theorem decagon_no_endblock_boundary_walk
    (intVerts openBdy : List (ℕ × ℕ)) (attach : ℕ × ℕ) (F : ℤ) (I J : ℕ)
    (hattach : 2 ≤ attach.1)
    (heuler : F = 1 + (I : ℤ) - (intVerts.length : ℤ))
    (hperim : 10 * F = ((attach :: openBdy).length : ℤ) + 4 * (I : ℤ) - 2 * (J : ℤ))
    (harcs1 : (intVerts.map Prod.snd).sum + ((attach :: openBdy).map Prod.snd).sum = 2 * J)
    (hdeg : (intVerts.map Prod.fst).sum + ((attach :: openBdy).map Prod.fst).sum =
      2 * (attach :: openBdy).length + 2 * I)
    (hint : ∀ vc ∈ intVerts, 3 ≤ vc.1 ∧ (vc.1 = 3 → 1 ≤ vc.2))
    {s t : DecagonState} {steps : List (DecagonState × ℤ)}
    (hwalk : ValidDecagonWalk s steps t)
    (hdom : (openBdy.map bdyTurnWeight).sum ≤ (steps.map Prod.snd).sum) :
    False := by
  have h9 := open_endblock_turn_weight_ge_nine intVerts openBdy attach F I J
    hattach heuler hperim harcs1 hdeg hint
  have h5 := decagon_walk_turn_weight_le_five hwalk
  omega

/-- Index-5 retraction `(b₀, b₁, b₂, b₃, b₄) ↦ (x, y, y⁻¹, x⁻¹, 1)` killing every cyclic-step
decagon product in an arbitrary group `H` (and descending from `Y(G_{2-syl})` onto any 2-generated
group `H = ⟨x, y⟩` satisfying `x⁵ = y⁵ = 1`, in particular `C₅ * C₅`). -/
def decagonRetract {H : Type*} [Group H] (x y : H) (i : ℕ) : H :=
  match i % 5 with
  | 0 => x
  | 1 => y
  | 2 => y⁻¹
  | 3 => x⁻¹
  | _ => 1

theorem decagon_kernel_retraction_vanishes {H : Type*} [Group H] (x y : H)
    (k d : Fin 5) (hd : d ≠ 0) (c : ℤ) :
    decagonRetract x y k.1 ^ c * decagonRetract x y (k.1 + d.1) ^ c *
      decagonRetract x y (k.1 + 2 * d.1) ^ c * decagonRetract x y (k.1 + 3 * d.1) ^ c *
      decagonRetract x y (k.1 + 4 * d.1) ^ c = 1 := by
  have hd0 : d.1 ≠ 0 := fun h ↦ hd (Fin.ext h)
  rcases k with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · omega

/-! ## Section 2: Universal 4-Decagon `SL₂(F)` Trace Collapse & Sharp `PSL₂(𝔽₁₁)` Witness -/

/-- Explicit `2 × 2` matrix over a commutative ring `R`, avoiding `Finset.sum` overhead in
polynomial `SL₂(R)` identities and computable evaluation. -/
structure Mat2 (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

namespace Mat2

@[ext]
lemma ext {R : Type*} {X Y : Mat2 R}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) : X = Y := by
  cases X; cases Y; simp_all

section RingOps
variable {R : Type*} [CommRing R]

instance : One (Mat2 R) := ⟨⟨1, 0, 0, 1⟩⟩

instance : Mul (Mat2 R) :=
  ⟨fun X Y ↦ ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
              X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩⟩

instance : Add (Mat2 R) := ⟨fun X Y ↦ ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩⟩

instance : Sub (Mat2 R) := ⟨fun X Y ↦ ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩⟩

instance : Neg (Mat2 R) := ⟨fun X ↦ ⟨-X.a, -X.b, -X.c, -X.d⟩⟩

def smul (k : R) (X : Mat2 R) : Mat2 R := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩

def det (X : Mat2 R) : R := X.a * X.d - X.b * X.c

def tr (X : Mat2 R) : R := X.a + X.d

/-- Adjugate matrix (equal to `X⁻¹` whenever `X.det = 1`). -/
def adj (X : Mat2 R) : Mat2 R := ⟨X.d, -X.b, -X.c, X.a⟩

def npow : ℕ → Mat2 R → Mat2 R
  | 0, _ => 1
  | n + 1, X => npow n X * X

instance : Pow (Mat2 R) ℕ := ⟨fun X n ↦ npow n X⟩

def IsScalar (X : Mat2 R) : Prop := X.b = 0 ∧ X.c = 0 ∧ X.a = X.d

@[simp] lemma one_a : (1 : Mat2 R).a = 1 := rfl
@[simp] lemma one_b : (1 : Mat2 R).b = 0 := rfl
@[simp] lemma one_c : (1 : Mat2 R).c = 0 := rfl
@[simp] lemma one_d : (1 : Mat2 R).d = 1 := rfl

@[simp] lemma mul_a (X Y : Mat2 R) : (X * Y).a = X.a * Y.a + X.b * Y.c := rfl
@[simp] lemma mul_b (X Y : Mat2 R) : (X * Y).b = X.a * Y.b + X.b * Y.d := rfl
@[simp] lemma mul_c (X Y : Mat2 R) : (X * Y).c = X.c * Y.a + X.d * Y.c := rfl
@[simp] lemma mul_d (X Y : Mat2 R) : (X * Y).d = X.c * Y.b + X.d * Y.d := rfl

@[simp] lemma sub_a (X Y : Mat2 R) : (X - Y).a = X.a - Y.a := rfl
@[simp] lemma sub_b (X Y : Mat2 R) : (X - Y).b = X.b - Y.b := rfl
@[simp] lemma sub_c (X Y : Mat2 R) : (X - Y).c = X.c - Y.c := rfl
@[simp] lemma sub_d (X Y : Mat2 R) : (X - Y).d = X.d - Y.d := rfl

@[simp] lemma neg_a (X : Mat2 R) : (-X).a = -X.a := rfl
@[simp] lemma neg_b (X : Mat2 R) : (-X).b = -X.b := rfl
@[simp] lemma neg_c (X : Mat2 R) : (-X).c = -X.c := rfl
@[simp] lemma neg_d (X : Mat2 R) : (-X).d = -X.d := rfl

@[simp] lemma smul_a (k : R) (X : Mat2 R) : (smul k X).a = k * X.a := rfl
@[simp] lemma smul_b (k : R) (X : Mat2 R) : (smul k X).b = k * X.b := rfl
@[simp] lemma smul_c (k : R) (X : Mat2 R) : (smul k X).c = k * X.c := rfl
@[simp] lemma smul_d (k : R) (X : Mat2 R) : (smul k X).d = k * X.d := rfl

@[simp] lemma adj_a (X : Mat2 R) : X.adj.a = X.d := rfl
@[simp] lemma adj_b (X : Mat2 R) : X.adj.b = -X.b := rfl
@[simp] lemma adj_c (X : Mat2 R) : X.adj.c = -X.c := rfl
@[simp] lemma adj_d (X : Mat2 R) : X.adj.d = X.a := rfl

@[simp] lemma pow_zero_mat (X : Mat2 R) : X ^ (0 : ℕ) = 1 := rfl
@[simp] lemma pow_succ_mat (X : Mat2 R) (n : ℕ) : X ^ (n + 1) = X ^ n * X := rfl

lemma mul_assoc_mat (X Y Z : Mat2 R) : X * Y * Z = X * (Y * Z) := by
  ext <;> simp <;> ring

lemma one_mul_mat (X : Mat2 R) : (1 : Mat2 R) * X = X := by
  ext <;> simp

lemma mul_one_mat (X : Mat2 R) : X * (1 : Mat2 R) = X := by
  ext <;> simp

lemma mul_adj_of_det_one {X : Mat2 R} (h : X.det = 1) : X * X.adj = 1 := by
  have hd : X.a * X.d - X.b * X.c = 1 := h
  ext <;> simp
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

lemma adj_mul_of_det_one {X : Mat2 R} (h : X.det = 1) : X.adj * X = 1 := by
  have hd : X.a * X.d - X.b * X.c = 1 := h
  ext <;> simp
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

lemma eq_smul_one_of_isScalar {X : Mat2 R} (hs : X.IsScalar) :
    X = smul X.a 1 := by
  rcases hs with ⟨hb, hc, had⟩
  ext <;> simp [hb, hc, had]

end RingOps
end Mat2

/-- Degree-4 Cayley–Hamilton trace polynomial `z⁴ - 3z² + 1` for projective order `5` in `SL₂`. -/
def f5Poly {R : Type*} [CommRing R] (z : R) : R :=
  z ^ 4 - 3 * z ^ 2 + 1

theorem mat2_pow_five_cayley_hamilton {R : Type*} [CommRing R] (M : Mat2 R) (hdet : M.det = 1) :
    M ^ 5 = Mat2.smul (f5Poly M.tr) M - Mat2.smul (M.tr ^ 3 - 2 * M.tr) (1 : Mat2 R) := by
  have hd : M.a * M.d - M.b * M.c = 1 := hdet
  have h5 : M ^ 5 = M * M * M * M * M := by
    change ((((1 * M) * M) * M) * M) * M = M * M * M * M * M
    rw [Mat2.one_mul_mat]
  rw [h5]
  ext <;> simp [Mat2.tr, f5Poly]
  · linear_combination
      (2 * M.d - M.d ^ 3 - 2 * M.b * M.c * M.d + 3 * M.a - 4 * M.a * M.d ^ 2 -
          3 * M.a * M.b * M.c - 6 * M.a ^ 2 * M.d - 4 * M.a ^ 3) * hd
  · linear_combination
      (M.b - 3 * M.b * M.d ^ 2 - M.b ^ 2 * M.c - 5 * M.a * M.b * M.d - 3 * M.a ^ 2 * M.b) * hd
  · linear_combination
      (M.c - 3 * M.c * M.d ^ 2 - M.b * M.c ^ 2 - 5 * M.a * M.c * M.d - 3 * M.a ^ 2 * M.c) * hd
  · linear_combination
      (3 * M.d - 4 * M.d ^ 3 - 3 * M.b * M.c * M.d + 2 * M.a - 6 * M.a * M.d ^ 2 -
          2 * M.a * M.b * M.c - 4 * M.a ^ 2 * M.d - M.a ^ 3) * hd

theorem mat2_fricke_trace_identities {R : Type*} [CommRing R] (A B : Mat2 R)
    (hA : A.det = 1) (hB : B.det = 1) :
    (A * B.adj).tr = A.tr * B.tr - (A * B).tr ∧
    (A ^ 2 * B).tr = A.tr * (A * B).tr - B.tr ∧
    (A ^ 2 * B.adj).tr = (A.tr ^ 2 - 1) * B.tr - A.tr * (A * B).tr ∧
    (A * B * A.adj * B.adj).tr =
      A.tr ^ 2 + B.tr ^ 2 + (A * B).tr ^ 2 - A.tr * B.tr * (A * B).tr - 2 := by
  have hdA : A.a * A.d - A.b * A.c = 1 := hA
  have hdB : B.a * B.d - B.b * B.c = 1 := hB
  have hA2 : A ^ 2 = A * A := by change (1 * A) * A = A * A; rw [Mat2.one_mul_mat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Mat2.tr]; ring
  · rw [hA2]; simp [Mat2.tr]
    linear_combination (-(B.a + B.d)) * hdA
  · rw [hA2]; simp [Mat2.tr]
    linear_combination (-(B.a + B.d)) * hdA
  · simp [Mat2.tr]
    linear_combination (B.d ^ 2 + 2 * B.b * B.c + B.a ^ 2) * hdA +
      (-2 + A.d ^ 2 + 2 * A.a * A.d + A.a ^ 2) * hdB

private lemma f5Poly_roots_of_golden {K : Type*} [CommRing K] [IsDomain K] {φ z : K}
    (hφ : φ ^ 2 = φ + 1) (hz : f5Poly z = 0) :
    z = φ ∨ z = -φ ∨ z = φ - 1 ∨ z = 1 - φ := by
  have hfac : (z - φ) * (z + φ) * (z - (φ - 1)) * (z + (φ - 1)) = 0 := by
    have hφ0 : φ ^ 2 - φ - 1 = 0 := by linear_combination hφ
    unfold f5Poly at hz
    linear_combination hz + (-2 * z ^ 2 + φ ^ 2 - φ + 1) * hφ0
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination h4)))

private lemma four_decagon_poly_collapse_of_golden {K : Type*} [CommRing K] [IsDomain K]
    {φ t s x : K} (hφ : φ ^ 2 = φ + 1)
    (ht : f5Poly t = 0) (hs : f5Poly s = 0) (hx : f5Poly x = 0)
    (h2 : f5Poly (t * s - x) = 0) (h3 : f5Poly (t * x - s) = 0)
    (h4 : f5Poly ((t ^ 2 - 1) * s - t * x) = 0) :
    t ^ 2 + s ^ 2 + x ^ 2 - t * s * x - 4 = 0 := by
  have hφ0 : φ ^ 2 - φ - 1 = 0 := by linear_combination hφ
  rcases f5Poly_roots_of_golden hφ ht with ht' | ht' | ht' | ht'
  · rcases f5Poly_roots_of_golden hφ hs with hs' | hs' | hs' | hs'
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-2) + (1) * φ) * h4 + ((2) + (-1) * φ + (6) * φ ^ 2 + (3) * φ ^ 3 +
            (-11) * φ ^ 4 + (-2) * φ ^ 5 + (3) * φ ^ 6 + (10) * φ ^ 7 + (-5) * φ ^ 8 +
            (-6) * φ ^ 9 + (5) * φ ^ 10 + (-1) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-13) + (8) * φ) * h3 + ((-21) + (13) * φ) * h4 + ((-30) + (51) * φ +
            (18) * φ ^ 2 + (-79) * φ ^ 3 + (69) * φ ^ 4 + (46) * φ ^ 5 + (-132) * φ ^ 6 +
            (-7) * φ ^ 7 + (103) * φ ^ 8 + (1) * φ ^ 9 + (-44) * φ ^ 10 +
            (-13) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-16) + (10) * φ) * h2 + ((-36) + (22) * φ) * h3 + ((-17) + (-1) * φ +
            (-78) * φ ^ 2 + (94) * φ ^ 3 + (84) * φ ^ 4 + (-8) * φ ^ 5 + (-20) * φ ^ 6 +
            (-32) * φ ^ 7) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-13) + (8) * φ) * h3 + ((-21) + (13) * φ) * h4 + ((-30) + (51) * φ +
            (18) * φ ^ 2 + (-79) * φ ^ 3 + (69) * φ ^ 4 + (46) * φ ^ 5 + (-132) * φ ^ 6 +
            (-7) * φ ^ 7 + (103) * φ ^ 8 + (1) * φ ^ 9 + (-44) * φ ^ 10 +
            (-13) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-2) + (1) * φ) * h4 + ((2) + (-1) * φ + (6) * φ ^ 2 + (3) * φ ^ 3 +
            (-11) * φ ^ 4 + (-2) * φ ^ 5 + (3) * φ ^ 6 + (10) * φ ^ 7 + (-5) * φ ^ 8 +
            (-6) * φ ^ 9 + (5) * φ ^ 10 + (-1) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-16) + (10) * φ) * h2 + ((-36) + (22) * φ) * h3 + ((-17) + (-1) * φ +
            (-78) * φ ^ 2 + (94) * φ ^ 3 + (84) * φ ^ 4 + (-8) * φ ^ 5 + (-20) * φ ^ 6 +
            (-32) * φ ^ 7) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-36) + (22) * φ) * h2 + ((-16) + (10) * φ) * h3 + ((-17) + (-1) * φ +
            (-78) * φ ^ 2 + (94) * φ ^ 3 + (84) * φ ^ 4 + (-8) * φ ^ 5 + (-20) * φ ^ 6 +
            (-32) * φ ^ 7) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (-2) * φ) * h4 + ((7) * φ + (-4) * φ ^ 2 + (24) * φ ^ 4 + (-72) * φ ^ 5 +
            (62) * φ ^ 6 + (20) * φ ^ 7 + (-70) * φ ^ 8 + (50) * φ ^ 9 + (-16) * φ ^ 10 +
            (2) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-36) + (22) * φ) * h2 + ((-16) + (10) * φ) * h3 + ((-17) + (-1) * φ +
            (-78) * φ ^ 2 + (94) * φ ^ 3 + (84) * φ ^ 4 + (-8) * φ ^ 5 + (-20) * φ ^ 6 +
            (-32) * φ ^ 7) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (-2) * φ) * h4 + ((7) * φ + (-4) * φ ^ 2 + (24) * φ ^ 4 + (-72) * φ ^ 5 +
            (62) * φ ^ 6 + (20) * φ ^ 7 + (-70) * φ ^ 8 + (50) * φ ^ 9 + (-16) * φ ^ 10 +
            (2) * φ ^ 11) * hφ0
  · rcases f5Poly_roots_of_golden hφ hs with hs' | hs' | hs' | hs'
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-13) + (8) * φ) * h3 + ((-21) + (13) * φ) * h4 + ((-30) + (51) * φ +
            (18) * φ ^ 2 + (-79) * φ ^ 3 + (69) * φ ^ 4 + (46) * φ ^ 5 + (-132) * φ ^ 6 +
            (-7) * φ ^ 7 + (103) * φ ^ 8 + (1) * φ ^ 9 + (-44) * φ ^ 10 +
            (-13) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-2) + (1) * φ) * h4 + ((2) + (-1) * φ + (6) * φ ^ 2 + (3) * φ ^ 3 +
            (-11) * φ ^ 4 + (-2) * φ ^ 5 + (3) * φ ^ 6 + (10) * φ ^ 7 + (-5) * φ ^ 8 +
            (-6) * φ ^ 9 + (5) * φ ^ 10 + (-1) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-16) + (10) * φ) * h2 + ((-36) + (22) * φ) * h3 + ((-17) + (-1) * φ +
            (-78) * φ ^ 2 + (94) * φ ^ 3 + (84) * φ ^ 4 + (-8) * φ ^ 5 + (-20) * φ ^ 6 +
            (-32) * φ ^ 7) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-2) + (1) * φ) * h4 + ((2) + (-1) * φ + (6) * φ ^ 2 + (3) * φ ^ 3 +
            (-11) * φ ^ 4 + (-2) * φ ^ 5 + (3) * φ ^ 6 + (10) * φ ^ 7 + (-5) * φ ^ 8 +
            (-6) * φ ^ 9 + (5) * φ ^ 10 + (-1) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-13) + (8) * φ) * h3 + ((-21) + (13) * φ) * h4 + ((-30) + (51) * φ +
            (18) * φ ^ 2 + (-79) * φ ^ 3 + (69) * φ ^ 4 + (46) * φ ^ 5 + (-132) * φ ^ 6 +
            (-7) * φ ^ 7 + (103) * φ ^ 8 + (1) * φ ^ 9 + (-44) * φ ^ 10 +
            (-13) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-16) + (10) * φ) * h2 + ((-36) + (22) * φ) * h3 + ((-17) + (-1) * φ +
            (-78) * φ ^ 2 + (94) * φ ^ 3 + (84) * φ ^ 4 + (-8) * φ ^ 5 + (-20) * φ ^ 6 +
            (-32) * φ ^ 7) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-36) + (22) * φ) * h2 + ((-16) + (10) * φ) * h3 + ((-17) + (-1) * φ +
            (-78) * φ ^ 2 + (94) * φ ^ 3 + (84) * φ ^ 4 + (-8) * φ ^ 5 + (-20) * φ ^ 6 +
            (-32) * φ ^ 7) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (-2) * φ) * h4 + ((7) * φ + (-4) * φ ^ 2 + (24) * φ ^ 4 + (-72) * φ ^ 5 +
            (62) * φ ^ 6 + (20) * φ ^ 7 + (-70) * φ ^ 8 + (50) * φ ^ 9 + (-16) * φ ^ 10 +
            (2) * φ ^ 11) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-36) + (22) * φ) * h2 + ((-16) + (10) * φ) * h3 + ((-17) + (-1) * φ +
            (-78) * φ ^ 2 + (94) * φ ^ 3 + (84) * φ ^ 4 + (-8) * φ ^ 5 + (-20) * φ ^ 6 +
            (-32) * φ ^ 7) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (-2) * φ) * h4 + ((7) * φ + (-4) * φ ^ 2 + (24) * φ ^ 4 + (-72) * φ ^ 5 +
            (62) * φ ^ 6 + (20) * φ ^ 7 + (-70) * φ ^ 8 + (50) * φ ^ 9 + (-16) * φ ^ 10 +
            (2) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
  · rcases f5Poly_roots_of_golden hφ hs with hs' | hs' | hs' | hs'
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) * φ) * h4 + ((3) + (1) * φ + (-6) * φ ^ 3 + (-6) * φ ^ 4 + (8) * φ ^ 5 +
            (6) * φ ^ 6 + (-10) * φ ^ 8 + (6) * φ ^ 10 + (-2) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-8) + (2) * φ) * h2 + ((2) + (-2) * φ) * h3 + ((8) + (-23) * φ + (-8) * φ ^ 2 +
            (56) * φ ^ 3 + (-52) * φ ^ 4 + (18) * φ ^ 5 + (-2) * φ ^ 6) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) * φ) * h4 + ((3) + (1) * φ + (-6) * φ ^ 3 + (-6) * φ ^ 4 + (8) * φ ^ 5 +
            (6) * φ ^ 6 + (-10) * φ ^ 8 + (6) * φ ^ 10 + (-2) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-8) + (2) * φ) * h2 + ((2) + (-2) * φ) * h3 + ((8) + (-23) * φ + (-8) * φ ^ 2 +
            (56) * φ ^ 3 + (-52) * φ ^ 4 + (18) * φ ^ 5 + (-2) * φ ^ 6) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (-2) * φ) * h2 + ((-8) + (2) * φ) * h3 + ((8) + (-23) * φ + (-8) * φ ^ 2 +
            (56) * φ ^ 3 + (-52) * φ ^ 4 + (18) * φ ^ 5 + (-2) * φ ^ 6) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-5) + (-8) * φ) * h3 + ((-8) + (-13) * φ) * h4 + ((-17) + (235) * φ +
            (-1247) * φ ^ 2 + (3801) * φ ^ 3 + (-8120) * φ ^ 4 + (12093) * φ ^ 5 +
            (-12459) * φ ^ 6 + (8717) * φ ^ 7 + (-4013) * φ ^ 8 + (1154) * φ ^ 9 +
            (-187) * φ ^ 10 + (13) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-1) + (-1) * φ) * h4 + ((3) + (1) * φ + (-2) * φ ^ 2 + (-12) * φ ^ 4 +
            (12) * φ ^ 5 + (17) * φ ^ 6 + (-24) * φ ^ 7 + (1) * φ ^ 8 + (11) * φ ^ 9 +
            (-6) * φ ^ 10 + (1) * φ ^ 11) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (-2) * φ) * h2 + ((-8) + (2) * φ) * h3 + ((8) + (-23) * φ + (-8) * φ ^ 2 +
            (56) * φ ^ 3 + (-52) * φ ^ 4 + (18) * φ ^ 5 + (-2) * φ ^ 6) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-1) + (-1) * φ) * h4 + ((3) + (1) * φ + (-2) * φ ^ 2 + (-12) * φ ^ 4 +
            (12) * φ ^ 5 + (17) * φ ^ 6 + (-24) * φ ^ 7 + (1) * φ ^ 8 + (11) * φ ^ 9 +
            (-6) * φ ^ 10 + (1) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-5) + (-8) * φ) * h3 + ((-8) + (-13) * φ) * h4 + ((-17) + (235) * φ +
            (-1247) * φ ^ 2 + (3801) * φ ^ 3 + (-8120) * φ ^ 4 + (12093) * φ ^ 5 +
            (-12459) * φ ^ 6 + (8717) * φ ^ 7 + (-4013) * φ ^ 8 + (1154) * φ ^ 9 +
            (-187) * φ ^ 10 + (13) * φ ^ 11) * hφ0
  · rcases f5Poly_roots_of_golden hφ hs with hs' | hs' | hs' | hs'
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) * φ) * h4 + ((3) + (1) * φ + (-6) * φ ^ 3 + (-6) * φ ^ 4 + (8) * φ ^ 5 +
            (6) * φ ^ 6 + (-10) * φ ^ 8 + (6) * φ ^ 10 + (-2) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-8) + (2) * φ) * h2 + ((2) + (-2) * φ) * h3 + ((8) + (-23) * φ + (-8) * φ ^ 2 +
            (56) * φ ^ 3 + (-52) * φ ^ 4 + (18) * φ ^ 5 + (-2) * φ ^ 6) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((3) + (-1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) * φ) * h4 + ((3) + (1) * φ + (-6) * φ ^ 3 + (-6) * φ ^ 4 + (8) * φ ^ 5 +
            (6) * φ ^ 6 + (-10) * φ ^ 8 + (6) * φ ^ 10 + (-2) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-8) + (2) * φ) * h2 + ((2) + (-2) * φ) * h3 + ((8) + (-23) * φ + (-8) * φ ^ 2 +
            (56) * φ ^ 3 + (-52) * φ ^ 4 + (18) * φ ^ 5 + (-2) * φ ^ 6) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (-2) * φ) * h2 + ((-8) + (2) * φ) * h3 + ((8) + (-23) * φ + (-8) * φ ^ 2 +
            (56) * φ ^ 3 + (-52) * φ ^ 4 + (18) * φ ^ 5 + (-2) * φ ^ 6) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-1) + (-1) * φ) * h4 + ((3) + (1) * φ + (-2) * φ ^ 2 + (-12) * φ ^ 4 +
            (12) * φ ^ 5 + (17) * φ ^ 6 + (-24) * φ ^ 7 + (1) * φ ^ 8 + (11) * φ ^ 9 +
            (-6) * φ ^ 10 + (1) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-5) + (-8) * φ) * h3 + ((-8) + (-13) * φ) * h4 + ((-17) + (235) * φ +
            (-1247) * φ ^ 2 + (3801) * φ ^ 3 + (-8120) * φ ^ 4 + (12093) * φ ^ 5 +
            (-12459) * φ ^ 6 + (8717) * φ ^ 7 + (-4013) * φ ^ 8 + (1154) * φ ^ 9 +
            (-187) * φ ^ 10 + (13) * φ ^ 11) * hφ0
    · rcases f5Poly_roots_of_golden hφ hx with hx' | hx' | hx' | hx'
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (-2) * φ) * h2 + ((-8) + (2) * φ) * h3 + ((8) + (-23) * φ + (-8) * φ ^ 2 +
            (56) * φ ^ 3 + (-52) * φ ^ 4 + (18) * φ ^ 5 + (-2) * φ ^ 6) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((2) + (1) * φ) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-5) + (-8) * φ) * h3 + ((-8) + (-13) * φ) * h4 + ((-17) + (235) * φ +
            (-1247) * φ ^ 2 + (3801) * φ ^ 3 + (-8120) * φ ^ 4 + (12093) * φ ^ 5 +
            (-12459) * φ ^ 6 + (8717) * φ ^ 7 + (-4013) * φ ^ 8 + (1154) * φ ^ 9 +
            (-187) * φ ^ 10 + (13) * φ ^ 11) * hφ0
      · rw [ht', hs', hx'] at h2 h3 h4 ⊢
        unfold f5Poly at h2 h3 h4
        linear_combination
          ((-1) + (-1) * φ) * h4 + ((3) + (1) * φ + (-2) * φ ^ 2 + (-12) * φ ^ 4 +
            (12) * φ ^ 5 + (17) * φ ^ 6 + (-24) * φ ^ 7 + (1) * φ ^ 8 + (11) * φ ^ 9 +
            (-6) * φ ^ 10 + (1) * φ ^ 11) * hφ0

/-- Quadratic extension `F[φ]/(φ² - φ - 1)` used when `X² - X - 1` has no root in `F`. -/
private structure QuadGold (F : Type*) where
  re : F
  im : F
  deriving DecidableEq

namespace QuadGold

@[ext]
lemma ext {F : Type*} {u v : QuadGold F} (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  cases u; cases v; simp_all

section FieldExt
variable {F : Type*} [Field F]

instance : Zero (QuadGold F) := ⟨⟨0, 0⟩⟩
instance : One (QuadGold F) := ⟨⟨1, 0⟩⟩
instance : Add (QuadGold F) := ⟨fun u v ↦ ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg (QuadGold F) := ⟨fun u ↦ ⟨-u.re, -u.im⟩⟩
instance : Sub (QuadGold F) := ⟨fun u v ↦ ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul (QuadGold F) :=
  ⟨fun u v ↦ ⟨u.re * v.re + u.im * v.im, u.re * v.im + u.im * v.re + u.im * v.im⟩⟩

@[simp] lemma zero_re : (0 : QuadGold F).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadGold F).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadGold F).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadGold F).im = 0 := rfl
@[simp] lemma add_re (u v : QuadGold F) : (u + v).re = u.re + v.re := rfl
@[simp] lemma add_im (u v : QuadGold F) : (u + v).im = u.im + v.im := rfl
@[simp] lemma neg_re (u : QuadGold F) : (-u).re = -u.re := rfl
@[simp] lemma neg_im (u : QuadGold F) : (-u).im = -u.im := rfl
@[simp] lemma sub_re (u v : QuadGold F) : (u - v).re = u.re - v.re := rfl
@[simp] lemma sub_im (u v : QuadGold F) : (u - v).im = u.im - v.im := rfl
@[simp] lemma mul_re (u v : QuadGold F) : (u * v).re = u.re * v.re + u.im * v.im := rfl
@[simp] lemma mul_im (u v : QuadGold F) :
    (u * v).im = u.re * v.im + u.im * v.re + u.im * v.im := rfl

instance : CommRing (QuadGold F) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  natCast n := ⟨(n : F), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast n := ⟨(n : F), 0⟩
  intCast_ofNat n := by
    change (⟨(Int.ofNat n : F), 0⟩ : QuadGold F) = ⟨(n : F), 0⟩
    ext <;> simp
  intCast_negSucc n := by
    change (⟨(Int.negSucc n : F), 0⟩ : QuadGold F) = -⟨((n + 1 : ℕ) : F), 0⟩
    ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadGold F).re = OfNat.ofNat n := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadGold F).im = 0 := rfl

def ofBase : F →+* QuadGold F where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma ofBase_re (a : F) : (ofBase a).re = a := rfl
@[simp] lemma ofBase_im (a : F) : (ofBase a).im = 0 := rfl

def phi : QuadGold F := ⟨0, 1⟩

lemma phi_sq : (phi : QuadGold F) ^ 2 = phi + 1 := by
  rw [sq]
  ext <;> simp [phi]

lemma isDomain_of_no_golden (hno : ¬ ∃ φ : F, φ ^ 2 = φ + 1) : IsDomain (QuadGold F) := by
  have hnt : Nontrivial (QuadGold F) := by
    refine ⟨⟨1, 0⟩, ⟨0, 0⟩, ?_⟩
    intro h10
    exact one_ne_zero (congrArg QuadGold.re h10)
  have hnz : NoZeroDivisors (QuadGold F) := by
    refine ⟨fun {u v} huv ↦ ?_⟩
    by_cases hv : v = 0
    · exact Or.inr hv
    · left
      have h1 : u.re * v.re + u.im * v.im = 0 := congrArg QuadGold.re huv
      have h2 : u.re * v.im + u.im * v.re + u.im * v.im = 0 := congrArg QuadGold.im huv
      by_cases hvim : v.im = 0
      · have hvre : v.re ≠ 0 := by
          intro h0; apply hv; ext <;> simp [h0, hvim]
        have hure : u.re = 0 := (mul_eq_zero.mp (by simpa [hvim] using h1)).resolve_right hvre
        have huim : u.im = 0 :=
          (mul_eq_zero.mp (by simpa [hvim, hure] using h2)).resolve_right hvre
        ext <;> simp [hure, huim]
      · let r : F := -v.re * v.im⁻¹
        have hvre_eq : v.re = -r * v.im := by
          have hinv : v.im⁻¹ * v.im = 1 := inv_mul_cancel₀ hvim
          dsimp [r]
          linear_combination -v.re * hinv
        have hure_eq : u.re = u.im * (r - 1) := by
          have h2' : (u.re - u.im * (r - 1)) * v.im = 0 := by
            have h2sub := h2
            rw [hvre_eq] at h2sub
            linear_combination h2sub
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right hvim)
        have hquad : u.im * v.im * (1 + r - r ^ 2) = 0 := by
          calc
            u.im * v.im * (1 + r - r ^ 2)
              = (u.im * (r - 1)) * (-r * v.im) + u.im * v.im := by ring
            _ = u.re * v.re + u.im * v.im := by rw [← hure_eq, ← hvre_eq]
            _ = 0 := h1
        rcases mul_eq_zero.mp hquad with huvi | hr0
        · have huim : u.im = 0 := (mul_eq_zero.mp huvi).resolve_right hvim
          have hure : u.re = 0 := by simp [hure_eq, huim]
          ext <;> simp [hure, huim]
        · exfalso
          apply hno
          exact ⟨r, by linear_combination -hr0⟩
  exact NoZeroDivisors.to_isDomain (QuadGold F)

end FieldExt
end QuadGold

private lemma f5Poly_eq_zero_or_isScalar_of_pow_five {F : Type*} [Field F] {M : Mat2 F}
    (hdet : M.det = 1) (h5 : M ^ 5 = 1 ∨ M ^ 5 = -1) :
    M.IsScalar ∨ f5Poly M.tr = 0 := by
  by_cases hf : f5Poly M.tr = 0
  · exact Or.inr hf
  · left
    have hch := mat2_pow_five_cayley_hamilton M hdet
    rcases h5 with hpos | hneg
    · rw [hpos] at hch
      have hb : M.b = 0 := by
        have := congrArg Mat2.b hch
        simp only [Mat2.one_b, Mat2.sub_b, Mat2.smul_b, mul_zero, sub_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hf
      have hc : M.c = 0 := by
        have := congrArg Mat2.c hch
        simp only [Mat2.one_c, Mat2.sub_c, Mat2.smul_c, mul_zero, sub_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hf
      have had : f5Poly M.tr * (M.a - M.d) = 0 := by
        have ha := congrArg Mat2.a hch
        have hd := congrArg Mat2.d hch
        simp only [Mat2.one_a, Mat2.one_d, Mat2.sub_a, Mat2.sub_d,
          Mat2.smul_a, Mat2.smul_d] at ha hd
        linear_combination hd - ha
      exact ⟨hb, hc, sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_left hf)⟩
    · rw [hneg] at hch
      have hb : M.b = 0 := by
        have := congrArg Mat2.b hch
        simp only [Mat2.neg_b, Mat2.one_b, neg_zero, Mat2.sub_b, Mat2.smul_b, mul_zero,
          sub_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hf
      have hc : M.c = 0 := by
        have := congrArg Mat2.c hch
        simp only [Mat2.neg_c, Mat2.one_c, neg_zero, Mat2.sub_c, Mat2.smul_c, mul_zero,
          sub_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hf
      have had : f5Poly M.tr * (M.a - M.d) = 0 := by
        have ha := congrArg Mat2.a hch
        have hd := congrArg Mat2.d hch
        simp only [Mat2.neg_a, Mat2.neg_d, Mat2.one_a, Mat2.one_d, Mat2.sub_a, Mat2.sub_d,
          Mat2.smul_a, Mat2.smul_d] at ha hd
        linear_combination hd - ha
      exact ⟨hb, hc, sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_left hf)⟩

private lemma comm_trace_two_of_commute {R : Type*} [CommRing R] {A B : Mat2 R}
    (hA : A.det = 1) (hB : B.det = 1) (hcomm : A * B = B * A) :
    (A * B * A.adj * B.adj).tr = 2 := by
  have h1 : A * B * A.adj * B.adj = (1 : Mat2 R) := by
    calc
      A * B * A.adj * B.adj = B * (A * A.adj) * B.adj := by
        rw [hcomm, Mat2.mul_assoc_mat B A A.adj]
      _ = B * B.adj := by rw [Mat2.mul_adj_of_det_one hA, Mat2.mul_one_mat]
      _ = 1 := Mat2.mul_adj_of_det_one hB
  rw [h1]
  simp [Mat2.tr]
  norm_num

private lemma commute_of_isScalar_left {R : Type*} [CommRing R] {M N : Mat2 R}
    (hs : M.IsScalar) : M * N = N * M := by
  rcases hs with ⟨hb, hc, had⟩
  ext <;> simp [hb, hc, ← had] <;> ring

private lemma smul_mul_left_mat2 {R : Type*} [CommRing R] (k : R) (X Y : Mat2 R) :
    Mat2.smul k X * Y = Mat2.smul k (X * Y) := by
  ext <;> simp <;> ring

private lemma mul_smul_right_mat2 {R : Type*} [CommRing R] (k : R) (X Y : Mat2 R) :
    X * Mat2.smul k Y = Mat2.smul k (X * Y) := by
  ext <;> simp <;> ring

private lemma smul_smul_mat2 {R : Type*} [CommRing R] (k₁ k₂ : R) (X : Mat2 R) :
    Mat2.smul k₁ (Mat2.smul k₂ X) = Mat2.smul (k₁ * k₂) X := by
  ext <;> simp <;> ring

private lemma one_smul_mat2 {R : Type*} [CommRing R] (X : Mat2 R) :
    Mat2.smul (1 : R) X = X := by
  ext <;> simp

private lemma det_mul_mat2 {R : Type*} [CommRing R] (X Y : Mat2 R) :
    (X * Y).det = X.det * Y.det := by
  simp [Mat2.det]; ring

private lemma det_adj_mat2 {R : Type*} [CommRing R] (X : Mat2 R) :
    X.adj.det = X.det := by
  simp [Mat2.det]; ring

theorem four_decagon_sl2_commutator_trace_eq_two {F : Type*} [Field F] (A B : Mat2 F)
    (hA : A.det = 1) (hB : B.det = 1)
    (hA5 : A ^ 5 = 1 ∨ A ^ 5 = -1)
    (hB5 : B ^ 5 = 1 ∨ B ^ 5 = -1)
    (hAB5 : (A * B) ^ 5 = 1 ∨ (A * B) ^ 5 = -1)
    (hAiB5 : (A * B.adj) ^ 5 = 1 ∨ (A * B.adj) ^ 5 = -1)
    (hA2B5 : (A ^ 2 * B) ^ 5 = 1 ∨ (A ^ 2 * B) ^ 5 = -1)
    (hA2iB5 : (A ^ 2 * B.adj) ^ 5 = 1 ∨ (A ^ 2 * B.adj) ^ 5 = -1) :
    (A * B * A.adj * B.adj).tr = 2 := by
  have hdAB : (A * B).det = 1 := by rw [det_mul_mat2, hA, hB, mul_one]
  have hdAiB : (A * B.adj).det = 1 := by rw [det_mul_mat2, det_adj_mat2, hA, hB, mul_one]
  have hA2_eq : A ^ 2 = A * A := by change (1 * A) * A = A * A; rw [Mat2.one_mul_mat]
  have hdA2 : (A ^ 2).det = 1 := by rw [hA2_eq, det_mul_mat2, hA, mul_one]
  have hdA2B : (A ^ 2 * B).det = 1 := by rw [det_mul_mat2, hdA2, hB, mul_one]
  have hdA2iB : (A ^ 2 * B.adj).det = 1 := by rw [det_mul_mat2, det_adj_mat2, hdA2, hB, mul_one]
  rcases f5Poly_eq_zero_or_isScalar_of_pow_five hA hA5 with hsA | hfA
  · exact comm_trace_two_of_commute hA hB (commute_of_isScalar_left hsA)
  rcases f5Poly_eq_zero_or_isScalar_of_pow_five hB hB5 with hsB | hfB
  · exact comm_trace_two_of_commute hA hB (commute_of_isScalar_left hsB).symm
  rcases f5Poly_eq_zero_or_isScalar_of_pow_five hdAB hAB5 with hsAB | hfAB
  · have hB_eq : B = Mat2.smul (A * B).a A.adj := by
      calc
        B = A.adj * (A * B) := by
          rw [← Mat2.mul_assoc_mat, Mat2.adj_mul_of_det_one hA, Mat2.one_mul_mat]
        _ = A.adj * Mat2.smul (A * B).a 1 := by rw [← Mat2.eq_smul_one_of_isScalar hsAB]
        _ = Mat2.smul (A * B).a A.adj := by rw [mul_smul_right_mat2, Mat2.mul_one_mat]
    have hcomm : A * B = B * A := by
      rw [hB_eq, mul_smul_right_mat2, smul_mul_left_mat2,
          Mat2.mul_adj_of_det_one hA, Mat2.adj_mul_of_det_one hA]
    exact comm_trace_two_of_commute hA hB hcomm
  rcases f5Poly_eq_zero_or_isScalar_of_pow_five hdAiB hAiB5 with hsAiB | hfAiB
  · have hA_eq : A = Mat2.smul (A * B.adj).a B := by
      calc
        A = (A * B.adj) * B := by
          rw [Mat2.mul_assoc_mat, Mat2.adj_mul_of_det_one hB, Mat2.mul_one_mat]
        _ = Mat2.smul (A * B.adj).a 1 * B := by rw [← Mat2.eq_smul_one_of_isScalar hsAiB]
        _ = Mat2.smul (A * B.adj).a B := by rw [smul_mul_left_mat2, Mat2.one_mul_mat]
    have hcomm : A * B = B * A := by
      rw [hA_eq, smul_mul_left_mat2, mul_smul_right_mat2]
    exact comm_trace_two_of_commute hA hB hcomm
  rcases f5Poly_eq_zero_or_isScalar_of_pow_five hdA2B hA2B5 with hsA2B | hfA2B
  · have hB_eq : B = Mat2.smul (A ^ 2 * B).a (A.adj * A.adj) := by
      calc
        B = A.adj * (A.adj * (A * A * B)) := by
          rw [Mat2.mul_assoc_mat A A B, ← Mat2.mul_assoc_mat A.adj A (A * B),
              Mat2.adj_mul_of_det_one hA, Mat2.one_mul_mat,
              ← Mat2.mul_assoc_mat A.adj A B, Mat2.adj_mul_of_det_one hA, Mat2.one_mul_mat]
        _ = A.adj * (A.adj * Mat2.smul (A ^ 2 * B).a 1) := by
          rw [← hA2_eq, ← Mat2.eq_smul_one_of_isScalar hsA2B]
        _ = Mat2.smul (A ^ 2 * B).a (A.adj * A.adj) := by
          rw [mul_smul_right_mat2, Mat2.mul_one_mat, mul_smul_right_mat2]
    have hcomm : A * B = B * A := by
      rw [hB_eq, mul_smul_right_mat2, smul_mul_left_mat2,
          ← Mat2.mul_assoc_mat A A.adj A.adj, Mat2.mul_adj_of_det_one hA, Mat2.one_mul_mat,
          Mat2.mul_assoc_mat A.adj A.adj A, Mat2.adj_mul_of_det_one hA, Mat2.mul_one_mat]
    exact comm_trace_two_of_commute hA hB hcomm
  rcases f5Poly_eq_zero_or_isScalar_of_pow_five hdA2iB hA2iB5 with hsA2iB | hfA2iB
  · let k := (A ^ 2 * B.adj).a
    have hk2 : k * k = 1 := by
      have hdetk := hdA2iB
      rw [Mat2.eq_smul_one_of_isScalar hsA2iB] at hdetk
      simpa [Mat2.det, k] using hdetk
    have hA2_smul : A * A = Mat2.smul k B := by
      calc
        A * A = (A ^ 2 * B.adj) * B := by
          rw [← hA2_eq, Mat2.mul_assoc_mat, Mat2.adj_mul_of_det_one hB, Mat2.mul_one_mat]
        _ = Mat2.smul k 1 * B := by rw [← Mat2.eq_smul_one_of_isScalar hsA2iB]
        _ = Mat2.smul k B := by rw [smul_mul_left_mat2, Mat2.one_mul_mat]
    have hB_eq : B = Mat2.smul k (A * A) := by
      calc
        B = Mat2.smul (k * k) B := by rw [hk2, one_smul_mat2]
        _ = Mat2.smul k (Mat2.smul k B) := (smul_smul_mat2 k k B).symm
        _ = Mat2.smul k (A * A) := by rw [← hA2_smul]
    have hcomm : A * B = B * A := by
      rw [hB_eq, mul_smul_right_mat2, smul_mul_left_mat2, Mat2.mul_assoc_mat]
    exact comm_trace_two_of_commute hA hB hcomm
  · have hfr := mat2_fricke_trace_identities A B hA hB
    rw [hfr.1] at hfAiB
    rw [hfr.2.1] at hfA2B
    rw [hfr.2.2.1] at hfA2iB
    rw [hfr.2.2.2]
    by_cases hgold : ∃ φ : F, φ ^ 2 = φ + 1
    · obtain ⟨φ, hφ⟩ := hgold
      have h0 := four_decagon_poly_collapse_of_golden hφ hfA hfB hfAB hfAiB hfA2B hfA2iB
      linear_combination h0
    · let ι := (QuadGold.ofBase : F →+* QuadGold F)
      have hdom : IsDomain (QuadGold F) := QuadGold.isDomain_of_no_golden hgold
      have map_f5 (z : F) (hz : f5Poly z = 0) : f5Poly (ι z) = 0 := by
        unfold f5Poly at hz ⊢
        simpa [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one] using congrArg ι hz
      have h0 := @four_decagon_poly_collapse_of_golden (QuadGold F) _ hdom
        QuadGold.phi (ι A.tr) (ι B.tr) (ι (A * B).tr) QuadGold.phi_sq
        (map_f5 _ hfA) (map_f5 _ hfB) (map_f5 _ hfAB)
        (by simpa [map_sub, map_mul] using map_f5 _ hfAiB)
        (by simpa [map_sub, map_mul] using map_f5 _ hfA2B)
        (by simpa [map_sub, map_mul, map_pow, map_one] using map_f5 _ hfA2iB)
      have hre : A.tr ^ 2 + B.tr ^ 2 + (A * B).tr ^ 2 - A.tr * B.tr * (A * B).tr - 4 = 0 := by
        have h4re : (4 : QuadGold F).re = 4 := rfl
        have := congrArg QuadGold.re h0
        simpa [ι, sq, h4re] using this
      linear_combination hre

def evalMat2Letter {R : Type*} [CommRing R] (A B : Mat2 R) : SignLetter → Mat2 R
  | .a => A
  | .A => A.adj
  | .b => B
  | .B => B.adj

def evalMat2Word {R : Type*} [CommRing R] (A B : Mat2 R) : List SignLetter → Mat2 R
  | [] => 1
  | g :: gs => evalMat2Letter A B g * evalMat2Word A B gs

def psl2F11A : Mat2 (ZMod 11) := ⟨0, 10, 1, 3⟩

def psl2F11B : Mat2 (ZMod 11) := ⟨0, 2, 5, 3⟩

set_option maxRecDepth 65536 in
theorem psl2_f11_three_decagon_j2_witness :
    psl2F11A.det = 1 ∧
    psl2F11B.det = 1 ∧
    psl2F11A ^ 5 = 1 ∧
    psl2F11B ^ 5 = 1 ∧
    (psl2F11A * psl2F11B.adj) ^ 5 = 1 ∧
    (psl2F11A ^ 2 * psl2F11B) ^ 5 = -1 ∧
    (psl2F11A * psl2F11B ^ 2) ^ 5 = -1 ∧
    (psl2F11A * psl2F11B * psl2F11A.adj * psl2F11B.adj).tr = 9 ∧
    (psl2F11A * psl2F11B * psl2F11A.adj * psl2F11B.adj).tr ≠ 2 ∧
    evalMat2Word psl2F11A psl2F11B j2Word ≠ 1 ∧
    evalMat2Word psl2F11A psl2F11B j2Word ≠ -1 := by
  decide

/-! ## Section 3: Two-Pentagon Star Presentation, Infinite-Order `ℤ⁵ ⋊ C₅` Witness & `E₇` Law -/

theorem two_pentagons_iff_v4_and_rev_conj {G : Type*} [Group G] (v₀ v₁ v₂ v₃ v₄ : G) :
    (v₀ * v₁ * v₂ * v₃ * v₄ = 1 ∧ v₀ * v₄ * v₃ * v₂ * v₁ = 1) ↔
    (v₄ = (v₀ * v₁ * v₂ * v₃)⁻¹ ∧ v₀ * (v₁ * v₂ * v₃) = (v₃ * v₂ * v₁) * v₀) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hv4 : v₄ = (v₀ * v₁ * v₂ * v₃)⁻¹ := eq_inv_of_mul_eq_one_right h1
    refine ⟨hv4, ?_⟩
    rw [hv4] at h2
    have h3 : (v₃ * v₂ * v₁) * (v₀ * ((v₀ * v₁ * v₂ * v₃)⁻¹ * v₃ * v₂ * v₁))⁻¹ * v₀ =
        (v₃ * v₂ * v₁) * 1⁻¹ * v₀ := by
      have h2' : v₀ * ((v₀ * v₁ * v₂ * v₃)⁻¹ * v₃ * v₂ * v₁) = 1 := by
        simpa [mul_assoc] using h2
      rw [h2']
    calc
      v₀ * (v₁ * v₂ * v₃) =
          (v₃ * v₂ * v₁) * (v₀ * ((v₀ * v₁ * v₂ * v₃)⁻¹ * v₃ * v₂ * v₁))⁻¹ * v₀ := by group
      _ = (v₃ * v₂ * v₁) * 1⁻¹ * v₀ := h3
      _ = (v₃ * v₂ * v₁) * v₀ := by group
  · rintro ⟨rfl, hrev⟩
    refine ⟨by group, ?_⟩
    calc
      v₀ * (v₀ * v₁ * v₂ * v₃)⁻¹ * v₃ * v₂ * v₁
        = v₀ * (v₁ * v₂ * v₃)⁻¹ * v₀⁻¹ * (v₃ * v₂ * v₁) := by group
      _ = ((v₀ * (v₁ * v₂ * v₃)) * v₀⁻¹)⁻¹ * (v₃ * v₂ * v₁) := by group
      _ = (((v₃ * v₂ * v₁) * v₀) * v₀⁻¹)⁻¹ * (v₃ * v₂ * v₁) := by rw [hrev]
      _ = 1 := by group

/-- Wreath/affine semidirect product `(ZMod 5 → ℤ) ⋊ ZMod 5` modeling zero-sum `ℤ[ζ₅] ⋊ C₅`
translations and cyclic shifts. -/
structure Aff5Z where
  f : ZMod 5 → ℤ
  r : ZMod 5

namespace Aff5Z

@[ext]
lemma ext {u v : Aff5Z} (hf : ∀ i, u.f i = v.f i) (hr : u.r = v.r) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨funext hf, hr⟩

instance : DecidableEq Aff5Z := fun u v ↦
  if h : u.r = v.r ∧ ∀ i : ZMod 5, u.f i = v.f i then
    isTrue (ext h.2 h.1)
  else
    isFalse (fun heq ↦ h ⟨heq ▸ rfl, fun _ ↦ heq ▸ rfl⟩)

instance : Group Aff5Z where
  mul u v := ⟨fun i ↦ u.f i + v.f (i - u.r), u.r + v.r⟩
  one := ⟨fun _ ↦ 0, 0⟩
  inv u := ⟨fun i ↦ -u.f (i + u.r), -u.r⟩
  mul_assoc a b c := by
    ext i
    · change (a.f i + b.f (i - a.r)) + c.f (i - (a.r + b.r)) =
        a.f i + (b.f (i - a.r) + c.f (i - a.r - b.r))
      rw [sub_add_eq_sub_sub, add_assoc]
    · exact add_assoc a.r b.r c.r
  one_mul a := by
    ext i
    · change 0 + a.f (i - 0) = a.f i; simp
    · exact zero_add a.r
  mul_one a := by
    ext i
    · change a.f i + 0 = a.f i; simp
    · exact add_zero a.r
  inv_mul_cancel a := by
    ext i
    · change -a.f (i + a.r) + a.f (i - -a.r) = 0
      rw [sub_neg_eq_add, neg_add_cancel]
    · exact neg_add_cancel a.r

lemma pure_npow_apply (u : Aff5Z) (hu : u.r = 0) :
    ∀ n : ℕ, (u ^ n).r = 0 ∧ (u ^ n).f 0 = (n : ℤ) * u.f 0
  | 0 => ⟨rfl, by simp; rfl⟩
  | n + 1 => by
    obtain ⟨hr, hf⟩ := pure_npow_apply u hu n
    rw [pow_succ]
    refine ⟨?_, ?_⟩
    · change (u ^ n).r + u.r = 0; rw [hr, hu, add_zero]
    · change (u ^ n).f 0 + u.f (0 - (u ^ n).r) = ((n + 1 : ℕ) : ℤ) * u.f 0
      rw [hr, sub_zero, hf, Nat.cast_add, Nat.cast_one]
      ring

lemma pure_zpow_apply (u : Aff5Z) (hu : u.r = 0) (n : ℤ) :
    (u ^ n).f 0 = n * u.f 0 := by
  cases n with
  | ofNat k =>
    simpa using (pure_npow_apply u hu k).2
  | negSucc k =>
    rw [zpow_negSucc]
    obtain ⟨hr, hf⟩ := pure_npow_apply u hu (k + 1)
    change -(u ^ (k + 1)).f (0 + (u ^ (k + 1)).r) = Int.negSucc k * u.f 0
    rw [hr, add_zero, hf, Int.negSucc_eq]
    push_cast
    ring

end Aff5Z

def affX : Aff5Z := ⟨fun _ ↦ 0, 3⟩

def affY : Aff5Z := ⟨fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0, 1⟩

def affV0 : Aff5Z := 1
def affV1 : Aff5Z := affX
def affV2 : Aff5Z := affY
def affV3 : Aff5Z := affX
def affV4 : Aff5Z := (affX * affY * affX)⁻¹

def affStarS2 : Aff5Z := affV0 * affV2 * affV4 * affV1 * affV3
def affStarSm2 : Aff5Z := affV0 * affV3 * affV1 * affV4 * affV2

theorem two_pentagon_aff5_laws :
    affV0 ^ 5 = 1 ∧
    affV1 ^ 5 = 1 ∧
    affV2 ^ 5 = 1 ∧
    affV3 ^ 5 = 1 ∧
    affV4 ^ 5 = 1 ∧
    affV0 * affV1 * affV2 * affV3 * affV4 = 1 ∧
    affV0 * affV4 * affV3 * affV2 * affV1 = 1 := by
  decide

theorem two_pentagon_aff5_s2_infinite_order {n : ℤ} (hn : n ≠ 0) :
    affStarS2 ^ n ≠ 1 := by
  have hr : affStarS2.r = 0 := by decide
  have hf0 : affStarS2.f 0 = 1 := by decide
  intro heq
  have hval : (affStarS2 ^ n).f 0 = (1 : Aff5Z).f 0 := congrFun (congrArg Aff5Z.f heq) 0
  rw [Aff5Z.pure_zpow_apply affStarS2 hr n, hf0] at hval
  change n * 1 = 0 at hval
  omega

theorem two_pentagon_aff5_sm2_infinite_order {n : ℤ} (hn : n ≠ 0) :
    affStarSm2 ^ n ≠ 1 := by
  have hr : affStarSm2.r = 0 := by decide
  have hf0 : affStarSm2.f 0 = -1 := by decide
  intro heq
  have hval : (affStarSm2 ^ n).f 0 = (1 : Aff5Z).f 0 := congrFun (congrArg Aff5Z.f heq) 0
  rw [Aff5Z.pure_zpow_apply affStarSm2 hr n, hf0] at hval
  change n * (-1) = 0 at hval
  omega

/-- Strictly upper-triangular `6 × 6` superdiagonal matrix `B(x, y)` over `ZMod 5` with first
superdiagonal `(x, x - y, x + y, y, x)` (`Order7.md` `E₇` numerator). -/
def e7B (x y : ZMod 5) : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then x
    else if i.1 = 1 ∧ j.1 = 2 then x - y
    else if i.1 = 2 ∧ j.1 = 3 then x + y
    else if i.1 = 3 ∧ j.1 = 4 then y
    else if i.1 = 4 ∧ j.1 = 5 then x
    else 0

def e7E16 : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  fun i j ↦ if i.1 = 0 ∧ j.1 = 5 then 1 else 0

theorem e7_superdiag_pow_five :
    ∀ x y : ZMod 5,
      (1 + e7B x y) ^ 5 = 1 + (x ^ 2 * y * (x ^ 2 - y ^ 2)) • e7E16 := by
  decide

theorem e7_superdiag_pow_five_vanish_iff :
    ∀ x y : ZMod 5,
      (1 + e7B x y) ^ 5 = 1 ↔ (x = 0 ∨ y = 0 ∨ x = y ∨ x = -y) := by
  decide

theorem e7_superdiag_pow_five_star_slopes_ne_one :
    (1 + e7B 1 2) ^ 5 ≠ 1 ∧ (1 + e7B 1 3) ^ 5 ≠ 1 := by
  decide

/-! ## Section 4: Universal Finite-Ambient `π(K) = π(K_R)` & Rooted-Tree `Aut(T)` Collapse -/

/-- Normal subgroup of `G` generated by all fifth powers `g ^ 5`. -/
def fifthClosure (G : Type*) [Group G] : Subgroup G :=
  Subgroup.normalClosure (Set.range fun g : G ↦ g ^ 5)

instance fifthClosure_normal (G : Type*) [Group G] : (fifthClosure G).Normal := by
  unfold fifthClosure
  infer_instance

private lemma pow_five_mem_fifthClosure {G : Type*} [Group G] (g : G) :
    g ^ 5 ∈ fifthClosure G :=
  Subgroup.subset_normalClosure ⟨g, rfl⟩

private lemma map_fifthClosure_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    fifthClosure H ≤ (fifthClosure G).map f := by
  have hnorm : ((fifthClosure G).map f).Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rcases hn with ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hf g
    have hx' : y * x * y⁻¹ ∈ fifthClosure G :=
      (fifthClosure_normal G).conj_mem x hx y
    exact ⟨y * x * y⁻¹, hx', by simp⟩
  exact @Subgroup.normalClosure_le_normal H _ (Set.range fun g : H ↦ g ^ 5)
    ((fifthClosure G).map f) hnorm (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x ^ 5, pow_five_mem_fifthClosure x, map_pow f x 5⟩)

theorem finite_target_fifthClosure_collapse
    {D : Type u} [Group D] (NR : Subgroup D)
    (h5_le : fifthClosure D ≤ NR)
    (hNR_univ :
      ∀ (Q : Type u) [Group Q] [Finite Q],
        (∀ q : Q, q ^ 5 = 1) → ∀ φ : D →* Q, NR ≤ φ.ker)
    {Γ : Type u} [Group Γ] [Finite Γ] (π : D →* Γ) :
    NR.map π = (fifthClosure D).map π := by
  apply le_antisymm
  · let Im := π.range
    let P := fifthClosure Im
    let Q := Im ⧸ P
    have hQ5 : ∀ q : Q, q ^ 5 = 1 := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective P q
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact pow_five_mem_fifthClosure y
    let φ : D →* Q := (QuotientGroup.mk' P).comp π.rangeRestrict
    have hker : NR ≤ φ.ker := hNR_univ Q hQ5 φ
    rintro _ ⟨x, hx, rfl⟩
    have hxP : π.rangeRestrict x ∈ P := by
      have h0 : φ x = 1 := hker hx
      exact (QuotientGroup.eq_one_iff _).mp h0
    have hsub : P ≤ (fifthClosure D).map π.rangeRestrict :=
      map_fifthClosure_surjective π.rangeRestrict π.rangeRestrict_surjective
    obtain ⟨w, hw, hw_eq⟩ := hsub hxP
    refine ⟨w, hw, ?_⟩
    exact congrArg Subtype.val hw_eq
  · exact Subgroup.map_mono h5_le

theorem finite_target_starPreimage_collapse
    {D : Type u} [Group D] (NR Hstar : Subgroup D)
    (h5_le : fifthClosure D ≤ NR)
    (hNR_univ :
      ∀ (Q : Type u) [Group Q] [Finite Q],
        (∀ q : Q, q ^ 5 = 1) → ∀ φ : D →* Q, NR ≤ φ.ker)
    {Γ : Type u} [Group Γ] [Finite Γ] (π : D →* Γ) :
    (fifthClosure D ⊔ Hstar).map π = (NR ⊔ Hstar).map π := by
  rw [Subgroup.map_sup, Subgroup.map_sup,
      finite_target_fifthClosure_collapse NR h5_le hNR_univ π]

private lemma card_lt_of_surjective_not_injective {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hsurj : Function.Surjective f) (hninj : ¬ Function.Injective f) :
    Nat.card β < Nat.card α := by
  have hinj_sec : Function.Injective (Function.surjInv hsurj) :=
    Function.injective_surjInv hsurj
  have hnot_surj_sec : ¬ Function.Surjective (Function.surjInv hsurj) := by
    intro hsurj_sec
    apply hninj
    intro a₁ a₂ heq
    obtain ⟨b₁, rfl⟩ := hsurj_sec a₁
    obtain ⟨b₂, rfl⟩ := hsurj_sec a₂
    rw [Function.surjInv_eq hsurj b₁, Function.surjInv_eq hsurj b₂] at heq
    rw [heq]
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  simp only [Nat.card_eq_fintype_card]
  have hle : Fintype.card β ≤ Fintype.card α := Fintype.card_le_of_injective _ hinj_sec
  apply lt_of_le_of_ne hle
  intro heq_card
  have hbij : Function.Bijective (Function.surjInv hsurj) :=
    (Fintype.bijective_iff_injective_and_card (Function.surjInv hsurj)).mpr ⟨hinj_sec, heq_card⟩
  exact hnot_surj_sec hbij.2

private lemma exists_stabilized_index_of_antitone_card_bound
    {G : Type*} [Group G] (K : ℕ → Subgroup G) [∀ n, (K n).Normal]
    (hanti : Antitone K) (hfin : ∀ n, Finite (G ⧸ K n))
    (M : ℕ) (hcard : ∀ n, Nat.card (G ⧸ K n) ≤ M) :
    ∀ b n : ℕ, M - Nat.card (G ⧸ K n) ≤ b → ∃ n₀, n ≤ n₀ ∧ ∀ m, n₀ ≤ m → K m = K n₀
  | 0, n, hb => by
    refine ⟨n, le_rfl, fun m hnm ↦ ?_⟩
    by_contra hne
    have hlt_sub : K m ≤ K n := hanti hnm
    have hnot_le : ¬ ((K n : Set G) ⊆ K m) := fun hle ↦ hne (le_antisymm hlt_sub hle)
    obtain ⟨x, hxKn, hxKm⟩ : ∃ x, x ∈ K n ∧ x ∉ K m := Set.not_subset.mp hnot_le
    let q : (G ⧸ K m) →* (G ⧸ K n) :=
      QuotientGroup.map (K m) (K n) (MonoidHom.id G) hlt_sub
    have hq_surj : Function.Surjective q := by
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (K n) y
      exact ⟨QuotientGroup.mk' (K m) g, rfl⟩
    have hq_ninj : ¬ Function.Injective q := by
      intro hinj
      have hq1 : q (QuotientGroup.mk' (K m) x) = q 1 := by
        rw [map_one]
        change QuotientGroup.mk' (K n) x = 1
        exact (QuotientGroup.eq_one_iff x).mpr hxKn
      have hx1 : QuotientGroup.mk' (K m) x = 1 := hinj hq1
      exact hxKm ((QuotientGroup.eq_one_iff x).mp hx1)
    have _ := hfin m
    have _ := hfin n
    have hlt_card : Nat.card (G ⧸ K n) < Nat.card (G ⧸ K m) :=
      card_lt_of_surjective_not_injective q hq_surj hq_ninj
    have hm_le := hcard m
    omega
  | b + 1, n, hb => by
    by_cases hstab : ∃ m, n ≤ m ∧ K m ≠ K n
    · obtain ⟨m, hnm, hne⟩ := hstab
      have hlt_sub : K m ≤ K n := hanti hnm
      have hnot_le : ¬ ((K n : Set G) ⊆ K m) := fun hle ↦ hne (le_antisymm hlt_sub hle)
      obtain ⟨x, hxKn, hxKm⟩ : ∃ x, x ∈ K n ∧ x ∉ K m := Set.not_subset.mp hnot_le
      let q : (G ⧸ K m) →* (G ⧸ K n) :=
        QuotientGroup.map (K m) (K n) (MonoidHom.id G) hlt_sub
      have hq_surj : Function.Surjective q := by
        intro y
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (K n) y
        exact ⟨QuotientGroup.mk' (K m) g, rfl⟩
      have hq_ninj : ¬ Function.Injective q := by
        intro hinj
        have hq1 : q (QuotientGroup.mk' (K m) x) = q 1 := by
          rw [map_one]
          change QuotientGroup.mk' (K n) x = 1
          exact (QuotientGroup.eq_one_iff x).mpr hxKn
        have hx1 : QuotientGroup.mk' (K m) x = 1 := hinj hq1
        exact hxKm ((QuotientGroup.eq_one_iff x).mp hx1)
      have _ := hfin m
      have _ := hfin n
      have hlt_card : Nat.card (G ⧸ K n) < Nat.card (G ⧸ K m) :=
        card_lt_of_surjective_not_injective q hq_surj hq_ninj
      have hm_le := hcard m
      obtain ⟨n₀, hmn₀, hstab₀⟩ :=
        exists_stabilized_index_of_antitone_card_bound K hanti hfin M hcard b m (by omega)
      exact ⟨n₀, le_trans hnm hmn₀, hstab₀⟩
    · refine ⟨n, le_rfl, fun m hnm ↦ ?_⟩
      by_contra hne
      exact hstab ⟨m, hnm, hne⟩

theorem finite_card_le_of_separating_chain_index_bound
    {G : Type*} [Group G] (K : ℕ → Subgroup G) [∀ n, (K n).Normal]
    (hanti : Antitone K) (hsep : (⨅ n, K n) = ⊥)
    (hfin : ∀ n, Finite (G ⧸ K n)) (M : ℕ) (hcard : ∀ n, Nat.card (G ⧸ K n) ≤ M) :
    (∃ n₀, K n₀ = ⊥) ∧ Nonempty (Finite G) ∧ Nat.card G ≤ M := by
  obtain ⟨n₀, -, hstab₀⟩ :=
    exists_stabilized_index_of_antitone_card_bound K hanti hfin M hcard
      (M - Nat.card (G ⧸ K 0)) 0 le_rfl
  have hbot : K n₀ = ⊥ := by
    apply le_bot_iff.mp
    rw [← hsep]
    refine le_iInf fun m ↦ ?_
    by_cases hle : m ≤ n₀
    · exact hanti hle
    · rw [hstab₀ m (Nat.le_of_not_le hle)]
  have _ : Finite (G ⧸ K n₀) := hfin n₀
  have hinj : Function.Injective (QuotientGroup.mk' (K n₀)) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hbot]
  have hbij : Function.Bijective (QuotientGroup.mk' (K n₀)) :=
    ⟨hinj, QuotientGroup.mk'_surjective (K n₀)⟩
  have hfinG : Finite G := Finite.of_injective _ hinj
  have hcardG : Nat.card G = Nat.card (G ⧸ K n₀) :=
    Nat.card_congr (Equiv.ofBijective _ hbij)
  exact ⟨⟨n₀, hbot⟩, ⟨hfinG⟩, hcardG ▸ hcard n₀⟩

/-- Level-stabilizer chain `K n = ⋂_{k ≤ n} ker(ρ_k)` for a family of permutation actions on finite
levels `L 0, L 1, ...` (such as the levels of any locally finite rooted tree `T`). -/
def levelStabChain {G : Type*} [Group G] {L : ℕ → Type*}
    (ρ : ∀ k, G →* Equiv.Perm (L k)) : ℕ → Subgroup G
  | 0 => (ρ 0).ker
  | n + 1 => levelStabChain ρ n ⊓ (ρ (n + 1)).ker

instance levelStabChain_normal {G : Type*} [Group G] {L : ℕ → Type*}
    (ρ : ∀ k, G →* Equiv.Perm (L k)) : ∀ n, (levelStabChain ρ n).Normal
  | 0 => by unfold levelStabChain; infer_instance
  | n + 1 => by
    unfold levelStabChain
    have _ := levelStabChain_normal ρ n
    infer_instance

private lemma levelStabChain_antitone {G : Type*} [Group G] {L : ℕ → Type*}
    (ρ : ∀ k, G →* Equiv.Perm (L k)) : Antitone (levelStabChain ρ) :=
  antitone_nat_of_succ_le fun _ ↦ inf_le_left

private lemma levelStabChain_le_ker {G : Type*} [Group G] {L : ℕ → Type*}
    (ρ : ∀ k, G →* Equiv.Perm (L k)) :
    ∀ {k n}, k ≤ n → levelStabChain ρ n ≤ (ρ k).ker
  | 0, 0, _ => le_rfl
  | 0, n + 1, _ => le_trans inf_le_left (levelStabChain_le_ker ρ (Nat.zero_le n))
  | k + 1, 0, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, n + 1, h => by
    rcases eq_or_lt_of_le h with heq | hlt
    · cases heq; exact inf_le_right
    · exact le_trans inf_le_left (levelStabChain_le_ker ρ (Nat.le_of_lt_succ hlt))

private lemma finite_quotient_levelStabChain {G : Type*} [Group G] {L : ℕ → Type*}
    [∀ k, Finite (L k)] (ρ : ∀ k, G →* Equiv.Perm (L k)) :
    ∀ n, Finite (G ⧸ levelStabChain ρ n)
  | 0 => by
    unfold levelStabChain
    exact Finite.of_injective _ (QuotientGroup.kerLift_injective (ρ 0))
  | n + 1 => by
    have _ := finite_quotient_levelStabChain ρ n
    have _ : Finite (G ⧸ (ρ (n + 1)).ker) :=
      Finite.of_injective _ (QuotientGroup.kerLift_injective (ρ (n + 1)))
    let φ : G →* (G ⧸ levelStabChain ρ n) × (G ⧸ (ρ (n + 1)).ker) :=
      MonoidHom.prod (QuotientGroup.mk' (levelStabChain ρ n))
        (QuotientGroup.mk' (ρ (n + 1)).ker)
    have hker : φ.ker = levelStabChain ρ (n + 1) := by
      ext g
      simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, levelStabChain]
    rw [← hker]
    exact Finite.of_injective _ (QuotientGroup.kerLift_injective φ)

theorem rooted_tree_faithful_action_card_le
    {G : Type u} [Group G] {L : ℕ → Type*} [∀ k, Finite (L k)]
    (ρ : ∀ k, G →* Equiv.Perm (L k))
    (hfaith : ∀ g : G, (∀ k x, ρ k g x = x) → g = 1)
    (M : ℕ)
    (hquot_bound :
      ∀ (Q : Type u) [Group Q] [Finite Q] (φ : G →* Q),
        Function.Surjective φ → Nat.card Q ≤ M) :
    (∃ n₀, levelStabChain ρ n₀ = ⊥) ∧ Nonempty (Finite G) ∧ Nat.card G ≤ M := by
  have hsep : (⨅ n, levelStabChain ρ n) = ⊥ := by
    apply le_bot_iff.mp
    intro g hg
    rw [Subgroup.mem_bot]
    apply hfaith g
    intro k x
    have hgk : g ∈ levelStabChain ρ k := Subgroup.mem_iInf.mp hg k
    have hker : g ∈ (ρ k).ker := levelStabChain_le_ker ρ le_rfl hgk
    have h1 : ρ k g = 1 := hker
    simp [h1]
  have hfin := finite_quotient_levelStabChain ρ
  have hcard : ∀ n, Nat.card (G ⧸ levelStabChain ρ n) ≤ M := by
    intro n
    have _ := hfin n
    exact hquot_bound (G ⧸ levelStabChain ρ n) (QuotientGroup.mk' (levelStabChain ρ n))
      (QuotientGroup.mk'_surjective (levelStabChain ρ n))
  exact finite_card_le_of_separating_chain_index_bound (levelStabChain ρ)
    (levelStabChain_antitone ρ) hsep hfin M hcard

end BurnsideFrontier

section AxiomAudit
#print axioms BurnsideFrontier.trivalent_opposite_turns_impossible
#print axioms BurnsideFrontier.interior_vertex_excess_nonneg
#print axioms BurnsideFrontier.suppressed_block_boundary_weight_ge_ten
#print axioms BurnsideFrontier.open_endblock_turn_weight_ge_nine
#print axioms BurnsideFrontier.aSlot_injective
#print axioms BurnsideFrontier.bSlot_injective
#print axioms BurnsideFrontier.bCycle_five_steps_trivial
#print axioms BurnsideFrontier.mark_generators_trace_free_basis
#print axioms BurnsideFrontier.decagonPot_bounds
#print axioms BurnsideFrontier.decagon_step_potential_bound
#print axioms BurnsideFrontier.decagon_walk_turn_weight_le_five
#print axioms BurnsideFrontier.decagon_no_endblock_boundary_walk
#print axioms BurnsideFrontier.decagon_kernel_retraction_vanishes
#print axioms BurnsideFrontier.mat2_pow_five_cayley_hamilton
#print axioms BurnsideFrontier.mat2_fricke_trace_identities
#print axioms BurnsideFrontier.four_decagon_sl2_commutator_trace_eq_two
#print axioms BurnsideFrontier.psl2_f11_three_decagon_j2_witness
#print axioms BurnsideFrontier.two_pentagons_iff_v4_and_rev_conj
#print axioms BurnsideFrontier.two_pentagon_aff5_laws
#print axioms BurnsideFrontier.two_pentagon_aff5_s2_infinite_order
#print axioms BurnsideFrontier.two_pentagon_aff5_sm2_infinite_order
#print axioms BurnsideFrontier.e7_superdiag_pow_five
#print axioms BurnsideFrontier.e7_superdiag_pow_five_vanish_iff
#print axioms BurnsideFrontier.e7_superdiag_pow_five_star_slopes_ne_one
#print axioms BurnsideFrontier.finite_target_fifthClosure_collapse
#print axioms BurnsideFrontier.finite_target_starPreimage_collapse
#print axioms BurnsideFrontier.finite_card_le_of_separating_chain_index_bound
#print axioms BurnsideFrontier.rooted_tree_faithful_action_card_le
end AxiomAudit
