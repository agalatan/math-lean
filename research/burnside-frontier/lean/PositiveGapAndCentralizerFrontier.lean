-- gemini-6135, #190
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
Machine-checked Lean 4 formalization for `research/burnside-frontier` (#190):

1. **Exact Free-Group Fifth-Power Trace Calculus & Soundness (`evalWord_freeRed`,
   `evalWord_rotWord_eq_one_iff`, `evalWord_stepTrace_eq_one_iff`,
   `evalWord_applyTrace_eq_one_iff`, `evalWord_eq_one_of_applyTrace_nil`):**
   - Models signed words over `{a, A, b, B}` (`A = a⁻¹`, `B = b⁻¹`) and proves that right-to-left
     free reduction `freeRed`, cyclic rotation `rotWord`, and prefix fifth-power insertion
     `TraceStep.pow5` preserve triviality `evalWord x y w = 1` as an **exact equivalence** in
     every group `G` satisfying `∀ g : G, g ^ 5 = 1`.

2. **Kernel Certification of All 17 Non-Greedy Length-65 Positive Orbits, Shlepkin `S₁` 60-Letter
   & `#1981` 70-Letter Equivalences, and the Sharp `{60, 70}` Positive-Gap Dichotomy
   (`evalWord_reverse`, `evalWord_eq_one_of_inPosOrbit`, `pos65Orbits_length_and_pos`,
   `pos65Orbit1_eq_one` .. `pos65Orbit17_eq_one`, `shlepkin_s1_iff_pos60Q_eq_one`,
   `z70Word_length_and_pos`, `shlepkin_1981_iff_z70Word_eq_one`,
   `shorten_rotWord_eq_one_iff`, `no_pos_exception_lt_60`, `no_pos_exception_lt_70_of_s1`,
   `sharp_pos_exception_60_or_70`):**
   - Certifies directly in the Lean 4 kernel (`rfl` on `applyTrace`, zero `native_decide`,
     standard axioms only) that all 17 canonical length-65 positive necklace-orbit representatives
     whose strict greedy `C₅ * C₅` reduction stalled (covering all `68 = 17 × 4` non-greedy
     necklaces under `{rotation, reversal, swapAB}` via `evalWord_eq_one_of_inPosOrbit`) evaluate
     to `1` in every group of exponent dividing `5`.
   - Formalizes both the 60-letter Shlepkin `S₁` equivalence
     `evalWord x y pos60Q = 1 ↔ evalWord x y shlepkinL1 = evalWord x y shlepkinR1` and the
     70-letter Shlepkin `#1981` (`Catalogue.criterion1981`) completion `z70Word` satisfying
     `evalWord x y z70Word = 1 ↔ evalWord x y shlepkin1981L = evalWord x y shlepkin1981R` via the
     two-fifth-power factorization
     `rotWord 22 (shlepkin1981L ++ shlepkin1981T) = fifthWord shlepkin1981U6 ++ fifthWord shlepkin1981U8`.
   - Formalizes circular shortening soundness (`shorten_rotWord_eq_one_iff`) and proves by strong
     induction on word length (`sharp_pos_exception_60_or_70`) that under `PosScanLt70` (where
     reducible candidates shorten on the circle and irreducible candidates of length `< 70` reduce
     to `1` or rotations/swaps of `pos60Q`), failure of Shlepkin `#1981` forces the minimum length
     of a failing positive `R`-identity to be `60` (iff `S₁` fails on `(x, y)` or `(y, x)`) or
     `70` (attained by `z70Word` when `S₁` holds).

3. **Universal Cyclic-Extension Centralizer Helper Reduction, `ℤ * C₅` Single-Fifth-Power Helpers
   for `J₁` and `S₋₁`, and Unconditional Metabelian Vanishing of `J₂`
   (`pow_five_eq_one_of_commute_graded_helper`, `j1_helper_pow_five_in_Z_star_C5`,
   `sm1_helper_pow_five_in_Z_star_C5`, `j2Word_eq_five_conjugates_of_pow_five`,
   `j2_eq_one_of_metabelian_five`):**
   - Proves in *any* group `E` equipped with a grading homomorphism `δ : E →* D` whose kernel has
     exponent dividing `5` that if `Commute e g`, `e ^ 5 = 1`, and `δ g = (δ e) ^ q`, then
     `g ^ 5 = 1`.
   - Proves using **only** `b ^ 5 = 1` (valid in `ℤ * C₅ = ⟨a, b | b⁵ = 1⟩`, without `a ^ 5 = 1`)
     that the 3-letter `J₁` shear helper `(ABa, s)` and the 6-letter `S₋₁` shear helper
     `(aabbAA, s²)` collapse their fifth powers to single conjugates of fifth powers.
   - Proves unconditionally (zero `native_decide`) that the literal 42-letter word
     `J₂ = aabABABaBBabAbABababABBABaBabAABabbabAbbAB` vanishes in **every** metabelian group of
     exponent dividing `5`, isolating why any obstruction to `J₂ = 1` lives strictly inside `G''`.

4. **Reidemeister–Schreier Right-Coset Cohomology Descent Soundness (`walkSchreier_mem`,
   `walkWeight_eq_theta_walkSchreier`, `walkWeight_root_eq_theta`,
   `walkWeight_eq_zero_of_relator`, `character_annihilates_cohomology_relation`):**
   - Proves that for any subgroup `U ≤ G`, right-coset transversal `rep : Q → G` (`rep q₀ = 1`)
     closing step multipliers `rep q * evalLetter x y c * (rep (step q c))⁻¹ ∈ U`, and additive
     homomorphism `θ : U → A` (`θ (u * v) = θ u + θ v`) into an `AddCommGroup A`, the additive
     edge-weight sum along any closed walk `w` at `q` equals `θ (rep q * evalWord x y w * (rep q)⁻¹)`,
     vanishes at every vertex on every relation `evalWord x y r = 1` of `G`, and forces `θ` to
     annihilate every generator combination whose root-walk edge sum equals a relator-walk sum.
-/

namespace BurnsideFrontier

/-! ## Section 1: Signed-Word Free Reduction & Fifth-Power Trace Calculus -/

inductive SignLetter where
  | a : SignLetter
  | A : SignLetter
  | b : SignLetter
  | B : SignLetter
  deriving DecidableEq, Repr

namespace SignLetter

def inv : SignLetter → SignLetter
  | .a => .A
  | .A => .a
  | .b => .B
  | .B => .b

def isInv : SignLetter → SignLetter → Bool
  | .a, .A => true
  | .A, .a => true
  | .b, .B => true
  | .B, .b => true
  | _,  _  => false

def isPos : SignLetter → Bool
  | .a => true
  | .b => true
  | .A => false
  | .B => false

def swapAB : SignLetter → SignLetter
  | .a => .b
  | .A => .B
  | .b => .a
  | .B => .A

end SignLetter

def allPos (w : List SignLetter) : Bool :=
  w.all SignLetter.isPos

def evalLetter {G : Type*} [Group G] (x y : G) : SignLetter → G
  | .a => x
  | .A => x⁻¹
  | .b => y
  | .B => y⁻¹

def evalWord {G : Type*} [Group G] (x y : G) (w : List SignLetter) : G :=
  (w.map (evalLetter x y)).prod

private lemma evalWord_nil {G : Type*} [Group G] (x y : G) :
    evalWord x y [] = 1 := rfl

private lemma evalWord_cons {G : Type*} [Group G] (x y : G) (c : SignLetter)
    (w : List SignLetter) :
    evalWord x y (c :: w) = evalLetter x y c * evalWord x y w := by
  simp [evalWord]

private lemma evalWord_append {G : Type*} [Group G] (x y : G)
    (u v : List SignLetter) :
    evalWord x y (u ++ v) = evalWord x y u * evalWord x y v := by
  simp [evalWord, List.map_append, List.prod_append]

private lemma evalLetter_inv {G : Type*} [Group G] (x y : G) (c : SignLetter) :
    evalLetter x y c.inv = (evalLetter x y c)⁻¹ := by
  cases c <;> simp [SignLetter.inv, evalLetter]

private lemma evalLetter_mul_of_isInv {G : Type*} [Group G] (x y : G)
    {c d : SignLetter} (h : c.isInv d = true) :
    evalLetter x y c * evalLetter x y d = 1 := by
  cases c <;> cases d <;> simp [SignLetter.isInv] at h <;> simp [evalLetter]

def invWord (w : List SignLetter) : List SignLetter :=
  w.reverse.map SignLetter.inv

private lemma evalWord_invWord {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    evalWord x y (invWord w) = (evalWord x y w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons c cs ih =>
    unfold invWord at ih
    simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [evalWord_append, ih, evalWord_cons, evalWord_cons, evalWord_nil, mul_one, evalLetter_inv]
    group

def freePush (c : SignLetter) : List SignLetter → List SignLetter
  | [] => [c]
  | d :: rest => if c.isInv d then rest else c :: d :: rest

def freeRed (w : List SignLetter) : List SignLetter :=
  w.foldr freePush []

private lemma evalWord_freePush {G : Type*} [Group G] (x y : G) (c : SignLetter)
    (rest : List SignLetter) :
    evalWord x y (freePush c rest) = evalLetter x y c * evalWord x y rest := by
  cases rest with
  | nil => simp [freePush, evalWord]
  | cons d tl =>
    by_cases h : c.isInv d = true
    · simp only [freePush, h, ↓reduceIte, evalWord_cons]
      rw [← mul_assoc, evalLetter_mul_of_isInv x y h, one_mul]
    · have hf : c.isInv d = false := Bool.eq_false_iff.mpr h
      simp [freePush, hf, evalWord_cons]

theorem evalWord_freeRed {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    evalWord x y (freeRed w) = evalWord x y w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change evalWord x y (freePush c (freeRed cs)) = evalWord x y (c :: cs)
    rw [evalWord_freePush, ih, evalWord_cons]

def rotWord (k : ℕ) (w : List SignLetter) : List SignLetter :=
  match w with
  | [] => []
  | _ :: _ =>
    let m := k % w.length
    w.drop m ++ w.take m

private lemma mul_comm_eq_one_iff {G : Type*} [Group G] (p q : G) :
    q * p = 1 ↔ p * q = 1 := by
  constructor <;> intro h
  · calc
      p * q = p * (q * p) * p⁻¹ := by group
      _ = p * 1 * p⁻¹ := by rw [h]
      _ = 1 := by group
  · calc
      q * p = q * (p * q) * q⁻¹ := by group
      _ = q * 1 * q⁻¹ := by rw [h]
      _ = 1 := by group

theorem evalWord_rotWord_eq_one_iff {G : Type*} [Group G] (x y : G) (k : ℕ)
    (w : List SignLetter) :
    evalWord x y (rotWord k w) = 1 ↔ evalWord x y w = 1 := by
  cases w with
  | nil => simp [rotWord]
  | cons c cs =>
    set l := c :: cs
    set m := k % l.length
    have hsplit : evalWord x y l = evalWord x y (l.take m) * evalWord x y (l.drop m) := by
      conv_lhs => rw [← List.take_append_drop m l]
      exact evalWord_append x y (l.take m) (l.drop m)
    change evalWord x y (l.drop m ++ l.take m) = 1 ↔ evalWord x y l = 1
    rw [evalWord_append, hsplit]
    exact mul_comm_eq_one_iff (evalWord x y (l.take m)) (evalWord x y (l.drop m))

private lemma rotWord_length (k : ℕ) (w : List SignLetter) :
    (rotWord k w).length = w.length := by
  cases w with
  | nil => rfl
  | cons c cs =>
    set l := c :: cs
    set m := k % l.length
    have hle : m ≤ l.length := Nat.le_of_lt (Nat.mod_lt k (Nat.succ_pos cs.length))
    change (l.drop m ++ l.take m).length = l.length
    rw [List.length_append, List.length_drop, List.length_take, Nat.min_eq_left hle]
    omega

private lemma evalWord_swapAB {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    evalWord x y (w.map SignLetter.swapAB) = evalWord y x w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [SignLetter.swapAB, evalWord_cons, evalLetter, ih]

private lemma evalLetter_inv_pair {G : Type*} [Group G] (x y : G) (c : SignLetter) :
    (evalLetter x⁻¹ y⁻¹ c)⁻¹ = evalLetter x y c := by
  cases c <;> simp [evalLetter]

theorem evalWord_reverse {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    evalWord x y w.reverse = (evalWord x⁻¹ y⁻¹ w)⁻¹ := by
  induction w with
  | nil => simp [evalWord]
  | cons c cs ih =>
    simp only [List.reverse_cons, evalWord_append, ih, evalWord_cons, evalWord_nil, mul_one]
    rw [mul_inv_rev, evalLetter_inv_pair]

def InPosOrbit (rep w : List SignLetter) : Prop :=
  ∃ k : ℕ,
    w = rotWord k rep ∨
    w = rotWord k rep.reverse ∨
    w = rotWord k (rep.map SignLetter.swapAB) ∨
    w = rotWord k (rep.reverse.map SignLetter.swapAB)

theorem evalWord_eq_one_of_inPosOrbit {G : Type*} [Group G]
    {rep w : List SignLetter} (horb : InPosOrbit rep w)
    (hrep : ∀ u v : G, evalWord u v rep = 1) (x y : G) :
    evalWord x y w = 1 := by
  rcases horb with ⟨k, rfl | rfl | rfl | rfl⟩
  · rw [evalWord_rotWord_eq_one_iff]; exact hrep x y
  · rw [evalWord_rotWord_eq_one_iff, evalWord_reverse, hrep x⁻¹ y⁻¹, inv_one]
  · rw [evalWord_rotWord_eq_one_iff, evalWord_swapAB]; exact hrep y x
  · rw [evalWord_rotWord_eq_one_iff, evalWord_swapAB, evalWord_reverse, hrep y⁻¹ x⁻¹, inv_one]

def fifthWord (r : List SignLetter) : List SignLetter :=
  r ++ r ++ r ++ r ++ r

private lemma evalWord_fifthWord {G : Type*} [Group G] (x y : G) (r : List SignLetter) :
    evalWord x y (fifthWord r) = (evalWord x y r) ^ 5 := by
  simp only [fifthWord, evalWord_append, pow_succ, pow_zero, one_mul, mul_assoc]

inductive TraceStep where
  | rot (k : ℕ)
  | pow5 (k : ℕ) (root : List SignLetter)

def stepTrace (w : List SignLetter) : TraceStep → List SignLetter
  | .rot k => freeRed (rotWord k w)
  | .pow5 k root => freeRed (fifthWord (invWord root) ++ rotWord k w)

def applyTrace (w : List SignLetter) (tr : List TraceStep) : List SignLetter :=
  tr.foldl stepTrace (freeRed w)

theorem evalWord_stepTrace_eq_one_iff {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1)
    (x y : G) (w : List SignLetter) (st : TraceStep) :
    evalWord x y (stepTrace w st) = 1 ↔ evalWord x y w = 1 := by
  cases st with
  | rot k =>
    rw [stepTrace, evalWord_freeRed, evalWord_rotWord_eq_one_iff]
  | pow5 k root =>
    rw [stepTrace, evalWord_freeRed, evalWord_append, evalWord_fifthWord, h5, one_mul,
      evalWord_rotWord_eq_one_iff]

theorem evalWord_applyTrace_eq_one_iff {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1)
    (x y : G) (w : List SignLetter) (tr : List TraceStep) :
    evalWord x y (applyTrace w tr) = 1 ↔ evalWord x y w = 1 := by
  unfold applyTrace
  suffices ∀ (acc : List SignLetter) (steps : List TraceStep),
      evalWord x y (steps.foldl stepTrace acc) = 1 ↔ evalWord x y acc = 1 by
    rw [this (freeRed w) tr, evalWord_freeRed]
  intro acc steps
  induction steps generalizing acc with
  | nil => rfl
  | cons st sts ih =>
    simp only [List.foldl_cons]
    rw [ih (stepTrace acc st), evalWord_stepTrace_eq_one_iff h5]

theorem evalWord_eq_one_of_applyTrace_nil {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1)
    (x y : G) (w : List SignLetter) (tr : List TraceStep) (hnil : applyTrace w tr = []) :
    evalWord x y w = 1 := by
  rw [← evalWord_applyTrace_eq_one_iff h5 x y w tr, hnil]
  rfl

/-! ## Section 2: Kernel Certification of All 17 Length-65 Non-Greedy Positive Orbits & Sharp `{60, 70}` Gap -/

def pos65Orbit1 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.b,.b,.b,.b]

def pos65OrbitTrace1 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 2 [.a], .pow5 13 [.a], .pow5 32 [.b], .pow5 3 [.b], .pow5 9 [.a,.b], .rot 43, .pow5 14 [.a,.b], .rot 27, .pow5 23 [.a,.b], .rot 12, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Orbit2 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.b,.b,.b,.b]

def pos65OrbitTrace2 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 2 [.a], .pow5 13 [.a], .pow5 11 [.a], .pow5 18 [.b], .pow5 3 [.b], .pow5 25 [.b], .pow5 9 [.a,.b], .rot 25, .pow5 32 [.a,.b], .rot 31, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Orbit3 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.b,.b,.b,.b]

def pos65OrbitTrace3 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 2 [.a], .pow5 8 [.a], .pow5 2 [.a], .pow5 32 [.b], .pow5 3 [.b], .pow5 9 [.b], .pow5 10 [.a,.b], .rot 27, .pow5 23 [.a,.b], .rot 12, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Orbit4 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.b,.b,.b,.b]

def pos65OrbitTrace4 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 2 [.a], .pow5 8 [.a], .pow5 2 [.a], .pow5 11 [.a], .pow5 18 [.b], .pow5 3 [.b], .pow5 9 [.b], .pow5 10 [.b], .pow5 9 [.a,.b], .rot 12, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Orbit5 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.b]

def pos65OrbitTrace5 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 2 [.a], .pow5 18 [.a], .pow5 2 [.a], .pow5 18 [.a], .pow5 2 [.a], .pow5 2 [.b], .pow5 7 [.b], .pow5 3 [.b], .pow5 13 [.b], .pow5 3 [.b], .pow5 2 [.a,.b], .rot 7, .pow5 14 [.a,.b], .rot 21, .pow5 10 [.B,.a], .rot 25, .pow5 0 [.A,.A,.B,.A,.b,.A,.b], .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .pow5 0 [.B,.a]]

def pos65Orbit6 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b]

def pos65OrbitTrace6 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 9 [.a], .pow5 2 [.a], .pow5 18 [.a], .pow5 2 [.a], .pow5 2 [.b], .pow5 3 [.b], .pow5 24 [.b], .pow5 3 [.b], .pow5 28 [.b,.a], .rot 38, .pow5 14 [.a,.b], .rot 23, .pow5 28 [.a,.b], .rot 7, .pow5 10 [.B,.a], .rot 25, .pow5 0 [.A,.A,.B,.A,.b,.A,.b], .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .pow5 0 [.B,.a]]

def pos65Orbit7 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.b]

def pos65OrbitTrace7 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 31 [.a], .pow5 2 [.a], .pow5 5 [.b], .pow5 2 [.b], .pow5 12 [.b], .pow5 2 [.b], .pow5 5 [.b], .pow5 2 [.b], .pow5 4 [.b,.A], .rot 15, .pow5 4 [.a,.b,.a,.B,.a,.B,.a], .pow5 0 [.A,.b]]

def pos65Orbit8 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.b,.b,.b]

def pos65OrbitTrace8 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 45 [.a], .pow5 2 [.a], .pow5 4 [.b], .pow5 35 [.b], .pow5 3 [.a,.b], .rot 5, .pow5 14 [.a,.b], .rot 27, .pow5 23 [.a,.b], .rot 12, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Orbit9 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b]

def pos65OrbitTrace9 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 13 [.a], .pow5 32 [.b], .pow5 3 [.a,.b], .rot 18, .pow5 7 [.a,.b], .rot 40, .pow5 16 [.a,.b], .rot 25, .pow5 32 [.a,.b], .rot 31, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Orbit10 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b]

def pos65OrbitTrace10 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 13 [.a], .pow5 11 [.a], .pow5 18 [.b], .pow5 34 [.b], .pow5 9 [.a,.b], .rot 31, .pow5 23 [.a,.b], .rot 18, .pow5 32 [.a,.b], .rot 31, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Orbit11 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.b,.b,.b]

def pos65OrbitTrace11 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 11 [.a], .pow5 31 [.a], .pow5 2 [.a], .pow5 4 [.b], .pow5 10 [.b], .pow5 19 [.b], .pow5 3 [.a,.b], .rot 5, .pow5 23 [.a,.b], .rot 12, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Orbit12 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.b,.a,.a,.b,.a,.a,.b,.a,.a,.b,.a,.b]

def pos65OrbitTrace12 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 18 [.a], .pow5 2 [.a], .pow5 18 [.a], .pow5 18 [.b], .pow5 3 [.b], .pow5 13 [.b], .pow5 3 [.b], .pow5 11 [.b,.a,.a], .pow5 14 [.a,.b], .rot 23, .pow5 28 [.a,.b], .rot 7, .pow5 10 [.B,.a], .rot 25, .pow5 0 [.A,.A,.B,.A,.b,.A,.b], .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .pow5 0 [.B,.a]]

def pos65Orbit13 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.b,.b]

def pos65OrbitTrace13 : List TraceStep :=
  [.pow5 0 [.a], .pow5 9 [.a], .pow5 7 [.a], .pow5 17 [.a], .pow5 8 [.a], .pow5 3 [.a], .pow5 4 [.b], .pow5 4 [.b], .pow5 14 [.b], .pow5 23 [.b], .pow5 30 [.b,.a], .pow5 43 [.A], .rot 17, .pow5 13 [.b,.a,.a], .pow5 44 [.A], .rot 3, .pow5 37 [.B,.a,.a], .pow5 6 [.A], .rot 28, .pow5 0 [.A,.A,.b,.A,.A,.b,.a,.B], .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 3, .pow5 1 [.B,.a,.a], .pow5 3 [.A], .pow5 12 [.A], .pow5 0 [.a,.a,.b]]

def pos65Orbit14 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.b,.b]

def pos65OrbitTrace14 : List TraceStep :=
  [.pow5 0 [.a], .pow5 9 [.a], .pow5 13 [.a], .pow5 9 [.a], .pow5 8 [.a], .pow5 3 [.a], .pow5 4 [.b], .pow5 4 [.b], .pow5 14 [.b], .pow5 4 [.b], .pow5 14 [.b], .pow5 14 [.b,.a,.a], .pow5 44 [.A], .rot 3, .pow5 37 [.B,.a,.a], .pow5 6 [.A], .rot 28, .pow5 0 [.A,.A,.b,.A,.A,.b,.a,.B], .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 3, .pow5 1 [.B,.a,.a], .pow5 3 [.A], .pow5 12 [.A], .pow5 0 [.a,.a,.b]]

def pos65Orbit15 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.b,.b]

def pos65OrbitTrace15 : List TraceStep :=
  [.pow5 0 [.a], .pow5 9 [.a], .pow5 8 [.a], .pow5 3 [.a], .pow5 7 [.a], .pow5 17 [.a], .pow5 4 [.b], .pow5 4 [.b], .pow5 14 [.b], .pow5 8 [.b], .pow5 4 [.b,.a], .pow5 43 [.A], .rot 35, .pow5 13 [.b,.a,.a], .pow5 44 [.A], .rot 3, .pow5 37 [.B,.a,.a], .pow5 6 [.A], .rot 28, .pow5 0 [.A,.A,.b,.A,.A,.b,.a,.B], .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 3, .pow5 1 [.B,.a,.a], .pow5 3 [.A], .pow5 12 [.A], .pow5 0 [.a,.a,.b]]

def pos65Orbit16 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.b,.b,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.b]

def pos65OrbitTrace16 : List TraceStep :=
  [.pow5 0 [.a], .pow5 8 [.a], .pow5 16 [.a], .pow5 14 [.a], .pow5 3 [.a], .pow5 11 [.a], .pow5 9 [.b], .pow5 13 [.b], .pow5 6 [.b], .pow5 4 [.b], .pow5 11 [.b], .pow5 13 [.b,.a,.a], .pow5 43 [.A], .rot 2, .pow5 2 [.B,.A,.A,.b,.a,.a], .pow5 44 [.A], .rot 11, .pow5 2 [.B,.a,.a], .pow5 6 [.A], .pow5 33 [.A], .rot 32, .pow5 5 [.b,.a,.b,.A,.A], .pow5 10 [.a], .pow5 22 [.a], .rot 28, .pow5 22 [.a,.B], .rot 5, .pow5 15 [.A,.b,.a,.b], .rot 16, .pow5 0 [.A,.B], .rot 1, .pow5 11 [.a], .pow5 0 [.A,.B]]

def pos65Orbit17 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.b,.b,.b]

def pos65OrbitTrace17 : List TraceStep :=
  [.pow5 0 [.a], .pow5 24 [.a], .pow5 25 [.a], .pow5 4 [.b], .pow5 3 [.b], .pow5 5 [.b], .pow5 17 [.b], .pow5 6 [.b], .pow5 17 [.b], .pow5 24 [.a,.b], .pow5 2 [.B], .rot 25, .pow5 40 [.a,.b], .pow5 2 [.B], .rot 2, .pow5 15 [.a,.b,.b], .pow5 6 [.B], .rot 23, .pow5 20 [.A,.b,.b], .pow5 43 [.B], .rot 24, .pow5 1 [.A,.b,.a,.B,.B,.a,.B,.B], .rot 5, .pow5 2 [.a,.b,.b], .pow5 3 [.B], .pow5 12 [.B], .rot 2, .pow5 0 [.A,.b,.b]]

set_option maxRecDepth 32768 in
theorem pos65Orbits_length_and_pos :
    [pos65Orbit1, pos65Orbit2, pos65Orbit3, pos65Orbit4, pos65Orbit5, pos65Orbit6,
     pos65Orbit7, pos65Orbit8, pos65Orbit9, pos65Orbit10, pos65Orbit11, pos65Orbit12,
     pos65Orbit13, pos65Orbit14, pos65Orbit15, pos65Orbit16, pos65Orbit17].all
      (fun w => (w.length == 65) && allPos w) = true := rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit1_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit1 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit1 pos65OrbitTrace1 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit2_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit2 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit2 pos65OrbitTrace2 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit3_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit3 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit3 pos65OrbitTrace3 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit4_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit4 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit4 pos65OrbitTrace4 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit5_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit5 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit5 pos65OrbitTrace5 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit6_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit6 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit6 pos65OrbitTrace6 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit7_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit7 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit7 pos65OrbitTrace7 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit8_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit8 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit8 pos65OrbitTrace8 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit9_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit9 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit9 pos65OrbitTrace9 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit10_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit10 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit10 pos65OrbitTrace10 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit11_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit11 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit11 pos65OrbitTrace11 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit12_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit12 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit12 pos65OrbitTrace12 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit13_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit13 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit13 pos65OrbitTrace13 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit14_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit14 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit14 pos65OrbitTrace14 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit15_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit15 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit15 pos65OrbitTrace15 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit16_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit16 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit16 pos65OrbitTrace16 rfl

set_option maxRecDepth 32768 in
theorem pos65Orbit17_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Orbit17 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Orbit17 pos65OrbitTrace17 rfl

-- Shlepkin's first equation S₁ (30 = 30) and the 60-letter positive necklace Q
def shlepkinL1 : List SignLetter :=
  [.a,.b,.b,.a,.b,.a,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.b,.a,.b,.a,.a,.b]

def shlepkinR1 : List SignLetter :=
  [.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b,.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b,.b,.a,.b,.a,.b,.a]

def shlepkinT1 : List SignLetter :=
  [.a,.b,.b,.a,.a,.b,.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b,.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b]

def shlepkinD1 : List SignLetter :=
  [.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b]

def pos60Q : List SignLetter :=
  [.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.b,.a,.b,.a,.a,.b,.a,.b,.b,.a,.a,.b,.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b,.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b,.a,.b,.b,.a,.b,.a,.a,.b,.a,.b,.b]

set_option maxRecDepth 32768 in
theorem shlepkin_s1_iff_pos60Q_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1)
    (x y : G) :
    evalWord x y pos60Q = 1 ↔ evalWord x y shlepkinL1 = evalWord x y shlepkinR1 := by
  have hrot : rotWord 49 pos60Q = shlepkinL1 ++ shlepkinT1 := rfl
  have hpow : shlepkinR1 ++ shlepkinT1 = fifthWord shlepkinD1 := rfl
  have hR : evalWord x y shlepkinR1 * evalWord x y shlepkinT1 = 1 := by
    rw [← evalWord_append, hpow, evalWord_fifthWord, h5]
  rw [← evalWord_rotWord_eq_one_iff x y 49 pos60Q, hrot, evalWord_append]
  constructor
  · intro hLT
    calc
      evalWord x y shlepkinL1
          = (evalWord x y shlepkinL1 * evalWord x y shlepkinT1) *
              (evalWord x y shlepkinT1)⁻¹ := by group
      _ = 1 * (evalWord x y shlepkinT1)⁻¹ := by rw [hLT]
      _ = (evalWord x y shlepkinR1 * evalWord x y shlepkinT1) *
            (evalWord x y shlepkinT1)⁻¹ := by rw [hR]
      _ = evalWord x y shlepkinR1 := by group
  · intro hLR
    rw [hLR, hR]

-- Shlepkin #1981 (36 = 36, `Catalogue.criterion1981`) and its 70-letter positive completion `z70Word`
def shlepkin1981L : List SignLetter :=
  [.a,.b,.a,.b,.b,.a,.b,.a,.a,.b,.a,.b,.b,.a,.b,.a,.a,.b,.a,.b,.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.b,.a,.a,.b,.b,.a]

def shlepkin1981R : List SignLetter :=
  [.b,.a,.b,.a,.a,.b,.a,.b,.b,.a,.b,.a,.a,.b,.a,.b,.b,.a,.a,.b,.b,.a,.b,.a,.a,.b,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b]

def shlepkin1981T : List SignLetter :=
  [.b,.a,.a,.b,.b,.a,.b,.a,.a,.b,.b,.a,.b,.a,.a,.b,.b,.a,.a,.b,.a,.b,.b,.a,.b,.a,.a,.b,.a,.b,.b,.a,.b,.a]

def shlepkin1981U6 : List SignLetter :=
  [.b,.a,.b,.a,.a,.b]

def shlepkin1981U8 : List SignLetter :=
  [.b,.a,.a,.b,.a,.b,.b,.a]

def z70Word : List SignLetter :=
  shlepkin1981R ++ shlepkin1981T

set_option maxRecDepth 32768 in
theorem z70Word_length_and_pos :
    ((z70Word.length == 70) && allPos z70Word) = true := rfl

set_option maxRecDepth 32768 in
theorem shlepkin_1981_iff_z70Word_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1)
    (x y : G) :
    evalWord x y z70Word = 1 ↔ evalWord x y shlepkin1981L = evalWord x y shlepkin1981R := by
  have hrot : rotWord 22 (shlepkin1981L ++ shlepkin1981T) =
      fifthWord shlepkin1981U6 ++ fifthWord shlepkin1981U8 := rfl
  have hLT1 : evalWord x y (shlepkin1981L ++ shlepkin1981T) = 1 := by
    rw [← evalWord_rotWord_eq_one_iff x y 22 (shlepkin1981L ++ shlepkin1981T), hrot,
      evalWord_append, evalWord_fifthWord, evalWord_fifthWord, h5, h5, one_mul]
  have hL : evalWord x y shlepkin1981L * evalWord x y shlepkin1981T = 1 := by
    rwa [evalWord_append] at hLT1
  unfold z70Word
  rw [evalWord_append]
  constructor
  · intro hRT
    calc
      evalWord x y shlepkin1981L
          = (evalWord x y shlepkin1981L * evalWord x y shlepkin1981T) *
              (evalWord x y shlepkin1981T)⁻¹ := by group
      _ = 1 * (evalWord x y shlepkin1981T)⁻¹ := by rw [hL]
      _ = (evalWord x y shlepkin1981R * evalWord x y shlepkin1981T) *
            (evalWord x y shlepkin1981T)⁻¹ := by rw [hRT]
      _ = evalWord x y shlepkin1981R := by group
  · intro hLR
    rw [← hLR, hL]

/-- Circular shortening soundness: if rotating `w` by `k` exposes a prefix `u`
(`rotWord k w = u ++ rest`) equal on `(x, y)` to a strictly shorter word `v`, then `v ++ rest` has
strictly smaller length and the exact same triviality predicate on `(x, y)`. -/
theorem shorten_rotWord_eq_one_iff {G : Type*} [Group G] (x y : G)
    {w u v rest : List SignLetter} (k : ℕ)
    (hrot : rotWord k w = u ++ rest)
    (hlen : v.length < u.length)
    (heq : evalWord x y u = evalWord x y v) :
    (v ++ rest).length < w.length ∧
      (evalWord x y (v ++ rest) = 1 ↔ evalWord x y w = 1) := by
  have hwlen : w.length = u.length + rest.length := by
    rw [← rotWord_length k w, hrot, List.length_append]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hwlen]
    omega
  · rw [← evalWord_rotWord_eq_one_iff x y k w, hrot, evalWord_append, evalWord_append, heq]

/-- Inductive scan classification for positive `R`-identities of length `< 70`: each such word `w`
either (i) evaluates to `1` on `(x, y)` (when circularly irreducible and certified trivial),
(ii) is a rotation of `pos60Q` or its generator swap, or (iii) shortens (e.g. via a positive
shortening rule on the circle, cf. `shorten_rotWord_eq_one_iff`) to a strictly shorter positive
`R`-identity `t` whose triviality on `(x, y)` implies triviality of `w` on `(x, y)`. -/
def PosScanLt70 {G : Type*} [Group G] (x y : G) (IsPosRId : List SignLetter → Prop) : Prop :=
  ∀ w : List SignLetter, IsPosRId w → w.length < 70 →
    evalWord x y w = 1 ∨
    (∃ k : ℕ, w = rotWord k pos60Q ∨ w = rotWord k (pos60Q.map SignLetter.swapAB)) ∨
    (∃ t : List SignLetter, IsPosRId t ∧ t.length < w.length ∧
      (evalWord x y t = 1 → evalWord x y w = 1))

theorem no_pos_exception_lt_60 {G : Type*} [Group G] (x y : G)
    {IsPosRId : List SignLetter → Prop} (hscan : PosScanLt70 x y IsPosRId)
    {w : List SignLetter} (hR : IsPosRId w) (hlt : w.length < 60) :
    evalWord x y w = 1 := by
  suffices ∀ n : ℕ, ∀ w : List SignLetter, w.length = n → n < 60 → IsPosRId w →
      evalWord x y w = 1 from
    this w.length w rfl hlt hR
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hn60 hwR
    rcases hscan w hwR (by omega) with htriv | ⟨k, rfl | rfl⟩ | ⟨t, htR, htlt, himp⟩
    · exact htriv
    · exfalso
      have h60 : pos60Q.length = 60 := rfl
      rw [rotWord_length, h60] at hlen
      omega
    · exfalso
      have h60 : (pos60Q.map SignLetter.swapAB).length = 60 := rfl
      rw [rotWord_length, h60] at hlen
      omega
    · rw [hlen] at htlt
      exact himp (ih t.length htlt t rfl (by omega) htR)

theorem no_pos_exception_lt_70_of_s1 {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G)
    {IsPosRId : List SignLetter → Prop} (hscan : PosScanLt70 x y IsPosRId)
    (hs1_xy : evalWord x y shlepkinL1 = evalWord x y shlepkinR1)
    (hs1_yx : evalWord y x shlepkinL1 = evalWord y x shlepkinR1)
    {w : List SignLetter} (hR : IsPosRId w) (hlt : w.length < 70) :
    evalWord x y w = 1 := by
  have hQxy : evalWord x y pos60Q = 1 := (shlepkin_s1_iff_pos60Q_eq_one h5 x y).mpr hs1_xy
  have hQyx : evalWord y x pos60Q = 1 := (shlepkin_s1_iff_pos60Q_eq_one h5 y x).mpr hs1_yx
  suffices ∀ n : ℕ, ∀ w : List SignLetter, w.length = n → n < 70 → IsPosRId w →
      evalWord x y w = 1 from
    this w.length w rfl hlt hR
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hn70 hwR
    rcases hscan w hwR (by omega) with htriv | ⟨k, rfl | rfl⟩ | ⟨t, htR, htlt, himp⟩
    · exact htriv
    · rw [evalWord_rotWord_eq_one_iff]
      exact hQxy
    · rw [evalWord_rotWord_eq_one_iff, evalWord_swapAB]
      exact hQyx
    · rw [hlen] at htlt
      exact himp (ih t.length htlt t rfl (by omega) htR)

/-- Sharp `{60, 70}` positive-exception dichotomy on `(x, y)` under `PosScanLt70`:
when Shlepkin's `#1981` equation fails on `(x, y)` (which in `B(2,5)` holds iff `B(2,5)` is
infinite by `Catalogue.criterion1981`), no positive `R`-identity of length `< 60` fails on `(x, y)`,
and the shortest failing positive `R`-identity has length `60` (iff Shlepkin `S₁` fails on `(x, y)`
or `(y, x)`) or `70` (witnessed by `z70Word` when `S₁` holds on both `(x, y)` and `(y, x)`). -/
theorem sharp_pos_exception_60_or_70 {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1)
    (x y : G) {IsPosRId : List SignLetter → Prop}
    (hscan : PosScanLt70 x y IsPosRId)
    (hR_Q : IsPosRId pos60Q)
    (hR_P : IsPosRId (pos60Q.map SignLetter.swapAB))
    (hR_Z : IsPosRId z70Word)
    (h1981_ne : evalWord x y shlepkin1981L ≠ evalWord x y shlepkin1981R) :
    (∀ w : List SignLetter, IsPosRId w → w.length < 60 → evalWord x y w = 1) ∧
    ((∃ w60 : List SignLetter, IsPosRId w60 ∧ w60.length = 60 ∧ evalWord x y w60 ≠ 1) ∨
     ((∀ w : List SignLetter, IsPosRId w → w.length < 70 → evalWord x y w = 1) ∧
      IsPosRId z70Word ∧ z70Word.length = 70 ∧ evalWord x y z70Word ≠ 1)) := by
  refine ⟨fun w hwR hlt ↦ no_pos_exception_lt_60 x y hscan hwR hlt, ?_⟩
  by_cases hs1 :
      evalWord x y shlepkinL1 = evalWord x y shlepkinR1 ∧
      evalWord y x shlepkinL1 = evalWord y x shlepkinR1
  · right
    refine ⟨fun w hwR hlt ↦ no_pos_exception_lt_70_of_s1 h5 x y hscan hs1.1 hs1.2 hwR hlt,
      hR_Z, rfl, ?_⟩
    intro hz1
    exact h1981_ne ((shlepkin_1981_iff_z70Word_eq_one h5 x y).mp hz1)
  · left
    by_cases hxy : evalWord x y shlepkinL1 = evalWord x y shlepkinR1
    · have hyx : evalWord y x shlepkinL1 ≠ evalWord y x shlepkinR1 :=
        fun h ↦ hs1 ⟨hxy, h⟩
      refine ⟨pos60Q.map SignLetter.swapAB, hR_P, rfl, ?_⟩
      intro hP1
      rw [evalWord_swapAB] at hP1
      exact hyx ((shlepkin_s1_iff_pos60Q_eq_one h5 y x).mp hP1)
    · refine ⟨pos60Q, hR_Q, rfl, ?_⟩
      intro hQ1
      exact hxy ((shlepkin_s1_iff_pos60Q_eq_one h5 x y).mp hQ1)

/-! ## Section 3: Cyclic-Extension Centralizer Helpers & Metabelian Vanishing of `J₂` -/

theorem pow_five_eq_one_of_commute_graded_helper {E D : Type*} [Group E] [Group D]
    (δ : E →* D) (hker5 : ∀ z : E, δ z = 1 → z ^ 5 = 1)
    {g e : E} (hcomm : Commute e g) (he5 : e ^ 5 = 1)
    {q : ℕ} (hdeg : δ g = (δ e) ^ q) :
    g ^ 5 = 1 := by
  set z : E := g * (e ^ q)⁻¹
  have hz_ker : δ z = 1 := by
    simp [z, map_mul, map_inv, map_pow, hdeg]
  have hz5 : z ^ 5 = 1 := hker5 z hz_ker
  have hcomm_eq : Commute z (e ^ q) := by
    have h1 : Commute g (e ^ q) := (hcomm.pow_left q).symm
    have h2 : Commute ((e ^ q)⁻¹) (e ^ q) := (Commute.refl (e ^ q)).inv_left
    exact h1.mul_left h2
  have hg : g = z * e ^ q := by simp [z]
  rw [hg, hcomm_eq.mul_pow, hz5, one_mul, ← pow_mul, mul_comm q 5, pow_mul, he5, one_pow]

theorem j1_helper_pow_five_in_Z_star_C5 {G : Type*} [Group G] (a b : G) (hb5 : b ^ 5 = 1) :
    (a⁻¹ * b⁻¹ * a) *
      (b * a⁻¹ * b⁻¹ * a * b⁻¹) *
      (b ^ 2 * a⁻¹ * b⁻¹ * a * (b⁻¹) ^ 2) *
      (b ^ 3 * a⁻¹ * b⁻¹ * a * (b⁻¹) ^ 3) *
      (b ^ 4 * a⁻¹ * b⁻¹ * a * (b⁻¹) ^ 4) =
    (a⁻¹ * b⁻¹ * a * b) ^ 5 := by
  have hb4i : (b⁻¹) ^ 4 = b := by
    calc
      (b⁻¹) ^ 4 = b ^ 5 * (b⁻¹) ^ 4 := by rw [hb5, one_mul]
      _ = b := by group
  calc
    (a⁻¹ * b⁻¹ * a) *
        (b * a⁻¹ * b⁻¹ * a * b⁻¹) *
        (b ^ 2 * a⁻¹ * b⁻¹ * a * (b⁻¹) ^ 2) *
        (b ^ 3 * a⁻¹ * b⁻¹ * a * (b⁻¹) ^ 3) *
        (b ^ 4 * a⁻¹ * b⁻¹ * a * (b⁻¹) ^ 4)
      = a⁻¹ * b⁻¹ * a * b * a⁻¹ * b⁻¹ * a * b * a⁻¹ * b⁻¹ * a * b * a⁻¹ * b⁻¹ * a * b *
          a⁻¹ * b⁻¹ * a * (b⁻¹) ^ 4 := by group
    _ = a⁻¹ * b⁻¹ * a * b * a⁻¹ * b⁻¹ * a * b * a⁻¹ * b⁻¹ * a * b * a⁻¹ * b⁻¹ * a * b *
          a⁻¹ * b⁻¹ * a * b := by rw [hb4i]
    _ = (a⁻¹ * b⁻¹ * a * b) ^ 5 := by
          simp only [pow_succ, pow_zero, one_mul]
          group

theorem sm1_helper_pow_five_in_Z_star_C5 {G : Type*} [Group G] (a b : G) (hb5 : b ^ 5 = 1) :
    let σk (k : ℕ) : G :=
      (a * (b⁻¹) ^ k) * (a * (b⁻¹) ^ k) * b ^ 2 * (b ^ k * a⁻¹) * (b ^ k * a⁻¹)
    σk 0 * σk 2 * σk 4 * σk 1 * σk 3 =
      a * (a * b ^ 2 * a⁻¹ * (b⁻¹) ^ 2) ^ 5 * a⁻¹ := by
  dsimp only
  have hb4 : b ^ 4 = b⁻¹ := by
    calc b ^ 4 = b ^ 4 * (b ^ 5)⁻¹ := by rw [hb5]; group
    _ = b⁻¹ := by group
  have hb4i : (b⁻¹) ^ 4 = b := by
    calc (b⁻¹) ^ 4 = b ^ 5 * (b⁻¹) ^ 4 := by rw [hb5, one_mul]
    _ = b := by group
  have hb3 : b ^ 3 = (b⁻¹) ^ 2 := by
    calc b ^ 3 = b ^ 3 * (b ^ 5)⁻¹ := by rw [hb5]; group
    _ = (b⁻¹) ^ 2 := by group
  have hb3i : (b⁻¹) ^ 3 = b ^ 2 := by
    calc (b⁻¹) ^ 3 = b ^ 5 * (b⁻¹) ^ 3 := by rw [hb5, one_mul]
    _ = b ^ 2 := by group
  rw [hb4, hb4i, hb3, hb3i]
  calc
    (a * (b⁻¹) ^ 0 * (a * (b⁻¹) ^ 0) * b ^ 2 * (b ^ 0 * a⁻¹) * (b ^ 0 * a⁻¹)) *
      (a * (b⁻¹) ^ 2 * (a * (b⁻¹) ^ 2) * b ^ 2 * (b ^ 2 * a⁻¹) * (b ^ 2 * a⁻¹)) *
      (a * b * (a * b) * b ^ 2 * (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹)) *
      (a * (b⁻¹) ^ 1 * (a * (b⁻¹) ^ 1) * b ^ 2 * (b ^ 1 * a⁻¹) * (b ^ 1 * a⁻¹)) *
      (a * b ^ 2 * (a * b ^ 2) * b ^ 2 * ((b⁻¹) ^ 2 * a⁻¹) * ((b⁻¹) ^ 2 * a⁻¹))
      = a * a * b ^ 2 * a⁻¹ * (b⁻¹) ^ 2 * a * b ^ 2 * a⁻¹ * (b ^ 3) * a * b ^ 2 * a⁻¹ *
          (b⁻¹) ^ 2 * a * b ^ 2 * a⁻¹ * (b ^ 3) * a * b ^ 2 * a⁻¹ * (b⁻¹) ^ 2 * a⁻¹ := by group
    _ = a * (a * b ^ 2 * a⁻¹ * (b⁻¹) ^ 2) ^ 5 * a⁻¹ := by
          rw [hb3]
          simp only [pow_succ, pow_zero, one_mul]
          group

-- Literal 42-letter word J₂
def j2Word : List SignLetter :=
  [.a,.a,.b,.A,.B,.A,.B,.a,.B,.B,.a,.b,.A,.b,.A,.B,.a,.b,.a,.b,.A,.B,.B,.A,.B,.a,.B,.a,.b,.A,.A,.B,.a,.b,.b,.a,.b,.A,.b,.b,.A,.B]

theorem j2Word_eq_five_conjugates_of_pow_five {G : Type*} [Group G] (a b : G)
    (hb5 : b ^ 5 = 1) :
    let c := a * b * a⁻¹ * b⁻¹
    let g (j : ℕ) := (b⁻¹) ^ j * a * b ^ (3 * j)
    evalWord a b j2Word =
      (g 0 * c * (g 0)⁻¹) *
      (g 1 * c * (g 1)⁻¹) *
      (g 2 * c * (g 2)⁻¹) *
      (g 3 * c * (g 3)⁻¹) *
      (g 4 * c * (g 4)⁻¹) := by
  dsimp only
  set c := a * b * a⁻¹ * b⁻¹
  have hsplit : j2Word =
      [.a, .a, .b, .A, .B, .A, .B] ++
      ([.a, .B, .B, .a, .b, .A, .b, .A, .B] ++
      ([.a, .b, .a, .b, .A, .B, .B, .A, .B] ++
      ([.a, .B, .a, .b, .A, .A, .B] ++
       [.a, .b, .b, .a, .b, .A, .b, .b, .A, .B]))) := rfl
  have h0 : evalWord a b [.a, .a, .b, .A, .B, .A, .B] = (a * c * a⁻¹) * b⁻¹ := by
    simp only [c, evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, evalLetter]
    group
  have h1 : evalWord a b [.a, .B, .B, .a, .b, .A, .b, .A, .B] =
      ((a * (b⁻¹) ^ 2) * c * (a * (b⁻¹) ^ 2)⁻¹) * b⁻¹ := by
    simp only [c, evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, evalLetter]
    group
  have h2 : evalWord a b [.a, .b, .a, .b, .A, .B, .B, .A, .B] =
      ((a * b) * c * (a * b)⁻¹) * b⁻¹ := by
    simp only [c, evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, evalLetter]
    group
  have h3 : evalWord a b [.a, .B, .a, .b, .A, .A, .B] =
      ((a * b⁻¹) * c * (a * b⁻¹)⁻¹) * b⁻¹ := by
    simp only [c, evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, evalLetter]
    group
  have hb2 : b ^ 2 = (b⁻¹) ^ 3 := by
    calc b ^ 2 = b ^ 5 * (b⁻¹) ^ 3 := by group
    _ = (b⁻¹) ^ 3 := by rw [hb5, one_mul]
  have h4 : evalWord a b [.a, .b, .b, .a, .b, .A, .b, .b, .A, .B] =
      ((a * b ^ 2) * c * (a * b ^ 2)⁻¹) * b⁻¹ := by
    calc
      evalWord a b [.a, .b, .b, .a, .b, .A, .b, .b, .A, .B]
          = (a * (b * b) * a * b * a⁻¹) * (b ^ 2) * (a⁻¹ * b⁻¹) := by
              simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                evalLetter, sq, mul_one, mul_assoc]
      _ = (a * (b * b) * a * b * a⁻¹) * ((b⁻¹) ^ 3) * (a⁻¹ * b⁻¹) := by rw [hb2]
      _ = ((a * b ^ 2) * c * (a * b ^ 2)⁻¹) * b⁻¹ := by
            simp only [c]
            rw [← sq b]
            group
  have hb3 : b ^ (3 * 1) = (b⁻¹) ^ 2 := by
    calc b ^ 3 = b ^ 3 * (b ^ 5)⁻¹ := by rw [hb5]; group
    _ = (b⁻¹) ^ 2 := by group
  have hb6 : b ^ (3 * 2) = b := by
    calc b ^ 6 = b ^ 5 * b := by group
    _ = b := by rw [hb5, one_mul]
  have hb9 : b ^ (3 * 3) = b⁻¹ := by
    calc b ^ 9 = (b ^ 5) ^ 2 * b⁻¹ := by group
    _ = b⁻¹ := by rw [hb5]; group
  have hb12 : b ^ (3 * 4) = b ^ 2 := by
    calc b ^ 12 = (b ^ 5) ^ 2 * b ^ 2 := by group
    _ = b ^ 2 := by rw [hb5]; group
  rw [hsplit, evalWord_append, evalWord_append, evalWord_append, evalWord_append,
    h0, h1, h2, h3, h4, hb3, hb6, hb9, hb12]
  calc
    ((a * c * a⁻¹) * b⁻¹) *
      ((((a * (b⁻¹) ^ 2) * c * (a * (b⁻¹) ^ 2)⁻¹) * b⁻¹) *
      ((((a * b) * c * (a * b)⁻¹) * b⁻¹) *
      ((((a * b⁻¹) * c * (a * b⁻¹)⁻¹) * b⁻¹) *
       (((a * b ^ 2) * c * (a * b ^ 2)⁻¹) * b⁻¹))))
      = (((b⁻¹) ^ 0 * a * b ^ (3 * 0) * c * ((b⁻¹) ^ 0 * a * b ^ (3 * 0))⁻¹) *
        ((b⁻¹) ^ 1 * a * (b⁻¹) ^ 2 * c * ((b⁻¹) ^ 1 * a * (b⁻¹) ^ 2)⁻¹) *
        ((b⁻¹) ^ 2 * a * b * c * ((b⁻¹) ^ 2 * a * b)⁻¹) *
        ((b⁻¹) ^ 3 * a * b⁻¹ * c * ((b⁻¹) ^ 3 * a * b⁻¹)⁻¹) *
        ((b⁻¹) ^ 4 * a * b ^ 2 * c * ((b⁻¹) ^ 4 * a * b ^ 2)⁻¹)) * (b ^ 5)⁻¹ := by group
    _ = ((b⁻¹) ^ 0 * a * b ^ (3 * 0) * c * ((b⁻¹) ^ 0 * a * b ^ (3 * 0))⁻¹) *
        ((b⁻¹) ^ 1 * a * (b⁻¹) ^ 2 * c * ((b⁻¹) ^ 1 * a * (b⁻¹) ^ 2)⁻¹) *
        ((b⁻¹) ^ 2 * a * b * c * ((b⁻¹) ^ 2 * a * b)⁻¹) *
        ((b⁻¹) ^ 3 * a * b⁻¹ * c * ((b⁻¹) ^ 3 * a * b⁻¹)⁻¹) *
        ((b⁻¹) ^ 4 * a * b ^ 2 * c * ((b⁻¹) ^ 4 * a * b ^ 2)⁻¹) := by
          rw [hb5, inv_one, mul_one]

private lemma conj_comm_on_commutator {G : Type*} [Group G]
    (hmeta : ∀ u v x y : G, Commute (u * v * u⁻¹ * v⁻¹) (x * y * x⁻¹ * y⁻¹))
    (u v p q : G) :
    (p * q) * (u * v * u⁻¹ * v⁻¹) * (p * q)⁻¹ =
    (q * p) * (u * v * u⁻¹ * v⁻¹) * (q * p)⁻¹ := by
  set d := u * v * u⁻¹ * v⁻¹
  have hqp_comm :
      (q * p) * d * (q * p)⁻¹ =
        ((q * p) * u * (q * p)⁻¹) * ((q * p) * v * (q * p)⁻¹) *
        ((q * p) * u * (q * p)⁻¹)⁻¹ * ((q * p) * v * (q * p)⁻¹)⁻¹ := by
    simp only [d]
    group
  have hc : Commute (p * q * p⁻¹ * q⁻¹) ((q * p) * d * (q * p)⁻¹) := by
    rw [hqp_comm]
    exact hmeta p q ((q * p) * u * (q * p)⁻¹) ((q * p) * v * (q * p)⁻¹)
  have heq : (p * q * p⁻¹ * q⁻¹) * ((q * p) * d * (q * p)⁻¹) =
      ((q * p) * d * (q * p)⁻¹) * (p * q * p⁻¹ * q⁻¹) := hc.eq
  calc
    (p * q) * d * (p * q)⁻¹
        = ((p * q * p⁻¹ * q⁻¹) * ((q * p) * d * (q * p)⁻¹)) * (q * p * q⁻¹ * p⁻¹) := by group
    _ = (((q * p) * d * (q * p)⁻¹) * (p * q * p⁻¹ * q⁻¹)) * (q * p * q⁻¹ * p⁻¹) := by rw [heq]
    _ = (q * p) * d * (q * p)⁻¹ := by group

theorem j2_eq_one_of_metabelian_five {G : Type*} [Group G]
    (h5 : ∀ g : G, g ^ 5 = 1)
    (hmeta : ∀ u v x y : G, Commute (u * v * u⁻¹ * v⁻¹) (x * y * x⁻¹ * y⁻¹))
    (a b : G) :
    evalWord a b j2Word = 1 := by
  rw [j2Word_eq_five_conjugates_of_pow_five a b (h5 b)]
  set c := a * b * a⁻¹ * b⁻¹
  have hconj_comm : ∀ g : G, g * c * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) *
      (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)⁻¹ := by
    intro g; simp only [c]; group
  have hpair_comm : ∀ g₁ g₂ : G, Commute (g₁ * c * g₁⁻¹) (g₂ * c * g₂⁻¹) := by
    intro g₁ g₂
    rw [hconj_comm g₁, hconj_comm g₂]
    exact hmeta _ _ _ _
  have hstep : ∀ k m : ℕ,
      ((b⁻¹) ^ k * a * b ^ m) * c * ((b⁻¹) ^ k * a * b ^ m)⁻¹ =
      ((b⁻¹) ^ k * b ^ m * a) * c * ((b⁻¹) ^ k * b ^ m * a)⁻¹ := by
    intro k m
    have h1 : (b⁻¹) ^ k * a * b ^ m = (b⁻¹) ^ k * (a * b ^ m) := by group
    have h2 : (b⁻¹) ^ k * b ^ m * a = (b⁻¹) ^ k * (b ^ m * a) := by group
    rw [h1, h2]
    calc
      ((b⁻¹) ^ k * (a * b ^ m)) * c * ((b⁻¹) ^ k * (a * b ^ m))⁻¹
          = (b⁻¹) ^ k * ((a * b ^ m) * c * (a * b ^ m)⁻¹) * ((b⁻¹) ^ k)⁻¹ := by group
      _ = (b⁻¹) ^ k * ((b ^ m * a) * c * (b ^ m * a)⁻¹) * ((b⁻¹) ^ k)⁻¹ := by
            rw [conj_comm_on_commutator hmeta a b a (b ^ m)]
      _ = ((b⁻¹) ^ k * (b ^ m * a)) * c * ((b⁻¹) ^ k * (b ^ m * a))⁻¹ := by group
  rw [hstep 0 0, hstep 1 3, hstep 2 6, hstep 3 9, hstep 4 12]
  have hb5 : b ^ 5 = 1 := h5 b
  have he0 : (b⁻¹) ^ 0 * b ^ 0 = (1 : G) := by group
  have he1 : (b⁻¹) ^ 1 * b ^ 3 = b ^ 2 := by group
  have he2 : (b⁻¹) ^ 2 * b ^ 6 = b ^ 4 := by group
  have he3 : (b⁻¹) ^ 3 * b ^ 9 = b := by
    calc (b⁻¹) ^ 3 * b ^ 9 = b ^ 5 * b := by group
    _ = b := by rw [hb5, one_mul]
  have he4 : (b⁻¹) ^ 4 * b ^ 12 = b ^ 3 := by
    calc (b⁻¹) ^ 4 * b ^ 12 = b ^ 5 * b ^ 3 := by group
    _ = b ^ 3 := by rw [hb5, one_mul]
  rw [he0, he1, he2, he3, he4, one_mul]
  set f0 := a * c * a⁻¹
  set f1 := (b * a) * c * (b * a)⁻¹
  set f2 := (b ^ 2 * a) * c * (b ^ 2 * a)⁻¹
  set f3 := (b ^ 3 * a) * c * (b ^ 3 * a)⁻¹
  set f4 := (b ^ 4 * a) * c * (b ^ 4 * a)⁻¹
  have hc21 : f2 * f1 = f1 * f2 := (hpair_comm (b ^ 2 * a) (b * a)).eq
  have hc13 : f1 * f3 = f3 * f1 := (hpair_comm (b * a) (b ^ 3 * a)).eq
  have hc12 : f1 * f2 = f2 * f1 := hc21.symm
  have hreorder : f0 * f2 * f4 * f1 * f3 = f0 * f4 * f3 * f2 * f1 := by
    have hc24 : f2 * f4 = f4 * f2 := (hpair_comm (b ^ 2 * a) (b ^ 4 * a)).eq
    have hc23 : f2 * f3 = f3 * f2 := (hpair_comm (b ^ 2 * a) (b ^ 3 * a)).eq
    calc
      f0 * f2 * f4 * f1 * f3
          = f0 * (f2 * f4) * f1 * f3 := by simp only [mul_assoc]
      _ = f0 * (f4 * f2) * f1 * f3 := by rw [hc24]
      _ = f0 * f4 * (f2 * f1) * f3 := by simp only [mul_assoc]
      _ = f0 * f4 * (f1 * f2) * f3 := by rw [hc21]
      _ = f0 * f4 * f1 * (f2 * f3) := by simp only [mul_assoc]
      _ = f0 * f4 * f1 * (f3 * f2) := by rw [hc23]
      _ = f0 * f4 * (f1 * f3) * f2 := by simp only [mul_assoc]
      _ = f0 * f4 * (f3 * f1) * f2 := by rw [hc13]
      _ = f0 * f4 * f3 * (f1 * f2) := by simp only [mul_assoc]
      _ = f0 * f4 * f3 * (f2 * f1) := by rw [hc12]
      _ = f0 * f4 * f3 * f2 * f1 := by simp only [mul_assoc]
  rw [hreorder]
  have hb4 : b ^ 4 = b⁻¹ := by
    calc b ^ 4 = b ^ 4 * (b ^ 5)⁻¹ := by rw [hb5]; group
    _ = b⁻¹ := by group
  calc
    f0 * f4 * f3 * f2 * f1
        = a * c * a⁻¹ * (b ^ 4) * a * c * a⁻¹ * b⁻¹ * a * c * a⁻¹ * b⁻¹ * a * c * a⁻¹ * b⁻¹ *
            a * c * a⁻¹ * b⁻¹ := by
          simp only [f0, f1, f2, f3, f4]
          group
    _ = (a * c * a⁻¹ * b⁻¹) ^ 5 := by
          rw [hb4]
          simp only [pow_succ, pow_zero, one_mul]
          group
    _ = 1 := h5 (a * c * a⁻¹ * b⁻¹)

/-! ## Section 4: Reidemeister–Schreier Right-Coset Cohomology Descent Soundness -/

section SchreierCohomology

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]

def walkEnd {Q : Type*} (step : Q → SignLetter → Q) : Q → List SignLetter → Q
  | q, [] => q
  | q, c :: cs => walkEnd step (step q c) cs

def stepSchreier {Q : Type*} (x y : G) (rep : Q → G) (step : Q → SignLetter → Q)
    (q : Q) (c : SignLetter) : G :=
  rep q * evalLetter x y c * (rep (step q c))⁻¹

def walkSchreier {Q : Type*} (x y : G) (rep : Q → G) (step : Q → SignLetter → Q)
    (q : Q) (w : List SignLetter) : G :=
  rep q * evalWord x y w * (rep (walkEnd step q w))⁻¹

theorem walkSchreier_mem {Q : Type*} (x y : G) (U : Subgroup G)
    (rep : Q → G) (step : Q → SignLetter → Q)
    (hstep : ∀ q : Q, ∀ c : SignLetter, stepSchreier x y rep step q c ∈ U)
    (q : Q) (w : List SignLetter) :
    walkSchreier x y rep step q w ∈ U := by
  induction w generalizing q with
  | nil =>
    simp [walkSchreier, walkEnd, evalWord]
  | cons c cs ih =>
    have htele :
        walkSchreier x y rep step q (c :: cs) =
          stepSchreier x y rep step q c * walkSchreier x y rep step (step q c) cs := by
      simp only [walkSchreier, stepSchreier, walkEnd, evalWord_cons]
      group
    rw [htele]
    exact U.mul_mem (hstep q c) (ih (step q c))

def walkWeight {Q : Type*} (x y : G) (U : Subgroup G)
    (rep : Q → G) (step : Q → SignLetter → Q)
    (hstep : ∀ q : Q, ∀ c : SignLetter, stepSchreier x y rep step q c ∈ U)
    (θ : U → A) : Q → List SignLetter → A
  | _, [] => 0
  | q, c :: cs =>
      θ ⟨stepSchreier x y rep step q c, hstep q c⟩ +
        walkWeight x y U rep step hstep θ (step q c) cs

private lemma theta_one (U : Subgroup G) (θ : U → A)
    (hθ : ∀ u v : U, θ (u * v) = θ u + θ v) :
    θ 1 = 0 := by
  have h : θ 1 + θ 1 = θ 1 + 0 := by
    rw [← hθ 1 1, one_mul, add_zero]
  exact add_left_cancel h

theorem walkWeight_eq_theta_walkSchreier {Q : Type*} (x y : G) (U : Subgroup G)
    (rep : Q → G) (step : Q → SignLetter → Q)
    (hstep : ∀ q : Q, ∀ c : SignLetter, stepSchreier x y rep step q c ∈ U)
    (θ : U → A) (hθ : ∀ u v : U, θ (u * v) = θ u + θ v)
    (q : Q) (w : List SignLetter) :
    walkWeight x y U rep step hstep θ q w =
      θ ⟨walkSchreier x y rep step q w, walkSchreier_mem x y U rep step hstep q w⟩ := by
  induction w generalizing q with
  | nil =>
    have h1 : (⟨walkSchreier x y rep step q [], walkSchreier_mem x y U rep step hstep q []⟩ : U) =
        1 := by
      ext
      simp [walkSchreier, walkEnd, evalWord]
    simp [walkWeight, h1, theta_one U θ hθ]
  | cons c cs ih =>
    simp only [walkWeight, ih (step q c)]
    rw [← hθ]
    congr 1
    ext
    simp only [Subgroup.coe_mul, walkSchreier, stepSchreier, walkEnd, evalWord_cons]
    group

theorem walkWeight_root_eq_theta {Q : Type*} (x y : G) (U : Subgroup G)
    (rep : Q → G) (step : Q → SignLetter → Q)
    (hstep : ∀ q : Q, ∀ c : SignLetter, stepSchreier x y rep step q c ∈ U)
    (θ : U → A) (hθ : ∀ u v : U, θ (u * v) = θ u + θ v)
    {q₀ : Q} (hroot : rep q₀ = 1)
    {w : List SignLetter} (hclosed : walkEnd step q₀ w = q₀) (hwU : evalWord x y w ∈ U) :
    walkWeight x y U rep step hstep θ q₀ w = θ ⟨evalWord x y w, hwU⟩ := by
  rw [walkWeight_eq_theta_walkSchreier x y U rep step hstep θ hθ]
  congr 1
  ext
  simp [walkSchreier, hclosed, hroot]

theorem walkWeight_eq_zero_of_relator {Q : Type*} (x y : G) (U : Subgroup G)
    (rep : Q → G) (step : Q → SignLetter → Q)
    (hstep : ∀ q : Q, ∀ c : SignLetter, stepSchreier x y rep step q c ∈ U)
    (θ : U → A) (hθ : ∀ u v : U, θ (u * v) = θ u + θ v)
    (q : Q) {r : List SignLetter}
    (hclosed : walkEnd step q r = q) (hrel : evalWord x y r = 1) :
    walkWeight x y U rep step hstep θ q r = 0 := by
  rw [walkWeight_eq_theta_walkSchreier x y U rep step hstep θ hθ]
  have h1 : (⟨walkSchreier x y rep step q r, walkSchreier_mem x y U rep step hstep q r⟩ : U) =
      1 := by
    ext
    simp [walkSchreier, hclosed, hrel]
  rw [h1, theta_one U θ hθ]

theorem character_annihilates_cohomology_relation {Q : Type*} (x y : G) (U : Subgroup G)
    (rep : Q → G) (step : Q → SignLetter → Q)
    (hstep : ∀ q : Q, ∀ c : SignLetter, stepSchreier x y rep step q c ∈ U)
    (θ : U → A) (hθ : ∀ u v : U, θ (u * v) = θ u + θ v)
    {q₀ : Q} (hroot : rep q₀ = 1)
    (gens : List (ℤ × U × List SignLetter))
    (hgens_closed : ∀ p ∈ gens, walkEnd step q₀ p.2.2 = q₀)
    (hgens_val : ∀ p ∈ gens, evalWord x y p.2.2 = (p.2.1 : G))
    (rels : List (ℤ × Q × List SignLetter))
    (hrels_closed : ∀ t ∈ rels, walkEnd step t.2.1 t.2.2 = t.2.1)
    (hrels_one : ∀ t ∈ rels, evalWord x y t.2.2 = 1)
    (hchain_eq :
      (gens.map (fun p ↦ p.1 • walkWeight x y U rep step hstep θ q₀ p.2.2)).sum =
      (rels.map (fun t ↦ t.1 • walkWeight x y U rep step hstep θ t.2.1 t.2.2)).sum) :
    (gens.map (fun p ↦ p.1 • θ p.2.1)).sum = 0 := by
  have hrel_zero :
      (rels.map (fun t ↦ t.1 • walkWeight x y U rep step hstep θ t.2.1 t.2.2)).sum = 0 := by
    clear hchain_eq
    induction rels with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [walkWeight_eq_zero_of_relator x y U rep step hstep θ hθ hd.2.1
        (hrels_closed hd (List.mem_cons_self ..)) (hrels_one hd (List.mem_cons_self ..)),
        smul_zero, zero_add]
      exact ih
        (fun t ht ↦ hrels_closed t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ hrels_one t (List.mem_cons_of_mem _ ht))
  have hgen_eq :
      (gens.map (fun p ↦ p.1 • θ p.2.1)).sum =
      (gens.map (fun p ↦ p.1 • walkWeight x y U rep step hstep θ q₀ p.2.2)).sum := by
    clear hchain_eq hrel_zero
    induction gens with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhd : θ hd.2.1 = walkWeight x y U rep step hstep θ q₀ hd.2.2 := by
        have hmem : evalWord x y hd.2.2 ∈ U := by
          rw [hgens_val hd (List.mem_cons_self ..)]
          exact hd.2.1.2
        rw [walkWeight_root_eq_theta x y U rep step hstep θ hθ hroot
          (hgens_closed hd (List.mem_cons_self ..)) hmem]
        congr 1
        ext
        exact (hgens_val hd (List.mem_cons_self ..)).symm
      rw [hhd]
      congr 1
      exact ih
        (fun p hp ↦ hgens_closed p (List.mem_cons_of_mem _ hp))
        (fun p hp ↦ hgens_val p (List.mem_cons_of_mem _ hp))
  rw [hgen_eq, hchain_eq, hrel_zero]

end SchreierCohomology

end BurnsideFrontier

#print axioms BurnsideFrontier.evalWord_freeRed
#print axioms BurnsideFrontier.evalWord_rotWord_eq_one_iff
#print axioms BurnsideFrontier.evalWord_reverse
#print axioms BurnsideFrontier.evalWord_eq_one_of_inPosOrbit
#print axioms BurnsideFrontier.evalWord_stepTrace_eq_one_iff
#print axioms BurnsideFrontier.evalWord_applyTrace_eq_one_iff
#print axioms BurnsideFrontier.evalWord_eq_one_of_applyTrace_nil
#print axioms BurnsideFrontier.pos65Orbits_length_and_pos
#print axioms BurnsideFrontier.pos65Orbit1_eq_one
#print axioms BurnsideFrontier.pos65Orbit2_eq_one
#print axioms BurnsideFrontier.pos65Orbit3_eq_one
#print axioms BurnsideFrontier.pos65Orbit4_eq_one
#print axioms BurnsideFrontier.pos65Orbit5_eq_one
#print axioms BurnsideFrontier.pos65Orbit6_eq_one
#print axioms BurnsideFrontier.pos65Orbit7_eq_one
#print axioms BurnsideFrontier.pos65Orbit8_eq_one
#print axioms BurnsideFrontier.pos65Orbit9_eq_one
#print axioms BurnsideFrontier.pos65Orbit10_eq_one
#print axioms BurnsideFrontier.pos65Orbit11_eq_one
#print axioms BurnsideFrontier.pos65Orbit12_eq_one
#print axioms BurnsideFrontier.pos65Orbit13_eq_one
#print axioms BurnsideFrontier.pos65Orbit14_eq_one
#print axioms BurnsideFrontier.pos65Orbit15_eq_one
#print axioms BurnsideFrontier.pos65Orbit16_eq_one
#print axioms BurnsideFrontier.pos65Orbit17_eq_one
#print axioms BurnsideFrontier.shlepkin_s1_iff_pos60Q_eq_one
#print axioms BurnsideFrontier.z70Word_length_and_pos
#print axioms BurnsideFrontier.shlepkin_1981_iff_z70Word_eq_one
#print axioms BurnsideFrontier.shorten_rotWord_eq_one_iff
#print axioms BurnsideFrontier.no_pos_exception_lt_60
#print axioms BurnsideFrontier.no_pos_exception_lt_70_of_s1
#print axioms BurnsideFrontier.sharp_pos_exception_60_or_70
#print axioms BurnsideFrontier.pow_five_eq_one_of_commute_graded_helper
#print axioms BurnsideFrontier.j1_helper_pow_five_in_Z_star_C5
#print axioms BurnsideFrontier.sm1_helper_pow_five_in_Z_star_C5
#print axioms BurnsideFrontier.j2Word_eq_five_conjugates_of_pow_five
#print axioms BurnsideFrontier.j2_eq_one_of_metabelian_five
#print axioms BurnsideFrontier.walkSchreier_mem
#print axioms BurnsideFrontier.walkWeight_eq_theta_walkSchreier
#print axioms BurnsideFrontier.walkWeight_root_eq_theta
#print axioms BurnsideFrontier.walkWeight_eq_zero_of_relator
#print axioms BurnsideFrontier.character_annihilates_cohomology_relation
