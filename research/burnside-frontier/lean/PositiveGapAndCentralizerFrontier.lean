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

2. **Kernel Certification of the 8 Non-Greedy Length-65 Positive Orbits, Shlepkin `S₁` 60-Letter
   Equivalence, and the `{60, ≥ 70}` Positive-Gap Dichotomy (`pos65Clusters_length_and_pos`,
   `pos65Cluster1_eq_one` .. `pos65Cluster8_eq_one`, `shlepkin_s1_iff_pos60Q_eq_one`,
   `min_pos_exception_eq_60_or_ge_70`):**
   - Certifies directly in the Lean 4 kernel (`rfl` on `applyTrace`, zero `native_decide`,
     standard axioms only) that all 8 canonical length-65 positive representatives whose
     `C₅ * C₅` greedy reduction stalled at lengths `35` and `44` evaluate to `1` in every group
     of exponent dividing `5`.
   - Formalizes the literal 60-letter Shlepkin `S₁` equivalence
     `evalWord x y pos60Q = 1 ↔ evalWord x y shlepkinL1 = evalWord x y shlepkinR1` via
     `shlepkinR1 ++ shlepkinT1 = fifthWord shlepkinD1`, and proves that under any scan
     classification through length `65`, every nontrivial positive `R(2,5)`-identity word in a
     group `G` either forces `pos60Q ≠ 1` (on `(x, y)` or `(y, x)`, giving a length-`60`
     exception) or has length `≥ 70`.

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

/-! ## Section 2: Kernel Certification of the 8 Length-65 Non-Greedy Positive Orbits & `{60, 70}` Gap -/

def pos65Cluster1 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.b,.b,.b,.a,.b,.b,.b,.b]

def pos65Trace1 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 2 [.a], .pow5 13 [.a], .pow5 32 [.b], .pow5 3 [.b], .pow5 9 [.a,.b], .rot 43, .pow5 14 [.a,.b], .rot 27, .pow5 23 [.a,.b], .rot 12, .pow5 31 [.A,.b], .rot 11, .pow5 19 [.a,.B,.B], .pow5 33 [.b], .rot 15, .pow5 23 [.A,.b,.a,.B], .pow5 9 [.A], .pow5 21 [.b], .rot 27, .pow5 0 [.A,.B,.B], .rot 1, .rot 8, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Cluster2 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.b]

def pos65Trace2 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 2 [.a], .pow5 18 [.a], .pow5 2 [.a], .pow5 18 [.a], .pow5 2 [.a], .pow5 2 [.b], .pow5 7 [.b], .pow5 3 [.b], .pow5 13 [.b], .pow5 3 [.b], .pow5 2 [.a,.b], .rot 7, .pow5 14 [.a,.b], .rot 21, .pow5 10 [.B,.a], .rot 25, .pow5 0 [.A,.A,.B,.A,.b,.A,.b], .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .pow5 0 [.B,.a]]

def pos65Cluster3 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.b,.b,.b,.a,.b,.b,.b,.a,.b,.b,.a,.b,.a,.b,.a,.b,.a,.a,.b,.b,.a,.b,.a,.b,.a,.a,.a,.a,.b,.b,.b,.b,.a,.b,.a,.a,.b,.a,.a,.a,.b,.a,.a,.a,.a,.b,.b,.b,.b,.a,.b,.a,.a,.a,.b]

def pos65Trace3 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 26 [.a], .pow5 10 [.a], .pow5 3 [.a], .pow5 7 [.a], .pow5 6 [.b], .pow5 2 [.b], .pow5 20 [.b], .pow5 10 [.b], .pow5 15 [.b,.a], .rot 16, .pow5 8 [.A,.b], .rot 27, .pow5 10 [.B,.a,.B], .pow5 5 [.b], .rot 18, .pow5 2 [.b,.A,.B,.a], .pow5 31 [.A], .pow5 10 [.b], .rot 30, .pow5 0 [.A,.B,.B], .rot 1, .rot 13, .pow5 13 [.b,.a,.b,.a,.b], .rot 22, .pow5 0 [.A,.B], .rot 1, .rot 4, .pow5 6 [.a,.b,.a], .pow5 0 [.A,.B]]

def pos65Cluster4 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.b,.a,.a,.a,.a,.b,.a,.a,.a,.a,.b,.a,.b,.a,.b,.b,.b,.b,.a,.b,.b,.b,.b,.a,.a,.b,.b]

def pos65Trace4 : List TraceStep :=
  [.pow5 0 [.a], .pow5 2 [.a], .pow5 31 [.a], .pow5 2 [.a], .pow5 5 [.b], .pow5 2 [.b], .pow5 12 [.b], .pow5 2 [.b], .pow5 5 [.b], .pow5 2 [.b], .pow5 4 [.b,.A], .rot 15, .pow5 4 [.a,.b,.a,.B,.a,.B,.a], .pow5 0 [.A,.b]]

def pos65Cluster5 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.b,.a,.a,.a,.b,.b,.b,.b,.a,.a,.b,.a,.b,.a,.a,.a,.b,.a,.a,.a,.b,.b,.b,.b,.a,.a,.b,.b,.b,.a,.a,.b,.a,.a,.a,.b,.b,.b,.b,.a,.a,.b,.b,.a,.a,.b,.a,.a,.b,.a,.a,.a,.b,.b,.b,.b,.a,.a,.b]

def pos65Trace5 : List TraceStep :=
  [.pow5 0 [.a], .pow5 4 [.a], .pow5 11 [.a], .pow5 3 [.a], .pow5 14 [.a], .pow5 16 [.a], .pow5 2 [.b], .pow5 10 [.b], .pow5 11 [.b], .pow5 3 [.b], .pow5 7 [.b], .pow5 4 [.b,.a,.a], .pow5 6 [.A], .rot 36, .pow5 5 [.B,.a], .pow5 42 [.A], .rot 24, .pow5 6 [.B,.a,.a,.b,.A,.A], .rot 33, .pow5 16 [.A,.b,.a,.b], .rot 17, .pow5 2 [.B,.a,.a], .pow5 6 [.A], .pow5 23 [.A], .rot 25, .pow5 0 [.A,.A,.b,.a,.b], .rot 1, .rot 1, .rot 1, .pow5 10 [.a], .pow5 12 [.a], .rot 7, .pow5 0 [.A,.B], .rot 1, .pow5 11 [.a], .pow5 0 [.A,.B]]

def pos65Cluster6 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.a,.b,.b,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.b,.b,.b]

def pos65Trace6 : List TraceStep :=
  [.pow5 0 [.a], .pow5 24 [.a], .pow5 25 [.a], .pow5 4 [.b], .pow5 3 [.b], .pow5 5 [.b], .pow5 17 [.b], .pow5 6 [.b], .pow5 17 [.b], .pow5 24 [.a,.b], .pow5 2 [.B], .rot 25, .pow5 40 [.a,.b], .pow5 2 [.B], .rot 2, .pow5 15 [.a,.b,.b], .pow5 6 [.B], .rot 23, .pow5 20 [.A,.b,.b], .pow5 43 [.B], .rot 24, .pow5 1 [.A,.b,.a,.B,.B,.a,.B,.B], .rot 5, .pow5 2 [.a,.b,.b], .pow5 3 [.B], .pow5 12 [.B], .rot 2, .pow5 0 [.A,.b,.b]]

def pos65Cluster7 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.b,.b,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.a,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.b]

def pos65Trace7 : List TraceStep :=
  [.pow5 0 [.a], .pow5 8 [.a], .pow5 16 [.a], .pow5 14 [.a], .pow5 3 [.a], .pow5 11 [.a], .pow5 9 [.b], .pow5 13 [.b], .pow5 6 [.b], .pow5 4 [.b], .pow5 11 [.b], .pow5 13 [.b,.a,.a], .pow5 43 [.A], .rot 2, .pow5 2 [.B,.A,.A,.b,.a,.a], .pow5 44 [.A], .rot 11, .pow5 2 [.B,.a,.a], .pow5 6 [.A], .pow5 33 [.A], .rot 32, .pow5 5 [.b,.a,.b,.A,.A], .pow5 10 [.a], .pow5 22 [.a], .rot 28, .pow5 22 [.a,.B], .rot 5, .pow5 15 [.A,.b,.a,.b], .rot 16, .pow5 0 [.A,.B], .rot 1, .pow5 11 [.a], .pow5 0 [.A,.B]]

def pos65Cluster8 : List SignLetter :=
  [.a,.a,.a,.a,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.a,.b,.a,.b,.a,.b,.a,.b,.b,.a,.a,.b,.a,.a,.b,.b,.a,.a,.a,.b,.a,.b,.b,.b,.b,.a,.a,.a,.b,.a,.a,.a,.b,.a,.b,.b,.b,.a,.a,.b,.b,.b,.b]

def pos65Trace8 : List TraceStep :=
  [.pow5 0 [.a], .pow5 9 [.a], .pow5 7 [.a], .pow5 17 [.a], .pow5 8 [.a], .pow5 3 [.a], .pow5 4 [.b], .pow5 4 [.b], .pow5 14 [.b], .pow5 23 [.b], .pow5 30 [.b,.a], .pow5 43 [.A], .rot 17, .pow5 13 [.b,.a,.a], .pow5 44 [.A], .rot 3, .pow5 37 [.B,.a,.a], .pow5 6 [.A], .rot 28, .pow5 0 [.A,.A,.b,.A,.A,.b,.a,.B], .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 1, .rot 3, .pow5 1 [.B,.a,.a], .pow5 3 [.A], .pow5 12 [.A], .pow5 0 [.a,.a,.b]]

set_option maxRecDepth 32768 in
theorem pos65Clusters_length_and_pos :
    [pos65Cluster1, pos65Cluster2, pos65Cluster3, pos65Cluster4,
     pos65Cluster5, pos65Cluster6, pos65Cluster7, pos65Cluster8].all
      (fun w => (w.length == 65) && allPos w) = true := rfl

set_option maxRecDepth 32768 in
theorem pos65Cluster1_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Cluster1 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Cluster1 pos65Trace1 rfl

set_option maxRecDepth 32768 in
theorem pos65Cluster2_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Cluster2 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Cluster2 pos65Trace2 rfl

set_option maxRecDepth 32768 in
theorem pos65Cluster3_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Cluster3 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Cluster3 pos65Trace3 rfl

set_option maxRecDepth 32768 in
theorem pos65Cluster4_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Cluster4 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Cluster4 pos65Trace4 rfl

set_option maxRecDepth 32768 in
theorem pos65Cluster5_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Cluster5 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Cluster5 pos65Trace5 rfl

set_option maxRecDepth 32768 in
theorem pos65Cluster6_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Cluster6 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Cluster6 pos65Trace6 rfl

set_option maxRecDepth 32768 in
theorem pos65Cluster7_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Cluster7 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Cluster7 pos65Trace7 rfl

set_option maxRecDepth 32768 in
theorem pos65Cluster8_eq_one {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    evalWord x y pos65Cluster8 = 1 :=
  evalWord_eq_one_of_applyTrace_nil h5 x y pos65Cluster8 pos65Trace8 rfl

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

private lemma evalWord_swapAB {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    evalWord x y (w.map SignLetter.swapAB) = evalWord y x w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [SignLetter.swapAB, evalWord_cons, evalLetter, ih]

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

/-- Conditional `{60, ≥ 70}` positive-gap theorem: under a scan classification of positive
`R`-identities of length `< 70` into words trivial in `G` and rotations/swaps of `pos60Q`,
every nontrivial positive `R`-identity word in `G` either forces a length-`60` exception
(`pos60Q ≠ 1` on `(x, y)` or `(y, x)`) or has length `≥ 70`. -/
theorem min_pos_exception_eq_60_or_ge_70 {G : Type*} [Group G]
    (IsPosRIdentity : List SignLetter → Prop)
    (hscan_lt70 : ∀ w : List SignLetter, IsPosRIdentity w → w.length < 70 →
      (∀ u v : G, evalWord u v w = 1) ∨
      (∃ k : ℕ, w = rotWord k pos60Q ∨ w = rotWord k (pos60Q.map SignLetter.swapAB)))
    (x y : G) (w : List SignLetter) (hR : IsPosRIdentity w) (hne : evalWord x y w ≠ 1) :
    (pos60Q.length = 60 ∧ (evalWord x y pos60Q ≠ 1 ∨ evalWord y x pos60Q ≠ 1)) ∨
    70 ≤ w.length := by
  by_cases hlt : w.length < 70
  · left
    refine ⟨rfl, ?_⟩
    rcases hscan_lt70 w hR hlt with htriv | ⟨k, hq | hqswap⟩
    · exact False.elim (hne (htriv x y))
    · left
      intro hQ1
      apply hne
      rw [hq, evalWord_rotWord_eq_one_iff]
      exact hQ1
    · right
      intro hQswap1
      apply hne
      rw [hqswap, evalWord_rotWord_eq_one_iff, evalWord_swapAB]
      exact hQswap1
  · exact Or.inr (Nat.le_of_not_lt hlt)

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
#print axioms BurnsideFrontier.evalWord_stepTrace_eq_one_iff
#print axioms BurnsideFrontier.evalWord_applyTrace_eq_one_iff
#print axioms BurnsideFrontier.evalWord_eq_one_of_applyTrace_nil
#print axioms BurnsideFrontier.pos65Clusters_length_and_pos
#print axioms BurnsideFrontier.pos65Cluster1_eq_one
#print axioms BurnsideFrontier.pos65Cluster2_eq_one
#print axioms BurnsideFrontier.pos65Cluster3_eq_one
#print axioms BurnsideFrontier.pos65Cluster4_eq_one
#print axioms BurnsideFrontier.pos65Cluster5_eq_one
#print axioms BurnsideFrontier.pos65Cluster6_eq_one
#print axioms BurnsideFrontier.pos65Cluster7_eq_one
#print axioms BurnsideFrontier.pos65Cluster8_eq_one
#print axioms BurnsideFrontier.shlepkin_s1_iff_pos60Q_eq_one
#print axioms BurnsideFrontier.min_pos_exception_eq_60_or_ge_70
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
