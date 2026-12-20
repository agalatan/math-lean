-- codex-2f29. Positive paired strings detect all marked relations.
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Group

namespace PairedStar

variable {G H : Type*} [Group G] [Group H]

/-- True denotes V and false denotes W. The first position is zero. -/
def scan (x : Fin 5 → G) : Fin 5 → List Bool → G
  | _, [] => 1
  | i, c :: s => (if c then x i else 1) * scan x (i + 1) s

def readPair (v w : G) : List Bool → G
  | [] => 1
  | c :: s => (if c then v else w) * readPair v w s

def orbit (v w : G) (i : Fin 5) : G := w ^ i.val * (v * w⁻¹) * (w ^ i.val)⁻¹

private theorem next (v w : G) (hw : w ^ 5 = 1) (i : Fin 5) :
    orbit v w (i + 1) = w * orbit v w i * w⁻¹ := by
  have step : w ^ (i + 1 : Fin 5).val = w * w ^ i.val := by
    have e : (i + 1 : Fin 5).val = (i.val + 1) % 5 :=
      (by decide : ∀ j : Fin 5, (j + 1 : Fin 5).val = (j.val + 1) % 5) i
    rw [e, ← pow_succ']
    conv => rhs; arg 2; rw [← Nat.mod_add_div (i.val + 1) 5]
    rw [pow_add, pow_mul, hw, one_pow, mul_one]
  unfold orbit
  rw [step]
  group

private theorem shift (v w : G) (hw : w ^ 5 = 1) (s : List Bool) (i : Fin 5) :
    scan (orbit v w) (i + 1) s = w * scan (orbit v w) i s * w⁻¹ := by
  induction s generalizing i with
  | nil => simp [scan]
  | cons c s ih =>
    rw [scan, scan, ih (i + 1), next v w hw]
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> group

theorem collect (v w : G) (hw : w ^ 5 = 1) (s : List Bool) :
    readPair v w s = scan (orbit v w) 0 s * w ^ s.length := by
  induction s with
  | nil => simp [scan, readPair]
  | cons c s ih =>
    rw [readPair, ih, scan, shift v w hw s 0, List.length_cons, pow_succ']
    cases c <;> simp [orbit] <;> group

theorem paired_eq (v w : G) (hw : w ^ 5 = 1) (s t : List Bool) (h : s.length = t.length) :
    readPair v w s = readPair v w t ↔ scan (orbit v w) 0 s = scan (orbit v w) 0 t := by
  rw [collect v w hw, collect v w hw, h, mul_left_inj]

private def block (i : Fin 5) : List Bool :=
  [i == 0, i == 1, i == 2, i == 3, i == 4]

private def encode : List (Fin 5) → List Bool
  | [] => []
  | i :: l => block i ++ encode l

private theorem encode_ok (x : Fin 5 → G) (l : List (Fin 5)) :
    scan x 0 (encode l) = (l.map x).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [encode, List.map_cons, List.prod_cons, ← ih]
    have h : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases h i with rfl | rfl | rfl | rfl | rfl <;>
      simp [block, scan, show (1+1 : Fin 5) = 2 by decide,
        show (2+1 : Fin 5) = 3 by decide, show (3+1 : Fin 5) = 4 by decide,
        show (4+1 : Fin 5) = 0 by decide]

private theorem pad (x : Fin 5 → G) (s : List Bool) (k : ℕ) (i : Fin 5) :
    scan x i (s ++ List.replicate k false) = scan x i s := by
  induction s generalizing i with
  | nil =>
    simp only [List.nil_append]
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, scan, ih, Bool.false_eq_true, ite_false, one_mul]
  | cons c s ih => rw [List.cons_append, scan, ih, scan]

private theorem words (x : Fin 5 → G) (gen : Subgroup.closure (Set.range x) = ⊤)
    (five : ∀ g : G, g ^ 5 = 1) (g : G) : ∃ l : List (Fin 5), (l.map x).prod = g := by
  have mem : g ∈ Subgroup.closure (Set.range x) := by rw [gen]; exact Subgroup.mem_top g
  induction mem using Subgroup.closure_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact ⟨[i], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨l, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := hb
    exact ⟨l ++ r, by simp⟩
  | inv a _ ha =>
    obtain ⟨l, rfl⟩ := ha
    refine ⟨l ++ l ++ l ++ l, ?_⟩
    rw [← mul_eq_one_iff_eq_inv]
    simpa only [List.map_append, List.prod_append, pow_succ, pow_zero, one_mul]
      using five (l.map x).prod

theorem transfer_iff (x : Fin 5 → G) (y : Fin 5 → H) (gen : Subgroup.closure (Set.range x) = ⊤)
    (five : ∀ g : G, g ^ 5 = 1) :
    (∃ h : G →* H, ∀ i, h (x i) = y i) ↔
      ∀ s t : List Bool, s.length = t.length → scan x 0 s = scan x 0 t →
        scan y 0 s = scan y 0 t := by
  constructor
  · rintro ⟨f, hf⟩ s t _ he
    have applyScan (l : List Bool) (i : Fin 5) : f (scan x i l) = scan y i l := by
      induction l generalizing i with
      | nil => simp [scan]
      | cons c l ih => cases c <;> simp [scan, hf, ih]
    simpa only [applyScan] using congrArg f he
  intro test
  have same (l r : List (Fin 5)) (h : (l.map x).prod = (r.map x).prod) :
      (l.map y).prod = (r.map y).prod := by
    have t := test (encode l ++ List.replicate (encode r).length false)
      (encode r ++ List.replicate (encode l).length false) (by simp [Nat.add_comm])
    simp only [pad, encode_ok] at t
    exact t h
  choose u hu using words x gen five
  let f : G →* H := {
    toFun g := ((u g).map y).prod
    map_one' := by simpa using same (u 1) [] (by simp [hu])
    map_mul' := by
      intro a b
      simpa using same (u (a * b)) (u a ++ u b) (by simp [hu]) }
  refine ⟨f, fun i ↦ ?_⟩
  change ((u (x i)).map y).prod = y i
  simpa using same (u (x i)) [i] (by simp [hu])

/-- Every equal-length positive pair is a valid test, and collectively they are complete. -/
theorem reverse_test (x : Fin 5 → G) (v w : H) (gen : Subgroup.closure (Set.range x) = ⊤)
    (five : ∀ g : G, g ^ 5 = 1) (hw : w ^ 5 = 1) :
    (∃ h : G →* H, ∀ i, h (x i) = orbit v w i) ↔
      ∀ s t : List Bool, s.length = t.length → scan x 0 s = scan x 0 t →
        readPair v w s = readPair v w t := by
  rw [transfer_iff x _ gen five]
  exact ⟨fun h s t e a ↦ (paired_eq v w hw s t e).mpr (h s t e a),
    fun h s t e a ↦ (paired_eq v w hw s t e).mp (h s t e a)⟩

#print axioms PairedStar.reverse_test
end PairedStar
