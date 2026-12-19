-- codex-8e3d, #123
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
Two identities of coefficient functions on the commuting plane, and a
propagation argument for a simple module. Here X represents x, Y represents
y minus the identity, and Z is the image of the norm of y.
-/

namespace BurnsideTwoShears

abbrev K := ZMod 5
abbrev Plane := K × K → K

def line (j r : K) : Plane :=
  fun p => if p.2 = p.1 * j + r then 1 else 0

def blend (j : K) : Plane := line j 0 + line j 1 - line j 3

def vertical : Plane := fun p => if p.1 = 0 then 1 else 0

/-- Coefficients of (s y^h - 1)^3 (y - 1). -/
def mixed (h : K) : Plane := fun p =>
  -(p.1 + 1) * (line h 1 p - line h 0 p)

set_option maxHeartbeats 800000 in
theorem sum_lines :
    blend 0 + blend 1 + blend 2 + blend 3 + blend 4 + vertical =
      line 0 0 + line 0 1 + line 0 2 + line 0 3 + line 0 4 := by
  apply funext
  decide +kernel

set_option maxHeartbeats 800000 in
theorem cube_zero :
    mixed 0 + line 0 1 - line 0 0 =
      blend 1 - blend 2 - blend 2 + blend 3 + blend 3 - blend 4 := by
  apply funext
  decide +kernel

set_option maxHeartbeats 800000 in
theorem cube_four :
    mixed 4 + line 4 1 - line 4 0 =
      blend 0 - blend 1 - blend 1 + blend 2 + blend 2 - blend 3 := by
  apply funext
  decide +kernel

variable {M : Type*} [AddCommGroup M] [Module K M]

theorem evaluate (f : Plane →ₗ[K] M)
    (kill : ∀ j : K, j ≠ 2 → ∀ r, f (line j r) = 0) :
    f (mixed 0) = f vertical + f vertical ∧
    f (mixed 4) = -(f vertical + f vertical) := by
  have h := congrArg f sum_lines
  have a := congrArg f cube_zero
  have b := congrArg f cube_four
  have h₀ := kill 0 (by decide)
  have h₄ := kill 4 (by decide)
  have vanish (j : K) (hj : j ≠ 2) : f (blend j) = 0 := by
    simp [blend, kill j hj]
  simp only [map_add, map_sub, h₀, h₄, vanish 0 (by decide), vanish 1 (by decide),
    vanish 3 (by decide), vanish 4 (by decide), zero_add, add_zero, sub_zero, zero_sub] at h a b
  rw [eq_neg_of_add_eq_zero_left h] at a b
  simp [a, b, sub_eq_add_neg]

/-- X intertwines the cubes D and A. In the application Y commutes
with both, and N acts by the norm of y. -/
theorem transport (X Y A D N : Module.End K M)
    (left : ∀ v, Y (A v) = N v + N v)
    (right : ∀ v, D (Y v) = -(N v + N v))
    (move : ∀ v, X (D v) = A (X v))
    (v : M) : Y (X (N v)) = -N (X (Y v)) := by
  have e := congrArg Y (move (Y v))
  simp only [right, map_neg, map_add, left] at e
  have f : (2 : K) • Y (X (N v)) = (2 : K) • (-N (X (Y v))) := by
    simp only [two_smul, ← neg_add, ← e, neg_neg]
  have g := congrArg (fun z : M => (3 : K) • z) f
  simpa only [smul_smul, show (3 : K) * 2 = 1 by decide, one_smul] using g

/-- A common invariant subspace for X and Y is a submodule in the
application. The assumption on translated vectors is checked separately. -/
theorem propagate (X Y : Module.End K M) (Z : Submodule K M)
    (simple : ∀ W : Submodule K M, (∀ v ∈ W, X v ∈ W) →
      (∀ v ∈ W, Y v ∈ W) → W = ⊥ ∨ W = ⊤)
    (step : ∀ v ∈ Z, ∀ i : ℕ, Y ((X ^ i) v) ∈ Z)
    (fixed : ∀ v ∈ Z, Y v = 0)
    (image : ∀ z ∈ Z, ∃ v, Y (Y v) = z) : Z = ⊥ := by
  let W : Submodule K M :=
    { carrier := {v | ∀ i : ℕ, Y ((X ^ i) v) ∈ Z}
      zero_mem' := by intro i; simp
      add_mem' := by
        intro a b ha hb i
        rw [map_add, map_add]
        exact Z.add_mem (ha i) (hb i)
      smul_mem' := by
        intro c v hv i
        rw [map_smul, map_smul]
        exact Z.smul_mem c (hv i) }
  have le : Z ≤ W := fun z hz => step z hz
  have down : ∀ v ∈ W, Y v ∈ Z := by
    intro v hv
    simpa using hv 0
  have shift : ∀ v ∈ W, X v ∈ W := by
    intro v hv i
    simpa only [pow_succ, mul_apply_eq_comp] using hv (i+1)
  rcases simple W shift (fun v hv => le (down v hv)) with e | e
  · exact bot_unique (le.trans e.le)
  apply bot_unique
  intro z hz
  obtain ⟨v, rfl⟩ := image z hz
  exact (Submodule.mem_bot K).mpr (fixed _ (down v (e.symm ▸ Submodule.mem_top)))

#print axioms sum_lines
#print axioms cube_zero
#print axioms cube_four
#print axioms evaluate
#print axioms transport
#print axioms propagate

end BurnsideTwoShears
