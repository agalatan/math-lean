-- codex-8e3d · #669. Two choices of stride on a cycle with a trivial slot.
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Basic

namespace TwentyNorms

abbrev I := Fin 5

def table (a b c d : I) (i : I) : I :=
  if i = 0 ∨ i = 1 then a else if i = 2 then b else if i = 3 then c else d

def constraints (x : I → I) (h d : I) : Prop :=
  x (-d) = x (-d + h) ∧
  ∀ i : I, x i = x (i - d) ↔ x (i + 1) = x (i - d + h)

instance (x : I → I) (h d : I) : Decidable (constraints x h d) := by
  unfold constraints
  infer_instance

set_option maxHeartbeats 1800000 in
theorem finiteFold : ∀ h d b c e : I, (h = 0 → d ≠ 2) → h ≠ 1 → (h = 4 → d ≠ 4) →
    constraints (table 0 b c e) h d → b = 0 ∧ c = 0 ∧ e = 0 := by
  decide +kernel

/-- Two paths reaching the same position define a single right coset.
The two edges with the same label preserve and reflect equality of these cosets. -/
theorem fold {X : Type*} (x : I → X) (h d : I) (h0 : h = 0 → d ≠ 2) (h1 : h ≠ 1)
    (exc : h = 4 → d ≠ 4) (first : x 0 = x 1) (second : x (-d) = x (-d + h))
    (cross : ∀ i : I, x i = x (i - d) ↔ x (i + 1) = x (i - d + h)) :
    ∀ i, x i = x 0 := by
  classical
  let code (y : X) : I := if h : ∃ i : I, x i = y then h.choose else 0
  have inv (i : I) : x (code (x i)) = x i := by
    have e : ∃ j : I, x j = x i := ⟨i, rfl⟩
    simp only [code, dite_eq_left e]
    exact e.choose_spec
  let v (i : I) := code (x i) - code (x 0)
  have eq (i j : I) : v i = v j ↔ x i = x j := by
    have cancel : ∀ a b t : I, a - t = b - t ↔ a = b := by decide
    simp only [v, cancel]
    exact ⟨fun e => (inv i).symm.trans ((congrArg x e).trans (inv j)), fun e => congrArg code e⟩
  have hzero : v 0 = 0 := (show ∀ a : I, a - a = 0 by decide) _
  have small : table 0 (v 2) (v 3) (v 4) = v := by
    funext i
    have enum : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
    have h' := (eq 0 1).mpr first
    rcases enum i with rfl | rfl | rfl | rfl | rfl
    · exact hzero.symm
    · exact hzero.symm.trans h'
    · rfl
    · rfl
    · rfl
  have hh := finiteFold h d (v 2) (v 3) (v 4) h0 h1 exc (by
    rw [small]
    exact ⟨(eq _ _).mpr second, fun i => (eq _ _).trans ((cross i).trans (eq _ _).symm)⟩)
  rw [hh.1, hh.2.1, hh.2.2] at small
  intro i
  apply (eq i 0).mp
  rw [← small]
  have zero : ∀ i : I, table 0 0 0 0 i = table 0 0 0 0 0 := by decide
  exact zero i

/-- The nonfolding case has a different proof. The two generators are
a and b = r a r. In an exponent-dividing-25 extension they recover r. -/
theorem recover {G : Type*} [Group G] (a b r : G) (U : Subgroup G)
    (ha : a ∈ U) (hb : b ∈ U) (he : b = r * a * r) (order : (r * a) ^ 25 = 1) :
    r ∈ U := by
  have sq : (r * a) ^ 2 ∈ U := by
    rw [pow_two, ← mul_assoc, ← he]
    exact U.mul_mem hb ha
  have hp := U.pow_mem sq 13
  rw [← pow_mul, show 2 * 13 = 25 + 1 from rfl, pow_succ, order, one_mul] at hp
  simpa using U.mul_mem hp (U.inv_mem ha)

/-- A shift and one marked factor at distance two. The zero
slot has already been moved to the start, followed by a, two
factors with product e, and the final factor b. -/
theorem recoverFactor {G : Type*} [Group G] (a b e : G) (U : Subgroup G)
    (five : ∀ g : G, g ^ 5 = 1) (he : e ∈ U) (hp : a * e * b ∈ U)
    (hh : a * b * a⁻¹ ∈ U)
    (hg : (a * e) * a * (a * e)⁻¹ ∈ U) : a ∈ U ∧ b ∈ U := by
  let f := e * (a * b * a⁻¹)
  have hf : f ∈ U := U.mul_mem he hh
  have sq : (a * f) ^ 2 ∈ U := by
    have eq : (a * f) ^ 2 = (a * e) * a * (a * e)⁻¹ * (a * e * b) * f := by
      unfold f
      rw [pow_two]
      group
    rw [eq]
    exact U.mul_mem (U.mul_mem hg hp) hf
  have h := U.pow_mem sq 3
  rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, five, one_mul] at h
  have ha : a ∈ U := by simpa using U.mul_mem h (U.inv_mem hf)
  exact ⟨ha, by simpa only [inv_mul_cancel_left] using U.mul_mem (U.inv_mem (U.mul_mem ha he)) hp⟩

def slot (i k n : I) := i + k*n

/-- After cyclic rotation to zero, deleting the zero factor gives
two contiguous pairs, one from {1,4} and the other from {2,3}. -/
theorem orderTable : ∀ i k : I, k ≠ 0 →
    ∃ r : I, (slot i k r = 0 ∧
      let v := fun n : I => slot i k (r + n)
      (v 1, v 2, v 3, v 4) = (1, 2, 3, 4) ∨
      (v 1, v 2, v 3, v 4) = (2, 4, 1, 3) ∨
      (v 1, v 2, v 3, v 4) = (3, 1, 4, 2) ∨
      (v 1, v 2, v 3, v 4) = (4, 3, 2, 1)) := by
  decide +kernel

/-- In a row supported at slots 0 and 1, record which of the
two factors comes first at a given translated starting point. -/
def time (i k j target : I) := k^3 * (target - (i + j))

theorem timeCorrect : ∀ i k j t : I, k ≠ 0 →
    slot (i+j) k (time i k j t) = t ∧ time i k j (slot (i+j) k t) = t := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem distinctOrders : ∀ i k r l : I, k ≠ 0 → l ≠ 0 →
    (∀ j : I, time i k j 0 < time i k j 1 ↔ time r l j 0 < time r l j 1) →
    i = r ∧ k = l := by
  decide +kernel

#print axioms timeCorrect
#print axioms distinctOrders
#print axioms orderTable
#print axioms fold
#print axioms recover
#print axioms recoverFactor
end TwentyNorms
