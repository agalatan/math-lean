import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Five binary translates

codex-2f29.  The algebraic part of the rank test.  In an application V is
the binary homology modulo the norm image and T is conjugation.  This file leaves
persistence from one radius to the next open.
-/

namespace Wheel125.Binary

open scoped Fin.CommRing Classical

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem twice (x : V) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun c : ZMod 2 ↦ c • x) (show (1 : ZMod 2) + 1 = 0 by decide)

/-- Nonzero points in the orbit are all different, by primality of five. -/
theorem orbit_distinct (v : Fin 5 → V) (T : Module.End (ZMod 2) V)
    (rot : ∀ i, T (v i) = v (i+1)) (total : ∑ i, v i = 0) (nz : v 0 ≠ 0) :
    (∀ i, v i ≠ 0) ∧ Function.Injective v := by
  have move (i : Fin 5) (k : ℕ) : (T ^ k) (v i) = v (i + (k : Fin 5)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, rot, Nat.cast_succ, add_assoc]
  have lift (i : Fin 5) : (i.val : Fin 5) = i := by fin_cases i <;> rfl
  constructor
  · intro i hi
    apply nz
    simpa [hi, lift] using (move i (-i).val).symm
  intro i j hij
  by_contra hne
  let d := j - i
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have periodic (k : Fin 5) : v k = v (k + d) := by
    have e := congrArg (fun x ↦ (T ^ (k-i).val) x) hij
    change (T ^ (k-i).val) (v i) = (T ^ (k-i).val) (v j) at e
    rw [move, move, lift, show i + (k-i) = k by abel,
      show j + (k-i) = k + d by dsimp [d]; abel] at e
    exact e
  have gen : ∀ b : Fin 5, b ≠ 0 → ∀ k : Fin 5,
      k = 0 ∨ k = b ∨ k = b+b ∨ k = b+b+b ∨ k = b+b+b+b := by decide
  have const (k : Fin 5) : v k = v 0 := by
    have a : v d = v 0 := by simpa using (periodic 0).symm
    rcases gen d hd k with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact a
    · exact (periodic d).symm.trans a
    · rw [← periodic, ← periodic, a]
    · rw [← periodic, ← periodic, ← periodic, a]
  apply nz
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, const, twice] at total
  simpa [twice] using total

private theorem small_sum (v : Fin 5 → V) (nz : ∀ i, v i ≠ 0)
    (inj : Function.Injective v) (s : Finset (Fin 5))
    (p : 0 < s.card) (h : s.card ≤ 2) : ∑ i ∈ s, v i ≠ 0 := by
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with ht | ht
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp ht
    simpa using nz i
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp ht
  rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
  intro e
  exact hij (inj (add_right_cancel (e.trans (twice (v j)).symm)))

/-- Every four distinct positions of a nonzero binary pentagon are independent. -/
theorem four_independent (v : Fin 5 → V) (T : Module.End (ZMod 2) V)
    (rot : ∀ i, T (v i) = v (i+1)) (total : ∑ i, v i = 0) (nz : v 0 ≠ 0)
    (a : Fin 4 → Fin 5) (ha : Function.Injective a) :
    LinearIndependent (ZMod 2) (v ∘ a) := by
  obtain ⟨avoid,inj⟩ := orbit_distinct v T rot total nz
  rw [Fintype.linearIndependent_iff]
  intro f he j
  by_contra hj
  let s := Finset.univ.filter (fun i ↦ f i ≠ 0)
  let u := s.image a
  have pos : 0 < s.card := Finset.card_pos.mpr ⟨j, by simp [s, hj]⟩
  have hcard : u.card = s.card := Finset.card_image_of_injective s ha
  have lim : s.card ≤ 4 := by simpa using s.card_le_univ
  have hz : ∑ i ∈ u, v i = 0 := by
    refine (Finset.sum_image ha.injOn).trans ?_
    dsimp [s]
    rw [Finset.sum_filter]
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (f i) with e | e <;> simp [e]
  by_cases small : u.card ≤ 2
  · exact small_sum v avoid inj u (by omega) small hz
  have cu : uᶜ.card = 5 - u.card := by rw [Finset.card_compl, Fintype.card_fin]
  apply small_sum v avoid inj uᶜ (by omega) (by omega)
  simpa only [hz, add_zero, total] using Finset.sum_compl_add_sum u v

/-- The full span has dimension zero or four, distinguished by one value. -/
theorem rank_formula (v : Fin 5 → V) (T : Module.End (ZMod 2) V)
    (rot : ∀ i, T (v i) = v (i+1)) (total : ∑ i, v i = 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) =
      if v 0 = 0 then 0 else 4 := by
  split
  next hz =>
    have zero (i : Fin 5) : v i = 0 := by
      have step (k : Fin 5) (hk : v k = 0) : v (k+1) = 0 := by rw [← rot, hk, map_zero]
      have one := step 0 hz
      have two := step _ one
      have three := step _ two
      have four := step _ three
      fin_cases i
      · exact hz
      · exact one
      · exact two
      · exact three
      · exact four
    rw [show v = fun _ ↦ 0 from funext zero]
    rw [Set.range_const, Submodule.span_zero_singleton, finrank_bot]
  next nz =>
    let w : Fin 4 → V := v ∘ (0 : Fin 5).succAbove
    have ind : LinearIndependent (ZMod 2) w :=
      four_independent v T rot total nz _ Fin.succAbove_right_injective
    have same : Submodule.span (ZMod 2) (Set.range v) =
        Submodule.span (ZMod 2) (Set.range w) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i,rfl⟩
        have mem (j : Fin 4) : w j ∈ Submodule.span (ZMod 2) (Set.range w) :=
          Submodule.subset_span (Set.mem_range_self _)
        induction i using Fin.succAboveCases 0
        · rw [Fin.sum_univ_succAbove v 0] at total
          rw [← neg_eq_of_add_eq_zero_left total]
          exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun j _ ↦ mem j))
        · exact mem _
      · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
    rw [same, finrank_span_eq_card ind, Fintype.card_fin]

#print axioms orbit_distinct
#print axioms four_independent
#print axioms rank_formula

section GroupInput

variable {G : Type*} [Group G]

/-- Difference from the transformed word, with the original on the left. -/
def loop (s : G →* G) (x : G) : G := x * (s x)⁻¹

private theorem loop_mul (s : G →* G) (x y : G) :
    loop s (x * y) = (x * loop s y * x⁻¹) * loop s x := by
  simp only [loop, map_mul, mul_inv_rev]
  group

/-- Orbit of a binary vector under the first five iterates of T. -/
def translates (T : Module.End (ZMod 2) V) (z : V) (i : Fin 5) : V :=
  (T ^ i.val) z

/-- A homomorphism on N, written with arbitrary values outside N.
In applications p is the binary abelianization modulo the image of 1+s.
The assumptions require that H preserves N, its action descends to T,
and that s preserves N and becomes trivial after applying p. -/
structure OrbitMap (N : Subgroup G) (s : G →* G) (H : G)
    (T : Module.End (ZMod 2) V) (p : G → V) : Prop where
  mul : ∀ x ∈ N, ∀ y ∈ N, p (x * y) = p x + p y
  rotate : ∀ x ∈ N, H * x * H⁻¹ ∈ N ∧ p (H * x * H⁻¹) = T (p x)
  reflected : ∀ x ∈ N, s x ∈ N ∧ p (s x) = p x
  fifth : H ^ 5 ∈ N

variable {N : Subgroup G} {s : G →* G} {H : G}
    {T : Module.End (ZMod 2) V} {p : G → V}

private theorem fifth_trivial (h : OrbitMap N s H T p) (x : G) (hx : x ∈ N) :
    T (T (T (T (T (p x))))) = p x := by
  have act (k : ℕ) : H^k * x * (H^k)⁻¹ ∈ N ∧
      p (H^k * x * (H^k)⁻¹) = (T ^ k) (p x) := by
    induction k with
    | zero => simpa using And.intro hx (Eq.refl (p x))
    | succ k ih =>
      rw [show H^(k+1) * x * (H^(k+1))⁻¹ = H * (H^k * x * (H^k)⁻¹) * H⁻¹ by group,
        pow_succ' T, mul_apply_eq_comp, ← ih.2]
      exact h.rotate _ ih.1
  change (T ^ 5) (p x) = p x
  rw [← (act 5).2]
  apply add_right_cancel (b := p (H ^ 5))
  rw [← h.mul _ (act 5).1 _ h.fifth, inv_mul_cancel_right,
    h.mul _ h.fifth _ hx, add_comm]

private theorem total_zero (h : OrbitMap N s H T p) (hL : loop s H ∈ N) :
    p (loop s H) + T (p (loop s H)) + T (T (p (loop s H))) +
      T (T (T (p (loop s H)))) + T (T (T (T (p (loop s H))))) = 0 := by
  have mem (k : ℕ) : loop s (H ^ k) ∈ N := by
    induction k with
    | zero => simp [loop]
    | succ k ih =>
      rw [pow_succ', loop_mul]
      exact N.mul_mem (h.rotate _ ih).1 hL
  have step (k : ℕ) : p (loop s (H^(k+1))) = T (p (loop s (H^k))) + p (loop s H) := by
    rw [pow_succ', loop_mul, h.mul _ (h.rotate _ (mem k)).1 _ hL,
      (h.rotate _ (mem k)).2]
  have zero : p (loop s (H^5)) = 0 := by
    have e := h.mul _ (mem 5) _ (h.reflected _ h.fifth).1
    rw [show loop s (H ^ 5) * s (H ^ 5) = H ^ 5 by simp [loop],
      (h.reflected _ h.fifth).2] at e
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  rw [step 4, step 3, step 2, step 1, pow_one] at zero
  simp only [map_add] at zero
  exact Eq.trans (by abel) zero

/-- If A and C are fixed modulo N and H = A C⁻¹, the two loop classes
give an orbit satisfying the exact hypotheses of the rank formula.
Only the values of p on N enter the calculation. -/
theorem loop_orbit (h : OrbitMap N s H T p) (A C : G) (eq : H = A * C⁻¹)
    (a : loop s A ∈ N) (b : loop s C ∈ N) :
    let v := translates T (p (loop s A) + p (loop s C))
    (∀ i, T (v i) = v (i + 1)) ∧ ∑ i, v i = 0 := by
  have formula : loop s A = (H * loop s C * H⁻¹) * loop s H := by
    simpa [eq] using loop_mul s H C
  have hL : loop s H ∈ N := by
    rw [formula] at a
    exact (N.mul_mem_cancel_left (h.rotate _ b).1).mp a
  have ap : p (loop s A) = T (p (loop s C)) + p (loop s H) := by
    rw [formula, h.mul _ (h.rotate _ b).1 _ hL, (h.rotate _ b).2]
  constructor
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · change T (T (T (T (T (p (loop s A) + p (loop s C)))))) =
        p (loop s A) + p (loop s C)
      simp only [map_add, fifth_trivial h _ a, fifth_trivial h _ b]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    let z := p (loop s A) + p (loop s C)
    change z + (T z + (T (T z) + (T (T (T z)) + T (T (T (T z)))))) = 0
    have bal : z = T (p (loop s C)) + p (loop s H) - p (loop s C) := by
      dsimp [z]
      rw [ap, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (twice (p (loop s C)))]
    simp only [bal, map_add, map_sub, fifth_trivial h _ b]
    exact Eq.trans (by abel) (total_zero h hL)

#print axioms loop_orbit

/-- The rank test for a subgroup on which the loop comparison can be made. -/
theorem loop_rank (h : OrbitMap N s H T p) (A C : G) (eq : H = A * C⁻¹)
    (a : loop s A ∈ N) (b : loop s C ∈ N) :
    let z := p (loop s A) + p (loop s C)
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (translates T z))) =
      if z = 0 then 0 else 4 := by
  obtain ⟨rot,total⟩ := loop_orbit h A C eq a b
  exact rank_formula _ T rot total

/-- An s-invariant binary character separating the loops must move under H. -/
theorem character_moves (f : G → ZMod 2) (mul : ∀ x ∈ N, ∀ y ∈ N, f (x*y) = f x + f y)
    (stable : ∀ x ∈ N, H * x * H⁻¹ ∈ N)
    (reflected : ∀ x ∈ N, s x ∈ N ∧ f (s x) = f x)
    (fifth : H ^ 5 ∈ N) (A C : G) (eq : H = A * C⁻¹)
    (a : loop s A ∈ N) (b : loop s C ∈ N) (sep : f (loop s A) ≠ f (loop s C)) :
    ∃ x ∈ N, f (H * x * H⁻¹) ≠ f x := by
  by_contra! fixed
  have h : OrbitMap N s H (LinearMap.id : Module.End (ZMod 2) (ZMod 2)) f :=
    ⟨mul, fun x hx ↦ ⟨stable x hx, fixed x hx⟩, reflected, fifth⟩
  have ht := (loop_orbit h A C eq a b).2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
  let z := f (loop s A) + f (loop s C)
  change z + (z + (z + (z + z))) = 0 at ht
  rw [twice, add_zero, twice, add_zero] at ht
  exact sep (add_right_cancel (ht.trans (twice (f (loop s C))).symm))

#print axioms loop_rank
#print axioms character_moves
end GroupInput
end Wheel125.Binary
