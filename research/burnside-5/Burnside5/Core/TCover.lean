-- Burnside5/Core/TCover.lean
import Burnside5.Core.TWords

namespace Burnside5

/-!
Right-coset coverage for a four-generator table. No distinctness or normality
of cosets is required. In exponent five, positive edges suffice for inverses.
The bound counts the entries of the list of surviving vertex names.
-/

namespace Burnside.TC
open Square.Certificate Subgroup
variable {G : Type*} [Group G]

/-- A bit for each natural number that occurs, with duplicates ignored. -/
private def mask : List Nat → Nat
 | [] => 0
 | i :: is => (1 <<< i) ||| mask is

private theorem mask_mem (xs : List Nat) (i : Nat) :
    (mask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons a xs ih =>
    rw [mask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := a) (b := i)]

private def edgeMask (liveMask : Nat) (k : Nat) (edges : List Arrow) : Nat :=
  mask ((edges.filter fun e => e.2.1 == k && liveMask.testBit e.2.2).map Prod.fst)

private theorem edgeMask_mem (live : List Nat) (k i : Nat) (edges : List Arrow) :
    (edgeMask (mask live) k edges).testBit i = true ↔ ∃ j ∈ live, (i,k,j) ∈ edges := by
  simp only [edgeMask, mask_mem, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b,c⟩, ⟨he,hb,hc⟩, ha⟩
    change a = i at ha
    change b = k at hb
    exact ⟨c, hc, ha ▸ hb ▸ he⟩
  · rintro ⟨j,hj,hij⟩
    exact ⟨(i,k,j), ⟨hij,rfl,hj⟩, rfl⟩

/-- Every surviving vertex has an outgoing edge on each positive letter
whose endpoint also survives. The initial name must survive. -/
def cover (live : List Nat) (edges : List Arrow) : Bool :=
  let v := mask live
  v.testBit 0 && [0,2,4,6].all fun k =>
    let seen := edgeMask v k edges
    live.all fun i => seen.testBit i

theorem cover_iff (live : List ℕ) (edges : List Arrow) :
    cover live edges = true ↔
      0 ∈ live ∧ ∀ i ∈ live, ∀ k ∈ ([0,2,4,6] : List ℕ),
        ∃ j ∈ live, (i,k,j) ∈ edges := by
  simp only [cover, Bool.and_eq_true, mask_mem, List.all_eq_true, edgeMask_mem]
  exact ⟨fun h => ⟨h.1, fun i hi k hk => h.2 k hk i hi⟩,
    fun h => ⟨h.1, fun k hk i hi => h.2 i hi k hk⟩⟩

private def ActsOn (H : Subgroup G) (r : ℕ → G) (live : List ℕ) (g : G) : Prop :=
  ∀ i ∈ live, ∃ j ∈ live, Edge H (r i) g (r j)

private theorem ActsOn.mul {H : Subgroup G} {r : ℕ → G} {live : List ℕ} {a b : G}
    (ha : ActsOn H r live a) (hb : ActsOn H r live b) : ActsOn H r live (a*b) := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := ha i hi
  obtain ⟨k,hk,hjk⟩ := hb j hj
  exact ⟨k,hk,hij.tr hjk⟩

private theorem index_of_action (H B : Subgroup G) (r : ℕ → G) (live : List ℕ)
    (base : r 0 = 1) (zero : 0 ∈ live) (ha : ∀ g ∈ B, ActsOn H r live g) :
    H.IsFiniteRelIndex B ∧ H.relIndex B ≤ live.length := by
  let Q := B ⧸ H.subgroupOf B
  have witness (q : Q) : ∃ i : Fin live.length,
      (↑(r (live.get i))⁻¹ : G ⧸ H) = ↑((Quotient.out q : B).val) := by
    obtain ⟨j, hj, he⟩ := ha _ (B.inv_mem (Quotient.out q).property) 0 zero
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hj
    rw [base] at he
    exact ⟨i, by simpa only [inv_inv] using he.done⟩
  let rep (q : Q) := Classical.choose (witness q)
  have key (q : Q) :
      (↑(r (live.get (rep q)))⁻¹ : G ⧸ H) = ↑((Quotient.out q : B).val) :=
    Classical.choose_spec (witness q)
  have inj : Function.Injective rep := by
    intro u v huv
    have hu := key u
    rw [huv] at hu
    have eq : (↑(Quotient.out u : B) : Q) = ↑(Quotient.out v : B) := by
      apply QuotientGroup.eq.mpr
      have hv := hu.symm.trans (key v)
      rw [QuotientGroup.eq] at hv
      exact hv
    exact (Quotient.out_eq u).symm.trans (eq.trans (Quotient.out_eq v))
  constructor
  · rw [isFiniteRelIndex_iff_finiteIndex, finiteIndex_iff_finite_quotient]
    exact Finite.of_injective rep inj
  · rw [relIndex, index_eq_card, ← Nat.card_fin live.length]
    exact Nat.card_le_card_of_injective rep inj

theorem cover_bound (f : ℕ → G) (H : Subgroup G) (r : ℕ → Word)
    (live : List ℕ) (edges : List Arrow) (base : r 0 = [])
    (sound : ∀ e ∈ edges, Sound f H r e)
    (ok : cover live edges = true) (five : Five G) :
    H.IsFiniteRelIndex (closure ({f 0, f 1, f 2, f 3} : Set G)) ∧
    H.relIndex (closure ({f 0, f 1, f 2, f 3} : Set G)) ≤ live.length := by
  obtain ⟨zero, step⟩ := (cover_iff live edges).mp ok
  let reps (i : ℕ) := eval f (r i)
  have rb : reps 0 = 1 := by simp [reps, base, eval]
  have move (k : ℕ) (hk : k ∈ ([0,2,4,6] : List ℕ)) :
      ActsOn H reps live (eval f (asWord k)) := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := step i hi k hk
    exact ⟨j,hj,sound _ hij⟩
  apply index_of_action H _ reps live rb zero
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simpa [eval, asWord, letter] using move 0 (by decide)
    · simpa [eval, asWord, letter] using move 2 (by decide)
    · simpa [eval, asWord, letter] using move 4 (by decide)
    · simpa [eval, asWord, letter] using move 6 (by decide)
  | one => exact fun i hi => ⟨i, hi, Edge.same _ _⟩
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv t _ ht =>
    have he : t⁻¹ = t*t*t*t := inv_eq_of_mul_eq_one_left (by
      simpa only [pow_succ, pow_zero, one_mul] using five t)
    rw [he]
    exact ((ht.mul ht).mul ht).mul ht

/-- Finite relative index from a table with sound arrows and positive coverage. -/
theorem cover_transfer (f : ℕ → G) (H : Subgroup G) (r : ℕ → Word)
    (live : List ℕ) (edges : List Arrow) (base : r 0 = [])
    (sound : ∀ e ∈ edges, Sound f H r e)
    (ok : cover live edges = true) (five : Five G) :
    H.IsFiniteRelIndex (closure ({f 0, f 1, f 2, f 3} : Set G)) :=
  (cover_bound f H r live edges base sound ok five).1

end Burnside.TC

end Burnside5
