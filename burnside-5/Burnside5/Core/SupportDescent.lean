-- burnside-5/Burnside5/Core/SupportDescent.lean
import Burnside5.Core.Base
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Localizing a bounded fixed-point test in one coordinate.
The length budget counts translates of the first generator, so substitution
multiplies budgets and taking a commutator with the second doubles the budget. -/
namespace Burnside5.Burnside.SupportDescent
open Finset
variable {G : Type*} [Group G]

inductive Cost (x y : G) : G → ℕ → Prop where
  | one : Cost x y 1 0
  | seed : Cost x y x 1
  | inv {u r} : Cost x y u r → Cost x y u⁻¹ r
  | shift {u r} : Cost x y u r → Cost x y (cj u y) r
  | mul {u v r s} : Cost x y u r → Cost x y v s → Cost x y (u*v) (r+s)
  | weaken {u r s} : Cost x y u r → r ≤ s → Cost x y u s

variable {x y z u : G} {r s : ℕ}

theorem Cost.subst (a : Cost x y z r) (b : Cost z y u s) : Cost x y u (r*s) := by
  induction b with
  | one => rw [Nat.mul_zero]; exact .one
  | seed => rw [Nat.mul_one]; exact a
  | inv _ ih => exact .inv ih
  | shift _ ih => exact .shift ih
  | mul _ _ ih jh => rw [Nat.mul_add]; exact .mul ih jh
  | weaken _ e ih => exact .weaken ih (Nat.mul_le_mul_left _ e)

theorem Cost.kill {H : Type*} [Group H] (q : G →* H) (h : q x = 1)
    (a : Cost x y u r) : q u = 1 := by
  induction a with
  | one => exact map_one q
  | seed => exact h
  | inv _ ih => simp [ih]
  | shift _ ih => simp [cj,ih]
  | mul _ _ ih jh => simp [ih,jh]
  | weaken _ _ ih => exact ih

/-- Some test fails on at least a reciprocal fraction of the coordinates. -/
private theorem cover {I J : Type*} (S : Finset I) (W : Finset J)
    (p : J → I → Prop) [∀ j, DecidablePred (p j)] (hw : W.Nonempty)
    (h : ∀ i ∈ S, ∃ j ∈ W, p j i) :
    ∃ j ∈ W, S.card ≤ W.card * (S.filter (p j)).card := by
  classical
  have sub : S ⊆ W.biUnion (fun j => S.filter (p j)) := by
    intro i hi
    obtain ⟨j,hj,b⟩ := h i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,b⟩⟩
  apply exists_le_of_sum_le (f := fun _ => S.card)
    (g := fun j => W.card * (S.filter (p j)).card) hw
  rw [sum_const,← mul_sum]
  change W.card * S.card ≤ W.card * _
  exact Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)

variable {I J : Type*} {H : I → Type*} [∀ i, Group (H i)]

def Valid (x y : G) (d : ℕ) : Prop :=
  ∀ u, Cost x y u d → u ≠ 1 → cm u y ≠ 1

/-- Extract a new first entry and a coordinate that passes all the listed tests.
All tests are evaluated on the *same* new entry. No choice of generators for
the resulting coordinate subgroup is asserted. -/
theorem extract (q : ∀ i, G →* H i) (S : Finset I) (W : Finset J)
    (w : J → G → G) {d k : ℕ} (hw : W.Nonempty) (hd : 0 < d)
    (budget : ∀ j ∈ W, ∀ t, Cost t y (w j t) d)
    (det : ∀ t : G, ∀ n, Cost x y t n → t ≠ 1 → ∃ i ∈ S, q i t ≠ 1)
    (active : ∀ i ∈ S, q i x ≠ 1)
    (nx : x ≠ 1) (test : Valid x y ((2*d)^k*d))
    (small : S.card*(W.card-1)^k < W.card^k) :
    ∃ z, Cost x y z ((2*d)^k) ∧ ∃ i ∈ S, q i z ≠ 1 ∧
      ∀ j ∈ W, q i (w j z) ≠ 1 → cm (q i (w j z)) (q i y) ≠ 1 := by
  classical
  have mw := card_pos.mpr hw
  induction k generalizing x S with
  | zero =>
    have : 0 < S.card := by
      obtain ⟨i,hi,-⟩ := det x 1 .seed nx
      exact card_pos.mpr ⟨i,hi⟩
    simp only [pow_zero,mul_one] at small
    omega
  | succ k ih =>
    by_cases first : ∃ i ∈ S, q i x ≠ 1 ∧
        ∀ j ∈ W, q i (w j x) ≠ 1 → cm (q i (w j x)) (q i y) ≠ 1
    · exact ⟨x, Cost.seed.weaken (Nat.one_le_iff_ne_zero.mpr (by positivity)),first⟩
    let bad (j : J) (i : I) :=
      (q i (w j x) ≠ 1 ∧ cm (q i (w j x)) (q i y) = 1)
    have all (i : I) (hi : i ∈ S) : ∃ j ∈ W, bad j i := by
      by_contra nf
      exact first ⟨i,hi,active i hi,fun j hj h e => nf ⟨j,hj,⟨h,e⟩⟩⟩
    obtain ⟨j,hj,drop⟩ := cover S W bad hw all
    let B := S.filter (bad j)
    let v := cm (w j x) y
    let T := S.filter fun i => q i v ≠ 1
    have sub : T ⊆ S \ B := by
      intro i hi
      obtain ⟨hs,hn⟩ := mem_filter.mp hi
      refine mem_sdiff.mpr ⟨hs,fun hh => hn ?_⟩
      have eq := (mem_filter.mp hh).2.2
      simpa only [v,cm,cj,map_mul,map_inv] using eq
    have le : T.card * W.card ≤ S.card * (W.card - 1) := by
      have count : T.card + B.card ≤ S.card := by
        exact (Nat.add_le_add_right (card_le_card sub) B.card).trans
          (card_sdiff_add_card_eq_card (filter_subset _ _)).le
      change S.card ≤ W.card * B.card at drop
      have h := Nat.mul_le_mul_left W.card count
      rw [Nat.mul_add] at h
      rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm T.card,Nat.mul_comm S.card]
      omega
    have few : T.card*(W.card-1)^k < W.card^k := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le W.card)
      calc
        _ = T.card*W.card*(W.card-1)^k := by ac_rfl
        _ ≤ S.card*(W.card-1)*(W.card-1)^k := Nat.mul_le_mul_right _ le
        _ = S.card*(W.card-1)^(k+1) := by rw [pow_succ]; ac_rfl
        _ < W.card^(k+1) := small
        _ = _ := pow_succ _ _
    have b := budget j hj x
    have len : Cost x y v (2*d) := by
      rw [two_mul]
      exact b.inv.mul b.shift
    have nv : v ≠ 1 :=
      test _ (b.weaken (Nat.le_mul_of_pos_left d (by positivity))) (by
        intro e
        have pos : 0 < B.card := by
          have s : 0 < S.card := by
            obtain ⟨i,hi,-⟩ := det x 1 .seed nx
            exact card_pos.mpr ⟨i,hi⟩
          apply Nat.pos_of_ne_zero
          intro bz
          change S.card ≤ W.card * B.card at drop
          rw [bz,mul_zero] at drop
          omega
        obtain ⟨i,hi⟩ := card_pos.mp pos
        exact (mem_filter.mp hi).2.1 (by rw [e,map_one]))
    have cut (t : G) (a : Cost v y t ((2*d)^k*d)) (nt : t ≠ 1) :
        cm t y ≠ 1 :=
      test _ (by rw [pow_succ',mul_assoc]; exact len.subst a) nt
    have keep (t : G) (n : ℕ) (ht : Cost v y t n) (nt : t ≠ 1) :
        ∃ i ∈ T, q i t ≠ 1 := by
      obtain ⟨i,hi,ni⟩ := det t _ (len.subst ht) nt
      exact ⟨i,mem_filter.mpr ⟨hi,fun e => ni (ht.kill (q i) e)⟩,ni⟩
    obtain ⟨z,l,i,h,n,c⟩ := ih T keep (fun _ a => (mem_filter.mp a).2) nv cut few
    exact ⟨z,by rw [pow_succ']; exact len.subst l,
      i,(mem_filter.mp h).1,n,c⟩

end Burnside5.Burnside.SupportDescent
