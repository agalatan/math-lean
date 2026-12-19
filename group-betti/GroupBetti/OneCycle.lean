-- group-betti/GroupBetti/OneCycle.lean
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-! # A strict almost-invariant cut with finite transverse boundary

The right translates of the boundary meet every left coset of the
infinite cyclic subgroup. Left almost invariance propagates both tails
of a single crossing to any other coset.
-/
namespace GroupBetti.MW.Ends
variable {G : Type*} [Group G] {A : Set G} {t : G}

private theorem ray (ht : ∀ x ∈ A, x*t ∈ A) {x : G} (hx : x ∈ A) (n : ℕ) :
    x*t^n ∈ A := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ,← mul_assoc]; exact ht _ ih

theorem crossing_infinite (ht : ∀ x ∈ A, x*t ∈ A)
    {x : G} (hx : x ∈ A) (hn : x*t⁻¹ ∉ A) : ¬ IsOfFinOrder t := by
  intro h
  obtain ⟨n,hpos,he⟩ := h.exists_pow_eq_one
  cases n with
  | zero => exact (Nat.lt_irrefl _ hpos)
  | succ n =>
    rw [pow_succ] at he
    apply hn
    rw [inv_eq_of_mul_eq_one_left he]
    exact ray ht hx n

private theorem propagate (hA : ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite)
    (ht : ¬ IsOfFinOrder t) (x y : G) :
    ∃ n : ℕ, y*t^n ∈ A ↔ x*t^n ∈ A := by
  have hi : Function.Injective (fun n : ℕ => x*t^n) :=
    fun _ _ h => (injective_pow_iff_not_isOfFinOrder.mpr ht) (mul_left_cancel h)
  obtain ⟨_,⟨n,rfl⟩,hn⟩ :=
    (Set.infinite_range_of_injective hi).exists_notMem_finite (hA (y*x⁻¹))
  exact ⟨n,by simpa [mul_assoc] using hn⟩

private theorem first_crossing {z : G} (hz : z ∉ A) (n : ℕ) (hn : z*t^n ∈ A) :
    ∃ m : ℕ, z*t^m ∈ A ∧ z*t^m*t⁻¹ ∉ A := by
  induction n with
  | zero => exact (hz (by simpa using hn)).elim
  | succ n ih =>
    by_cases h : z*t^n ∈ A
    · exact ih h
    · exact ⟨n+1,hn,by simpa [pow_succ,← mul_assoc] using h⟩

theorem cycle (hA : ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite)
    (ht : ∀ x ∈ A, x*t ∈ A)
    (hf : {x | x ∈ A ∧ x*t⁻¹ ∉ A}.Finite)
    (hne : {x | x ∈ A ∧ x*t⁻¹ ∉ A}.Nonempty) :
    (Subgroup.zpowers t).FiniteIndex := by
  obtain ⟨x,hx,hn⟩ := hne
  have hi := crossing_infinite ht hx hn
  have hback : ∀ z ∈ Aᶜ, z*t⁻¹ ∈ Aᶜ := by
    intro z hz h
    exact hz (by simpa using ht _ h)
  rw [Subgroup.finiteIndex_iff_finite_quotient,← Set.finite_univ_iff]
  apply (hf.image (QuotientGroup.mk (s := Subgroup.zpowers t))).subset
  intro q _
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k,hk⟩ := propagate hA (mt IsOfFinOrder.of_inv hi) (x*t⁻¹) y
  have hz : y*t⁻¹^k ∉ A := fun h => ray hback hn k (hk.mp h)
  obtain ⟨n,hn'⟩ := propagate hA hi x (y*t⁻¹^k)
  obtain ⟨m,hm⟩ := first_crossing hz n (hn'.mpr (ray ht hx n))
  have hs := Subgroup.mem_zpowers t
  exact ⟨_,hm,(QuotientGroup.mk_mul_of_mem _ ((Subgroup.zpowers t).pow_mem hs m)).trans
    (QuotientGroup.mk_mul_of_mem _ ((Subgroup.zpowers t).pow_mem
      ((Subgroup.zpowers t).inv_mem hs) k))⟩

end GroupBetti.MW.Ends
