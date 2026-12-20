import Growth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat
-- codex-2f29
/-! An injection from the two outgoing edges of each word into the allowed
words and their forbidden suffix extensions. The numerical cost estimate
is a hypothesis. No estimate at unbounded lengths is assumed as an axiom. -/
namespace Frontier
open Burnside5.Burnside Finset

def follow (p : W × Bool) : W := p.1 * letter p.2
private theorem inj : Function.Injective follow := by
  rintro ⟨u,i⟩ ⟨v,j⟩ e
  change u * letter i = v * letter j at e
  have l := congrArg len e
  simp only [len_mul,len_letter,Nat.add_right_cancel_iff] at l
  have eq := congrArg FreeMonoid.toList e
  rw [FreeMonoid.toList_mul,FreeMonoid.toList_mul] at eq
  obtain ⟨h,k⟩ := List.append_inj eq l
  exact Prod.ext (FreeMonoid.ext h) (FreeMonoid.of_injective (FreeMonoid.ext k))

/-- The extra cost is charged only on extensions exiting the finite set.
This permits distinct weights and finite sets at each stage. -/
structure Budget (n : ℕ) where
  S : Finset W
  D : Finset W
  f : W → ℚ
  c : W → ℚ
  start : 1 ∈ S
  positive : 0 < f 1
  nonneg : ∀ w, 0 ≤ f w
  good : ∀ w ∈ S, len w ≤ n ∧ ∀ z, len z < len w → ¬forced n w z
  grow : ∀ w ∈ S, len w < n →
    191/184 * f w ≤ f (w * letter true) + f (w * letter false)
  cover : ∀ w ∈ S, len w < n → ∀ i, f (w * letter i) ≠ 0 →
    w * letter i ∈ S ∨ ∃ u ∈ S, ∃ d ∈ D, u * d = w * letter i
  cost : ∀ d ∈ D, (∑ u ∈ S, f (u*d)) ≤ (∑ u ∈ S, f u) * c d
  bound : ∑ d ∈ D, c d < 7/184

theorem Budget.fresh {n : ℕ} (b : Budget n) : Fresh n := by
  classical
  by_contra h
  have short (w : W) (hw : w ∈ b.S) : len w < n := by
    obtain ⟨le,k⟩ := b.good w hw
    exact lt_of_le_of_ne le fun e => h ⟨w,e,by simpa only [e] using k⟩
  let L := b.S ×ˢ (univ : Finset Bool)
  let R := b.S.disjSum (b.S ×ˢ b.D)
  let out : W ⊕ W × W → W := Sum.elim id (fun p => p.1 * p.2)
  have incl : ((L.image follow).filter fun z => b.f z ≠ 0) ⊆ R.image out := by
    intro w hw
    obtain ⟨h1,h2⟩ := mem_filter.mp hw
    obtain ⟨⟨v,i⟩,hp,rfl⟩ := mem_image.mp h1
    have hv : v ∈ b.S := (mem_product.mp hp).1
    rcases b.cover v hv (short v hv) i h2 with ok | ⟨u,hu,d,hd,he⟩
    · exact mem_image.mpr ⟨Sum.inl (v * letter i),by simp [R,ok],rfl⟩
    · exact mem_image.mpr ⟨Sum.inr (u,d),by simp [R,hu,hd],he⟩
  let A := ∑ x ∈ b.S, b.f x
  have pos : 0 < A := sum_pos' (fun x _ => b.nonneg x) ⟨1,b.start,b.positive⟩
  have total : 191/184 * A ≤ A + A * (∑ d ∈ b.D, b.c d) := by
    calc
      _ ≤ ∑ p ∈ L, b.f (follow p) := by
        unfold A L
        rw [mul_sum,sum_product]
        apply sum_le_sum
        intro u hu
        rw [Fintype.sum_bool]
        exact b.grow u hu (short u hu)
      _ = ∑ w ∈ L.image follow, b.f w := (sum_image inj.injOn).symm
      _ = ∑ w ∈ (L.image follow).filter (fun z => b.f z ≠ 0), b.f w :=
        (sum_filter_ne_zero _).symm
      _ ≤ ∑ w ∈ R.image out, b.f w :=
        sum_le_sum_of_subset_of_nonneg incl (fun w _ _ => b.nonneg w)
      _ ≤ ∑ z ∈ R, b.f (out z) := sum_image_le_of_nonneg (fun z _ => b.nonneg z)
      _ = A + ∑ p ∈ b.S ×ˢ b.D, b.f (p.1*p.2) := by
        unfold R
        rw [sum_disjSum]
        rfl
      _ ≤ _ := by
        apply add_le_add_right
        unfold A
        rw [sum_product,sum_comm,mul_sum]
        exact sum_le_sum b.cost
  linarith [mul_lt_mul_of_pos_left b.bound pos]

theorem infinite_of_budgets (h : ∀ n, Nonempty (Budget n)) : Infinite Free.B :=
  frontier_iff.mpr fun n => (h n).some.fresh

theorem numerical :
    (100/87 : ℚ)*(19/23)^27/(1 - 19/23) < 7/184 := by norm_num

#print axioms Budget.fresh
#print axioms infinite_of_budgets
#print axioms numerical
end Frontier
