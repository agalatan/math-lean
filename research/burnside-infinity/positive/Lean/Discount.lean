import Weighted
-- codex-2f29
/-! Average scores on a finite prefix-closed tree. The potential values here
are already discounted. No assertion about unbounded suffix costs is assumed. -/

namespace Frontier
open Finset

/-- Summing over the tree cancels the potential of every internal edge.
Potential on edges leaving the tree is nonnegative. -/
lemma average (S : Finset W) (f m z : W → ℚ)
    («prefix» : ∀ w i, w * letter i ∈ S → w ∈ S)
    (zroot : z 1 = 0) (nz : ∀ w, 0 ≤ z w)
    (step : ∀ w ∈ S, f w - 87/100 * m w ≥ z (w*letter true) + z (w*letter false) - z w) :
    87/100 * (∑ w ∈ S, m w) ≤ ∑ w ∈ S, f w := by
  classical
  let L := S ×ˢ (univ : Finset Bool)
  have incl : (S.filter fun w => z w ≠ 0) ⊆ L.image follow := by
    intro w hw
    obtain ⟨hs,hz⟩ := mem_filter.mp hw
    obtain ⟨l⟩ := w
    induction l using List.reverseRecOn with
    | nil => exact (hz zroot).elim
    | append_singleton l i _ =>
      rw [FreeMonoid.ofList_append, FreeMonoid.ofList_singleton] at hs ⊢
      have h := «prefix» (FreeMonoid.ofList l) i hs
      exact mem_image.mpr ⟨(FreeMonoid.ofList l,i), mem_product.mpr ⟨h,mem_univ i⟩, rfl⟩
  have edges : (∑ u ∈ S, z u) ≤
      ∑ u ∈ S, (z (u * letter true) + z (u * letter false)) := by
    calc
      _ = ∑ u ∈ S.filter (fun w => z w ≠ 0), z u := (sum_filter_ne_zero _).symm
      _ ≤ ∑ w ∈ L.image follow, z w := sum_le_sum_of_subset_of_nonneg incl (fun w _ _ => nz w)
      _ ≤ ∑ x ∈ L, z (follow x) := sum_image_le_of_nonneg (fun x _ => nz x)
      _ = _ := by simp only [L, follow, sum_product, Fintype.sum_bool]
  have upper := sum_le_sum (fun w hw => (step w hw).le)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum] at upper
  linarith

/-- An aggregate cost bound from the discounted average. -/
lemma average_cost (S : Finset W) (f m : W → ℚ)
    (avg : 87/100 * (∑ u ∈ S, m u) ≤ ∑ u ∈ S, f u)
    (d : W) (hd : 0 ≤ m d) (upper : ∀ u ∈ S, f (u*d) ≤ m u * m d) :
    (∑ u ∈ S, f (u*d)) ≤ (∑ u ∈ S, f u) * (100/87 * m d) := by
  apply le_trans (sum_le_sum upper)
  rw [← sum_mul]
  have aux := mul_le_mul_of_nonneg_right avg hd
  linarith

#print axioms average
#print axioms average_cost
end Frontier
