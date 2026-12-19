-- group-betti/GroupBetti/GrowthAverage.lean
import GroupBetti.HeatTransferExponential

/-! # A norm estimate from two boundary counts -/
namespace GroupBetti.MW.HeatTransfer
open Finset
open scoped Pointwise

theorem avg_boundary {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Finset G} (h1 : (1:G) ∈ S) (n : ℕ) {s : G} (hs : s ∈ S)
    (b : G → E) {L : ℝ} (hb : ∀ g ∈ S^(n+1), ‖b g‖ ≤ L) :
    ‖(∑ g ∈ S^n, b (s*g)) - (∑ g ∈ S^n, b g)‖ ≤
      2 * (((S^(n+1)).card:ℝ) - ((S^n).card:ℝ)) * L := by
  let T := S^(n+1)
  let A := (S^n).image (fun x => s*x)
  have hc : A.card = (S^n).card := card_image_of_injective _ (fun x y h => mul_left_cancel h)
  have hA : A ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    unfold T
    rw [pow_succ']
    exact mem_mul.mpr ⟨s,hs,y,hy,rfl⟩
  have hS : S^n ⊆ T := by
    intro x hx
    unfold T
    rw [pow_succ']
    exact mem_mul.mpr ⟨1,h1,x,hx,one_mul x⟩
  have hu (D : Finset G) (hd : D ⊆ T) :
      ‖(∑ g ∈ T, b g) - (∑ g ∈ D, b g)‖ ≤ ((T.card:ℝ)-D.card)*L := by
    rw [← sum_sdiff_eq_sub hd]
    calc
      _ ≤ ∑ g ∈ T \ D, ‖b g‖ := norm_sum_le _ _
      _ ≤ ∑ _g ∈ T \ D, L := sum_le_sum (fun g hg => hb g (mem_sdiff.mp hg).1)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hd,
        Nat.cast_sub (card_le_card hd)]
  have he : (∑ g ∈ A, b g) = ∑ g ∈ S^n, b (s*g) :=
    sum_image (fun _ _ _ _ h => mul_left_cancel h)
  have ee (a u v : E) : u - v = a - v - (a - u) := by abel
  rw [← he,ee (∑ g ∈ T, b g)]
  refine (norm_sub_le _ _).trans ((add_le_add (hu _ hS) (hu _ hA)).trans ?_)
  rw [hc]
  unfold T
  ring_nf
  exact le_rfl

end GroupBetti.MW.HeatTransfer
