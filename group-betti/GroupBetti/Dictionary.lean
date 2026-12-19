-- group-betti/GroupBetti/Dictionary.lean
import GroupBetti.Avoidance

/-! # Finite coordinate sets with explicit bounds -/
noncomputable section
namespace GroupBetti.MW
open Finset
open scoped Classical
variable {G : Type*} [Group G] {f : G → ℝ} {len : G → ℕ} {p : ℕ} {L ε : ℝ}

/-- The bound is needed only for finite partial sums. -/
structure Control (f : G → ℝ) (len : G → ℕ) (p : ℕ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  bound : ∀ g (F : Finset G), (∑ x ∈ F, |signal f g x|^p) ≤ (L * len g)^p

def cap (L ε : ℝ) (N p : ℕ) : ℕ := ⌈(L * N)^p / ε^p⌉₊

theorem Control.finite (h : Control f len p L) (he : 0 < ε) (N : ℕ) (g : G) (hg : len g ≤ N) :
    ∃ D : Finset G, D.card ≤ cap L ε N p ∧ ∀ x, x ∉ D → |signal f g x| ≤ ε := by
  let U := {x | ε < |signal f g x|}
  have aux (F : Finset G) (hF : ↑F ⊆ U) : F.card ≤ cap L ε N p := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil _)
    apply (le_div_iff₀ (pow_pos he p)).mpr
    calc
      _ = ∑ _x ∈ F, ε^p := by simp
      _ ≤ ∑ x ∈ F, |signal f g x|^p := by
        exact sum_le_sum fun x hx => pow_le_pow_left₀ he.le (le_of_lt (hF hx)) _
      _ ≤ _ := (h.bound g F).trans (pow_le_pow_left₀
        (mul_nonneg h.nonneg (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) h.nonneg) _)
  have hu : U.Finite := by
    by_contra hi
    obtain ⟨F,hF,hc⟩ := Set.Infinite.exists_subset_card_eq hi (cap L ε N p + 1)
    have := aux F hF
    omega
  refine ⟨hu.toFinset, aux _ (by simp), fun x hx => le_of_not_gt fun h' => ?_⟩
  exact hx (hu.mem_toFinset.mpr h')

theorem Control.levels (h : Control f len p L) (he : 0 < ε) (N : ℕ) (U : Finset G)
    (hu : ∀ g ∈ U, len g ≤ N) :
    ∃ D : Finset G, D.card ≤ U.card * cap L ε N p ∧ Levels f ε U D := by
  have hh (g : G) : ∃ D : Finset G, D.card ≤ cap L ε N p ∧
      (g ∈ U → ∀ x, x ∉ D → |signal f g x| ≤ ε) := by
    by_cases hg : g ∈ U
    · obtain ⟨D,hD,hg'⟩ := h.finite he N g (hu _ hg)
      exact ⟨D,hD,fun _ => hg'⟩
    · exact ⟨∅,by simp,fun hh => (hg hh).elim⟩
  choose D hD hlev using hh
  exact ⟨U.biUnion D, card_biUnion_le_card_mul U D _ (fun g _ => hD g),
    fun g hg x hx => hlev g hg x fun hm => hx (mem_biUnion.mpr ⟨g,hg,hm⟩)⟩

def labelBudget (s a c : ℕ) :=
  let d := (s + 2*a)*c
  d + (d+1)*c

theorem Control.labels (h : Control f len p L) (he : 0 < ε) (y : G)
    {A S : Finset G} {T : ℕ} (B : ℕ)
    (hl : Length len) (ha : ∀ a ∈ A, len a ≤ T) (hs : ∀ a ∈ S, len a ≤ 1) :
    ∃ D E J, Labels f y ε S A len B D E J ∧
      E.card ≤ labelBudget S.card A.card (cap L ε (1+T+B) p) := by
  let U := S ∪ (A ∪ A.image Inv.inv)
  have hc : U.card ≤ S.card + 2*A.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)
  have hu (x) (hx : x ∈ U) : len x ≤ 1+T+B := by
    rcases mem_union.mp hx with hx | hx
    · have := hs x hx; omega
    rcases mem_union.mp hx with hx | hx
    · have := ha x hx; omega
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    rw [hl.inv]; have := ha a ha'; omega
  obtain ⟨D,hD,hg⟩ := h.levels he _ U hu
  let J := insert 1 ((D.image (fun a => y * a⁻¹)).filter (fun g => len g ≤ B))
  have hj (g) (hg : g ∈ J) : len g ≤ 1+T+B := by
    rcases mem_insert.mp hg with rfl | hh
    · rw [hl.one]; omega
    have := (mem_filter.mp hh).2; omega
  obtain ⟨F,hF,hg'⟩ := h.levels he _ J hj
  refine ⟨D,D ∪ F,J,⟨subset_union_left,mem_insert_self _ _,?_,?_,?_,?_⟩,?_⟩
  · intro a h1 h2
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem _ h1,h2⟩)
  · exact fun g h1 => hg g (mem_union_left _ h1)
  · intro c ha' x hx
    exact ⟨hg c (mem_union_right _ (mem_union_left _ ha')) _ hx,
      hg c⁻¹ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ ha'))) _ hx⟩
  · exact fun g h1 x hx => hg' g h1 x (fun h2 => hx (mem_union_right _ h2))
  · have hJ : J.card ≤ D.card + 1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_filter_le _ _).trans card_image_le) _)
    have hd := hD.trans (Nat.mul_le_mul_right _ hc)
    exact (card_union_le _ _).trans (Nat.add_le_add hd (hF.trans
      (Nat.mul_le_mul_right _ (hJ.trans (Nat.add_le_add_right hd 1)))))

end GroupBetti.MW
