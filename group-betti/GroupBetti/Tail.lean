-- group-betti/GroupBetti/Tail.lean
import GroupBetti.BoundedExponent

/-! Quantitative tail control on almost conjugation-invariant finite sets. -/
namespace GroupBetti.Burnside

open Finset Filter
variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G} {f : G → ℝ} {D : ℝ}

/-- The fixed error term is uniform in the number of layers. Each successive layer
expands into the preceding layer together with the same exterior boundary. -/
theorem conj_tail_geometric (h1 : (1 : G) ∈ S) (hD : 0 ≤ D)
    (hf : ∀ s ∈ S, ∀ x, |f (s*x*s⁻¹) - f x| ≤ D)
    {C c : ℝ} (hc : 0 < c)
    (he : ∀ B : Finset G, (∀ x ∈ B, C < f x) →
      (1+c) * (B.card : ℝ) ≤ ((conjSet S B).card : ℝ))
    {L : ℝ} (hL : C ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) {A : Finset G}
    (hA : ((conjSet S A).card : ℝ) ≤ (1+c*τ)*(A.card : ℝ)) (n : ℕ) :
    ((A.filter fun x => L + (n : ℝ)*D < f x).card : ℝ) ≤
      (((1+c)⁻¹)^n + τ)*(A.card : ℝ) := by
  have hsub : A ⊆ conjSet S A := by
    intro x hx
    exact mem_biUnion.mpr ⟨1, h1, mem_image.mpr ⟨x, hx, by simp⟩⟩
  have hdiff : ((conjSet S A \ A).card : ℝ) ≤ c*τ*(A.card : ℝ) := by
    have hcA : ((conjSet S A \ A).card : ℝ) + (A.card : ℝ) = ((conjSet S A).card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    linarith
  induction n with
  | zero =>
    rw [pow_zero]
    calc
      _ ≤ (A.card : ℝ) := by exact_mod_cast card_le_card (filter_subset _ A)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  | succ n ih =>
    let B := A.filter fun x => L + ((n+1 : ℕ) : ℝ)*D < f x
    let B' := A.filter fun x => L + (n : ℝ)*D < f x
    have hB : ∀ x ∈ B, C < f x := by
      intro x hx
      exact (hL.trans (le_add_of_nonneg_right (by positivity))).trans_lt (mem_filter.mp hx).2
    have hs : conjSet S B ⊆ B' ∪ (conjSet S A \ A) := by
      intro y hy
      obtain ⟨s, hs, hy⟩ := mem_biUnion.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxa, hxf⟩ := mem_filter.mp hx
      by_cases h : s*x*s⁻¹ ∈ A
      · apply mem_union_left
        apply mem_filter.mpr
        refine ⟨h, ?_⟩
        push_cast at hxf
        linarith [(abs_le.mp (hf s hs x)).1]
      · apply mem_union_right
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨x, hxa, rfl⟩⟩, h⟩
    have hc' : 0 < 1+c := by linarith
    apply (mul_le_mul_iff_right₀ hc').mp
    calc
      _ ≤ ((conjSet S B).card : ℝ) := he B hB
      _ ≤ (B'.card : ℝ) + ((conjSet S A \ A).card : ℝ) := by
        exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
      _ ≤ (((1+c)⁻¹)^n + τ)*(A.card : ℝ) + c*τ*(A.card : ℝ) := add_le_add ih hdiff
      _ = _ := by
        rw [pow_succ', ← mul_assoc, mul_add, ← mul_assoc, mul_inv_cancel₀ hc'.ne']
        ring

/-- Above a sufficiently high threshold the proportion of points is uniformly
small, even after weighting by the threshold plus the step bound. -/
theorem conj_tail (h1 : (1 : G) ∈ S) (hD : 0 ≤ D)
    (hf : ∀ s ∈ S, ∀ x, |f (s*x*s⁻¹) - f x| ≤ D)
    (he : ∃ C : ℝ, ConjExpands S (fun x => C < f x)) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ A : Finset G,
      ((conjSet S A).card : ℝ) ≤ (1+δ)*(A.card : ℝ) →
      (R+D)*((A.filter fun x => R < f x).card : ℝ) ≤ ε*(A.card : ℝ) := by
  obtain ⟨C, c, hc, h⟩ := he
  let L := max C 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let q := (1+c)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul (2*(L+D))).add
    ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hq.le hq').const_mul (2*D))
  simp only [pow_one, mul_zero, add_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hε).exists
  have hn' : (L + (n : ℝ)*D + D) * (q^n + q^n) ≤ ε := by linarith
  refine ⟨L + (n : ℝ)*D, by positivity, c*q^n, by positivity, ?_⟩
  intro A hA
  calc
    _ ≤ (L + (n : ℝ)*D + D) * ((q^n + q^n)*(A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (conj_tail_geometric h1 hD hf hc h (le_max_left C 1)
          (pow_nonneg hq.le n) hA n) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn' (by positivity)

/-- A lower bound for the relative boundary in each sublevel set, losing only
a linear factor in the level, combines with tail expansion to give expansion
on any specified subset. -/
theorem conj_tail_expands_on {L e : ℝ} {P : G → Prop} (h1 : (1:G) ∈ S) (hD : 1 ≤ D)
    (hf : ∀ s ∈ S, ∀ x, |f (s*x*s⁻¹) - f x| ≤ D)
    (he : ∃ C : ℝ, ConjExpands S (fun x => C < f x)) (hL : 0 ≤ L) (hp : 0 < e)
    (hB : ∀ R : ℝ, 0 < R → ∀ B : Finset G, (∀ x ∈ B, P x) →
      (∀ x ∈ B, f x ≤ R) →
      e * (B.card:ℝ) ≤ (R+D) * (((conjSet S B).card:ℝ) - (B.card:ℝ)) * L) :
    ConjExpands S P := by
  let ε := e / (1 + e + 2*L)
  have he₀ : 0 < 1 + e + 2*L := by positivity
  have hε : 0 < ε := div_pos hp he₀
  have heq : ε * (1 + e + 2*L) = e := div_mul_cancel₀ _ he₀.ne'
  obtain ⟨R, hR, δ, hδ, ht⟩ := conj_tail h1 (by linarith : 0 ≤ D) hf he ε hε
  have hRD : 0 < R+D := by linarith
  let d := min δ (ε / (R+D))
  have hd : 0 < d := lt_min hδ (div_pos hε hRD)
  refine ⟨d, hd, ?_⟩
  intro A hA
  by_contra! hsmall
  have hpos : 0 < (A.card : ℝ) := by
    by_contra! hzero
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+d by linarith) hzero
    exact (not_lt_of_ge (Nat.cast_nonneg (conjSet S A).card)) (hsmall.trans_le this)
  have hcut := ht A (hsmall.le.trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left δ _) 1) hpos.le))
  let T := A.filter fun x => R < f x
  let B := A.filter fun x => ¬ R < f x
  have hsplit : (T.card : ℝ) + (B.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun x => R < f x)
  have hsmallT : (T.card : ℝ) ≤ ε * (A.card : ℝ) :=
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ R+D by linarith)).trans hcut
  have hmono : conjSet S B ⊆ conjSet S A :=
    biUnion_mono (fun _ _ => image_mono _ (filter_subset _ A))
  have hb := hB R hR B (fun x hx => hA x (mem_filter.mp hx).1)
    (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
  have hbd : (R+D) * (((conjSet S B).card:ℝ) - (B.card:ℝ)) ≤
      2 * ε * (A.card : ℝ) := by
    have hcard : ((conjSet S B).card : ℝ) ≤ ((conjSet S A).card : ℝ) := by
      exact_mod_cast card_le_card hmono
    have hext : ((conjSet S B).card:ℝ) - (B.card:ℝ) ≤
        d * (A.card:ℝ) + (T.card:ℝ) := by linarith only [hcard, hsmall, hsplit]
    have hd' : d * (R+D) ≤ ε := (le_div_iff₀ hRD).mp (min_le_right _ _)
    change (R + D) * (T.card : ℝ) ≤ ε * (A.card : ℝ) at hcut
    linarith only [mul_le_mul_of_nonneg_left hext hRD.le,
      mul_le_mul_of_nonneg_right hd' hpos.le, hcut]
  have hbound := hb.trans (mul_le_mul_of_nonneg_right hbd hL)
  linarith only [hbound, mul_le_mul_of_nonneg_left hsmallT hp.le, congrArg (e * ·) hsplit,
    congrArg (· * (A.card : ℝ)) heq, mul_pos hε hpos]

/-- A lower bound for the relative boundary in each sublevel set, losing only
a linear factor in the level, combines with tail expansion to give expansion
outside the exceptional set. -/
theorem conj_tail_expands {L e : ℝ} {K : Finset G} (h1 : (1:G) ∈ S) (hD : 1 ≤ D)
    (hf : ∀ s ∈ S, ∀ x, |f (s*x*s⁻¹) - f x| ≤ D)
    (he : ∃ C : ℝ, ConjExpands S (fun x => C < f x)) (hL : 0 ≤ L) (hp : 0 < e)
    (hB : ∀ R : ℝ, 0 < R → ∀ B : Finset G, (∀ x ∈ B, x ∉ K) →
      (∀ x ∈ B, f x ≤ R) →
      e * (B.card:ℝ) ≤ (R+D) * (((conjSet S B).card:ℝ) - (B.card:ℝ)) * L) :
    ConjExpands S (fun x => x ∉ K) :=
  conj_tail_expands_on h1 hD hf he hL hp hB

end GroupBetti.Burnside
