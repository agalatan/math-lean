-- group-betti/GroupBetti/Burnside/ConjExpand.lean
import GroupBetti.Burnside.Conjugation
import GroupBetti.Burnside.Heat
import GroupBetti.Burnside.Regular

/-! # Expansion on infinite conjugacy classes -/

noncomputable section

/-! ## A proper regular cocycle transfers expansion to conjugation

Normalize the cocycle outside its zero set. Translation of a normalized vector
is close to the vector indexed by the corresponding conjugate. For a finite
set of indices, the sum of the pointwise squared norms is a nonnegative
scalar density. Its expansion under left translation forces expansion of the
indices under conjugation, up to a finite exceptional set.
-/

namespace GroupBetti.Burnside
open scoped Pointwise lp ENNReal Topology
open Finset Filter
variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset G}

private def direction (v : E) := ‖v‖⁻¹ • v

private theorem norm_direction {v : E} (hv : 0 < ‖v‖) : ‖direction v‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hv.ne']

private theorem norm_direction_le (v : E) : ‖direction v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv, direction]
  · exact (norm_direction (norm_pos_iff.mpr hv)).le

private theorem scale_direction (v : E) : ‖v‖ • direction v = v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v

omit [DecidableEq G] in
private theorem direction_approx {π : Rep G E} {b : G → E} (hb : Cocycle π b)
    (s g : G) : ‖b g‖ * ‖π s (direction (b g)) - direction (b (s*g*s⁻¹))‖ ≤ 4 * ‖b s‖ := by
  let h := s*g*s⁻¹
  have he : π s (b g) - b h = π h (b s) - b s := by
    have hh := hb h s
    rw [show h * s = s * g by simp [h], hb s g] at hh
    calc
      _ = b s + π s (b g) - b h - b s := by abel
      _ = _ := by rw [hh]; abel
  have hb' : ‖π s (b g) - b h‖ ≤ 2 * ‖b s‖ := by
    rw [he, two_mul]
    simpa using norm_sub_le (π h (b s)) (b s)
  have he' : ‖b g‖ • (π s (direction (b g)) - direction (b h)) =
      π s (b g) - b h + (‖b h‖ - ‖b g‖) • direction (b h) := by
    rw [smul_sub, ← map_smul, scale_direction, sub_smul, scale_direction]
    abel
  have hn := abs_norm_sub_norm_le (b h) (π s (b g))
  rw [(π s).norm_map, norm_sub_rev] at hn
  change ‖b g‖ * ‖π s (direction (b g)) - direction (b h)‖ ≤ _
  rw [← Real.norm_of_nonneg (norm_nonneg (b g)), ← norm_smul, he']
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  have hbd := mul_le_mul_of_nonneg_left (norm_direction_le (b h)) (abs_nonneg (‖b h‖ - ‖b g‖))
  linarith

omit [Group G] [DecidableEq G] [InnerProductSpace ℝ E] in
private theorem density_sum (A : Finset G) (v : G → ℓ²(G,E)) :
    HasSum (fun x => ∑ g ∈ A, ‖v g x‖^2) (∑ g ∈ A, ‖v g‖^2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
  apply hasSum_sum (f := fun g x => ‖v g x‖^2)
  intro g _
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm hp (v g)

omit [InnerProductSpace ℝ E] in
private theorem density_point {δ : ℝ} (hd : 0 < δ) (A : Finset G) (u : G → ℓ²(G,E))
    (s : G) (hs : s ∈ S) (x : G) :
    δ * (∑ g ∈ A, ‖u g x‖^2) ≤
      (δ+δ^2) * (∑ h ∈ conjSet S A, ‖u h (s*x)‖^2) +
      (1+δ) * ∑ r ∈ S, ∑ g ∈ A, ‖u g (r⁻¹*(s*x)) - u (r*g*r⁻¹) (s*x)‖^2 := by
  let h := fun g => s*g*s⁻¹
  have hs' : A.image h ⊆ conjSet S A := subset_biUnion_of_mem (fun s => A.image fun g => s*g*s⁻¹) hs
  have hmain : ∑ g ∈ A, ‖u (h g) (s*x)‖^2 ≤
      ∑ t ∈ conjSet S A, ‖u t (s*x)‖^2 := by
    have hi : Function.Injective h := fun _ _ he => mul_left_cancel (mul_right_cancel he)
    rw [← sum_image (f := fun t => ‖u t (s*x)‖^2) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => sq_nonneg _)
  have herror := single_le_sum
    (f := fun r => ∑ g ∈ A, ‖u g (r⁻¹*(s*x)) - u (r*g*r⁻¹) (s*x)‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hs
  rw [inv_mul_cancel_left] at herror
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity))
    (mul_le_mul_of_nonneg_left herror (by positivity)))
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro g _
  change δ * ‖u g x‖^2 ≤ (δ+δ^2)*‖u (h g) (s*x)‖^2 +
    (1+δ)*‖u g x-u (h g) (s*x)‖^2
  have hp := sq_le_sq.mpr ((abs_norm_sub_norm_le (u g x) (u (h g) (s*x))).trans
    (le_abs_self _))
  linarith [sq_nonneg (‖u g x‖ - (1+δ)*‖u (h g) (s*x)‖),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+δ by positivity)]

/-- Transfer a scalar expansion bound to the index set, with a penalty
for the equivariance defect of the family. -/
private theorem density_bound {δ : ℝ} (hd : 0 < δ)
    (he : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ))
    (A : Finset G) (u : G → ℓ²(G,E)) :
    (1+3*δ) * (δ * ∑ g ∈ A, ‖u g‖^2) ≤
      (δ+δ^2) * (∑ h ∈ conjSet S A, ‖u h‖^2) +
      (1+δ) * ∑ s ∈ S, ∑ g ∈ A, ‖leftRegular G E s (u g) - u (s*g*s⁻¹)‖^2 := by
  let d := fun (s g : G) => leftRegular G E s (u g) - u (s*g*s⁻¹)
  let f := fun x => δ * ∑ g ∈ A, ‖u g x‖^2
  let F := fun x => (δ+δ^2) * (∑ h ∈ conjSet S A, ‖u h x‖^2) +
      (1+δ) * ∑ s ∈ S, ∑ g ∈ A, ‖d s g x‖^2
  have hf : HasSum f (δ * ∑ g ∈ A, ‖u g‖^2) := (density_sum A u).mul_left δ
  have hd' : HasSum (fun x => ∑ s ∈ S, ∑ g ∈ A, ‖d s g x‖^2)
      (∑ s ∈ S, ∑ g ∈ A, ‖d s g‖^2) :=
    hasSum_sum (f := fun s x => ∑ g ∈ A, ‖d s g x‖^2) (fun s _ => density_sum A (d s))
  have hF := ((density_sum (conjSet S A) u).mul_left (δ+δ^2)).add (hd'.mul_left (1+δ))
  have ht : Tendsto (fun B : Finset G => (1+3*δ) * ∑ x ∈ B, f x)
      atTop (𝓝 ((1+3*δ) * (δ * ∑ g ∈ A, ‖u g‖^2))) :=
    (show Tendsto (fun B : Finset G => ∑ x ∈ B, f x) atTop
      (𝓝 (δ * ∑ g ∈ A, ‖u g‖^2)) from hf).const_mul _
  refine le_of_tendsto ht (Eventually.of_forall fun B => ?_)
  refine (layer_bound he B f F (fun _ _ => by unfold f; positivity)
    (fun s hs x _ => density_point hd A u s hs x)).trans ?_
  exact hF.summable.sum_le_tsum (S * B) (fun x _ => by dsimp; positivity) |>.trans_eq hF.tsum_eq

private theorem density_expansion {δ : ℝ} (hd : 0 < δ)
    (he : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ))
    (A : Finset G) (u : G → ℓ²(G,E))
    (hu : ∀ g, ‖u g‖ ≤ 1) (hu' : ∀ g ∈ A, ‖u g‖ = 1)
    {t : ℝ} (ht : (1+δ)*S.card*t^2 = δ^2)
    (ha : ∀ s ∈ S, ∀ g ∈ A, ‖leftRegular G E s (u g) - u (s*g*s⁻¹)‖ ≤ t) :
    (1+δ/(1+δ)) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ) := by
  have hmain : (∑ h ∈ conjSet S A, ‖u h‖^2) ≤ ((conjSet S A).card : ℝ) := by
    simpa using sum_le_card_nsmul (conjSet S A) (fun h => ‖u h‖^2) 1
      (fun h _ => pow_le_one₀ (norm_nonneg _) (hu h))
  have herror : (∑ s ∈ S, ∑ g ∈ A, ‖leftRegular G E s (u g) - u (s*g*s⁻¹)‖^2) ≤
      ∑ _ ∈ S, ∑ _ ∈ A, t^2 :=
    sum_le_sum fun s hs => sum_le_sum fun g hg =>
      pow_le_pow_left₀ (norm_nonneg _) (ha s hs g hg) _
  have hb := (density_bound hd he A u).trans (add_le_add
    (mul_le_mul_of_nonneg_left hmain (by positivity))
    (mul_le_mul_of_nonneg_left herror (by positivity)))
  rw [sum_congr rfl (fun g hg => show ‖u g‖^2 = (1:ℝ) by rw [hu' g hg, one_pow])] at hb
  simp only [sum_const, nsmul_eq_mul, mul_one] at hb
  have hx := congrArg (fun y : ℝ => y * A.card) ht
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hd
  linarith

/-- Conjugation expands outside a bounded cocycle sublevel set. -/
theorem cocycle_conj_off (h1 : 1 ∈ S) (he : Expands S)
    {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b) :
    ∃ C : ℝ, 0 < C ∧ ConjExpands S (fun g => C < ‖b g‖) := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ) := by
    rwa [show 1+3*δ = 1+ε by dsimp [δ]; ring]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨1, h1⟩)
  let t := Real.sqrt (δ^2/((1+δ)*S.card))
  have ht : 0 < t := by unfold t; positivity
  have ht' : (1+δ)*S.card*t^2 = δ^2 := by
    rw [show t^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ δ^2/((1+δ)*S.card)),
      mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r, _, hr⟩ := S.exists_max_image (fun s => ‖b s‖) ⟨1,h1⟩
  let C := 4 * ‖b r‖ / t
  refine ⟨C + 1, by unfold C; positivity, δ/(1+δ), by positivity, fun A hA => ?_⟩
  have ha (g : G) (hg : g ∈ A) : C < ‖b g‖ := by linarith [hA g hg]
  have hg' (g : G) (hg : g ∈ A) : 0 < ‖b g‖ :=
    lt_of_le_of_lt (by unfold C; positivity) (ha g hg)
  refine density_expansion hd he' A (fun g => direction (b g))
    (fun g => norm_direction_le _) (fun g hg => norm_direction (hg' g hg)) ht' ?_
  intro s hs g hg
  apply le_of_mul_le_mul_left _ (hg' g hg)
  exact (direction_approx hb s g).trans ((mul_le_mul_of_nonneg_left (hr s hs)
    (by norm_num : (0:ℝ) ≤ 4)).trans ((div_lt_iff₀ ht).mp (ha g hg)).le)

/-- Conjugation expands away from a fixed finite set. -/
theorem proper_conj_off (h1 : 1 ∈ S) (he : Expands S)
    {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b) (hp : Proper b) :
    ∃ K : Finset G, ConjExpands S (fun g => g ∉ K) := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ) := by
    rwa [show 1+3*δ = 1+ε by dsimp [δ]; ring]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨1, h1⟩)
  let t := Real.sqrt (δ^2/((1+δ)*S.card))
  have ht : 0 < t := by unfold t; positivity
  have ht' : (1+δ)*S.card*t^2 = δ^2 := by
    rw [show t^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ δ^2/((1+δ)*S.card)),
      mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r, _, hr⟩ := S.exists_max_image (fun s => ‖b s‖) ⟨1,h1⟩
  let C := 4 * ‖b r‖ / t
  let K := (hp C).toFinset
  refine ⟨K, δ/(1+δ), by positivity, fun A hA => ?_⟩
  have ha (g : G) (hg : g ∈ A) : C < ‖b g‖ := by
    by_contra! h
    exact hA g hg ((hp C).mem_toFinset.mpr h)
  have hg' (g : G) (hg : g ∈ A) : 0 < ‖b g‖ :=
    lt_of_le_of_lt (by unfold C; positivity) (ha g hg)
  refine density_expansion hd he' A (fun g => direction (b g))
    (fun g => norm_direction_le _) (fun g hg => norm_direction (hg' g hg)) ht' ?_
  intro s hs g hg
  apply le_of_mul_le_mul_left _ (hg' g hg)
  exact (direction_approx hb s g).trans ((mul_le_mul_of_nonneg_left (hr s hs)
    (by norm_num : (0:ℝ) ≤ 4)).trans ((div_lt_iff₀ ht).mp (ha g hg)).le)

/-- A finite nonempty subset of infinite conjugacy classes strictly grows
under a symmetric generating set containing the identity. -/
theorem conjSet_grows (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (A : Finset G) (ha : A.Nonempty)
    (hi : ∀ g ∈ A, (Set.range fun s : G => s*g*s⁻¹).Infinite) :
    A.card < (conjSet S A).card := by
  have hsub : A ⊆ conjSet S A := by
    intro g hg
    exact mem_biUnion.mpr ⟨1, h1, mem_image.mpr ⟨g, hg, by simp⟩⟩
  by_contra! hn
  have he := eq_of_subset_of_card_le hsub hn
  have hstep (s : G) (hs : s ∈ S) (x : G) (hx : x ∈ A) : s*x*s⁻¹ ∈ A := by
    rw [he]
    exact mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hall (s : G) (hs : s ∈ Subgroup.closure (S : Set G)) :
      ∀ x ∈ A, s*x*s⁻¹ ∈ A ∧ s⁻¹*x*s ∈ A := by
    induction hs using Subgroup.closure_induction with
    | mem g hg =>
      intro x hx
      exact ⟨hstep g hg x hx, by simpa using hstep g⁻¹ (hsym g hg) x hx⟩
    | one => simp
    | mul u v _ _ hu hv =>
      intro x hx
      constructor
      · simpa only [mul_inv_rev, mul_assoc] using (hu _ (hv x hx).1).1
      · simpa only [mul_inv_rev, mul_assoc] using (hv _ (hu x hx).2).2
    | inv g _ hg =>
      intro x hx
      simpa only [inv_inv] using And.symm (hg x hx)
  obtain ⟨g, hg⟩ := ha
  apply hi g hg
  apply (finite_toSet A).subset
  rintro _ ⟨s, rfl⟩
  exact (hall s (by rw [hgen]; exact Subgroup.mem_top _) g hg).1

/-- The finite exceptional set can be discarded on all infinite conjugacy
orbits at once. The proof uses strict growth to absorb its contribution. -/
theorem proper_conj_expands (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (he : Expands S) {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b)
    (hp : Proper b) :
    ConjExpands S (fun g => (Set.range fun s : G => s*g*s⁻¹).Infinite) := by
  obtain ⟨K, δ, hd, hx⟩ := proper_conj_off h1 he hb hp
  refine ⟨δ / (1 + (1+δ) * K.card), by positivity, fun A hA => ?_⟩
  rcases A.eq_empty_or_nonempty with h|ha
  · rw [h, card_empty, Nat.cast_zero, mul_zero]; positivity
  have high : (A.card : ℝ) + 1 ≤ (conjSet S A).card := by
    exact_mod_cast conjSet_grows h1 hsym hgen A ha hA
  have hsub : conjSet S (A \ K) ⊆ conjSet S A := by
    intro x h
    obtain ⟨s, hs, hmem⟩ := mem_biUnion.mp h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hmem
    exact mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨y, (mem_sdiff.mp hy).1, rfl⟩⟩
  have h1' : (1+δ) * ((A \ K).card : ℝ) ≤ (conjSet S A).card :=
    (hx _ fun g hg => (mem_sdiff.mp hg).2).trans (Nat.cast_le.mpr (card_le_card hsub))
  have hcard : (A.card : ℝ) ≤ (A \ K).card + (K.card : ℝ) := by
    exact_mod_cast (show A.card ≤ (A \ K).card + K.card from card_le_card_sdiff_add_card)
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have h' := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 1+δ)
  have h'' := mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ (1+δ)*(K.card : ℝ))
  linarith

end GroupBetti.Burnside

end
