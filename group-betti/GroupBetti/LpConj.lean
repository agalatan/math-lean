-- group-betti/GroupBetti/LpConj.lean
import GroupBetti.GrowthBridgeFolner
import GroupBetti.Tail
import GroupBetti.LpLarge

/-! # Conjugation expansion from a nonzero reduced regular class

Averages of translates of a fixed ℓᵖ vector over any sufficiently large
finite set have small norm. Thus averaging a cocycle over a conjugation
Følner set in a sublevel set gives an approximate coboundary. The
geometric tail estimate transfers the resulting lower bound to the
union of all infinite conjugacy classes.
-/

namespace GroupBetti.MW.HeatTransfer
open Finset Filter Real
open scoped ENNReal Pointwise
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : G → G → ℝ}

def translated (hp : 0 < p.toReal) (g : G) (v : Seq G p) : Seq G p :=
  ⟨fun x => v (g⁻¹*x), memℓp_gen (((lp.memℓp v).summable hp).comp_injective
    (Equiv.mulLeft g⁻¹).injective)⟩

omit [DecidableEq G] [Fact (1 ≤ p)] in
private theorem translated_norm (hp : 0 < p.toReal) (g : G) (v : Seq G p) :
    ‖translated hp g v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp v]
  exact congrArg (fun x : ℝ => x^(1/p.toReal))
    ((Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖v x‖^p.toReal))

omit [DecidableEq G] in
private theorem cocycle_conjugate (hb : RegularCocycle b) (s g x : G) :
    b (s*g*s⁻¹) x = b s x + b g (s⁻¹*x) - b s ((s*g*s⁻¹)⁻¹*x) := by
  have he := hb (s*g*s⁻¹) s x
  rw [inv_mul_cancel_right, hb s g] at he
  linarith

omit [DecidableEq G] in
theorem lp_conj_control (h1 : 1 ∈ S) (hp : 0 < p.toReal)
    (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s ∈ S, ∀ g,
      |‖(⟨b (s*g*s⁻¹),hm _⟩ : Seq G p)‖ - ‖(⟨b g,hm _⟩ : Seq G p)‖| ≤ D := by
  let V : G → Seq G p := fun x => ⟨b x, hm x⟩
  obtain ⟨u, _, hu⟩ := S.exists_max_image (fun x => ‖V x‖) ⟨1,h1⟩
  refine ⟨1+2*‖V u‖, by simp, ?_⟩
  intro s hs g
  let z := s*g*s⁻¹
  have he : V z - translated hp s (V g) = V s - translated hp z (V s) := by
    apply lp.ext
    funext x
    change b z x - b g (s⁻¹*x) = b s x - b s (z⁻¹*x)
    unfold z
    rw [cocycle_conjugate hb]
    ring
  have h := abs_norm_sub_norm_le (V z) (translated hp s (V g))
  rw [translated_norm, he] at h
  refine h.trans ((norm_sub_le _ _).trans ?_)
  rw [translated_norm]
  linarith [hu s hs]

omit [Fact (1 ≤ p)] in
/-- Uniform sublinear norm of sums over arbitrary sets of distinct translates. -/
theorem translates_sublinear (hp : 1 < p.toReal) (hp0 : 0 < p.toReal) (v : Seq G p)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset G, A.card ≤ n →
      ‖∑ g ∈ A, translated hp0 g v‖ ≤ ε*n := by
  let f (x : G) := ‖v x‖
  have hf (x) : 0 ≤ f x := norm_nonneg _
  have hs : Summable (fun x => f x ^ p.toReal) := (lp.memℓp v).summable hp0
  let η := (ε ^ p.toReal / 2) / 2^p.toReal
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK⟩ := finite_tail hf hs hη
  let C := (K.card:ℝ)*(2*(∑ y ∈ K, f y))^p.toReal
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(p.toReal-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (C / (ε^p.toReal / 2))),
    eventually_ge_atTop 1] with n hn hn' A hA
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  refine lp.norm_le_of_forall_sum_le hp0 (by positivity) ?_
  intro F
  have hgf (x : G) : ‖(∑ g ∈ A, translated hp0 g v) x‖ ≤ ∑ u ∈ A, f (u⁻¹*x) := by
    simp only [lp.coeFn_sum, Finset.sum_apply]
    exact norm_sum_le A (fun u => v (u⁻¹*x))
  refine le_trans (sum_le_sum (fun x _ => rpow_le_rpow (norm_nonneg _) (hgf x) hp0.le))
    ((convolution_bound hp hf hK hη A F hn' hA).trans ?_)
  have hu := (div_le_iff₀ (by positivity : 0 < ε^p.toReal / 2)).mp hn
  rw [Real.rpow_sub_one hn0.ne'] at hu
  have hnC : (n:ℝ)*C ≤ (n:ℝ)^p.toReal * (ε^p.toReal/2) := by
    refine (mul_le_mul_of_nonneg_left hu hn0.le).trans (le_of_eq ?_)
    field_simp
  have heq : 2^p.toReal * η = ε^p.toReal/2 := by
    unfold η; rw [mul_div_cancel₀ _ (by positivity)]
  rw [Real.mul_rpow he.le hn0.le,heq]
  change (n:ℝ)*C + _ ≤ _
  linarith

private theorem conj_average_error {E : Type*} [NormedAddCommGroup E]
    (h1 : 1 ∈ S) {s : G} (hs : s ∈ S) (B : Finset G) (v : G → E)
    {U : ℝ} (hb : ∀ g ∈ Burnside.conjSet S B, ‖v g‖ ≤ U) :
    ‖(∑ x ∈ B, v (s*x*s⁻¹)) - ∑ x ∈ B, v x‖ ≤
      2 * U * (((Burnside.conjSet S B).card:ℝ) - (B.card:ℝ)) := by
  let T := Burnside.conjSet S B
  let A := B.image (fun x => s*x*s⁻¹)
  have hc : A.card = B.card :=
    card_image_of_injective _ (fun _ _ h => mul_left_cancel (mul_right_cancel h))
  have hA : A ⊆ T := subset_biUnion_of_mem (fun s => B.image fun x => s*x*s⁻¹) hs
  have hB : B ⊆ T := fun x hx =>
    mem_biUnion.mpr ⟨1, h1, mem_image.mpr ⟨x, hx, by simp⟩⟩
  have hu (D : Finset G) (hd : D ⊆ T) :
      ‖(∑ g ∈ T, v g) - (∑ g ∈ D, v g)‖ ≤ ((T.card:ℝ)-D.card)*U := by
    rw [← sum_sdiff_eq_sub hd]
    calc
      _ ≤ ∑ g ∈ T \ D, ‖v g‖ := norm_sum_le _ _
      _ ≤ ∑ _g ∈ T \ D, U := sum_le_sum (fun g hg => hb g (mem_sdiff.mp hg).1)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hd,
        Nat.cast_sub (card_le_card hd)]
  have he : (∑ g ∈ A, v g) = ∑ g ∈ B, v (s*g*s⁻¹) :=
    sum_image (fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h))
  have ee (a u v : E) : u - v = a - v - (a - u) := by abel
  rw [← he,ee (∑ g ∈ T, v g)]
  refine (norm_sub_le _ _).trans ((add_le_add (hu _ hB) (hu _ hA)).trans ?_)
  rw [hc]
  unfold T
  exact le_of_eq (by ring)

omit [DecidableEq G] [Fact (1 ≤ p)] in
private theorem average_identity (hp : 0 < p.toReal) (hb : RegularCocycle b)
    (hm : ∀ g, Memℓp (b g) p) (B : Finset G) (hB : 0 < (B.card : ℝ)) (s x : G) :
    let V : G → Seq G p := fun g => ⟨b g, hm g⟩
    let v := (B.card : ℝ)⁻¹ • ∑ g ∈ B, V g
    let d := (B.card : ℝ)⁻¹ • (((∑ g ∈ B, V (s*g*s⁻¹)) - ∑ g ∈ B, V g) +
      ∑ g ∈ B, translated hp (s*g*s⁻¹) (V s))
    d x = b s x - (v x - v (s⁻¹*x)) := by
  dsimp only
  simp only [lp.coeFn_smul, lp.coeFn_sum, lp.coeFn_sub, lp.coeFn_add, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, translated]
  simp_rw [cocycle_conjugate hb]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- A nonzero reduced regular class forces expansion on all infinite
conjugacy classes as soon as the upper norm tail expands. No harmonic
representative is required. -/
theorem lp_conj_expands (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hp : 1 < p.toReal) (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (hn : ¬ AlmostInner p b)
    (he : ∃ C : ℝ, Burnside.ConjExpands S (fun x => C < ‖(⟨b x,hm x⟩ : Seq G p)‖)) :
    Burnside.ConjExpands S (fun g => (Set.range fun s : G => s*g*s⁻¹).Infinite) := by
  let V : G → Seq G p := fun x => ⟨b x, hm x⟩
  have hp0 : 0 < p.toReal := by linarith
  obtain ⟨D, hD, hf⟩ := lp_conj_control h1 hp0 hb hm
  by_contra hbad
  apply hn
  apply almostInner_of_generator h1 hsym hgen hp0 hb
  intro ε hε
  have ht : ∀ᶠ n : ℕ in atTop, ∀ s ∈ S, ∀ A : Finset G, A.card ≤ n →
      ‖∑ g ∈ A, translated hp0 g (V s)‖ ≤ (ε/2)*n :=
    (Finset.eventually_all S).mpr fun s _ => translates_sublinear hp hp0 (V s) _ (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  by_contra hnever
  apply hbad
  let L := 1 + ε * N
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have he' : 0 < ε/4 := by positivity
  refine Burnside.conj_tail_expands_on (f := fun x => ‖V x‖) h1 hD hf he
    (zero_le_one.trans hL) he' ?_
  intro R hR B hi hR'
  rcases B.eq_empty_or_nonempty with h|h
  · rw [h, card_empty, Nat.cast_zero, mul_zero, sub_zero]
    have : 0 < R+D := by linarith
    have : 0 ≤ L := zero_le_one.trans hL
    positivity
  have hsize : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  have hstrict : (B.card:ℝ)+1 ≤ (Burnside.conjSet S B).card := by
    exact_mod_cast Burnside.conjSet_grows h1 hsym hgen B h hi
  have hbd : 1 ≤ (R+D) * (((Burnside.conjSet S B).card:ℝ) - (B.card:ℝ)) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  by_cases hsmall : B.card < N
  · refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans hL) hbd)
    unfold L
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall.le) hε.le, mul_pos hε hsize]
  refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hbd) hL)
  by_contra! hcost
  have hU : ∀ x ∈ Burnside.conjSet S B, ‖V x‖ ≤ R+D := by
    intro x hx
    obtain ⟨s, hs, ht⟩ := mem_biUnion.mp hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp ht
    have ha : ‖V (s*g*s⁻¹)‖ - ‖V g‖ ≤ D := (abs_le.mp (hf s hs g)).2
    linarith only [ha, hR' _ hg]
  apply hnever
  refine ⟨(B.card:ℝ)⁻¹ • ∑ g ∈ B, V g, ?_⟩
  intro s hs
  have hc : ‖∑ g ∈ B, translated hp0 (s*g*s⁻¹) (V s)‖ ≤ (ε/2) * B.card := by
    let u : G → G := fun g => s*g*s⁻¹
    have hu : Function.Injective u := fun _ _ he => mul_left_cancel (mul_right_cancel he)
    have h' := hN B.card (le_of_not_gt hsmall) s hs (B.image u)
      (card_image_of_injective B hu).le
    rw [sum_image hu.injOn] at h'
    exact h'
  refine ⟨(B.card : ℝ)⁻¹ • (((∑ g ∈ B, V (s*g*s⁻¹)) - ∑ g ∈ B, V g) +
    ∑ g ∈ B, translated hp0 (s*g*s⁻¹) (V s)), average_identity hp0 hb hm B hsize s, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsize.le), inv_mul_le_iff₀ hsize]
  refine (norm_add_le _ _).trans ((add_le_add (conj_average_error h1 hs B V hU) hc).trans ?_)
  linarith only [hcost]

omit [Fact (1 ≤ p)] in
/-- Conjugation expansion from ordinary expansion and a single nonzero
reduced regular class, for all finite real exponents strictly above one. -/
theorem lp_conj_expands_of_reduced (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Burnside.Expands S)
    (hp : 1 < p.toReal) (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (hn : ¬ AlmostInner p b) :
    Burnside.ConjExpands S (fun g => (Set.range fun s : G => s*g*s⁻¹).Infinite) := by
  have hp0 : 0 < p.toReal := by linarith
  have : Fact (1 ≤ p) := ⟨(ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.toReal_pos_iff.mp hp0).2.ne).mp (by rw [ENNReal.toReal_one]; exact hp.le)⟩
  obtain ⟨C, _, hC⟩ := lp_conj_off_real h1 he hp.le hb hm
  exact lp_conj_expands h1 hsym hgen hp hb hm hn ⟨C, hC⟩

end
end GroupBetti.MW.HeatTransfer
