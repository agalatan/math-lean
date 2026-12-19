-- group-betti/GroupBetti/LOLimit.lean
import GroupBetti.LOBase

/-! # Passing marked regular cocycles to their limit

Pointwise convergence on free words suffices. Distinct lifts of any
finite subset in the limit group remain distinct eventually. This
gives lower semicontinuity of the joint generator energy with no
identification of the varying finite Hilbert spaces.
-/
noncomputable section
namespace GroupBetti.MW.LO
open BP Filter Burnside Finset
open scoped ENNReal Classical Topology lp

variable {l : ℕ} {G : Type} [Group G]

theorem Coc.add_rule {φ : F →* G} {d : F → H G} (h : Coc φ d)
    (u v : F) : d (u*v) = d u + regular G (φ u) (d v) := by
  apply lp.ext
  exact funext (h u v)

theorem Coc.at_one {φ : F →* G} {d : F → H G} (h : Coc φ d) :
    d 1 = 0 := by
  apply lp.ext
  funext x
  have hh := h 1 1 x
  simpa using hh

theorem word_norm (M : ℕ → Model l) (c : ∀ n, F → H (M n).Q)
    (hc : ∀ n, Coc (M n).φ (c n))
    (h1 : ∀ n, ‖c n a‖^2 + ‖c n b‖^2 ≤ 1) (w : F) :
    ∃ K : ℝ, ∀ n, ‖c n w‖ ≤ K := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0,fun n => by simp [(hc n).at_one]⟩
  | of x =>
    refine ⟨1,fun n => ?_⟩
    cases x
    · change ‖c n a‖ ≤ 1
      nlinarith [h1 n,sq_nonneg ‖c n b‖]
    · change ‖c n b‖ ≤ 1
      nlinarith [h1 n,sq_nonneg ‖c n a‖]
  | inv_of x h =>
    obtain ⟨K,hK⟩ := h
    refine ⟨K,fun n => ?_⟩
    have he := (hc n).add_rule (FreeGroup.of x)⁻¹ (FreeGroup.of x)
    rw [inv_mul_cancel,(hc n).at_one] at he
    rw [eq_neg_of_add_eq_zero_left he.symm,norm_neg,LinearIsometryEquiv.norm_map]
    exact hK n
  | mul x y hx hy =>
    obtain ⟨K,hK⟩ := hx
    obtain ⟨L,hL⟩ := hy
    refine ⟨K+L,fun n => ?_⟩
    rw [(hc n).add_rule]
    exact (norm_add_le _ _).trans (add_le_add (hK n) (by
      rw [LinearIsometryEquiv.norm_map]; exact hL n))


omit [Group G] in
private theorem has_energy (v : H G) :
    HasSum (fun x => ‖v x‖^2) (‖v‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) v

omit [Group G] in
private theorem finite_energy {E : Finset G} {Q : Type} (v : H Q) (i : G → Q)
    (hi : Set.InjOn i (E : Set G)) :
    ∑ x ∈ E, ‖v (i x)‖^2 ≤ ‖v‖^2 := by
  have hh := has_energy v
  rw [← sum_image (f:=fun y => ‖v y‖^2) hi]
  exact (hh.summable.sum_le_tsum _ (fun x _ => sq_nonneg _)).trans_eq hh.tsum_eq

private theorem rel {M : ℕ → Model l} {q : F →* G}
    (he : ∀ w : F, ∀ᶠ n in atTop, ((M n).φ w = 1 ↔ q w = 1)) (u v : F) :
    ∀ᶠ n in atTop, ((M n).φ u = (M n).φ v ↔ q u = q v) := by
  simpa only [map_mul,map_inv,mul_inv_eq_one] using he (u*v⁻¹)

private theorem local_inj {M : ℕ → Model l} {q : F →* G}
    (he : ∀ w : F, ∀ᶠ n in atTop, ((M n).φ w = 1 ↔ q w = 1))
    (s : G → F) (hs : ∀ x, q (s x) = x) (E : Finset G) :
    ∀ᶠ n in atTop, Set.InjOn ((M n).φ ∘ s) (E : Set G) := by
  have h : ∀ᶠ n in atTop, ∀ x ∈ E, ∀ y ∈ E,
      ((M n).φ (s x) = (M n).φ (s y) ↔ q (s x) = q (s y)) :=
    (Finset.eventually_all E).mpr fun x _ =>
      (Finset.eventually_all E).mpr fun y _ => rel he (s x) (s y)
  exact h.mono (fun _ hn x hx y hy heq => by simpa [hs] using (hn x hx y hy).mp heq)


omit [Group G] in
private theorem mem_of_bounds {g : G → ℝ} {K : ℝ}
    (h : ∀ E : Finset G, ∑ x ∈ E, ‖g x‖^2 ≤ K) :
    Memℓp g 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact summable_of_sum_le (fun _ => sq_nonneg _) h

private theorem eq_limit {M : ℕ → Model l} {q : F →* G} {c : ∀ n, F → H (M n).Q}
    {f : F → F → ℝ}
    (he : ∀ w : F, ∀ᶠ n in atTop, ((M n).φ w = 1 ↔ q w = 1))
    (hc : ∀ n, Coc (M n).φ (c n))
    (hk : ∀ w, q w = 1 → ∀ᶠ n in atTop, c n w = 0)
    (hf : ∀ w u, Tendsto (fun n => c n w ((M n).φ u)) atTop (𝓝 (f w u)))
    {w w' u u' : F} (hw : q w = q w') (hu : q u = q u') :
    f w u = f w' u' := by
  apply tendsto_nhds_unique (hf w u)
  apply (hf w' u').congr'
  have hz : q (w'⁻¹*w) = 1 := by rw [map_mul,map_inv,hw,inv_mul_cancel]
  filter_upwards [hk _ hz, rel he u u'] with n hn heq
  have hh := (hc n).add_rule w' (w'⁻¹*w)
  rw [mul_inv_cancel_left,hn,map_zero,add_zero] at hh
  rw [hh,(heq.mpr hu)]


theorem transfer (M : ℕ → Model l) (q : F →* G) (hq : Function.Surjective q)
    (he : ∀ w : F, ∀ᶠ n in atTop, ((M n).φ w = 1 ↔ q w = 1))
    (c : ∀ n, F → H (M n).Q) (hc : ∀ n, Coc (M n).φ (c n))
    (hk : ∀ w, q w = 1 → ∀ᶠ n in atTop, c n w = 0)
    (h1 : ∀ n, ‖c n a‖^2 + ‖c n b‖^2 ≤ 1) (r : ℝ)
    (hr : Tendsto (fun n => ‖c n a‖^2 + ‖c n b‖^2) atTop (𝓝 r)) (f : F → F → ℝ)
    (hf : ∀ w u, Tendsto (fun n => c n w ((M n).φ u)) atTop (𝓝 (f w u))) :
    ∃ v : G → H G, Burnside.Cocycle (Burnside.regular G) v ∧
      (∀ w u, v (q w) (q u) = f w u) ∧ ‖v (q a)‖^2 + ‖v (q b)‖^2 ≤ r := by
  choose s hs using (show ∀ x, ∃ w, q w = x from hq)
  have ht (w : F) (E : Finset G) :
      Tendsto (fun n => ∑ x ∈ E, ‖c n w ((M n).φ (s x))‖^2) atTop
        (𝓝 (∑ x ∈ E, ‖f w (s x)‖^2)) :=
    tendsto_finsetSum E fun x _ => (hf w (s x)).norm.pow 2
  have hm (w : F) : Memℓp (fun x => f w (s x)) 2 := by
    obtain ⟨K,hK⟩ := word_norm M c hc h1 w
    refine mem_of_bounds (K:=K^2) fun E => le_of_tendsto (ht w E) ?_
    filter_upwards [local_inj he s hs E] with n hn
    exact (finite_energy (c n w) _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) (hK n) 2)
  let v (x : G) : H G := ⟨_,hm (s x)⟩
  have hv (w u : F) : v (q w) (q u) = f w u :=
    eq_limit he hc hk hf (hs (q w)) (hs (q u))
  refine ⟨v,?_,hv,?_⟩
  · intro x y
    apply lp.ext
    funext z
    obtain ⟨u,rfl⟩ := hq x
    obtain ⟨w,rfl⟩ := hq y
    obtain ⟨t,rfl⟩ := hq z
    change v (q u*q w) (q t) = v (q u) (q t) + v (q w) ((q u)⁻¹*q t)
    rw [← map_mul,← map_inv,← map_mul,hv,hv,hv]
    apply tendsto_nhds_unique (hf _ _)
    apply ((hf u t).add (hf w (u⁻¹*t))).congr'
    exact Eventually.of_forall fun n => by
      simp only [map_mul,map_inv]
      exact (hc n u w _).symm
  · have hh (w : F) (x : G) : v (q w) x = f w (s x) := by
      simpa only [hs] using hv w (s x)
    have hvlim (w : F) : Tendsto (fun E : Finset G => ∑ x ∈ E, ‖f w (s x)‖^2)
        atTop (𝓝 (‖v (q w)‖^2)) := by
      have hh' : Tendsto (fun E : Finset G => ∑ x ∈ E, ‖v (q w) x‖^2)
          atTop (𝓝 (‖v (q w)‖^2)) := has_energy _
      simpa only [hh] using hh'
    refine le_of_tendsto ((hvlim a).add (hvlim b)) (Eventually.of_forall fun E => ?_)
    refine le_of_tendsto_of_tendsto ((ht a E).add (ht b E)) hr ?_
    filter_upwards [local_inj he s hs E] with n hn
    exact add_le_add (finite_energy (c n a) _ hn) (finite_energy (c n b) _ hn)

end GroupBetti.MW.LO
