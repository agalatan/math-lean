-- group-betti/GroupBetti/OneTails.lean
import GroupBetti.General

/-! # Separated infinite tails of a potential

Contrapositively, each bounded clipping concentrates at infinity at one
level. Soft thresholding about that level produces finite-support
potentials. The original, possibly unbounded potential is recovered in
gradient norm by dominated convergence. -/
noncomputable section
namespace GroupBetti.MW
open HeatTransfer Filter Finset
open scoped ENNReal Topology Classical
variable {G : Type*}

private theorem concentrate {f : G → ℝ}
    (h : ∀ a b : ℝ, a < b → {x | f x ≤ a}.Infinite → {x | b ≤ f x}.Finite)
    {r e : ℝ} (hr : 0 ≤ r) (he : 0 < e) :
    ∃ c : ℝ, ∀ᶠ x in cofinite, |clip r (f x) - c| ≤ e := by
  let A : Set ℝ := {a | -r ≤ a ∧ a ≤ r ∧ {x | f x ≤ a}.Infinite}
  have hlo : BddBelow A := ⟨-r,fun _ ha => ha.1⟩
  have above (a : ℝ) (ha : {x | f x ≤ a}.Finite) : ∀ᶠ x in cofinite, a < f x := by
    apply Filter.mem_cofinite.mpr
    exact ha.subset (fun x hx => show f x ≤ a from le_of_not_gt hx)
  by_cases hn : A.Nonempty
  · let c := sInf A
    have hc : -r ≤ c := le_csInf hn (fun _ ha => ha.1)
    have hc' : c ≤ r := (csInf_le hlo hn.choose_spec).trans hn.choose_spec.2.1
    have hl : ∀ᶠ x in cofinite, c-e ≤ clip r (f x) := by
      by_cases hce : -r ≤ c-e
      · have hf : {x | f x ≤ c-e}.Finite := by
          by_contra hf
          have ha : c-e ∈ A := ⟨hce,by linarith,hf⟩
          exact (sub_lt_self c he).not_ge (csInf_le hlo ha)
        filter_upwards [above _ hf] with x hx
        exact le_trans (le_min (by linarith) hx.le) (le_max_right _ _)
      · exact Eventually.of_forall fun _ => le_trans (le_of_not_ge hce) (le_max_left _ _)
    obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt hn (show sInf A < c+e from lt_add_of_pos_right _ he)
    have hu : ∀ᶠ x in cofinite, f x < c+e := by
      apply Filter.mem_cofinite.mpr
      exact (h a (c+e) ha' ha.2.2).subset fun x hx => show c+e ≤ f x from le_of_not_gt hx
    refine ⟨c,?_⟩
    filter_upwards [hl,hu] with x hx hy
    have hu' : clip r (f x) ≤ c+e := max_le (by linarith) ((min_le_right _ _).trans hy.le)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hf : {x | f x ≤ r}.Finite := by
      by_contra hi
      exact hn ⟨r,by linarith,le_rfl,hi⟩
    refine ⟨r,?_⟩
    filter_upwards [above _ hf] with x hx
    rw [clip,min_eq_left hx.le,max_eq_right (by linarith),sub_self,abs_zero]
    exact he.le

private theorem clip_bound {e : ℝ} (he : 0 ≤ e) (x : ℝ) : ‖clip e x‖ ≤ e := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem finite_approximants {f : G → ℝ}
    (h : ∀ a b : ℝ, a < b → {x | f x ≤ a}.Infinite → {x | b ≤ f x}.Finite) :
    ∃ V : ℕ → G → ℝ, (∀ n, Memℓp (V n) 1) ∧
      (∀ x y, Tendsto (fun n => V n x - V n y) atTop (𝓝 (f x - f y))) ∧
      ∀ n x y, ‖V n x - V n y‖ ≤ 2*‖f x - f y‖ := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n) : 0 < e n := by unfold e; positivity
  have he' : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose c hc using fun n : ℕ => concentrate h (Nat.cast_nonneg n) (he n)
  let u (n : ℕ) (x : G) := clip n (f x) - c n
  let V (n : ℕ) (x : G) := cut (e n) (u n x)
  have hid (n) (x y) : V n x - V n y = (clip n (f x) - clip n (f y)) +
      (clip (e n) (u n y) - clip (e n) (u n x)) := by
    unfold V cut u
    ring
  refine ⟨V,fun n => ?_,fun x y => ?_,fun n x y => ?_⟩
  · apply Memℓp.of_exponent_ge _ (show (0 : ℝ≥0∞) ≤ 1 from bot_le)
    apply memℓp_zero
    rw [← compl_compl {i | V n i ≠ 0}, ← Filter.mem_cofinite]
    filter_upwards [hc n] with x hx
    have hu : |u n x| ≤ e n := hx
    change ¬ V n x ≠ 0
    unfold V
    rw [cut,clip,min_eq_right (abs_le.mp hu).2,max_eq_right (abs_le.mp hu).1,sub_self]
    simp
  · have hlim (z : G) : Tendsto (fun n : ℕ => clip n (f z)) atTop (𝓝 (f z)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f z|)] with n hn
      rw [clip,min_eq_right (abs_le.mp hn).2,max_eq_right (abs_le.mp hn).1]
    have hlim' (z : G) : Tendsto (fun n => clip (e n) (u n z)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => clip_bound (he n).le _) he'
    simp_rw [hid]
    simpa only [sub_zero,add_zero] using ((hlim x).sub (hlim y)).add ((hlim' y).sub (hlim' x))
  · rw [hid,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact clip_sub_le _ _ _
    · apply (clip_sub_le _ _ _).trans
      unfold u
      rw [sub_sub_sub_cancel_right]
      exact (clip_sub_le _ _ _).trans_eq (norm_sub_rev _ _)

variable [Group G]

private theorem inner_of_concentration {f : G → ℝ} {b : G → G → ℝ}
    (hm : ∀ g, Summable (fun x => ‖b g x‖)) (hb : ∀ g x, b g x = f x - f (g⁻¹*x))
    (h : ∀ a b : ℝ, a < b → {x | f x ≤ a}.Infinite → {x | b ≤ f x}.Finite) :
    AlmostInner 1 b := by
  obtain ⟨V,hV,hlim,hle⟩ := finite_approximants h
  let D (n : ℕ) (g x : G) := ‖b g x - (V n x - V n (g⁻¹*x))‖
  have ht (g : G) : Tendsto (fun n => ∑' x, D n g x) atTop (𝓝 0) := by
    have lim : Tendsto (fun n => ∑' x, D n g x) atTop (𝓝 (∑' _ : G, (0:ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (f := fun n => D n g)
        (g := fun _ => 0) ((hm g).mul_left 3) ?_ ?_
      · intro x
        have ht := ((tendsto_const_nhds (x:=b g x)).sub (hlim x (g⁻¹*x))).norm
        rw [← hb, sub_self,norm_zero] at ht
        exact ht
      · filter_upwards with n x
        unfold D
        rw [norm_norm]
        refine (norm_sub_le _ _).trans ?_
        rw [hb]
        linarith [hle n x (g⁻¹*x)]
    simpa using lim
  intro K ε hε
  obtain ⟨n,hn⟩ := ((Finset.eventually_all K).mpr
    (fun g _ => (ht g).eventually_lt_const hε)).exists
  refine ⟨V n,hV n,fun g hg => ?_⟩
  simpa only [ENNReal.toReal_one,Real.rpow_one] using hn g hg

theorem HasLpClass.one_tails (h : HasLpClass G 1) :
    ∃ f : G → ℝ, (∀ g, Summable (fun x => ‖f (g*x)-f x‖)) ∧
      ∃ a b : ℝ, a < b ∧ {x | f x ≤ a}.Infinite ∧ {x | b ≤ f x}.Infinite := by
  obtain ⟨b,hb,hm,hn⟩ := h
  obtain ⟨u,hu⟩ := potential hb
  let f (x : G) := -u x
  have he (g x) : b g x = f x - f (g⁻¹*x) := by
    rw [hu,signal]
    unfold f; ring
  have hs (g : G) : Summable fun x => ‖b g x‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using (hm g).summable (by norm_num)
  refine ⟨f,fun g => ?_,?_⟩
  · apply (hs g⁻¹).congr
    intro x
    rw [he,inv_inv,norm_sub_rev]
  · by_contra ht
    apply hn
    refine inner_of_concentration hs he ?_
    intro a b hab ha
    by_contra h'
    exact ht ⟨a,b,hab,ha,h'⟩

end GroupBetti.MW

namespace GroupBetti.MW

theorem tails_of_nontrivial {G : Type*} [Group G] {f : G → ℝ} {d : G → G → ℝ}
    (hm : ∀ g, Summable (fun x => ‖d g x‖)) (hd : ∀ g x, d g x = f x - f (g⁻¹*x))
    (hn : ¬HeatTransfer.AlmostInner 1 d) :
    ∃ a b : ℝ, a < b ∧ {x | f x ≤ a}.Infinite ∧ {x | b ≤ f x}.Infinite := by
  by_contra ht
  apply hn
  refine inner_of_concentration hm hd ?_
  intro a b hab ha
  by_contra h'
  exact ht ⟨a,b,hab,ha,h'⟩

end GroupBetti.MW
