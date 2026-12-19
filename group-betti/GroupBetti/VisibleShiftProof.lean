-- group-betti/GroupBetti/VisibleShiftProof.lean
import GroupBetti.VisibleShift

/-! # The shifted visibility theorem, including adaptive sensors -/
namespace GroupBetti.MW.Visible
open Finset Real Overlap
open scoped ENNReal Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {n : ℕ}
    (μ : Overlap.Law Ω) (step : Ω → G)

def contrast (f : G → ℝ) (y : G → G) (z g : G) (j i : ℕ) (ω : Fin n → Ω) : ℝ :=
  process step f (y (shiftArg z g)) j i ω -
    process step f ((shiftArg z g)⁻¹ * y (shiftArg z g)) j i ω

def shiftTarget (f : G → ℝ) (y : G → G) (z : G) (u : G → ℝ) (g : G) : ℝ :=
  u (sensor y z g) - difference z (signal f g) (sensor y z g)

omit [Fintype Ω] in
theorem contrast_splice (f : G → ℝ) (y : G → G) (z g : G) (j i : ℕ)
    (ω η : Fin n → Ω) :
    contrast step f y z g j i (splice (fun l : Fin n => j ≤ l.val) ω η) =
      contrast step f y z g j i η := by
  have he : seg (walk step (splice (fun l : Fin n => j ≤ l.val) ω η)) j (j+i) =
      seg (walk step η) j (j+i) := by
    apply seg_agree step (by omega)
    intro l hl _
    simp [splice,hl]
  simp only [contrast,process,he]

omit [Fintype Ω] in
theorem shift_shown (f : G → ℝ) (y : G → G) (z : G) (u : G → ℝ) (δ : ℝ)
    {j : ℕ} (hj : j ≤ n) (ω : Fin n → Ω) :
    shownAt (chosen step (contrast step f y z)) (fun l η => shiftTarget f y z u (walk step η l))
      δ (fun i => n - i) j ω ↔
      δ < |difference z (signal f (walk step ω n)) (sensor y z (walk step ω j)) -
           u (sensor y z (walk step ω j))| := by
  unfold shownAt chosen contrast process signal shiftTarget difference sensor shiftArg seg
  rw [Nat.add_sub_of_le hj]
  simp only [signal,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
  ring_nf

theorem short_lower (f : G → ℝ) (y : G → G) (z g u : G) (j i : ℕ) (hi : j+i ≤ n) :
    endpoint μ step i u *
      |difference (shiftArg z g) (signal f u) (y (shiftArg z g))| ≤
      (onPaths μ n).avg (fun ω => |contrast step f y z g j i ω|) := by
  let E := fun ω : Fin n → Ω => seg (walk step ω) j (j+i) = u
  have he : (onPaths μ n).prob E = endpoint μ step i u := by
    unfold E endpoint
    rw [onPaths_prob,block_law μ step (show j ≤ j+i by omega) hi (fun x => x = u),
      Nat.add_sub_cancel_left]
  rw [← he,mul_comm,PathMeasure.prob,← avg_scale]
  apply avg_mono
  intro ω
  by_cases h : E ω
  · have eq : seg (walk step ω) j (j+i) = u := h
    simp only [ind,h,ite_true,mul_one,difference,contrast,process,eq,le_refl]
  · simp only [ind,h,ite_false,mul_zero,abs_nonneg]

theorem shifted_of_moments (f : G → ℝ) {a C c θ : ℝ} {Y : Finset G} {m : ℕ}
    (H : Detection μ step (signal f) Y m a)
    (hC : 0 ≤ C) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (M : ∀ (n : ℕ) v, Moments (onPaths μ n) n (process step f v) 0
      (fun i => C * exp (-c * (i:ℝ)^θ))) :
    Shifted μ step (signal f) θ := by
  let y (h : G) := if hh : h ≠ 1 then (H.every h hh).choose else 1
  have hy (h : G) (hh : h ≠ 1) : y h ∈ Y ∧ ∃ i ≤ m, ∃ u,
      a ≤ endpoint μ step i u * |difference h (signal f u) (y h)| := by
    simp only [y,dite_eq_left hh,difference]
    exact (H.every h hh).choose_spec
  let r := fun i : ℕ => exp (-c * (i:ℝ)^θ)
  obtain ⟨k,δ,L,p,s,e,d,hδ,hp,hs,hm,hpar⟩ :=
    stretched_parameters_from (r := r) m H.pos (show 0 ≤ 4*C by positivity)
      zero_le_one hc hθ hθ1 (fun _ => by simp [r])
  have hk := (hpar 0).block
  let b := s * p / (64*k)
  have hb : 0 < b := by unfold b; positivity
  let K := 2 * exp (b * ((2*k:ℕ):ℝ)^θ)
  refine ⟨Y,y,δ,p/(32*k),b,K,fun h hh => (hy h hh).1,hδ,by positivity,hb,by unfold K; positivity,?_⟩
  intro z hz n u
  by_cases hn : 2*k ≤ n
  · have hM (g : G) : Moments (onPaths μ n) n (contrast step f y z g) 0
        (fun i => 4*C*r i) := by
      simp only [mul_assoc,r]
      exact (M n _).diff (M n _)
    have hshort (g : G) (j : ℕ) (hj : j+k ≤ n) :
        ∃ i ≤ k, a ≤ (onPaths μ n).avg (fun ω => |contrast step f y z g j i ω|) := by
      obtain ⟨i,hi,w,hw⟩ := (hy _ (shiftArg_ne hz g)).2
      exact ⟨i,hi.trans hm,hw.trans (short_lower μ step f y z g w j i (by omega))⟩
    have ht := adaptive_test μ step (contrast step f y z) hM (hpar n) hshort
      (contrast_splice step f y z) (shiftTarget f y z u)
    rw [onPaths_prob] at ht
    refine le_trans ((μ.iid (Fin n)).mono ?_) (ht.trans ?_)
    · intro ω h
      rw [count_eq_card]
      refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (lt_of_lt_of_le h (floor_mass hk hn hp))
      intro j hj
      obtain ⟨hstart,hshow⟩ := mem_filter.mp hj
      obtain ⟨hj,hhalf⟩ := starts_bound hstart
      have hj' : 1 ≤ j := by obtain ⟨i,_,rfl⟩ := mem_image.mp hstart; omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj',hhalf⟩,
        (shift_shown step f y z u δ (by omega : j ≤ n) ω).mp hshow⟩
    · have hK : 2 ≤ K := le_mul_of_one_le_right (by norm_num) (one_le_exp (by positivity))
      exact mul_le_mul hK (exp_le_exp.mpr (neg_le_neg (floor_decay hk hn hp hs θ)))
        (exp_pos _).le (by linarith)
  · refine le_trans ?_ (show 1 ≤ K * exp (-(b * (n:ℝ)^θ)) from ?_)
    · apply le_trans ((μ.iid (Fin n)).mono (C := fun _ => True) (by simp))
      simp [Overlap.Law.pr,Overlap.Law.total]
    · unfold K
      rw [mul_assoc, ← exp_add]
      have h := mul_le_mul_of_nonneg_left (rpow_le_rpow
        (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) ≤ ((2*k:ℕ):ℝ) by exact_mod_cast (le_of_not_ge hn)) hθ.le) hb.le
      linarith [one_le_exp (show 0 ≤ b * ((2*k:ℕ):ℝ)^θ + -(b * (n:ℝ)^θ) by linarith)]

/-- Conditional second-moment estimates for arbitrary finite power sums.
The first moment is left as a variable for applications at a single
coordinate, and can always be taken to be zero. -/
theorem power_moments (f : G → ℝ)
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hmem : ∀ x, Memℓp (signal f (step x)) r)
    (hmean : ∀ z, ∑ x, μ.w x * signal f (step x) z = 0)
    {A c θ : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hatom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => walk step ω i = z) ≤
      A * exp (-c * (i:ℝ)^θ)) :
    ∃ B d : ℝ, 0 ≤ B ∧ 0 < d ∧ ∀ (n : ℕ) (y : G) (a : ℝ),
      a ≤ expect μ (fun x => |signal f (step x) y|) →
      Moments (onPaths μ n) n (process step f y) a (fun i => B * exp (-d * (i:ℝ)^θ)) := by
  let p := max 1 r.toReal
  let q := ENNReal.ofReal (2*p)
  have hp : 1 ≤ p := le_max_left _ _
  have hp' : 0 < 2*p := by linarith
  have he : q.toReal = 2*p := ENNReal.toReal_ofReal hp'.le
  have hq : r ≤ q := (ENNReal.toReal_le_toReal hr ENNReal.ofReal_ne_top).mp
    (by rw [he]; linarith [show r.toReal ≤ p from le_max_right _ _])
  have hs (x : Ω) : Summable (fun z => |signal f (step x) z|^(2*p)) := by
    have hh := ((hmem x).of_exponent_ge hq).summable (show 0 < q.toReal by rwa [he])
    simpa only [Real.norm_eq_abs,he] using hh
  let E (x : Ω) := ∑' z, |signal f (step x) z|^(2*p)
  have he' (x : Ω) : 0 ≤ E x := tsum_nonneg (fun z => by positivity)
  have hC (x : Ω) (S : Finset G) :
      ∑ z ∈ S, |signal f (step x) z|^(2*p) ≤ ∑ t, E t :=
    ((hs x).sum_le_tsum S (fun z _ => by positivity)).trans
      (single_le_sum (f := E) (fun z _ => he' z) (mem_univ x))
  let C := ∑ t, E t
  have hC0 : 0 ≤ C := sum_nonneg (fun t _ => he' t)
  have hp0 : 0 < p := by linarith
  refine ⟨C^p⁻¹ * A^p⁻¹,c*p⁻¹,by positivity,by positivity,?_⟩
  intro n y a ha
  refine weighted_moments μ step f y hmean ha ?_
  intro j i hi
  have hh (z : G) : (μ.iid (Fin n)).pr (fun ω => seg (walk step ω) j (j+i) = z) ≤
       A * exp (-c * (i:ℝ)^θ) := by
    rw [block_law μ step (show j ≤ j+i by omega) hi.le (fun x => x = z),
      Nat.add_sub_cancel_left]
    exact hatom _ _
  have hx := variance_power μ step f y hp hC n j i (by positivity) hh
  have he : 0 ≤ (onPaths μ n).avg (fun ω => energy μ step f y (seg (walk step ω) j (j+i))) :=
    avg_nonneg _ (fun ω => sum_nonneg (fun x _ => mul_nonneg (μ.pos x) (sq_nonneg _)))
  have ht := rpow_le_rpow (rpow_nonneg he p) hx (inv_pos.mpr hp0).le
  rw [rpow_rpow_inv he hp0.ne', mul_rpow hC0 (by positivity),
    mul_rpow hA (by positivity), ← exp_mul] at ht
  rw [show -c * (i:ℝ)^θ * p⁻¹ = -(c*p⁻¹) * (i:ℝ)^θ by ring] at ht
  rwa [mul_assoc]

/-- Proposition 6 for every nonidentity shift. The only random walk
estimate assumed here concerns ordinary endpoint atoms. -/
theorem visibility_shifted (B : G → G → ℝ) (hB : HeatTransfer.RegularCocycle B)
    (hgen : PositiveStepsGenerate μ step)
    (hicc : ∀ h : G, h ≠ 1 → (Set.range fun g => g*h*g⁻¹).Infinite)
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hmem : ∀ x, Memℓp (B (step x)) r)
    (hmean : ∀ z, ∑ x, μ.w x * B (step x) z = 0)
    (hne : ∃ x y, 0 < μ.w x ∧ B (step x) y ≠ 0)
    {A c θ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hatom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => walk step ω i = z) ≤
      A * exp (-c * (i:ℝ)^θ)) : Shifted μ step B θ := by
  obtain ⟨Y,m,a,H⟩ := detection μ step B hB hgen hicc hr hmem hne
  obtain ⟨f,rfl⟩ := potential hB
  obtain ⟨C,d,hC,hd,hM⟩ := power_moments μ step f hr hmem hmean hA hc hatom
  exact shifted_of_moments μ step f H hC hd hθ hθ1 (fun n y => hM n y 0
    (sum_nonneg fun x _ => mul_nonneg (μ.pos x) (abs_nonneg _)))

end
end GroupBetti.MW.Visible
