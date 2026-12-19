-- group-betti/GroupBetti/FCMaximum.lean
import GroupBetti.FCDescent

/-! # FC descent by a finite maximum principle

This argument does not require the heat-kernel assumption. At a positive
maximum over one finite conjugacy class and all spatial coordinates, the
cocycle identity forces all steps of positive weight to preserve the
maximizer set. This set is finite, so inverses preserve it as well.
-/

open Filter Finset GroupBetti.MW.HeatTransfer
open scoped ENNReal Topology

noncomputable section
namespace GroupBetti.MW.FC

variable {G : Type*} [Group G]
variable {b : G → G → ℝ} {μ : StepMeasure G} {r : ℝ≥0∞}

/-- Zero-weight points of the finite law play no role. -/
def SupportGenerates (μ : StepMeasure G) : Prop :=
  Subgroup.closure {s | s ∈ μ.S ∧ 0 < μ.w s} = ⊤

private def action (s : G) (z : G × G) := (s⁻¹ * z.1 * s, s⁻¹ * z.2)

private theorem cancel (g : G) (z : G × G) :
    action g⁻¹ (action g z) = z := by
  apply Prod.ext <;> simp only [action] <;> group

private theorem all_preserve {E : Set (G × G)} (hf : E.Finite)
    (hgen : SupportGenerates μ)
    (hh : ∀ s ∈ μ.S, 0 < μ.w s → Set.MapsTo (action s) E E) :
    ∀ g : G, Set.MapsTo (action g) E E := by
  intro g
  have hg : g ∈ Subgroup.closure {s | s ∈ μ.S ∧ 0 < μ.w s} := by
    unfold SupportGenerates at hgen
    rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hh s hs.1 hs.2
  | one => intro z hz; simpa [action] using hz
  | mul s t _ _ hs ht =>
    intro z hz
    have eq : action (s * t) z = action t (action s z) := by
      apply Prod.ext <;> simp only [action] <;> group
    rw [eq]
    exact ht (hs hz)
  | inv s _ hs =>
    have hinj : Function.Injective (action s) :=
      (show Function.LeftInverse (action s⁻¹) (action s) from cancel s).injective
    have hb := (hf.injOn_iff_bijOn_of_mapsTo hs).mp hinj.injOn
    intro z hz
    obtain ⟨v,hv,rfl⟩ := hb.surjOn hz
    rwa [cancel]

private theorem finite_level (hr : 0 < r.toReal) (hm : ∀ g, Memℓp (b g) r)
    {h : G} (hf : h ∈ centre G) {c : ℝ} (hc : 0 < c) :
    {z : G × G | z.1 ∈ orbit h ∧ c ≤ b z.1 z.2}.Finite := by
  change (orbit h).Finite at hf
  let X (g : G) := {x | c ≤ b g x}
  have hx (g : G) : (X g).Finite := by
    have hsmall : ∀ᶠ x in cofinite, ‖b g x‖ ^ r.toReal < c ^ r.toReal :=
      ((hm g).summable hr).tendsto_cofinite_zero.eventually
        (gt_mem_nhds (Real.rpow_pos_of_pos hc _))
    rw [Filter.Eventually, Filter.mem_cofinite] at hsmall
    refine hsmall.subset ?_
    intro x h
    change c ≤ b g x at h
    exact not_lt.mpr (Real.rpow_le_rpow hc.le (h.trans (le_abs_self _)) hr.le)
  refine (hf.prod (hf.biUnion (t := X) fun g _ => hx g)).subset ?_
  rintro z ⟨hg, h⟩
  exact ⟨hg, Set.mem_biUnion hg (show z.2 ∈ X z.1 from h)⟩

private theorem maximum_nonpos (hr : 0 < r.toReal)
    (hgen : SupportGenerates μ) (hb : RegularCocycle b) (hh : Harmonic μ b)
    (hm : ∀ g, Memℓp (b g) r) (h : G) (hf : h ∈ centre G) (x : G) : b h x ≤ 0 := by
  by_contra! hpos
  let D := {z : G × G | z.1 ∈ orbit h ∧ b h x ≤ b z.1 z.2}
  have hD : D.Finite := finite_level hr hm hf hpos
  obtain ⟨⟨k,y⟩,⟨hk,hy⟩,hmax⟩ := Set.exists_max_image D (fun z => b z.1 z.2)
    hD ⟨(h,x), mem_orbit h, le_rfl⟩
  change b h x ≤ b k y at hy
  have htop : ∀ l ∈ orbit h, ∀ z, b l z ≤ b k y := by
    intro l hl z
    by_cases hz : b h x ≤ b l z
    · exact hmax (l,z) ⟨hl, hz⟩
    · exact (le_of_not_ge hz).trans hy
  let E := {z : G × G | z.1 ∈ orbit h ∧ b z.1 z.2 = b k y}
  have hE : E.Finite := hD.subset fun z hz => ⟨hz.1, hy.trans hz.2.ge⟩
  have hs : ∀ s ∈ μ.S, 0 < μ.w s → Set.MapsTo (action s) E E := by
    rintro s hs hp ⟨l,z⟩ ⟨hl,hz⟩
    change b l z = b k y at hz
    have hconj (u : G) : u⁻¹ * l * u ∈ orbit h := by
      simpa using conj_orbit hl u⁻¹
    have hbound : ∀ t ∈ μ.S, μ.w t * b (t⁻¹ * l * t) (t⁻¹ * z) ≤ μ.w t * b k y :=
      fun t ht => mul_le_mul_of_nonneg_left (htop _ (hconj t) _) (μ.pos t ht)
    have hsum : ∑ t ∈ μ.S, μ.w t * b (t⁻¹ * l * t) (t⁻¹ * z) =
        ∑ t ∈ μ.S, μ.w t * b k y := by
      rw [← diagonal hb hh, ← sum_mul, μ.mass, one_mul, hz]
    exact ⟨hconj s, mul_left_cancel₀ hp.ne' ((sum_eq_sum_iff_of_le hbound).mp hsum s hs)⟩
  have hstable (g : G) : action g (k,y) ∈ E :=
    all_preserve hE hgen hs g (show (k,y) ∈ E from ⟨hk, rfl⟩)
  have hG : (Set.univ : Set G).Finite := by
    refine (hE.image Prod.snd).subset ?_
    intro t _
    exact ⟨action (y * t⁻¹) (k,y), hstable _, by dsimp [action]; group⟩
  let _ : Finite G := Set.finite_univ_iff.mp hG
  have hunit : b 1 y = 0 := by
    have e := hb 1 1 y
    simpa using e
  have hpow (m : ℕ) : b (k ^ m) y = (m:ℝ) * b k y := by
    induction m with
    | zero => simp [hunit]
    | succ m ih =>
      have hkm : (k ^ m)⁻¹ * k * k ^ m = k := by
        rw [mul_assoc, (Commute.self_pow k m).eq, inv_mul_cancel_left]
      have hval : b ((k ^ m)⁻¹ * k * k ^ m) ((k ^ m)⁻¹ * y) = b k y :=
        (hstable (k ^ m)).2
      rw [hkm] at hval
      rw [pow_succ, hb, ih, hval, Nat.cast_succ, add_mul, one_mul]
  have hzero := hpow (orderOf k)
  rw [pow_orderOf_eq_one, hunit] at hzero
  exact (mul_pos (Nat.cast_pos.mpr (orderOf_pos k)) (hpos.trans_le hy)).ne hzero

/-- No diffuseness hypothesis is needed when the support generates. -/
theorem zero_on_centre_of_generates (hr : 0 < r.toReal)
    (hgen : SupportGenerates μ) (hb : RegularCocycle b) (hh : Harmonic μ b)
    (hm : ∀ g, Memℓp (b g) r) (h : G) (hf : h ∈ centre G) (x : G) : b h x = 0 := by
  have hneg : RegularCocycle (fun g z => -b g z) := by
    intro g l z
    simp only [hb g l z, neg_add]
  have hneg' : Harmonic μ (fun g z => -b g z) := by
    intro z
    simp only [mul_neg, sum_neg_distrib, hh z, neg_zero]
  have hl := maximum_nonpos hr hgen hneg hneg' (fun g => (hm g).neg) h hf x
  exact le_antisymm (maximum_nonpos hr hgen hb hh hm h hf x) (neg_nonpos.mp hl)

/-- FC descent for a harmonic cocycle and a generating probability law, valid
for every finite positive exponent. The quotient law sums step weights. -/
theorem descent_of_generates (hr : 0 < r.toReal)
    (hgen : SupportGenerates μ) (hb : RegularCocycle b) (hh : Harmonic μ b)
    (hm : ∀ g, Memℓp (b g) r) (hn : ∃ g x, b g x ≠ 0) :
    (centre G : Set G).Finite ∧ (∀ x : Q G, x ≠ 1 → (orbit x).Infinite) ∧
    RegularCocycle (down b) ∧ Harmonic (push μ (proj G)) (down b) ∧
    (∀ g, Memℓp (down b g) r) ∧ (∃ g x, down b g x ≠ 0) ∧
    (∀ g x, down b (proj G g) (proj G x) = b g x) := by
  have hz := zero_on_centre_of_generates hr hgen hb hh hm
  have hf := finite_of_zero hr hb hm hn hz
  refine ⟨hf, icc hf, down_cocycle hb hz, down_harmonic hb hh hz, down_mem hr hm, ?_,
    down_apply hb hz⟩
  obtain ⟨g, x, h⟩ := hn
  exact ⟨proj G g, proj G x, by rwa [down_apply hb hz]⟩

end GroupBetti.MW.FC
