-- group-betti/GroupBetti/FCDescent.lean
import GroupBetti.HeatTransfer
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Finiteness

/-! # Harmonic regular cocycles descend through the FC-centre

The law is arbitrary and can be nonsymmetric. The proof of vanishing
on the FC-centre uses the heat bound already needed for harmonic
replacement. Averaging the cocycle identity expresses each value as an
average of translates of conjugate values. Jensen iteration dominates
their powers by the heat flow of a summable function.
-/

open Filter Finset MW.HeatTransfer
open scoped ENNReal Topology

noncomputable section
namespace MW.FC

variable {G : Type*} [Group G]

def orbit (h : G) : Set G := Set.range fun g => g * h * g⁻¹

theorem mem_orbit (h : G) : h ∈ orbit h := ⟨1, by simp⟩

theorem conj_orbit {h k : G} (hk : k ∈ orbit h) (s : G) :
    s * k * s⁻¹ ∈ orbit h := by
  obtain ⟨g, rfl⟩ := hk
  exact ⟨s * g, by group⟩

/-- The subgroup of all elements with finite conjugacy class. -/
def centre (G : Type*) [Group G] : Subgroup G where
  carrier := {h | (orbit h).Finite}
  one_mem' := by
    refine (Set.finite_singleton (1 : G)).subset ?_
    rintro _ ⟨x, rfl⟩
    simp
  mul_mem' := by
    intro x y hx hy
    change (orbit x).Finite at hx
    change (orbit y).Finite at hy
    refine ((hx.prod hy).image (fun p : G × G => p.1 * p.2)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨(g * x * g⁻¹, g * y * g⁻¹), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, by dsimp; group⟩
  inv_mem' := by
    intro x hx
    change (orbit x).Finite at hx
    refine (hx.image (fun g => g⁻¹)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨g * x * g⁻¹, ⟨g, rfl⟩, by dsimp; group⟩

instance centre_normal : (centre G).Normal := by
  constructor
  intro h hh g
  change (orbit h).Finite at hh
  refine hh.subset ?_
  rintro _ ⟨k, rfl⟩
  exact conj_orbit (conj_orbit (mem_orbit h) g) k

abbrev Q (G : Type*) [Group G] := G ⧸ centre G

def proj (G : Type*) [Group G] : G →* Q G := QuotientGroup.mk' _

theorem onto : Function.Surjective (proj G) := QuotientGroup.mk_surjective

theorem icc (hf : (centre G : Set G).Finite) (x : Q G) (hx : x ≠ 1) :
    (orbit x).Infinite := by
  obtain ⟨g, rfl⟩ := onto x
  intro horb
  have hg : (orbit g).Finite := by
    apply Set.Finite.of_finite_fibers (proj G)
    · apply horb.subset
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨proj G s, by simp⟩
    · rintro _ ⟨s, -, rfl⟩
      refine (hf.image (fun z => s * z)).subset ?_
      rintro t ⟨-, ht⟩
      change proj G t = proj G s at ht
      exact ⟨s⁻¹ * t, QuotientGroup.eq.mp ht.symm, by simp⟩
  exact hx (QuotientGroup.eq_one_iff _ |>.mpr hg)

variable {b : G → G → ℝ} {μ : Law G} {r : ℝ≥0∞}

/-- Harmonicity on the diagonal action by conjugation and translation. -/
theorem diagonal (hb : Cocycle b) (hh : Harmonic μ b) (h x : G) :
    b h x = ∑ s ∈ μ.S, μ.w s * b (s⁻¹ * h * s) (s⁻¹ * x) := by
  have he (s : G) :
      b (s⁻¹ * h * s) (s⁻¹ * x) = b h x + b s (h⁻¹ * x) - b s x := by
    have hc := hb s (s⁻¹ * h * s) x
    rw [show s * (s⁻¹ * h * s) = h * s by group, hb] at hc
    linarith
  unfold Harmonic at hh
  simp only [he, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, μ.mass, one_mul, hh, add_zero, sub_zero]

/-- Every element with a finite conjugacy class is killed by a harmonic
regular cocycle, once the largest transition atom tends to zero. -/
theorem zero_on_centre (hr : 1 ≤ r.toReal) (hb : Cocycle b) (hh : Harmonic μ b)
    (hm : ∀ g, Memℓp (b g) r) {a : ℕ → ℝ}
    (hk : ∀ n x y, kernel μ n x y ≤ a n) (ha : Tendsto a atTop (𝓝 0))
    (h : G) (hfin : h ∈ centre G) (x : G) : b h x = 0 := by
  classical
  have hr0 : 0 < r.toReal := by linarith
  change (orbit h).Finite at hfin
  let f (z : G) := ∑ k ∈ hfin.toFinset, ‖b k z‖ ^ r.toReal
  have hf : Summable f := summable_sum fun k _ => (hm k).summable hr0
  have hf0 : ∀ z, 0 ≤ f z := fun z =>
    sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have bound (n : ℕ) (u : G) (hu : u ∈ orbit h) (z : G) :
      ‖b u z‖ ^ r.toReal ≤ ((P μ)^[n] f) z := by
    induction n generalizing u z with
    | zero =>
      exact single_le_sum (f := fun k => ‖b k z‖ ^ r.toReal)
        (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (hfin.mem_toFinset.mpr hu)
    | succ n ih =>
      rw [diagonal hb hh u z, Function.iterate_succ_apply']
      let v := fun s => b (s⁻¹ * u * s) (s⁻¹ * z)
      have hv : ‖∑ s ∈ μ.S, μ.w s * v s‖ ≤ ∑ s ∈ μ.S, μ.w s * ‖v s‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro s hs
        rw [norm_mul, Real.norm_of_nonneg (μ.pos s hs)]
      refine (Real.rpow_le_rpow (norm_nonneg _) hv hr0.le).trans ?_
      refine (Real.rpow_arith_mean_le_arith_mean_rpow μ.S μ.w (fun s => ‖v s‖)
        μ.pos μ.mass (fun _ _ => norm_nonneg _) hr).trans ?_
      refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (μ.pos s hs)
      exact ih _ (by simpa using conj_orbit hu s⁻¹) _
  have hz : ‖b h x‖ ^ r.toReal ≤ 0 := by
    have ht := ha.mul_const (∑' z, f z)
    rw [zero_mul] at ht
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n =>
      (bound n h (mem_orbit h) x).trans (mean_bound μ (hk n) hf hf0 x)
  exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hr0.ne').mp
    (le_antisymm hz (Real.rpow_nonneg (norm_nonneg _) _)))

theorem fixed_of_zero (hb : Cocycle b)
    (hz : ∀ h ∈ centre G, ∀ x, b h x = 0)
    {h : G} (hf : h ∈ centre G) (g x : G) : b g (h⁻¹ * x) = b g x := by
  have hh : g⁻¹ * h * g ∈ centre G := by
    simpa using (centre_normal (G := G)).conj_mem h hf g⁻¹
  have h0 := hb h g x
  rw [show h * g = g * (g⁻¹ * h * g) by group, hb, hz _ hh, hz _ hf,
    add_zero, zero_add] at h0
  exact h0.symm

theorem finite_of_zero (hr : 0 < r.toReal) (hb : Cocycle b)
    (hm : ∀ g, Memℓp (b g) r) (hn : ∃ g x, b g x ≠ 0)
    (hz : ∀ h ∈ centre G, ∀ x, b h x = 0) : (centre G : Set G).Finite := by
  obtain ⟨g, x, hx⟩ := hn
  have hpos := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) r.toReal
  have hh : ∀ᶠ y in cofinite, ‖b g y‖ ^ r.toReal < ‖b g x‖ ^ r.toReal :=
    ((hm g).summable hr).tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
  rw [Filter.Eventually, Filter.mem_cofinite] at hh
  have hinj : Function.Injective (fun y : G => y⁻¹ * x) := by
    intro i j h
    exact inv_injective (mul_right_cancel h)
  refine (hh.preimage hinj.injOn).subset ?_
  intro h hm
  change ¬ ‖b g (h⁻¹ * x)‖ ^ r.toReal < ‖b g x‖ ^ r.toReal
  rw [fixed_of_zero hb hz hm]
  exact lt_irrefl _

/-- A representative of a coset. -/
def rep (G : Type*) [Group G] : Q G → G := Function.surjInv (onto (G := G))

theorem proj_rep (x : Q G) : proj G (rep G x) = x := Function.surjInv_eq onto x

/-- The cocycle on the quotient uses the common fibre value, without rescaling. -/
def down (b : G → G → ℝ) (g x : Q G) := b (rep G g) (rep G x)

theorem down_apply (hb : Cocycle b) (hz : ∀ h ∈ centre G, ∀ x, b h x = 0)
    (g x : G) : down b (proj G g) (proj G x) = b g x := by
  unfold down
  have h1 : g⁻¹ * rep G (proj G g) ∈ centre G :=
    QuotientGroup.eq.mp (proj_rep (proj G g)).symm
  have h2 : x * (rep G (proj G x))⁻¹ ∈ centre G := by
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp (proj_rep (proj G x)).symm
  have e := hb g (g⁻¹ * rep G (proj G g)) (rep G (proj G x))
  rw [mul_inv_cancel_left, hz _ h1, add_zero] at e
  have f := fixed_of_zero hb hz h2 g x
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at f
  exact e.trans f

theorem down_cocycle (hb : Cocycle b) (hz : ∀ h ∈ centre G, ∀ x, b h x = 0) :
    Cocycle (down b) := by
  intro g h x
  obtain ⟨g, rfl⟩ := onto g
  obtain ⟨h, rfl⟩ := onto h
  obtain ⟨x, rfl⟩ := onto x
  rw [← map_mul, ← map_inv, ← map_mul, down_apply hb hz, down_apply hb hz,
    down_apply hb hz, hb]

theorem down_mem (hr : 0 < r.toReal) (hm : ∀ g, Memℓp (b g) r) (g : Q G) :
    Memℓp (down b g) r := by
  have hinj : Function.Injective (rep G) :=
    (show Function.LeftInverse (proj G) (rep G) from proj_rep).injective
  exact memℓp_gen (((hm (rep G g)).summable hr).comp_injective hinj)

variable {H : Type*}

def push (μ : Law G) (f : G → H) : Law H := by
  classical
  exact {
    S := μ.S.image f
    w := fun y => ∑ s ∈ μ.S with f s = y, μ.w s
    pos := fun _ _ => sum_nonneg fun s hs => μ.pos s (mem_filter.mp hs).1
    mass := (sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem f hs) μ.w).trans μ.mass
  }

omit [Group G] in
theorem push_sum (μ : Law G) (f : G → H) (u : H → ℝ) :
    ∑ y ∈ (push μ f).S, (push μ f).w y * u y = ∑ s ∈ μ.S, μ.w s * u (f s) := by
  classical
  unfold push
  dsimp only
  rw [← sum_fiberwise_of_maps_to (s := μ.S) (g := f) (t := μ.S.image f)
      (fun s hs => mem_image_of_mem f hs) (fun s => μ.w s * u (f s))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]

theorem down_harmonic (hb : Cocycle b) (hh : Harmonic μ b)
    (hz : ∀ h ∈ centre G, ∀ x, b h x = 0) :
    Harmonic (push μ (proj G)) (down b) := by
  intro x
  obtain ⟨x, rfl⟩ := onto x
  rw [push_sum μ _ (fun g => down b g (proj G x))]
  simp only [down_apply hb hz]
  exact hh x

/-- Full FC descent, with the original law pushed forward by summing
the weights in each fibre. -/
theorem descent (hr : 1 ≤ r.toReal) (hb : Cocycle b) (hh : Harmonic μ b)
    (hm : ∀ g, Memℓp (b g) r) (hn : ∃ g x, b g x ≠ 0)
    {a : ℕ → ℝ} (hk : ∀ n x y, kernel μ n x y ≤ a n)
    (ha : Tendsto a atTop (𝓝 0)) :
    (centre G : Set G).Finite ∧ (∀ x : Q G, x ≠ 1 → (orbit x).Infinite) ∧
    Cocycle (down b) ∧ Harmonic (push μ (proj G)) (down b) ∧
    (∀ g, Memℓp (down b g) r) ∧ (∃ g x, down b g x ≠ 0) ∧
    (∀ g x, down b (proj G g) (proj G x) = b g x) := by
  have hr0 : 0 < r.toReal := by linarith
  have hz := zero_on_centre hr hb hh hm hk ha
  have hf := finite_of_zero hr0 hb hm hn hz
  refine ⟨hf, icc hf, down_cocycle hb hz, down_harmonic hb hh hz, down_mem hr0 hm, ?_,
    down_apply hb hz⟩
  obtain ⟨g, x, h⟩ := hn
  exact ⟨proj G g, proj G x, by rwa [down_apply hb hz]⟩

/-- The probability operator intertwines pullback from the quotient. -/
theorem push_iterate [Group H] (μ : Law G) (f : G →* H) (u : H → ℝ) (n : ℕ) (x : G) :
    ((P (push μ f))^[n] u) (f x) = ((P μ)^[n] (u ∘ f)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', P, P,
      push_sum μ f (fun g => ((P (push μ f))^[n] u) (g⁻¹ * f x))]
    exact sum_congr rfl fun s _ => by rw [← map_inv, ← map_mul, ih]

/-- Passing to the quotient costs at most the size of one fibre in the
uniform transition bound. -/
theorem push_kernel (hf : (centre G : Set G).Finite) {a : ℕ → ℝ}
    (hk : ∀ n x y, kernel μ n x y ≤ a n) (n : ℕ) (x y : Q G) :
    kernel (push μ (proj G)) n x y ≤ a n * hf.toFinset.card := by
  classical
  obtain ⟨x, rfl⟩ := onto x
  obtain ⟨y, rfl⟩ := onto y
  let f (z : Q G) := if proj G y = z then (1:ℝ) else 0
  let E := hf.toFinset.image (fun g => y * g)
  have he (z : G) : z ∈ E ↔ proj G y = proj G z := by
    change z ∈ hf.toFinset.image _ ↔ _
    rw [mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      apply QuotientGroup.eq.mpr
      simpa using hf.mem_toFinset.mp hg
    · intro hg
      exact ⟨y⁻¹ * z, hf.mem_toFinset.mpr (QuotientGroup.eq.mp hg), by simp⟩
  have supp (z : G) (hz : z ∉ E) : (f ∘ proj G) z = 0 := by
    simp [f, mt (he z).mpr hz]
  have mass : (∑' z, (f ∘ proj G) z) = hf.toFinset.card := by
    rw [tsum_eq_sum supp]
    calc
      _ = ∑ _ ∈ E, (1:ℝ) := sum_congr rfl fun z hz => by simp [f, (he z).mp hz]
      _ = _ := by
        have hcard : E.card = hf.toFinset.card :=
          card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
        simp [hcard]
  have hu : ∀ z, 0 ≤ (f ∘ proj G) z := by
    intro z; simp [f]; split <;> norm_num
  have heq : kernel (push μ (proj G)) n (proj G x) (proj G y) =
      ((P (push μ (proj G)))^[n] f) (proj G x) := by
    unfold kernel f
    refine congrArg (fun u => ((P (push μ (proj G)))^[n] u) (proj G x)) ?_
    funext z
    by_cases h : proj G y = z <;> simp [h]
  rw [heq]
  rw [push_iterate]
  have ht := mean_bound μ (hk n) (summable_of_ne_finset_zero supp) hu x
  rwa [mass] at ht

/-- The actual composition of the heat-kernel hypothesis, harmonic
replacement, and FC descent with a quantitative bound on quotient atoms. -/
theorem from_reduced {p : ℝ≥0∞}
    (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hk : ∀ n x y, kernel μ n x y ≤ a n)
    (hs : Summable fun n => a n ^ (1 / p.toReal - 1 / r.toReal))
    (hb : Cocycle b) (hm : ∀ g, Memℓp (b g) p) (hn : ¬ AlmostInner p b) :
    ∃ hf : (centre G : Set G).Finite,
      (∀ x : Q G, x ≠ 1 → (orbit x).Infinite) ∧
      (∀ n x y, kernel (push μ (proj G)) n x y ≤ a n * hf.toFinset.card) ∧
      ∃ (v : G → ℝ) (c : Q G → Q G → ℝ), Memℓp v r ∧
        Cocycle c ∧ Harmonic (push μ (proj G)) c ∧
        (∀ g, Memℓp (c g) r) ∧ (∃ g x, c g x ≠ 0) ∧
        ∀ g x, c (proj G g) (proj G x) = b g x - (v x - v (g⁻¹ * x)) := by
  have hp0 : 0 < p.toReal := by linarith
  let t := 1 / p.toReal - 1 / r.toReal
  have ht : 0 < t := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hr)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hu := (Real.continuous_rpow_const (inv_nonneg.mpr ht.le)).continuousAt.tendsto.comp
      hs.tendsto_atTop_zero
    rw [Real.zero_rpow (inv_ne_zero ht.ne')] at hu
    exact hu.congr (fun i => Real.rpow_rpow_inv (ha i) ht.ne')
  obtain ⟨v,hv,he,hh,hmem,hne⟩ := harmonic_replacement μ hp hr ha hk hs hb hm hn
  obtain ⟨hf,hi,hc,hd,hm',ho,heq⟩ := descent (hp.trans hr.le) he hh hmem hne hk ha0
  exact ⟨hf,hi,push_kernel hf hk,v,down (center b v),hv,hc,hd,hm',ho,heq⟩

end MW.FC
