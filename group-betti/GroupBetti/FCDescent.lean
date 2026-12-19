-- group-betti/GroupBetti/FCDescent.lean
import GroupBetti.HeatTransfer
import GroupBetti.Statement.Groups
import Mathlib.GroupTheory.Finiteness

/-! # Descent of regular cocycles through the FC-centre

The diagonal identity is used by the finite maximum principle in FCMaximum.
Vanishing on the FC-centre makes the cocycle descend in both variables,
and the projected step law preserves harmonicity.
-/

open Filter Finset GroupBetti.MW.HeatTransfer
open scoped ENNReal Topology

noncomputable section
namespace GroupBetti.MW.FC

variable {G : Type*} [Group G]

/-- The explicit conjugation orbit agrees with Mathlib's conjugacy class. -/
theorem orbit_eq_conjugatesOf (h : G) : orbit h = conjugatesOf h :=
  Set.ext fun k => (isConj_iff (a := h) (b := k)).symm

/-- Membership in the FC-centre in terms of Mathlib's conjugacy class. -/
theorem mem_centre_iff (h : G) : h ∈ centre G ↔ (conjugatesOf h).Finite := by
  change (orbit h).Finite ↔ (conjugatesOf h).Finite
  rw [orbit_eq_conjugatesOf]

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

variable {b : G → G → ℝ} {μ : StepMeasure G} {r : ℝ≥0∞}

/-- Harmonicity on the diagonal action by conjugation and translation. -/
theorem diagonal (hb : RegularCocycle b) (hh : Harmonic μ b) (h x : G) :
    b h x = ∑ s ∈ μ.S, μ.w s * b (s⁻¹ * h * s) (s⁻¹ * x) := by
  have he (s : G) :
      b (s⁻¹ * h * s) (s⁻¹ * x) = b h x + b s (h⁻¹ * x) - b s x := by
    have hc := hb s (s⁻¹ * h * s) x
    rw [show s * (s⁻¹ * h * s) = h * s by group, hb] at hc
    linarith
  unfold Harmonic at hh
  simp only [he, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, μ.mass, one_mul, hh, add_zero, sub_zero]

theorem fixed_of_zero (hb : RegularCocycle b)
    (hz : ∀ h ∈ centre G, ∀ x, b h x = 0)
    {h : G} (hf : h ∈ centre G) (g x : G) : b g (h⁻¹ * x) = b g x := by
  have hh : g⁻¹ * h * g ∈ centre G := by
    simpa using (centre_normal (G := G)).conj_mem h hf g⁻¹
  have h0 := hb h g x
  rw [show h * g = g * (g⁻¹ * h * g) by group, hb, hz _ hh, hz _ hf,
    add_zero, zero_add] at h0
  exact h0.symm

theorem finite_of_zero (hr : 0 < r.toReal) (hb : RegularCocycle b)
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

theorem down_apply (hb : RegularCocycle b) (hz : ∀ h ∈ centre G, ∀ x, b h x = 0)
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

theorem down_cocycle (hb : RegularCocycle b) (hz : ∀ h ∈ centre G, ∀ x, b h x = 0) :
    RegularCocycle (down b) := by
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

def push (μ : StepMeasure G) (f : G → H) : StepMeasure H := by
  classical
  exact {
    S := μ.S.image f
    w := fun y => ∑ s ∈ μ.S with f s = y, μ.w s
    pos := fun _ _ => sum_nonneg fun s hs => μ.pos s (mem_filter.mp hs).1
    mass := (sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem f hs) μ.w).trans μ.mass
  }

omit [Group G] in
theorem push_sum (μ : StepMeasure G) (f : G → H) (u : H → ℝ) :
    ∑ y ∈ (push μ f).S, (push μ f).w y * u y = ∑ s ∈ μ.S, μ.w s * u (f s) := by
  classical
  unfold push
  dsimp only
  rw [← sum_fiberwise_of_maps_to (s := μ.S) (g := f) (t := μ.S.image f)
      (fun s hs => mem_image_of_mem f hs) (fun s => μ.w s * u (f s))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]

theorem down_harmonic (hb : RegularCocycle b) (hh : Harmonic μ b)
    (hz : ∀ h ∈ centre G, ∀ x, b h x = 0) :
    Harmonic (push μ (proj G)) (down b) := by
  intro x
  obtain ⟨x, rfl⟩ := onto x
  rw [push_sum μ _ (fun g => down b g (proj G x))]
  simp only [down_apply hb hz]
  exact hh x

end GroupBetti.MW.FC
