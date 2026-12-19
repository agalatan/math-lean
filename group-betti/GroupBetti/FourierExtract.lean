-- group-betti/GroupBetti/FourierExtract.lean
import GroupBetti.FourierLimit

/-! # Extraction of an individual group Fourier coefficient
The product b* u a u⁻¹ is computed by its convergent coefficient series.
Each coefficient is controlled by one term plus a uniform error bounded
using the Bessel estimate for b away from its distinguished coordinate. -/
namespace GroupBetti.MW.Fourier
open Filter Finset
open scoped Classical Topology
noncomputable section

variable {ι : Type*} [Preorder ι]
variable {G : Type*} [Group G]
variable {u : ι → G} {g h l : G} {a : G → ℂ} {b : ι → G → ℂ}

/-- Finite upper bounds for the squared Fourier norm. -/
def Energy (a : G → ℂ) (C : ℝ) : Prop :=
  ∀ E : Finset G, ∑ z ∈ E, ‖a z‖ ^ 2 ≤ C

def product (a b : G → ℂ) (u x : G) : ℂ :=
  ∑' h, star (b (pair u h x)) * a h

theorem injective (u x : G) : Function.Injective (fun h => pair u h x) := by
  intro i j h
  exact mul_left_cancel (mul_right_cancel (mul_right_cancel
    (show u*i*u⁻¹*x⁻¹ = u*j*u⁻¹*x⁻¹ from h)))

theorem mass {c : G → ℂ} (hb : Bessel c) (u x : G) (E : Finset G) :
    ∑ h ∈ E, ‖c (pair u h x)‖^2 ≤ 1 := by
  have he := hb (E.image (fun h => pair u h x))
  rw [sum_image (injective u x).injOn] at he
  exact he

theorem product_hasSum {c : G → ℂ} {C : ℝ} (ha : Energy a C)
    (hb : Bessel c) (u x : G) :
    HasSum (fun h => star (c (pair u h x)) * a h) (product a c u x) := by
  apply Summable.hasSum
  apply Summable.of_norm
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c:=Real.sqrt 1 * Real.sqrt C) ?_
  intro E
  simp only [norm_mul,norm_star]
  apply (Real.sum_mul_le_sqrt_mul_sqrt E (fun h => ‖c (pair u h x)‖) (fun h => ‖a h‖)).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (mass hb u x E)) (Real.sqrt_le_sqrt (ha E))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem product_bound {c : G → ℂ} {C : ℝ} (ha : Energy a C)
    (hb : Bessel c) (u x q : G) :
    ‖product a c u x - star (c (pair u q x)) * a q‖ ≤
      Real.sqrt (1 - ‖c (pair u q x)‖^2) * Real.sqrt C := by
  let f (h : G) := star (c (pair u h x)) * a h
  have hs : Tendsto (fun E : Finset G => ∑ h ∈ E, f h) atTop (𝓝 (product a c u x)) :=
    product_hasSum ha hb u x
  apply le_of_tendsto ((hs.sub_const (f q)).norm)
  filter_upwards [eventually_ge_atTop ({q} : Finset G)] with E hE
  have hq : q ∈ E := hE (mem_singleton_self q)
  rw [← sum_erase_eq_sub hq]
  apply (norm_sum_le _ _).trans
  simp only [f,norm_mul,norm_star]
  apply (Real.sum_mul_le_sqrt_mul_sqrt (E.erase q)
    (fun h => ‖c (pair u h x)‖) (fun h => ‖a h‖)).trans
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt (ha _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [sum_erase_eq_sub hq]
  exact sub_le_sub (mass hb u x E) le_rfl

/-- The unique coefficient matching the point mass at w. -/
def matching (u g x : G) := g * conj u⁻¹ (g⁻¹ * x)

theorem matching_pair (u g x : G) : pair u (matching u g x) x = pair u g g := by
  unfold matching pair conj
  group

theorem matching_limit {C : ℝ} (ha : Energy a C) (hv : Alternates (fun n => (u n)⁻¹))
    (x : G) :
    Tendsto (fun n => a (matching (u n) g x)) atTop (𝓝 (if x = g then a g else 0)) := by
  by_cases e : x = g
  · subst x
    simp [matching,conj]
    exact tendsto_const_nhds
  rw [ite_eq_right e]
  have hs : Summable (fun z => ‖a z‖^2) := summable_of_sum_le (fun z => sq_nonneg _) ha
  have ht : Tendsto (fun n => matching (u n) g x) atTop cofinite := by
    intro S hS
    have hfin : Sᶜ.Finite := hS
    have he : ∀ᶠ n in atTop, ∀ z ∈ hfin.toFinset, matching (u n) g x ≠ z := by
      refine (Finset.eventually_all _).mpr ?_
      intro z _
      filter_upwards [hv.escape (show g⁻¹*x ≠ 1 from mt inv_mul_eq_one.mp (Ne.symm e))
        (g⁻¹*z)] with n hn
      exact fun he => hn (by rw [← he]; simp [matching])
    change ∀ᶠ n in atTop, matching (u n) g x ∈ S
    filter_upwards [he] with n hn
    by_contra hn'
    exact hn _ (hfin.mem_toFinset.mpr hn') rfl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (hs.tendsto_cofinite_zero.comp ht).sqrt

theorem product_limit {C : ℝ} (ha : Energy a C)
    (hv : Alternates (fun n => (u n)⁻¹)) (hb : ∀ n, Bessel (b n))
    (hd : Tendsto (fun n => b n (pair (u n) g g)) atTop (𝓝 1)) (x : G) :
    Tendsto (fun n => product a (b n) (u n) x) atTop (𝓝 (if x = g then a g else 0)) := by
  let f (n : ι) := star (b n (pair (u n) g g)) * a (matching (u n) g x)
  have he : Tendsto f atTop (𝓝 (if x = g then a g else 0)) := by
    simpa [f] using hd.star.mul (matching_limit (g:=g) ha hv x)
  have ht : Tendsto (fun n => product a (b n) (u n) x - f n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hd.norm.pow 2)).sqrt.mul_const (Real.sqrt C)
    simp only [norm_one,one_pow,sub_self,Real.sqrt_zero,zero_mul] at hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => norm_nonneg _) ?_
    intro n
    have H := product_bound ha (hb n) (u n) x (matching (u n) g x)
    rw [matching_pair] at H
    exact H
  simpa only [sub_add_cancel,zero_add] using ht.add he

/-- Relative extraction with explicit analytic inputs. The hypotheses on b
are precisely the finite Bessel bounds, conjugation invariance, and the
truncated trace estimate. No rate of approximation is assumed. -/
theorem relative_extraction {K : Subgroup G} [K.Normal] {k : G} (hk : k ∈ K) (hk' : k ≠ 1)
    {t : ι → G} (ht : Separates t) (hu : ∀ n, u n = conj (t n) k)
    (hg : g ≠ 1) {C : ℝ} (ha : Energy a C) (hag : a g ≠ 0)
    (hb : ∀ n, Bessel (b n)) (hi : ∀ n, Invariant (b n) (pair (u n) g g))
    (htr : Truncation u g a b) :
    (∀ n, u n ∈ K ∧ pair (u n) g g ∈ K) ∧
    ∀ x, Tendsto (fun n => product a (b n) (u n) x) atTop
      (𝓝 (if x = g then a g else 0)) := by
  have hu' (n : ι) : u n ∈ K := by
    rw [hu]
    exact Subgroup.Normal.conj_mem k hk (t n)
  have hu₀ : Alternates u := by rw [funext hu]; exact ht.alternates hk'
  have hu₁ : Alternates (fun n => (u n)⁻¹) := by
    simpa [hu,conj,mul_assoc] using ht.alternates (inv_ne_one.mpr hk')
  refine ⟨fun n => ⟨hu' n, ?_⟩, product_limit ha hu₁ hb
    (diagonal hu₀ hu₁ hg hb hi hag htr)⟩
  have h := Subgroup.Normal.conj_mem (u n)⁻¹ (K.inv_mem (hu' n)) g
  simpa [pair,conj,mul_assoc] using K.mul_mem (hu' n) h

end
end GroupBetti.MW.Fourier
