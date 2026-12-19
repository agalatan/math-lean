-- group-betti/GroupBetti/VRectangle.lean
import GroupBetti.VAlgebra

/-! # Rectangular Fourier truncation and the finite matrix identity
Independent cutoffs in the two coordinates allow successive Hilbert-space
approximations. They need not be nested or omit the identity. -/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Finset Fourier
open scoped Classical Topology lp InnerProductSpace

variable {ι : Type*} [Preorder ι]
variable {G : Type*} [Group G]
variable {u : ι → G} {g : G} {a : G → ℂ} {b : ι → G → ℂ}

private theorem negligible_rect (hu : Alternates u)
    (hoff : ∀ h l, h ≠ 1 → l ≠ 1 → (h,l) ≠ (g,g) →
      Tendsto (fun n => b n (pair (u n) h l)) atTop (𝓝 0)) (a : G → ℂ)
    (ha0 : a 1 = 0) (E F : Finset G) :
    Tendsto (fun n => ∑ p ∈ (E ×ˢ F).erase (g,g), term a (b n) (u n) g p) atTop (𝓝 0) := by
  have ht (p : G × G) (hp : p ∈ (E ×ˢ F).erase (g,g)) :
      Tendsto (fun n => term a (b n) (u n) g p) atTop (𝓝 0) := by
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    by_cases hh : p.1 = 1
    · simp [term,hh,ha0]
      exact tendsto_const_nhds
    by_cases hl : p.2 = 1
    · simp [term,hl,ha0]
      exact tendsto_const_nhds
    have hc := hoff _ _ hh hl hne
    have hc' := hc.const_mul (star (a p.1) * a p.2)
    rw [mul_zero] at hc'
    apply hc'.congr'
    filter_upwards [distinct (h:=p.1) (l:=p.2) hu hne] with n hn
    simp [term,hn]
  simpa using tendsto_finsetSum _ ht

theorem diagonal_rect (hu : Alternates u)
    (hoff : ∀ h l, h ≠ 1 → l ≠ 1 → (h,l) ≠ (g,g) →
      Tendsto (fun n => b n (pair (u n) h l)) atTop (𝓝 0)) (ha : a g ≠ 0)
    (ha0 : a 1 = 0)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ E F : Finset G, g ∈ E ∧ g ∈ F ∧
      ∀ᶠ n in atTop, ‖∑ p ∈ E ×ˢ F, term a (b n) (u n) g p‖ ≤ ε) :
    Tendsto (fun n => b n (pair (u n) g g)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := star (a g) * a g
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (mul_ne_zero (star_ne_zero.mpr ha) ha)
  have hd : 0 < ‖c‖ * ε / 2 := by positivity
  obtain ⟨E,F,hgE,hgF,hbound⟩ := ht _ hd
  filter_upwards [(Metric.tendsto_nhds.mp (negligible_rect hu hoff a ha0 E F)) _ hd,hbound] with n hn hbn
  rw [dist_zero_right] at hn
  have he : (g,g) ∈ E ×ˢ F := mem_product.mpr (And.intro hgE hgF)
  have heq : term a (b n) (u n) g (g,g) =
      (∑ p ∈ E ×ˢ F, term a (b n) (u n) g p) -
        ∑ p ∈ (E ×ˢ F).erase (g,g), term a (b n) (u n) g p :=
    eq_sub_iff_add_eq.mpr (add_sum_erase _ _ he)
  have h := (norm_sub_le _ _).trans_lt (add_lt_add_of_le_of_lt hbn hn)
  rw [← heq, term, ite_eq_left rfl, norm_mul] at h
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left (by convert h using 1; ring) hc.le

/-- Relative extraction with explicit analytic inputs. The hypotheses on b
are precisely the finite Bessel bounds, conjugation invariance, and the
truncated trace estimate. No rate of approximation is assumed. -/
theorem rectangle_extraction {K : Subgroup G} [K.Normal] {k : G} (hk : k ∈ K) (hk' : k ≠ 1)
    {t : ι → G} (ht : Separates t) (hu : ∀ n, u n = conj (t n) k)
    (hg : g ≠ 1) {C : ℝ} (ha : Energy a C) (hag : a g ≠ 0)
    (hb : ∀ n, Bessel (b n)) (hi : ∀ n, Invariant (b n) (pair (u n) g g))
    (ha0 : a 1 = 0)
    (htr : ∀ ε : ℝ, 0 < ε → ∃ E F : Finset G, g ∈ E ∧ g ∈ F ∧
      ∀ n, ‖∑ p ∈ E ×ˢ F, term a (b n) (u n) g p‖ ≤ ε) :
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
    (diagonal_rect hu₀ (fun _ _ hh hl hn => offdiag hu₀ hu₁ hg hh hl hn hb hi) hag ha0 (by
      intro ε hε
      obtain ⟨E,F,h1,h2,hb⟩ := htr ε hε
      exact ⟨E,F,h1,h2,Eventually.of_forall hb⟩))⟩
  have h := Subgroup.Normal.conj_mem (u n)⁻¹ (K.inv_mem (hu' n)) g
  simpa [pair,conj,mul_assoc] using K.mul_mem (hu' n) h


private theorem lhs_atom (u x y : G) (c d : ℂ) :
    atOne (lhs u * (c • lhs x) * lhs u⁻¹ * star (d • lhs y)) =
      c • (star d • e (Fourier.pair u x y)) := by
  rw [star_smul,lhs_star]
  change lhs u (c • lhs x (lhs u⁻¹ (star d • lhs y⁻¹ (e 1)))) = _
  rw [map_smul,map_smul,map_smul,map_smul,lhs_e,mul_one,lhs_e,lhs_e,lhs_e]
  simp only [Fourier.pair,Fourier.conj,mul_assoc]

/-- The finite sum is the trace pairing with the rectangular approximation
in the conjugate-linear argument. The order of the scalar factors matters
for the inner-product convention. -/
theorem rect_matrix (a : Op G) (v : V G) (u g : G) (E F : Finset G) :
    (∑ p ∈ E ×ˢ F, Fourier.term (vec a) v u g p) =
      inner ℂ (vec (translate u (trunc a E) * star (trunc a F)))
        (v - e (Fourier.pair u g g)) := by
  let w := v - e (Fourier.pair u g g)
  change _ = inner ℂ (atOne (translate u (trunc a E) * star (trunc a F))) w
  rw [sum_product,translate,trunc,trunc]
  erw [star_sum F (fun y => vec a y • lhs y),mul_sum E,sum_mul E,sum_mul E]
  simp only [map_sum,sum_inner]
  refine sum_congr rfl ?_
  intro x _
  erw [mul_sum,map_sum,sum_inner]
  refine sum_congr rfl ?_
  intro y _
  rw [lhs_atom,inner_smul_left,inner_smul_left]
  change _ = star (vec a x) * (star (star (vec a y)) *
    inner ℂ (e (Fourier.pair u x y)) w)
  rw [star_star,inner_e,← mul_assoc]
  simp only [w,lp.coeFn_sub,Pi.sub_apply,e_apply,Fourier.term]

end GroupBetti.MW.VN
