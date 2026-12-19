-- group-betti/GroupBetti/FourierTruncate.lean
import GroupBetti.FourierExtract

/-! # From pointwise trace orthogonality to simultaneous Fourier truncation
We use a finite matrix estimate for a contractive multiplier. This implies
Bessel and the coefficient bound for the product. The trace limit below
is pointwise in the substituting element, with no uniformity hypothesis. -/

namespace GroupBetti.MW.Fourier
open Filter Finset
open scoped Classical Topology
noncomputable section

variable {G : Type*} [Group G]
variable {a b : G → ℂ} {C : ℝ}

def delta (w : G) : G → ℂ := fun z => if z = w then 1 else 0
def energy (a : G → ℂ) (E : Finset G) := ∑ x ∈ E, ‖a x‖^2

/-- Finite compressions of multiplication by b* are contractive. -/
def Contract (b : G → ℂ) : Prop :=
  ∀ (u : G) (a : G → ℂ) (E F : Finset G),
    ∑ x ∈ F, ‖∑ h ∈ E, star (b (pair u h x)) * a h‖^2 ≤ energy a E

theorem Contract.bessel (hb : Contract b) : Bessel b := by
  intro F
  have he := hb 1 (fun _ => 1) {1} (F.image Inv.inv)
  rw [sum_image inv_injective.injOn] at he
  simpa [energy,pair,conj] using he

theorem Contract.product (hb : Contract b) (ha : Energy a C) (u : G) :
    Energy (Fourier.product a b u) C := by
  intro F
  have ht (x : G) : Tendsto (fun E : Finset G =>
      ‖∑ h ∈ E, star (b (pair u h x)) * a h‖^2) atTop
      (𝓝 (‖Fourier.product a b u x‖^2)) := by
    have hh : Tendsto (fun E : Finset G =>
        ∑ h ∈ E, star (b (pair u h x)) * a h) atTop (𝓝 (Fourier.product a b u x)) :=
      product_hasSum ha hb.bessel u x
    exact hh.norm.pow 2
  exact le_of_tendsto (tendsto_finsetSum F (fun x _ => ht x))
    (Eventually.of_forall (fun E => (hb u a E F).trans (ha E)))

theorem delta_contract (w : G) : Contract (delta w) := by
  intro u a E F
  let f (x : G) := conj u⁻¹ (w*x)
  have he (h x : G) : pair u h x = w ↔ h = f x := by
    unfold pair f conj
    constructor
    · intro hh
      rw [← hh]
      group
    · rintro rfl
      group
  have hf : Function.Injective f := by
    intro x y heq
    unfold f conj at heq
    exact mul_left_cancel (mul_left_cancel (mul_right_cancel heq))
  have hi (x : G) : (∑ h ∈ E, star (delta w (pair u h x)) * a h) =
      if f x ∈ E then a (f x) else 0 := by
    simp [delta,he,ite_mul]
  simp only [hi, apply_ite Norm.norm,norm_zero,ite_pow,show (0:ℝ)^2=0 by norm_num]
  rw [← sum_filter]
  have hs : (F.filter (fun x => f x ∈ E)).image f ⊆ E := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun h => ‖a h‖^2) hs
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image hf.injOn] at h
  exact h

def matrix (a b : G → ℂ) (u : G) (E F : Finset G) : ℂ :=
  ∑ p ∈ E ×ˢ F, star (a p.1) * a p.2 * b (pair u p.1 p.2)

theorem Contract.matrix (hb : Contract b) (a : G → ℂ) (u : G) (E F : Finset G) :
    ‖Fourier.matrix a b u E F‖ ≤ Real.sqrt (energy a E) * Real.sqrt (energy a F) := by
  let v (x : G) := ∑ h ∈ E, star (b (pair u h x)) * a h
  have he : Fourier.matrix a b u E F = ∑ x ∈ F, star (v x) * a x := by
    rw [Fourier.matrix,sum_product,sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [v,star_sum,star_mul,star_star,sum_mul]
    apply sum_congr rfl
    intro h _
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_star]
  apply (Real.sum_mul_le_sqrt_mul_sqrt F (fun x => ‖v x‖) (fun x => ‖a x‖)).trans
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hb u a E F)) (Real.sqrt_nonneg _)

def traceErr (a b : G → ℂ) (u w : G) (E F : Finset G) :=
  matrix a b u E F - matrix a (delta w) u E F

theorem trace_bound (hb : Contract b) (a : G → ℂ) (u w : G) (E F : Finset G) :
    ‖traceErr a b u w E F‖ ≤ 2 * (Real.sqrt (energy a E) * Real.sqrt (energy a F)) := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb.matrix a u E F) ((delta_contract w).matrix a u E F))

theorem matrix_split (a b : G → ℂ) (u : G) {E F : Finset G} (h : E ⊆ F) :
    matrix a b u F F - matrix a b u E E =
      matrix a b u (F \ E) F + matrix a b u E (F \ E) := by
  simp only [matrix,sum_product,sum_sdiff_eq_sub h,sum_sub_distrib]
  ring

theorem trace_split (a b : G → ℂ) (u w : G) {E F : Finset G} (h : E ⊆ F) :
    traceErr a b u w F F - traceErr a b u w E E =
      traceErr a b u w (F \ E) F + traceErr a b u w E (F \ E) := by
  unfold traceErr
  rw [sub_sub_sub_comm,matrix_split _ _ _ h,matrix_split _ _ _ h]
  ring

theorem trace_sum (a b : G → ℂ) (u g : G) (E : Finset G) :
    (∑ p ∈ E ×ˢ E, term a b u g p) = traceErr a b u (pair u g g) E E := by
  simp only [traceErr,matrix,delta,term,mul_sub,sum_sub_distrib]

private theorem trace_erase {a : G → ℂ} (ha : a 1 = 0) (b : G → ℂ) (u g : G) (E : Finset G) :
    (∑ p ∈ E.erase 1 ×ˢ E.erase 1, term a b u g p) = traceErr a b u (pair u g g) E E := by
  rw [← trace_sum]
  apply sum_subset (product_subset_product (erase_subset _ _) (erase_subset _ _))
  intro p hp hnp
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  by_cases h : p.1 = 1
  · simp [term,h,ha]
  by_cases k : p.2 = 1
  · simp [term,k,ha]
  exact (hnp (mem_product.mpr ⟨mem_erase.mpr ⟨h,hl⟩,mem_erase.mpr ⟨k,hr⟩⟩)).elim

/-- Pointwise trace orthogonality in the finite-section formulation.
The truncations tend to the trace identity for each fixed b,u,w. -/
def Orthogonal (a b : G → ℂ) (u w : G) : Prop :=
  Tendsto (fun F => traceErr a b u w F F) atTop (𝓝 0)

theorem Orthogonal.bound (hb : Contract b) {u w : G} (ho : Orthogonal a b u w)
    (ha : Energy a C) (E : Finset G) :
    ‖traceErr a b u w E E‖ ≤ 4 * (Real.sqrt ((∑' x, ‖a x‖^2) - energy a E) * Real.sqrt C) := by
  have hs : Summable (fun z => ‖a z‖^2) := summable_of_sum_le (fun z => sq_nonneg _) ha
  have ht := (ho.sub_const (traceErr a b u w E E)).norm
  rw [zero_sub,norm_neg] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop E] with F hF
  rw [trace_split _ _ _ _ hF]
  have h : energy a (F \ E) ≤ (∑' x, ‖a x‖^2) - energy a E := by
    unfold energy
    rw [sum_sdiff_eq_sub hF]
    exact sub_le_sub (hs.sum_le_tsum F (fun _ _ => sq_nonneg _)) le_rfl
  have he := (norm_add_le _ _).trans (add_le_add
    (trace_bound hb a u w (F \ E) F) (trace_bound hb a u w E (F \ E)))
  refine he.trans ?_
  have h₁ := mul_le_mul (Real.sqrt_le_sqrt h) (Real.sqrt_le_sqrt (ha F))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ := mul_le_mul (Real.sqrt_le_sqrt (ha E)) (Real.sqrt_le_sqrt h)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold energy at *
  linarith

theorem uniform_truncation {u : ℕ → G} {g : G} {b : ℕ → G → ℂ}
    (hg : g ≠ 1) (ha : Energy a C) (h0 : a 1 = 0)
    (hb : ∀ n, Contract (b n)) (ho : ∀ n, Orthogonal a (b n) (u n) (pair (u n) g g)) :
    Truncation u g a b := by
  intro ε hε
  have hs : Summable (fun z => ‖a z‖^2) := summable_of_sum_le (fun z => sq_nonneg _) ha
  let L := ∑' x, ‖a x‖^2
  have hm : Tendsto (energy a) atTop (𝓝 L) := hs.hasSum
  have ht := (((tendsto_const_nhds (x:=L)).sub hm).sqrt.mul_const (Real.sqrt C)).const_mul 4
  simp only [sub_self,Real.sqrt_zero,zero_mul,mul_zero] at ht
  obtain ⟨E,hE,hgE⟩ := ((ht.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop ({g} : Finset G))).exists
  refine ⟨E.erase 1, mem_erase.mpr ⟨hg,hgE (mem_singleton_self _)⟩,notMem_erase _ _,fun n => ?_⟩
  rw [trace_erase h0]
  exact ((ho n).bound (hb n) ha E).trans (le_of_lt hE)

end
end GroupBetti.MW.Fourier
