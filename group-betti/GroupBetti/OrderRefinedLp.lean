-- group-betti/GroupBetti/OrderRefinedLp.lean
import GroupBetti.OrderRefined
import GroupBetti.Volume

/-! # The real-p theorem with the improved return exponent
The retained law is specified by its equality on all group functions.
The final estimate is for every horizon, including nonmultiples of d. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap FC
open scoped Classical ENNReal
noncomputable section

variable {G Ω Ξ : Type*} [Group G] [Fintype Ω] [Fintype Ξ]
    {μ : Law Ω} {ν : Law Ξ} {X : Ω → G} {Y : Ξ → G}
    {d : ℕ} {a v : ℝ} {p : ℝ≥0∞}

/-- No generation or irreducibility hypothesis is needed on the retained law. -/
theorem Deleted.harmonic_gain (h : Deleted μ X ν Y d a) (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a < 1)
    {b : G → G → ℝ} (hp : 1 ≤ p.toReal)
    (hb : HeatTransfer.RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (hh : ∀ x, ∑ i, μ.w i * b (X i) x = 0)
    (hn : ∃ i x, 0 < μ.w i ∧ b (X i) x ≠ 0)
    (hv : 0 < v) (hgap : 2*(p.toReal-1)*v < (1-a)/d * log (1/kappa ν Y)) :
    FastOrder μ X v := by
  obtain ⟨f,rfl⟩ := potential hb
  obtain ⟨i,y,hi,hy⟩ := hn
  have hfirst : 0 < Visible.expect μ (fun x => |signal f (X x) y|) :=
    lt_of_lt_of_le (mul_pos hi (abs_pos.mpr hy)) (single_le_sum
      (f := fun x => μ.w x * |signal f (X x) y|)
      (fun z _ => mul_nonneg (μ.pos z) (abs_nonneg _)) (mem_univ i))
  let S := univ.image X ∪ univ.image Y
  let L (g : G) := ∑' x, ‖signal f g x‖ ^ p.toReal
  obtain ⟨g,_,hg⟩ := S.exists_max_image L
    ⟨X i,mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  have hL (s : G) (hs : s ∈ S) (E : Finset G) :
      ∑ z ∈ E, |signal f s z|^p.toReal ≤ L g := by
    apply le_trans _ (hg s hs)
    have hsum := ((hm s).summable (by linarith : 0 < p.toReal)).sum_le_tsum E
      (fun _ _ => rpow_nonneg (norm_nonneg _) _)
    simpa only [Real.norm_eq_abs,L] using hsum
  exact h.gain hd ha ha' hp (fun i => hL (X i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
    (fun j => hL (Y j) (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))) hh hfirst hv hgap

/-- Strengthened exponent for all real p, including p=1. -/
theorem refined_period [DecidableEq G] {Ξ' : Type*} [Fintype Ξ'] {ρ : Law Ξ'}
    {Z : Ξ' → Q G} (h : HasLpClass G p) (hp : 1 ≤ p.toReal) (hg : Generates μ X)
    (he : Burnside.Expands (HeatTransfer.symmetric (HeatTransfer.push μ X)))
    (hdel : Deleted μ (proj G ∘ X) ρ Z d a) (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a < 1) (hv : 0 < v)
    (hgap : 2*(p.toReal-1)*v < (1-a)/d * log (1/kappa ρ Z)) :
    FastOrder μ (proj G ∘ X) v ∧ FastOrder μ X v := by
  let M := (1-a)/d * log (1/kappa ρ Z)
  have hh : p.toReal < M/(2*v)+1 := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)]
    unfold M
    linarith
  obtain ⟨r,hpr,hr⟩ := exists_between hh
  let q := ENNReal.ofReal r
  have hq : q.toReal = r := ENNReal.toReal_ofReal (by linarith)
  have hqr : p.toReal < q.toReal := by rwa [hq]
  obtain ⟨b,hb,hm,hn⟩ := h
  have hvol := fast_of_symmetric _ (HeatTransfer.expGrowth_of_expands he).fast
  obtain ⟨z,_,hc,hha,hc',hn'⟩ := HeatTransfer.harmonic_replacement_of_growth _
    (HeatTransfer.push_pos μ X) hvol hp hqr hb hm hn
  let F := HeatTransfer.center b z
  obtain ⟨_,_,hd',_,hd'',_,he'⟩ := descent_of_generates (by linarith : 0 < q.toReal)
    hg.closure hc hha hc' hn'
  have hh' (u : Q G) : ∑ i, μ.w i * down F ((proj G ∘ X) i) u = 0 := by
    obtain ⟨x,rfl⟩ := FC.onto u
    simp only [Function.comp_apply,F,he']
    exact (HeatTransfer.push_harmonic μ X F).mp hha x
  obtain ⟨i,x,hi,hx⟩ := hg.detect hc hn'
  have hn'' : down F ((proj G ∘ X) i) (proj G x) ≠ 0 := by
    simpa only [F,Function.comp_apply,he']
  have hrate : 2*(q.toReal-1)*v < M := by
    rw [hq]
    have H := (lt_div_iff₀ (by positivity : 0 < 2*v)).mp
      (show r - 1 < M/(2*v) by linarith)
    linarith
  have h' := hdel.harmonic_gain hd ha ha' (hp.trans hqr.le)
    hd' hd'' hh' ⟨i,proj G x,hi,hn''⟩ hv hrate
  exact ⟨h',FastOrder.upstairs (X:=X) (proj G) h'⟩

end
end GroupBetti.MW.Order
