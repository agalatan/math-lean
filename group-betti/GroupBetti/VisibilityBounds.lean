-- group-betti/GroupBetti/VisibilityBounds.lean
import GroupBetti.HarmonicReplacement
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Visibility and conjugation probabilities in the FC quotient

The unshifted and shifted tests share all constants and a common finite
set of sensor labels. A sensor only uses the current prefix product. We
count all indices in the first half, including repetitions of a location.
-/

noncomputable section
namespace GroupBetti.MW
open Real Overlap FC Finset MeasureTheory
open scoped ENNReal Classical

namespace Visible
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Overlap.Law Ω}
    {step : Ω → G} {B : G → G → ℝ} {θ : ℝ}

/-- The symbol none is the unshifted case. -/
def channel (z : Option G) (v : G → ℝ) : G → ℝ :=
  match z with
  | none => v
  | some h => difference h v

def miss (μ : Overlap.Law Ω) (step : Ω → G) (B : G → G → ℝ)
    (z : Option G) (y : G → G) (δ ρ : ℝ) (n : ℕ) (u : G → ℝ) : ℝ :=
  (μ.iid (Fin n)).pr (fun ω =>
    (((Icc 1 (n/2)).filter (fun j =>
      δ < |channel z (B (walk step ω n)) (walk step ω j * y (walk step ω j)) -
        u (walk step ω j * y (walk step ω j))|)).card : ℝ) < ρ * n)

def UniformTests (μ : Overlap.Law Ω) (step : Ω → G) (B : G → G → ℝ) (θ : ℝ) : Prop :=
  ∃ (Y : Finset G) (y : Option G → G → G) (δ ρ c C : ℝ),
    (∀ z, z ≠ some 1 → ∀ g, y z g ∈ Y) ∧ (∀ g, y none g = y none 1) ∧
    0 < δ ∧ 0 < ρ ∧ 0 < c ∧ 0 < C ∧
    ∀ z, z ≠ some 1 → ∀ n : ℕ, ∀ u : G → ℝ,
      miss μ step B z (y z) δ ρ n u ≤ C * exp (-(c * (n:ℝ)^θ))

private theorem weaken {z : Option G} {y : G → G} {n : ℕ} {u : G → ℝ}
    {δ ρ c C δ' ρ' c' C' : ℝ}
    (hδ : δ ≤ δ') (hρ : ρ ≤ ρ') (hc : c ≤ c') (hC : C' ≤ C) (h0 : 0 < C')
    (h : miss μ step B z y δ' ρ' n u ≤ C' * exp (-(c' * (n:ℝ)^θ))) :
    miss μ step B z y δ ρ n u ≤ C * exp (-(c * (n:ℝ)^θ)) := by
  refine le_trans ?_ (h.trans (mul_le_mul hC (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity)))) (exp_pos _).le (h0.le.trans hC)))
  apply Overlap.Law.mono
  intro ω hω
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_))
    (hω.trans_le (mul_le_mul_of_nonneg_right hρ (by positivity)))
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hδ.trans_lt (mem_filter.mp hj).2⟩

theorem uniform_visible (hB : HeatTransfer.RegularCocycle B)
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hmem : ∀ x, Memℓp (B (step x)) r)
    (hmean : ∀ z, ∑ x, μ.w x * B (step x) z = 0)
    (hne : ∃ x y, 0 < μ.w x ∧ B (step x) y ≠ 0)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : OrdinaryDecay μ step θ)
    (hs : Shifted μ step B θ) : UniformTests μ step B θ := by
  obtain ⟨A,t,hA,ht,hatom⟩ := ha
  obtain ⟨Y,y,δ,ρ,c,C,hy,hδ,hρ,hc,hC,h⟩ := hs
  obtain ⟨v,d,w,b,K,hd,hw,hb,hK,hv⟩ :=
    visibility_cocycle μ step B hB hr hmem hmean hne hA.le ht hθ hθ1 hatom
  let f : Option G → G → G := fun z g => match z with
    | none => v
    | some u => y (shiftArg u g)
  refine ⟨insert v Y,f,min d δ,min w ρ,min b c,max K C,?_,fun _ => rfl,
    lt_min hd hδ,lt_min hw hρ,lt_min hb hc,hK.trans_le (le_max_left _ _),?_⟩
  · intro z hz g
    cases z with
    | none => exact mem_insert_self _ _
    | some u =>
      have hu : u ≠ 1 := fun e => hz (congrArg some e)
      exact mem_insert_of_mem (hy _ (shiftArg_ne hu g))
  · intro z hz n u
    cases z with
    | none =>
      exact weaken (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
        (le_max_left _ _) hK (hv n u)
    | some a =>
      have hu : a ≠ 1 := fun e => hz (congrArg some e)
      exact weaken (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
        (le_max_right _ _) hC (h a hu n u)

/-- The probability for an independent target is the integral of the
fixed-target probability against its law. We allow any probability space. -/
theorem UniformTests.random (h : UniformTests μ step B θ) :
    ∃ (Y : Finset G) (y : Option G → G → G) (δ ρ c C : ℝ),
      (∀ z, z ≠ some 1 → ∀ g, y z g ∈ Y) ∧ (∀ g, y none g = y none 1) ∧
      0 < δ ∧ 0 < ρ ∧ 0 < c ∧ 0 < C ∧
      ∀ z, z ≠ some 1 → ∀ n : ℕ, ∀ {Λ : Type*} [MeasurableSpace Λ]
        (P : Measure Λ) [IsProbabilityMeasure P] (u : Λ → G → ℝ),
        (∫⁻ ω, ENNReal.ofReal (miss μ step B z (y z) δ ρ n (u ω)) ∂P) ≤
          ENNReal.ofReal (C * exp (-(c * (n:ℝ)^θ))) := by
  obtain ⟨Y,y,δ,ρ,c,C,hy,hy',hδ,hρ,hc,hC,h⟩ := h
  refine ⟨Y,y,δ,ρ,c,C,hy,hy',hδ,hρ,hc,hC,?_⟩
  intro z hz n Λ _ P _ u
  refine (lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (h z hz n (u ω)))).trans ?_
  simp

end Visible

variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G]
    {μ : Overlap.Law Ω} {step : Ω → G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}

/-- Proposition 6 for an arbitrary real r above p. In the definition of
UniformTests, none denotes the unshifted channel and some z the difference.
Every prefix index from 1 to ⌊n/2⌋ is used. -/
theorem fixed_target_visibility (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hr : p.toReal < r) :
    ∃ b : Q G → Q G → ℝ, HeatTransfer.RegularCocycle b ∧
      (∀ x, ∑ i, μ.w i * b (proj G (step i)) x = 0) ∧
      (∀ g, Memℓp (b g) (ENNReal.ofReal r)) ∧
      (∃ i x, 0 < μ.w i ∧ b (proj G (step i)) x ≠ 0) ∧
      Visible.UniformTests μ (proj G ∘ step) b (theta G) := by
  have hr' : p.toReal < (ENNReal.ofReal r).toReal := by
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ r)]
  obtain ⟨_,hi,ha,b,hb,hm,hl,hd⟩ := harmonic_descent hp hne hg hn hr'
  refine ⟨b,hb,hm,hl,hd,Visible.uniform_visible hb ENNReal.ofReal_ne_top
    (fun _ => hl _) hm hd (theta_pos G) (theta_le_one G) ha ?_⟩
  obtain ⟨A,t,hA,ht,hatom⟩ := ha
  exact Visible.visibility_shifted μ _ _ hb hg.projection hi ENNReal.ofReal_ne_top
    (fun _ => hl _) hm hd hA.le ht (theta_pos G) (theta_le_one G) hatom

/-- Corollary 7 in any chosen finite symmetric generating set containing 1.
The initial element ranges over its entire radius-m ball. -/
theorem conjugation_bound_at_target (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hr : p.toReal < r) (S : Finset (Q G)) (h1 : 1 ∈ S)
    (hs : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set (Q G)) = ⊤) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ len : Q G → ℕ, Length len ∧ (∀ s ∈ S, len s ≤ 1) ∧
      ∀ (n : ℕ) (h z : Q G), h ≠ 1 →
        (μ.iid (Fin n)).pr (fun ω =>
          let W := walk (proj G ∘ step) ω n
          W * h * W⁻¹ = z) ≤ C * (1+(len h:ℝ))^r * exp (-c * (n:ℝ)^(theta G)) := by
  have he : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (by linarith)
  have hr' : p.toReal < (ENNReal.ofReal r).toReal := by rwa [he]
  obtain ⟨_,hi,⟨A,t,hA,ht,hatom⟩,b,hb,hm,hl,hd⟩ := harmonic_descent hp hne hg hn hr'
  have H := Visible.visibility_shifted μ _ _ hb hg.projection hi ENNReal.ofReal_ne_top
    (fun _ => hl _) hm hd hA.le ht (theta_pos G) (theta_le_one G) hatom
  obtain ⟨len,L,hL,hst,_,h0,hc⟩ := HeatTransfer.finite_control h1 hs hgen
    (hp.trans hr'.le) hb hl
  simp only [he] at hc
  obtain ⟨C,c,hC,ht,h⟩ := Visible.conjugation_atoms μ _ _ hb H (theta_pos G) hA.le ht
    hatom len (by linarith : 0 < r) h0 hc
  exact ⟨C,c,hC,ht,len,hL,hst,h⟩

/-- Corollary 7 in the actual word metric of the projected support.
We take the step alphabet to be its positive support. -/
theorem uniform_conjugation_bound (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) (hr : p.toReal < r) :
    ∃ (L : Q G → ℕ) (C c : ℝ), (∀ g n, L g ≤ n ↔ g ∈ wordBall (proj G ∘ step) n) ∧
      0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (h z : Q G), h ≠ 1 →
        (μ.iid (Fin n)).pr (fun ω =>
          let W := walk (proj G ∘ step) ω n
          W * h * W⁻¹ = z) ≤ C * (1+(L h:ℝ))^r * exp (-c * (n:ℝ)^(theta G)) := by
  obtain ⟨L,_,_,_,_,hL⟩ := actual_metric hg.projected hw
  obtain ⟨h1,hs,hgen⟩ := hg.projected.hull
  obtain ⟨C,c,hC,hc,len,hl,hst,h⟩ :=
    conjugation_bound_at_target hp hne hg hn hr _ h1 hs hgen
  have hslen (i : Ω) : len ((proj G ∘ step) i) ≤ 1 :=
    hst _ (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hw i⟩))))
  refine ⟨L,C,c,hL,hC,hc,fun n x z hx => (h n x z hx).trans ?_⟩
  have hle : len x ≤ L x := hl.on_ball hslen _ ((hL x _).mp le_rfl)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)

end GroupBetti.MW
