-- group-betti/GroupBetti/Hilbert.lean
import GroupBetti.ConjGap
import GroupBetti.FCControl
import GroupBetti.QuotientHeat
import GroupBetti.ExponentialRisk

/-! # Positive harmonic trace and the reduced cohomology quotient -/
noncomputable section
namespace GroupBetti.MW
open Finset Burnside
open scoped lp Classical
variable {G : Type*} [Group G] {S : Finset G}

def HasClass (G : Type*) [Group G] :=
  ∃ b : G → ℓ²(G,ℝ), Cocycle (regular G) b ∧ ¬AlmostInner (regular G) b

theorem class_of_reduced (hn : Nontrivial (ReducedH1 (regular G))) : HasClass G := by
  by_contra h
  unfold HasClass at h
  push Not at h
  obtain ⟨x,y,hxy⟩ := hn
  exact hxy ((reducedH1_zero h).elim _ _)

theorem class_of_beta [Group.FG G] (hn : 0 < betaOne G) : HasClass G := by
  by_contra h
  unfold HasClass at h
  push Not at h
  let S := (exists_symmetric_generators G).choose
  obtain ⟨_,hsym,hgen⟩ := (exists_symmetric_generators G).choose_spec
  have hp : harmonicProjection S = 0 := by
    have hsub : Submodule.span ℝ (harmonicTuples S) ≤ (⊥ : Submodule ℝ (EdgeSpace S)) := by
      refine Submodule.span_le.mpr ?_
      rintro z ⟨b, hb, hh, rfl⟩
      have hz : b = 0 := funext (harmonic_almostInner_zero S hsym hgen hb hh (h b hb))
      rw [SetLike.mem_coe, Submodule.mem_bot]
      ext s
      simp [hz]
    have hzero := bot_unique hsub
    ext1 x
    have hmem : harmonicProjection S x ∈
        (Submodule.span ℝ (harmonicTuples S)).topologicalClosure := by
      unfold harmonicProjection
      exact Submodule.starProjection_apply_mem _ _
    rw [hzero] at hmem
    change harmonicProjection S x ∈ closure
      ((⊥ : Submodule ℝ (EdgeSpace S)) : Set (EdgeSpace S)) at hmem
    simpa using hmem
  change 0 < harmonicTrace S at hn
  simp [harmonicTrace,hp] at hn

theorem HasClass.harmonic (h : HasClass G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ b : G → ℓ²(G,ℝ), Cocycle (regular G) b ∧ ∑ s ∈ S, b s = 0 ∧ ∃ g, b g ≠ 0 := by
  obtain ⟨b,hb,hb'⟩ := h
  obtain ⟨c,⟨hc,hh,ha⟩,_⟩ := existsUnique_harmonic S hsym hgen hb
  refine ⟨c,hc,hh,?_⟩
  by_contra! hz
  rw [show c = 0 from funext hz,sub_zero] at ha
  exact hb' ha


open FC Overlap

theorem scalar {b : G → ℓ²(G,ℝ)} (hb : Cocycle (regular G) b) :
    HeatTransfer.RegularCocycle (fun g x => b g x) := by
  intro g h x
  exact congrArg (fun v : ℓ²(G,ℝ) => v x) (hb g h)

def unif (S : Finset G) (hS : S.Nonempty) : HeatTransfer.StepMeasure G where
  S := S
  w _ := (S.card:ℝ)⁻¹
  pos _ _ := by positivity
  mass := by
    have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
    simp [hc.ne']

theorem project_harmonic (h1 : 1 ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {b : G → ℓ²(G,ℝ)} (hb : Cocycle (regular G) b) (hh : ∑ s ∈ S, b s = 0)
    (hn : ∃ g, b g ≠ 0) :
    (centre G : Set G).Finite ∧ (∀ x : Q G, x ≠ 1 → (orbit x).Infinite) ∧
    ∃ B : Q G → Q G → ℝ, HeatTransfer.RegularCocycle B ∧
      (∀ x, ∑ s : S, (uniform S ⟨1,h1⟩).w s * B (proj G s.val) x = 0) ∧
      (∀ g, Memℓp (B g) 2) ∧ ∃ g x, B g x ≠ 0 := by
  let ν := unif S ⟨1,h1⟩
  have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩)
  have hg : SupportGenerates ν := by
    simpa [SupportGenerates,ν,unif,inv_pos,hc] using hgen
  have ha : HeatTransfer.Harmonic ν (fun g x => b g x) := by
    intro x
    have ht := congrArg (fun v : ℓ²(G,ℝ) => v x) hh
    simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_zero, Pi.zero_apply] at ht
    change ∑ s ∈ S, (S.card : ℝ)⁻¹ * b s x = 0
    rw [← mul_sum,ht,mul_zero]
  have hn' : ∃ g x, b g x ≠ 0 := by
    obtain ⟨g,hg⟩ := hn
    by_contra! hz
    exact hg (lp.ext (funext (hz g)))
  obtain ⟨hf,hi,hb',ha',hm,hn',_⟩ :=
    descent_of_generates (r := 2) (by norm_num) hg (scalar hb) ha (fun g => (b g).2) hn'
  refine ⟨hf,hi,_,hb',?_,hm,hn'⟩
  intro x
  have h := ha' x
  rw [push_sum ν _ (fun g => down (fun g x => b g x) g x)] at h
  change ∑ s : S, (S.card : ℝ)⁻¹ * down (fun g x => b g x) (proj G s.val) x = 0
  rw [← sum_coe_sort ν.S] at h
  exact h


variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {step : Ω → G}

/-- Simultaneous uniform and quantitative conclusions for a walk lifted
from G to its quotient. The length conditions imply that every word of
length T in the projected generators and their inverses is allowed. -/
def Conclusion (μ : Law Ω) (step : Ω → G) :=
  (centre G : Set G).Finite ∧ (∀ x : Q G, x ≠ 1 → (orbit x).Infinite) ∧
  ∃ (len : Q G → ℕ) (D : ℕ), Length len ∧ (∀ a, len (proj G (step a)) ≤ 1) ∧
    Balls len D ∧ PolynomialRisk μ (proj G ∘ step) len 1 ∧ ExponentialRisk μ (proj G ∘ step) len

theorem Conclusion.mif (h : Conclusion μ step) : Mixed.MIF (Q G) := by
  obtain ⟨_,_,_,_,_,_,_,_,hw⟩ := h
  exact hw.mif

theorem Conclusion.lawless (h : Conclusion μ step) (I : Type*) [Fintype I]
    (w : FreeGroup I) (hw : w ≠ 1) : ∃ X : I → G, FreeGroup.lift X w ≠ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := h
  refine lawless_of_avoidance (proj G) (A := ↑({1} : Finset (Q G))) (by simp) ?_ hw
  intro N
  obtain ⟨U,hU⟩ := hh.finite_avoid I {1} N
  refine ⟨rep G ∘ U,?_⟩
  rwa [show proj G ∘ (rep G ∘ U) = U by funext i; exact proj_rep _]

theorem assemble (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hstep : ∀ a, step a ∈ S)
    (hf : (centre G : Set G).Finite) (hi : ∀ x : Q G, x ≠ 1 → (orbit x).Infinite)
    {B : Q G → Q G → ℝ} (hb : HeatTransfer.RegularCocycle B)
    (hh : ∀ x, ∑ a, μ.w a * B (proj G (step a)) x = 0)
    (hm : ∀ g, Memℓp (B g) 2)
    (hn : ∃ a x, 0 < μ.w a ∧ B (proj G (step a)) x ≠ 0)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c) (hdis : Disperses μ (proj G ∘ step) K c 1) :
    Conclusion μ step := by
  obtain ⟨len,L,hl,hs,hballs,hL,hb'⟩ := quotient_control h1 hsym hgen hb hm
  obtain ⟨f,rfl⟩ := potential hb
  obtain ⟨a,y,ha,hy⟩ := hn
  have hd : 0 < Visible.expect μ (fun x => |signal f (proj G (step x)) y|) :=
    lt_of_lt_of_le (mul_pos ha (abs_pos.mpr hy)) (single_le_sum
      (f := fun x => μ.w x * |signal f (proj G (step x)) y|)
      (fun z _ => mul_nonneg (μ.pos z) (abs_nonneg _)) (mem_univ a))
  have hs' (z) (hz : z ∈ S.image (proj G)) : len z ≤ 1 := by
    obtain ⟨s,h,rfl⟩ := mem_image.mp hz
    exact hs s h

  have hu : Control f len 2 L := ⟨hL,hb'⟩
  have he (x : Ω) (F : Finset (Q G)) :
      ∑ z ∈ F, (signal f (proj G (step x)) z)^2 ≤ L^2 := by
    have ht := hb' (proj G (step x)) F
    simp only [sq_abs] at ht
    exact ht.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hL (Nat.cast_le_one.mpr (hs _ (hstep x)))) 2)
  have hr := polynomial hK hc zero_lt_one le_rfl hdis hh hd (sq_nonneg L)
    he hu hl hs' (fun x => mem_image_of_mem _ (hstep x))
  exact ⟨hf,hi,len,S.card,hl,fun a => hs _ (hstep a),hballs,hr,
    hr.exponential_risk (Finset.card_pos.mpr ⟨1,h1⟩) hballs⟩

theorem harmonic_uniform [DecidableEq G] (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    {b : G → ℓ²(G,ℝ)} (hb : Cocycle (regular G) b) (hh : ∑ s ∈ S, b s = 0)
    (hn : ∃ g, b g ≠ 0) : Conclusion (uniform S ⟨1,h1⟩) Subtype.val := by
  have he : Expands S := by
    by_contra hf
    obtain ⟨g,hg⟩ := hn
    exact hg (folner_regular S h1 hsym hgen hf b hb hh g)
  have hc := harmonic_conj_expands h1 hsym hgen hb hh hn
  obtain ⟨hf,hi,B,hB,hH,hm,hN⟩ := project_harmonic h1 hgen hb hh hn
  obtain ⟨s,hs,x,hx⟩ := nonzero_step h1 hsym hgen hB hN
  obtain ⟨K,c,hK,hc,hdis⟩ := quotient_heat h1 he hc hf
  have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩)
  refine assemble h1 hsym hgen (fun x => x.property) hf hi hB hH hm
    ⟨⟨s,hs⟩,x,inv_pos.mpr hp,hx⟩ hK hc ?_
  simpa only [Disperses,Real.rpow_one,Function.comp_def] using hdis

theorem HasClass.uniform [DecidableEq G] (h : HasClass G) (h1 : 1 ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    Conclusion (Overlap.uniform S ⟨1,h1⟩) Subtype.val := by
  obtain ⟨b,hb,hh,hn⟩ := h.harmonic hsym hgen
  exact harmonic_uniform h1 hsym hgen hb hh hn

end GroupBetti.MW
