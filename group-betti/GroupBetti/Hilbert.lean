-- group-betti/GroupBetti/Hilbert.lean
import GroupBetti.ConjGap
import GroupBetti.FCControl
import GroupBetti.QuotientHeat
import GroupBetti.ExponentialRisk

/-! # Positive harmonic trace and the reduced cohomology quotient -/
noncomputable section
namespace GroupBetti.MW
open Finset Hilbert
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

theorem class_of_beta [Group.FG G] (hn : 0 < chosenTrace G) : HasClass G := by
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

variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {step : Ω → G}

/-- Simultaneous uniform and quantitative conclusions for a walk lifted
from G to its quotient. The length conditions imply that every word of
length T in the projected generators and their inverses is allowed. -/
def Conclusion (μ : Law Ω) (step : Ω → G) :=
  (centre G : Set G).Finite ∧ (∀ x : Q G, x ≠ 1 → (orbit x).Infinite) ∧
  ∃ (len : Q G → ℕ) (D : ℕ), Length len ∧ (∀ a, len (proj G (step a)) ≤ 1) ∧
    Balls len D ∧ PolynomialRisk μ (proj G ∘ step) len 1 ∧ ExponentialRisk μ (proj G ∘ step) len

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

end GroupBetti.MW
