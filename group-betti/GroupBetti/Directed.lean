-- group-betti/GroupBetti/Directed.lean
import GroupBetti.Hilbert
import GroupBetti.HeatTransferHarmonic

/-! # No reversibility or laziness assumption on the walk -/
noncomputable section
namespace MW
open Finset FC Overlap Burnside
open scoped lp Pointwise Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G]
    {μ : Law Ω} {step : Ω → G}

def Generates (μ : Law Ω) (step : Ω → G) :=
  Subgroup.closure ((HeatTransfer.push μ step).S : Set G) = ⊤

theorem Generates.closure (h : Generates μ step) :
    FC.Generates (HeatTransfer.push μ step) := by
  apply top_unique
  rw [← show Subgroup.closure ((HeatTransfer.push μ step).S : Set G) = ⊤ from h]
  exact Subgroup.closure_mono fun g hg => ⟨hg,HeatTransfer.push_pos μ step g hg⟩

theorem Generates.hull (h : Generates μ step) :
    let S := HeatTransfer.symmetric (HeatTransfer.push μ step)
    1 ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ := by
  dsimp only [HeatTransfer.symmetric]
  refine ⟨mem_insert_self _ _,?_,?_⟩
  · intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · simp
    apply mem_insert_of_mem
    rcases mem_union.mp hs with hs | hs
    · exact mem_union_right _ (by simpa using hs)
    · exact mem_union_left _ (by simpa using hs)
  · apply top_unique
    rw [← show Subgroup.closure ((HeatTransfer.push μ step).S : Set G) = ⊤ from h]
    exact Subgroup.closure_mono fun g hg => mem_insert_of_mem (mem_union_left _ hg)

theorem Generates.gaps (h : Generates μ step) (hc : HasClass G) :
    let S := HeatTransfer.symmetric (HeatTransfer.push μ step)
    Expands S ∧ ConjExpands S (fun x => (orbit x).Infinite) := by
  obtain ⟨h1,hs,hg⟩ := h.hull
  obtain ⟨b,hb,hh,hn⟩ := hc.harmonic hs hg
  refine ⟨?_,harmonic_conj_expands h1 hs hg hb hh hn⟩
  by_contra hf
  obtain ⟨g,hg'⟩ := hn
  exact hg' (folner_regular _ h1 hs hg hf b hb hh g)


theorem Generates.disperses (h : Generates μ step) (hc : HasClass G)
    (hf : (centre G : Set G).Finite) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ Disperses μ (proj G ∘ step) K c 1 := by
  obtain ⟨he,hconj⟩ := h.gaps hc
  have inv (s x : G) (hx : (orbit x).Infinite) : (orbit (s*x*s⁻¹)).Infinite := by
    intro hy
    apply hx
    refine hy.subset ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨t*s⁻¹, by group⟩
  obtain ⟨K,c,hK,hc',hdis⟩ :=
    HeatTransfer.weighted_decay_on μ step _ he hconj (fun s _ => inv s)
  have hk : 0 < hf.toFinset.card := by
    refine Finset.card_pos.mpr ⟨1,?_⟩
    rw [Set.Finite.mem_toFinset]
    exact (centre G).one_mem
  refine ⟨hf.toFinset.card*K,c,by positivity,hc',fun n => ?_⟩
  simp only [Real.rpow_one,mul_assoc (hf.toFinset.card:ℝ),Function.comp_def]
  constructor
  · intro z
    exact proj_atom hf _ (fun ω => walk step ω n) _ (fun ω => map_walk (proj G) _ ω n)
      _ (hdis n).1 z
  · intro x y hx
    obtain ⟨u,rfl⟩ := FC.onto x
    have hu : (orbit u).Infinite := fun h =>
      hx ((QuotientGroup.eq_one_iff _).mpr h)
    refine proj_atom hf _ (fun ω => walk step ω n * u * (walk step ω n)⁻¹)
        _ ?_ _ (fun w => (hdis n).2 u w hu) y
    intro ω
    rw [map_mul,map_mul,map_inv,map_walk]


theorem Generates.detect (h : Generates μ step)
    {b : G → G → ℝ} (hb : HeatTransfer.Cocycle b) (hn : ∃ g x, b g x ≠ 0) :
    ∃ a x, 0 < μ.w a ∧ b (step a) x ≠ 0 := by
  by_contra! hz
  have h0 (x) : b 1 x = 0 := by simpa using hb 1 1 x
  have hh (g : G) : ∀ x, b g x = 0 := by
    have hg : g ∈ Subgroup.closure ((HeatTransfer.push μ step).S : Set G) := by
      rw [show Subgroup.closure ((HeatTransfer.push μ step).S : Set G) = ⊤ from h]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hm =>
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
      exact fun x => hz a x (mem_filter.mp ha).2
    | one => exact h0
    | mul u v _ _ hu hv => intro x; rw [hb,hu,hv,add_zero]
    | inv u _ hu =>
      intro x
      have hh := hb u⁻¹ u x
      rw [inv_mul_cancel,h0,hu,add_zero] at hh
      exact hh.symm
  obtain ⟨g,x,hx⟩ := hn
  exact hx (hh g x)

/-- Every finite generating step law. One can take its support for Ω.
Repetition of labels is allowed and the support need not be symmetric. -/
theorem HasClass.directed (h : HasClass G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) : Conclusion μ step := by
  obtain ⟨h1,hs,hgen⟩ := hg.hull
  obtain ⟨b,hb,hh,hm,hn⟩ := HeatTransfer.weighted_harmonic μ step (hg.gaps h).1 h
  obtain ⟨hf,hi,hb',_,hm',_,hd⟩ :=
    descent_of_generates (r := 2) (by norm_num) hg.closure hb hh hm hn
  obtain ⟨K,c,hK,hc,hdis⟩ := hg.disperses h hf
  refine assemble h1 hs hgen ?_ hf hi hb' ?_ hm' ?_ hK hc hdis
  · intro a
    exact mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp a⟩)))
  · intro x
    obtain ⟨x,rfl⟩ := FC.onto x
    simp only [hd]
    exact (HeatTransfer.push_harmonic μ step b).mp hh x
  · obtain ⟨a,x,ha,hx⟩ := hg.detect hb hn
    exact ⟨a,proj G x,ha,by rwa [hd]⟩

theorem theorem_one [Group.FG G] (h : 0 < betaOne G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) : Conclusion μ step :=
  (class_of_beta h).directed hg hp

theorem theorem_one_reduced (h : Nontrivial (ReducedH1 (regular G))) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) : Conclusion μ step :=
  (class_of_reduced h).directed hg hp

end MW
