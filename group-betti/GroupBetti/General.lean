-- group-betti/GroupBetti/General.lean
import GroupBetti.Directed
import GroupBetti.VisibleRisk
import GroupBetti.Sublinear
import GroupBetti.GirthRates
import GroupBetti.HeatTransferControl

/-! # General real regular cohomology and arbitrary step laws -/
noncomputable section
namespace GroupBetti.MW
open Finset FC Overlap Real
open scoped ENNReal Pointwise Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G]
    {μ : Law Ω} {step : Ω → G} {p : ℝ≥0∞}
    {q : ℕ} {θ : ℝ}

def HasLpClass (G : Type*) [Group G] (p : ℝ≥0∞) :=
  ∃ b : G → G → ℝ, HeatTransfer.RegularCocycle b ∧ (∀ g, Memℓp (b g) p) ∧
    ¬ HeatTransfer.AlmostInner p b

def LpConclusion (μ : Law Ω) (step : Ω → G) (θ : ℝ) :=
  (centre G : Set G).Finite ∧ (∀ x : Q G, x ≠ 1 → (orbit x).Infinite) ∧
  ∃ (len : Q G → ℕ) (D : ℕ), Length len ∧ (∀ a, len (proj G (step a)) ≤ 1) ∧
    Balls len D ∧ PolynomialRisk μ (proj G ∘ step) len θ

def OrdinaryDecay (μ : Law Ω) (step : Ω → G) (θ : ℝ) :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n z,
    (μ.iid (Fin n)).pr (fun ω => walk step ω n = z) ≤ K * exp (-c*(n:ℝ)^θ)

omit [DecidableEq G] in
theorem OrdinaryDecay.quotient (h : OrdinaryDecay μ step θ)
    (hf : (centre G : Set G).Finite) : OrdinaryDecay μ (proj G ∘ step) θ := by
  obtain ⟨K,c,hK,hc,hdis⟩ := h
  have hk : 0 < hf.toFinset.card := by
    refine Finset.card_pos.mpr ⟨1,?_⟩
    rw [Set.Finite.mem_toFinset]
    exact (centre G).one_mem
  refine ⟨hf.toFinset.card*K,c,by positivity,hc,fun n z => ?_⟩
  rw [mul_assoc]
  exact proj_atom hf _ (fun ω => walk step ω n) _ (fun ω => map_walk (proj G) _ ω n)
    _ (hdis n) z

theorem Generates.projection (hg : Generates μ step) : Visible.PositiveStepsGenerate μ (proj G ∘ step) := by
  apply top_unique
  rw [← FC.closure_image_top (φ := proj G) FC.onto
    (show Subgroup.closure ((HeatTransfer.push μ step).S : Set G) = ⊤ from hg)]
  apply Subgroup.closure_mono
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  exact ⟨a,(mem_filter.mp ha).2,rfl⟩

theorem OrdinaryDecay.of_expansion
    (he : Burnside.Expands (HeatTransfer.symmetric (HeatTransfer.push μ step))) :
    OrdinaryDecay μ step 1 := by
  obtain ⟨K,c,hK,hc,h⟩ := HeatTransfer.Comparison.left_geometric _
    (HeatTransfer.push_pos μ step) he
  refine ⟨K,c,hK,hc,fun n x => ?_⟩
  rw [Real.rpow_one]
  exact (HeatTransfer.push_endpoint_action μ step (fun s y => s⁻¹*y) 1 (fun z => z) rfl
    (fun s x y => (eq_inv_mul_iff_mul_eq).symm) n x).le.trans (h n x)


theorem OrdinaryDecay.of_growth (he : HeatTransfer.ExpGrowth (HeatTransfer.push μ step).S) :
    OrdinaryDecay μ step (1/3) := by
  obtain ⟨K,c,hK,hc,h⟩ := HeatTransfer.stretched_exponential _
    (HeatTransfer.push_pos μ step) he
  refine ⟨K,c,hK,hc,fun n x => ?_⟩
  rw [HeatTransfer.push_endpoint]
  exact h n x 1

open Filter

omit [DecidableEq G] in
theorem LpConclusion.finite_avoid (h : LpConclusion μ step θ) (hθ : 0 < θ)
    (I : Type*) [Fintype I] (A : Finset (Q G)) (M : ℕ) :
    ∃ X : I → Q G, Avoid X A M := by
  obtain ⟨_,_,len,_,_,_,_,hr⟩ := h
  obtain ⟨α,hα,c,hc,h⟩ := Marking.supply_of_polynomial hr hθ A
  let k := Fintype.card I
  have t : Tendsto (fun n : ℕ => (n:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hs,hn0⟩ :=
    (h.and ((t.eventually (eventually_ge_atTop (((k:ℝ)+M)/α))).and
      (eventually_ge_atTop 1))).exists
  have hh : (k:ℝ)+M ≤ α*(n:ℝ)^θ := by
    rw [mul_comm]; exact (div_le_iff₀ hα).mp hs
  have hp := hn k M (by linarith [add_one_le_exp (α*(n:ℝ)^θ)])
    (by linarith [add_one_le_exp (α*(n:ℝ)^θ)])
  have h0 : (0:ℝ) < n := Nat.cast_pos.mpr hn0
  obtain ⟨ω,hω⟩ := risk_lt_one (hp.trans_lt (exp_lt_one_iff.mpr (by
    exact neg_lt_zero.mpr (by positivity))))
  exact ⟨_,hω.reindex (Fintype.equivFin I).toEmbedding⟩


omit [DecidableEq G] in
theorem LpConclusion.lawless (h : LpConclusion μ step θ) (hθ : 0 < θ)
    (I : Type*) [Fintype I] (w : FreeGroup I) (hw : w ≠ 1) :
    ∃ X : I → G, FreeGroup.lift X w ≠ 1 := by
  refine lawless_of_avoidance (proj G) (A := ↑({1} : Finset (Q G))) (by simp) ?_ hw
  intro N
  obtain ⟨U,hU⟩ := h.finite_avoid hθ I {1} N
  refine ⟨rep G ∘ U,?_⟩
  rwa [show proj G ∘ (rep G ∘ U) = U by funext i; exact proj_rep _]

/-- End-to-end version given the quantitative volume assumption and
ordinary return probabilities. -/
theorem HasLpClass.transfer (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hg : Generates μ step) (hw : ∀ a, 0 < μ.w a)
    (hvol : HeatTransfer.FastGrowth (HeatTransfer.push μ step).S)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (heat : OrdinaryDecay μ step θ) :
    LpConclusion μ step θ := by
  obtain ⟨b,hb,hm,hn⟩ := h
  obtain ⟨q,hq⟩ := exists_nat_gt p.toReal
  have hq1 : 1 ≤ q := by exact_mod_cast hp.trans hq.le
  have ht : p.toReal < (q:ℝ≥0∞).toReal := by simpa
  obtain ⟨v,_,hb',hh,hm',hn'⟩ :=
    HeatTransfer.harmonic_replacement_of_growth _
      (HeatTransfer.push_pos μ step) hvol hp ht hb hm hn
  obtain ⟨hf,hi,hb'',_,hm'',_,hd⟩ :=
    descent_of_generates (r := q) (by linarith) hg.closure hb' hh hm' hn'
  obtain ⟨h1,hs,hgen⟩ := hg.hull
  obtain ⟨h1',hs',hg'⟩ := projected_generators h1 hs hgen
  obtain ⟨len,L,hl,hr,hballs,hL,hcon⟩ := HeatTransfer.p_control h1' hs' hg' hq1 hb'' hm''
  have hslen (a : Ω) : len (proj G (step a)) ≤ 1 := by
    apply hr
    apply mem_image_of_mem
    exact mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hw a⟩)))

  obtain ⟨K,c,hK,hc,hdis⟩ := heat.quotient hf
  refine ⟨hf,hi,len,_,hl,hslen,hballs,polynomial_lp hb'' hg.projection hi hq1
    (fun x => hm'' _) ?_ ?_ hK.le hc hθ hθ1 hdis hL hcon hl hslen⟩
  · intro x
    obtain ⟨x,rfl⟩ := FC.onto x
    simp only [Function.comp_apply,hd]
    exact (HeatTransfer.push_harmonic μ step _).mp hh x
  · obtain ⟨a,x,ha,hx⟩ := hg.detect hb' hn'
    exact ⟨a,proj G x,ha,by simpa only [Function.comp_apply,hd]⟩

end GroupBetti.MW
