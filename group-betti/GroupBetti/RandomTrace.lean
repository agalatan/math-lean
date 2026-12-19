-- group-betti/GroupBetti/RandomTrace.lean
import GroupBetti.RandomMoments
import GroupBetti.RDBase
import GroupBetti.Volume
import GroupBetti.ReducedLp

/-! # Exact almost sure moments of the regular unitaries -/
noncomputable section
namespace GroupBetti.MW
open Filter MeasureTheory Overlap Mixed VN
open scoped ENNReal Classical Topology

variable {G Ω Λ : Type*} [Group G] [Fintype Ω] [MeasurableSpace Λ]
  {P : Measure Λ} {μ : Law Ω} {step : Ω → G}
  {θ : ℝ} {k : ℕ} {Y : Λ → ℕ → Fin k → FC.Q G}

/-- Eventual identity of the regular traces on arbitrary finite sums. -/
theorem Mixed.Separates.regular {I : Type*} {X : ℕ → I → G} (h : Separates X)
    (T : Finset (FP G I)) (f : FP G I → ℂ) :
    ∀ᶠ n in atTop, vec (RD.eval (subst (X n)) T f) 1 =
      vec (RD.eval (MonoidHom.id _) T f) 1 := by
  filter_upwards [h.inj (insert 1 T)] with n hn
  simp only [RD.vec_eval,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,
    e_apply,MonoidHom.id_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hi : 1 = subst (X n) x ↔ 1 = x := by
    simpa only [map_one] using hn.eq_iff (show 1 ∈ insert 1 T from by simp)
      (Finset.mem_insert_of_mem hx)
  simp only [hi]

def ExactTrace (X : ℕ → Fin k → G) : Prop :=
  (∀ (T : Finset (FP G (Fin k))) (f : FP G (Fin k) → ℂ),
    ∀ᶠ n in atTop, vec (RD.eval (subst (X n)) T f) 1 =
      vec (RD.eval (MonoidHom.id _) T f) 1) ∧
  ∀ (A : MonoidAlgebra ℂ (FP G (Fin k))) (j : ℕ),
      ∀ᶠ n in atTop, ((Mixed.push ℂ (X n) A)^j).coeff 1 = (A^j).coeff 1

theorem LpConclusion.exactTrace (h : LpConclusion μ step θ) (ht : 0 < θ)
    (hy : Coupled P μ (FC.proj G ∘ step) Y) :
    ∀ᵐ ω ∂P, ExactTrace (Y ω) := by
  obtain ⟨_,_,len,B,hl,hs,hb,hr⟩ := h
  have hp : 1 ≤ B := by
    obtain ⟨A,hA,hB⟩ := hb 0
    have hh : 1 ≤ A.card := Finset.card_pos.mpr ⟨1,(hA 1).mpr hl.one.le⟩
    simpa using hh.trans hB
  filter_upwards [ae_separates hr ht hp hb hl hs hy] with ω hω
  exact ⟨hω.regular,hω.moments⟩

variable [DecidableEq G]

theorem beta_trace [Group.FG G] (h : 0 < Burnside.betaOne G)
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hy : Coupled P μ (FC.proj G ∘ step) Y) :
    ∀ᵐ ω ∂P, ExactTrace (Y ω) := by
  obtain ⟨hf,hi,len,B,hl,hs,hb,hr,_⟩ := exponential_of_trace h hg hw
  exact LpConclusion.exactTrace (θ:=1) (step:=step) ⟨hf,hi,len,B,hl,hs,hb,hr⟩ zero_lt_one hy

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem reduced_trace (hp : 1 < p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hy : Coupled P μ (FC.proj G ∘ step) Y) :
    ∀ᵐ ω ∂P, ExactTrace (Y ω) :=
  (risk_of_lp_class ((hasLpClass_iff hp.le).mpr hne) hp hg hw).exactTrace (by norm_num) hy

theorem growth_trace (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hv : HeatTransfer.FastGrowth (HeatTransfer.push μ step).S)
    (hy : Coupled P μ (FC.proj G ∘ step) Y) :
    ∀ᵐ ω ∂P, ExactTrace (Y ω) :=
  (risk_of_growth ((hasLpClass_iff hp).mpr hne) hp hg hw hv).exactTrace (by norm_num) hy

end GroupBetti.MW
