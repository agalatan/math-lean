-- group-betti/GroupBetti/OrderApplications.lean
import GroupBetti.General
import GroupBetti.OrderKappa

/-! # The single-element rate for the regular cohomology hypotheses
Both rates use the limsup on the FC quotient and bound the probabilities
in the original group as well as in the quotient. -/

namespace GroupBetti.MW.Order
open Finset Real Overlap FC
open scoped Classical ENNReal
noncomputable section

variable {G H Ω : Type*} [Group G] [Group H] [Fintype Ω] {μ : Law Ω}
    {X : Ω → G} {v : ℝ} {p : ℝ≥0∞}

theorem FastOrder.upstairs (φ : G →* H) (h : FastOrder μ (φ ∘ X) v) :
    FastOrder μ X v := by
  obtain ⟨D,η,hD,hη,h⟩ := h
  refine ⟨D,η,hD,hη,fun n => le_trans ((μ.iid (Fin n)).mono ?_) (h n)⟩
  intro ω hω
  have hd := orderOf_map_dvd φ (endpt X n ω)
  have hp := hω.1.orderOf_pos
  have he : endpt (φ ∘ X) n ω = φ (endpt X n ω) := (map_walk φ X ω n).symm
  rw [he]
  exact ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hp),
    (Nat.cast_le.mpr (Nat.le_of_dvd hp hd)).trans hω.2⟩

omit [Group G] in
private theorem finite_norm {b : G → G → ℝ} (hp : 0 < p.toReal)
    (hm : ∀ g, Memℓp (b g) p) (μ : Law Ω) (X : Ω → G) :
    ∃ C : ℝ, ∀ i (E : Finset G), ∑ z ∈ E, |b (X i) z|^p.toReal ≤ C := by
  have he : (univ : Finset Ω).Nonempty := by
    by_contra h
    have hh := μ.total
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hh
    exact zero_ne_one hh
  let L (i : Ω) := ∑' z, ‖b (X i) z‖ ^ p.toReal
  obtain ⟨i,_,h⟩ := univ.exists_max_image L he
  refine ⟨L i,fun j E => le_trans ?_ (h j (mem_univ _))⟩
  have hs := ((hm (X j)).summable hp).sum_le_tsum E
    (fun _ _ => rpow_nonneg (norm_nonneg _) _)
  simpa only [Real.norm_eq_abs,L] using hs

theorem harmonic {b : G → G → ℝ} (hp : 1 ≤ p.toReal)
    (hb : HeatTransfer.RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (hh : ∀ x, ∑ i, μ.w i * b (X i) x = 0)
    (hn : ∃ i x, 0 < μ.w i ∧ b (X i) x ≠ 0)
    (hv : 0 < v) (hgap : 2*(p.toReal-1)*v < log (1/kappa μ X)) :
    FastOrder μ X v := by
  obtain ⟨C,hC⟩ := finite_norm (by linarith : 0 < p.toReal) hm μ X
  obtain ⟨f,rfl⟩ := potential hb
  obtain ⟨i,y,hi,hy⟩ := hn
  have hne : X i ≠ 1 := by intro e; simp [signal,e] at hy
  have : Nontrivial G := ⟨X i,1,hne⟩
  have hfirst : 0 < Visible.expect μ (fun x => |signal f (X x) y|) :=
    lt_of_lt_of_le (mul_pos hi (abs_pos.mpr hy)) (single_le_sum
      (f := fun x => μ.w x * |signal f (X x) y|)
      (fun z _ => mul_nonneg (μ.pos z) (abs_nonneg _)) (mem_univ i))
  exact sharp hp hC hh hfirst hv hgap

variable [DecidableEq G]

/-- Lemma 15 and the first assertion of Theorem 16 in the Hilbert case,
for arbitrary finite generating probability laws, including zero weights. -/
theorem hilbert (h : HasClass G) (hg : Generates μ X) :
    let Y := proj G ∘ X
    0 < kappa μ Y ∧ kappa μ Y < 1 ∧
      ∀ v : ℝ, 0 < v → 2*v < log (1/kappa μ Y) → FastOrder μ Y v ∧ FastOrder μ X v := by
  let Y := proj G ∘ X
  obtain ⟨b,hb,hh,hm,hn⟩ := HeatTransfer.weighted_harmonic μ X (hg.gaps h).1 h
  obtain ⟨hf,_,hb',_,hm',_,hd⟩ :=
    descent_of_generates (r := 2) (by norm_num) hg.closure hb hh hm hn
  obtain ⟨K,c,hK,hc,hdis⟩ := hg.disperses h hf
  have ha : ExpAtoms μ Y K c := by
    intro n
    simpa only [Real.rpow_one,Y,Atoms,endpt] using (hdis n).2
  obtain ⟨a,x,ha',hx⟩ := hg.detect hb hn
  have hn' : down b (Y a) (proj G x) ≠ 0 := by simpa only [Y,Function.comp_apply,hd]
  have hy : Y a ≠ 1 := by
    intro he
    rw [he] at hn'
    exact hn' (by simpa using hb' 1 1 (proj G x))
  have : Nontrivial (Q G) := ⟨Y a,1,hy⟩
  refine ⟨kappa_pos μ Y,(kappa_le hK ha).trans_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)),?_⟩
  intro v hv hgap
  have hh' (z : Q G) : ∑ i, μ.w i * down b (Y i) z = 0 := by
    obtain ⟨x,rfl⟩ := FC.onto z
    simp only [Y,Function.comp_apply,hd]
    exact (HeatTransfer.push_harmonic μ X b).mp hh x
  have hq := harmonic (by norm_num : 1 ≤ (2:ℝ≥0∞).toReal) hb' hm' hh'
    ⟨a,proj G x,ha',hn'⟩ hv (by norm_num [Y] at hgap ⊢; exact hgap)
  exact ⟨hq,FastOrder.upstairs (X:=X) (proj G) hq⟩

/-- The order exponent for an arbitrary real p. Here the strict gap
is assumed at the actual conjugation exponent of the quotient. -/
theorem lp (h : HasLpClass G p) (hp : 1 ≤ p.toReal) (hg : Generates μ X)
    (hvol : HeatTransfer.FastGrowth (HeatTransfer.push μ X).S) (hv : 0 < v)
    (hgap : 2*(p.toReal-1)*v < log (1/kappa μ (proj G ∘ X))) :
    FastOrder μ (proj G ∘ X) v ∧ FastOrder μ X v := by
  let M := log (1/kappa μ (proj G ∘ X))
  have hh : p.toReal < M/(2*v)+1 := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)]
    change _ < M
    unfold M
    linarith
  obtain ⟨r,hpr,hr⟩ := exists_between hh
  let q := ENNReal.ofReal r
  have hq : q.toReal = r := ENNReal.toReal_ofReal (by linarith)
  have hqr : p.toReal < q.toReal := by rwa [hq]
  obtain ⟨b,hb,hm,hn⟩ := h
  obtain ⟨z,_,hc,hha,hc',hn'⟩ := HeatTransfer.harmonic_replacement_of_growth _
    (HeatTransfer.push_pos μ X) hvol hp hqr hb hm hn
  let d := HeatTransfer.center b z
  obtain ⟨_,_,hd,_,hd',_,he⟩ := descent_of_generates (by linarith : 0 < q.toReal)
    hg.closure hc hha hc' hn'
  have hh' (u : Q G) : ∑ i, μ.w i * down d ((proj G ∘ X) i) u = 0 := by
    obtain ⟨x,rfl⟩ := FC.onto u
    simp only [Function.comp_apply,d,he]
    exact (HeatTransfer.push_harmonic μ X d).mp hha x
  obtain ⟨a,x,ha,hx⟩ := hg.detect hc hn'
  have hn'' : down d ((proj G ∘ X) a) (proj G x) ≠ 0 := by
    simpa only [d,Function.comp_apply,he]
  have hrate : 2*(q.toReal-1)*v < M := by
    rw [hq]
    have H := (lt_div_iff₀ (by positivity : 0 < 2*v)).mp
      (show r - 1 < M/(2*v) by linarith)
    linarith
  have h' := harmonic (hp.trans hqr.le) hd hd' hh' ⟨a,proj G x,ha,hn''⟩ hv hrate
  exact ⟨h',FastOrder.upstairs (X:=X) (proj G) h'⟩

end
end GroupBetti.MW.Order
