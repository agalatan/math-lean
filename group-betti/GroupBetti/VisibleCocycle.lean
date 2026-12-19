-- group-betti/GroupBetti/VisibleCocycle.lean
import GroupBetti.VisiblePower
import GroupBetti.Avoidance

/-! # The unshifted visibility theorem on regular cocycles -/
namespace GroupBetti.MW.Visible
open Finset Real Overlap
open scoped Classical ENNReal
noncomputable section

variable {Ω G : Type*} [Fintype Ω] [Group G]
    (μ : Overlap.Law Ω) (step : Ω → G)

/-- A single nonzero step coordinate suffices. For arbitrary finite ℓʳ
exponents and arbitrary stretched exponential endpoint decay, this
produces a positive proportion of visible times in the first half.
The target function can be different at each horizon. -/
theorem visibility_cocycle (B : G → G → ℝ) (hB : HeatTransfer.RegularCocycle B)
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hmem : ∀ x, Memℓp (B (step x)) r)
    (hmean : ∀ z, ∑ x, μ.w x * B (step x) z = 0)
    (hne : ∃ x y, 0 < μ.w x ∧ B (step x) y ≠ 0)
    {A c θ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hatom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => walk step ω i = z) ≤
      A * exp (-c * (i:ℝ)^θ)) :
    ∃ (y : G) (δ ρ b K : ℝ), 0 < δ ∧ 0 < ρ ∧ 0 < b ∧ 0 < K ∧
      ∀ (n : ℕ) (u : G → ℝ), (μ.iid (Fin n)).pr (fun ω =>
        (((Icc 1 (n/2)).filter (fun j =>
           δ < |B (walk step ω n) (walk step ω j * y) - u (walk step ω j * y)|)).card : ℝ)
             < ρ * n) ≤ K * exp (-(b * (n:ℝ)^θ)) := by
  obtain ⟨f,rfl⟩ := potential hB
  obtain ⟨x,y,hx,hy⟩ := hne
  have hf : 0 < expect μ (fun x => |signal f (step x) y|) :=
    lt_of_lt_of_le (mul_pos hx (abs_pos.mpr hy)) (single_le_sum
      (f := fun x => μ.w x * |signal f (step x) y|)
      (fun z _ => mul_nonneg (μ.pos z) (abs_nonneg _)) (mem_univ x))
  let p := max 1 r.toReal
  let q := ENNReal.ofReal (2*p)
  have hp : 1 ≤ p := le_max_left _ _
  have hp' : 0 < 2*p := by linarith
  have he : q.toReal = 2*p := ENNReal.toReal_ofReal hp'.le
  have hq : r ≤ q := (ENNReal.toReal_le_toReal hr ENNReal.ofReal_ne_top).mp
    (by rw [he]; linarith [show r.toReal ≤ p from le_max_right _ _])
  have hs (x : Ω) : Summable (fun z => |signal f (step x) z|^(2*p)) := by
    have hh := ((hmem x).of_exponent_ge hq).summable (show 0 < q.toReal by rwa [he])
    simpa only [Real.norm_eq_abs,he] using hh
  let E (x : Ω) := ∑' z, |signal f (step x) z|^(2*p)
  have he' (x : Ω) : 0 ≤ E x := tsum_nonneg (fun z => by positivity)
  have hC (x : Ω) (S : Finset G) :
      ∑ z ∈ S, |signal f (step x) z|^(2*p) ≤ ∑ t, E t :=
    ((hs x).sum_le_tsum S (fun z _ => by positivity)).trans
      (single_le_sum (f := E) (fun z _ => he' z) (mem_univ x))
  exact ⟨y, visibility_power μ step f y hp hA hc hθ hθ1 hmean hf hC hatom⟩

omit [Group G] in
/-- Average any uniform estimate against an independent finite random target. -/
theorem independent_target {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : Overlap.Law X) (η : Overlap.Law Y) (F : Y → G → ℝ)
    (Bad : (G → ℝ) → X → Prop) {v : ℝ}
    (hv : ∀ u, ν.pr (Bad u) ≤ v) :
    ∑ y, η.w y * ν.pr (Bad (F y)) ≤ v := by
  calc
    _ ≤ ∑ y, η.w y * v := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hv _) (η.pos y)
    _ = _ := by rw [← sum_mul,η.total,one_mul]

end
end GroupBetti.MW.Visible
