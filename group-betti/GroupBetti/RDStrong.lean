-- group-betti/GroupBetti/RDStrong.lean
import GroupBetti.RDAlgebra
import GroupBetti.RDLimit
import GroupBetti.RDLower
import GroupBetti.RDPowers

/-! # Strong convergence under rapid decay
No coupling between different times is required in the applications.
Eventual injectivity on polynomially growing balls yields convergence
of the reduced norm of every fixed group-algebra element.
-/
namespace GroupBetti.MW.RD
open MW.VN Finset Filter Real
open scoped Classical Topology

variable {D G : Type*} [Group D] [Group G]
    {len : G → ℕ} {dlen : D → ℕ} {C s a θ : ℝ} {φ : ℕ → D →* G}

theorem moment_bound (hRD : RapidDecay len C s) (hC : 0 < C) (hd : Length dlen)
    {ψ : D →* G} {n : ℕ} {r : ℝ}
    (hi : Set.InjOn ψ {g | (dlen g : ℝ) ≤ r})
    (hl : ∀ g, len (ψ g) ≤ dlen g*n) (T : Finset D) (f : D → ℂ)
    {m : ℕ} (hm : ∀ x ∈ T, dlen x ≤ m) (j : ℕ) (hj : ((2*j*m:ℕ):ℝ) ≤ r) :
    ‖eval ψ T f‖^(2*j) ≤ C * (1 + ((2*j*m*n:ℕ):ℝ))^s *
      ‖eval (MonoidHom.id D) T f‖^(2*j) := by
  obtain ⟨U,h,hU,h1,h2⟩ := power_eval hd T f hm j ψ
  rw [← norm_moment,← norm_moment,h1,h2]
  have hi' : Set.InjOn ψ (U : Set D) := hi.mono (fun x hx =>
    (Nat.cast_le.mpr (hU x hx)).trans hj)
  refine (hRD.eval ψ U h (R:=2*j*m*n)
    (fun x hx => (hl x).trans (Nat.mul_le_mul_right _ (hU x hx)))).trans ?_
  rw [norm_vec_eval ψ U h hi']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ‖e (1:D)‖ = 1 := by rw [e,lp.norm_single (by norm_num),norm_one]
  simpa only [vec,he,mul_one] using (eval (MonoidHom.id D) U h).le_opNorm (e 1)

theorem strong (hRD : RapidDecay len C s) (hC : 0 < C) (hs : 0 ≤ s)
    (ha : 0 < a) (hθ : 0 < θ) (hd : Length dlen)
    (hφ : ∀ᶠ n in atTop, Set.InjOn (φ n) {g | (dlen g : ℝ) ≤ a * (n:ℝ)^θ} ∧
      ∀ g, len (φ n g) ≤ dlen g*n) (T : Finset D) (f : D → ℂ) :
    Tendsto (fun n => ‖eval (φ n) T f‖) atTop (𝓝 ‖eval (MonoidHom.id D) T f‖) := by
  apply tendsto_order.mpr
  constructor
  · apply lower
    intro U
    have ht := ((tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop ha
    filter_upwards [hφ,ht.eventually (eventually_ge_atTop ((U.sup dlen : ℕ) : ℝ))] with n hn h
    exact hn.1.mono fun x hx => (Nat.cast_le.mpr (le_sup (f:=dlen) (s:=U) hx) : (dlen x : ℝ) ≤ ((U.sup dlen : ℕ):ℝ)).trans h
  · apply upper_limit ha hC hs hθ (norm_nonneg _) (T.sup dlen)
    filter_upwards [hφ] with n hn
    exact moment_bound hRD hC hd hn.1 hn.2 T f (fun _ hx => le_sup hx)

end GroupBetti.MW.RD
