-- group-betti/GroupBetti/FourierLimit.lean
import GroupBetti.Fourier

/-! # Bessel bounds for the conjugation orbit

Off-diagonal coefficients are controlled by distinct translates of the orbit.
The summand for the product pairing is recorded for rectangular truncations.
-/
namespace GroupBetti.MW.Fourier
open Filter Finset
open scoped Classical Topology
noncomputable section

variable {ι : Type*} [Preorder ι]
variable {G : Type*} [Group G]
variable {u : ι → G} {g h l : G} {a : G → ℂ} {b : ι → G → ℂ}

def Bessel (b : G → ℂ) : Prop := ∀ E : Finset G, ∑ z ∈ E, ‖b z‖ ^ 2 ≤ 1

def Invariant (b : G → ℂ) (w : G) : Prop := ∀ x, b (conj w x) = b x

theorem Invariant.const {w : G} {c : G → ℂ} (h : Invariant c w) (x : G) (i : ℕ) :
    c (orbit w x i) = c x := by
  induction i with
  | zero => simp [orbit,conj]
  | succ i ih =>
    rw [show orbit w x (i+1) = conj w (orbit w x i) by simp [orbit,conj,pow_succ',mul_assoc]]
    exact (h _).trans ih

theorem orbit_mass {w z : G} {c : G → ℂ} (hb : Bessel c) (hi : Invariant c w)
    {M : ℕ} (hm : Set.InjOn (orbit w z) ↑(range M)) :
    (M : ℝ) * ‖c z‖ ^ 2 ≤ 1 := by
  have hh := hb ((range M).image (orbit w z))
  rw [sum_image hm] at hh
  simpa only [hi.const, sum_const, card_range, nsmul_eq_mul] using hh

theorem offdiag (hu : Alternates u) (hv : Alternates (fun n => (u n)⁻¹))
    (hg : g ≠ 1) (hh : h ≠ 1) (hl : l ≠ 1) (hne : (h,l) ≠ (g,g))
    (hb : ∀ n, Bessel (b n)) (hi : ∀ n, Invariant (b n) (pair (u n) g g)) :
    Tendsto (fun n => b n (pair (u n) h l)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / ε^2)
  have he := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hM
  filter_upwards [orbit_injective hu hv hg hh hl hne M] with n hn
  have hh := orbit_mass (hb n) (hi n) hn
  rw [dist_zero_right]
  by_contra! h
  exact he.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2)
    (Nat.cast_nonneg M)).trans hh)

theorem distinct (hu : Alternates u) (hne : (h,l) ≠ (g,g)) :
    ∀ᶠ n in atTop, pair (u n) h l ≠ pair (u n) g g := by
  by_cases e : h = g
  · subst h
    exact Eventually.of_forall (fun n he => hne (Prod.ext rfl (inv_injective
      (mul_left_cancel (show conj (u n) g * l⁻¹ = conj (u n) g * g⁻¹ from he)))))
  filter_upwards [hu.escape (show g⁻¹ * h ≠ 1 from mt inv_mul_eq_one.mp (Ne.symm e))
    (g⁻¹ * l)] with n hn he
  apply hn
  calc
    _ = (conj (u n) g)⁻¹ * (pair (u n) h l) * l := by simp [pair,conj,mul_assoc]
    _ = _ := by rw [he]; simp [pair]

/-- Difference of the two trace pairings after Fourier truncation, conjugated
so that b itself occurs without a star. -/
def term (a b : G → ℂ) (u g : G) (p : G × G) : ℂ :=
  (star (a p.1) * a p.2) *
    (b (pair u p.1 p.2) - if pair u p.1 p.2 = pair u g g then 1 else 0)

end
end GroupBetti.MW.Fourier
