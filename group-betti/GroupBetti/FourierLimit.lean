-- group-betti/GroupBetti/FourierLimit.lean
import GroupBetti.Fourier

/-! # The finite Fourier truncation argument
The analytic input at this stage is a uniform finite truncation estimate
for the trace pairing. Convergence of the distinguished coefficient follows
from the group geometry and finite Bessel estimates. -/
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

def Truncation (u : ι → G) (g : G) (a : G → ℂ) (b : ι → G → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ E : Finset G, g ∈ E ∧ 1 ∉ E ∧
    ∀ n, ‖∑ p ∈ E ×ˢ E, term a (b n) (u n) g p‖ ≤ ε

theorem negligible (hu : Alternates u) (hv : Alternates (fun n => (u n)⁻¹))
    (hg : g ≠ 1) (hb : ∀ n, Bessel (b n))
    (hi : ∀ n, Invariant (b n) (pair (u n) g g)) (a : G → ℂ)
    {E : Finset G} (hE : 1 ∉ E) :
    Tendsto (fun n => ∑ p ∈ (E ×ˢ E).erase (g,g), term a (b n) (u n) g p) atTop (𝓝 0) := by
  have ht (p : G × G) (hp : p ∈ (E ×ˢ E).erase (g,g)) :
      Tendsto (fun n => term a (b n) (u n) g p) atTop (𝓝 0) := by
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hh,hl⟩ := mem_product.mp hp
    have hc := offdiag hu hv hg (show p.1 ≠ 1 from fun e => hE (e ▸ hh))
      (show p.2 ≠ 1 from fun e => hE (e ▸ hl)) hne hb hi
    have hc' := hc.const_mul (star (a p.1) * a p.2)
    rw [mul_zero] at hc'
    apply hc'.congr'
    filter_upwards [distinct (h:=p.1) (l:=p.2) hu hne] with n hn
    simp [term,hn]
  simpa using tendsto_finsetSum _ ht

theorem diagonal (hu : Alternates u) (hv : Alternates (fun n => (u n)⁻¹))
    (hg : g ≠ 1) (hb : ∀ n, Bessel (b n))
    (hi : ∀ n, Invariant (b n) (pair (u n) g g)) (ha : a g ≠ 0)
    (ht : Truncation u g a b) :
    Tendsto (fun n => b n (pair (u n) g g)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := star (a g) * a g
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (mul_ne_zero (star_ne_zero.mpr ha) ha)
  have hd : 0 < ‖c‖ * ε / 2 := by positivity
  obtain ⟨E,hgE,hE,hbound⟩ := ht _ hd
  filter_upwards [(Metric.tendsto_nhds.mp (negligible hu hv hg hb hi a hE)) _ hd] with n hn
  rw [dist_zero_right] at hn
  have he : (g,g) ∈ E ×ˢ E := mem_product.mpr (And.intro hgE hgE)
  have heq : term a (b n) (u n) g (g,g) =
      (∑ p ∈ E ×ˢ E, term a (b n) (u n) g p) -
        ∑ p ∈ (E ×ˢ E).erase (g,g), term a (b n) (u n) g p :=
    eq_sub_iff_add_eq.mpr (add_sum_erase _ _ he)
  have h := (norm_sub_le _ _).trans_lt (add_lt_add_of_le_of_lt (hbound n) hn)
  rw [← heq, term, ite_eq_left rfl, norm_mul] at h
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left (by convert h using 1; ring) hc.le

end
end GroupBetti.MW.Fourier
