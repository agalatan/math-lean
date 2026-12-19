-- BurnsideCocycles/FC.lean
import BurnsideCocycles.Cyclic

/-!
Harmonic cocycles on finite conjugacy classes. The sum of the increments on
a finite conjugacy class gives a canonical vector. The coboundary of this
vector is the sum of the linear differences on the cocycle. Taking the mean
over the generating set and using positivity gives two fixed-vector tests.
-/
noncomputable section
namespace Burnside
open Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

private theorem fixed_of_sum (π : Rep G E) (D : Finset G) (v : E)
    (hs : ∑ k ∈ D, (v - π k v) = 0) : ∀ k ∈ D, π k v = v := by
  have he (k : G) : ‖π k v - v‖ ^ 2 = 2 * ⟪v - π k v, v⟫ := by
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have hz : ∑ k ∈ D, ‖π k v - v‖ ^ 2 = 0 := by
    simp_rw [he, ← mul_sum, ← sum_inner, hs, inner_zero_left, mul_zero]
  intro k hk
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz k hk
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

private theorem sum_conjugates (hb : Cocycle π b) {h : G}
    (hfin : (Set.range (fun g : G => g*h*g⁻¹)).Finite) (g : G) :
    ∑ k ∈ hfin.toFinset, (b g - π k (b g)) =
      (∑ k ∈ hfin.toFinset, b k) - π g (∑ k ∈ hfin.toFinset, b k) := by
  have perm (g : G) (k : G) (hk : k ∈ hfin.toFinset) : g*k*g⁻¹ ∈ hfin.toFinset := by
    obtain ⟨x, rfl⟩ := hfin.mem_toFinset.mp hk
    exact hfin.mem_toFinset.mpr ⟨g*x, by simp only [mul_inv_rev, mul_assoc]⟩
  have hp : ∑ k ∈ hfin.toFinset, b (g⁻¹*k*g) = ∑ k ∈ hfin.toFinset, b k := by
    apply sum_bij' (fun k _ => g⁻¹*k*g) (fun k _ => g*k*g⁻¹)
    · intro k hk
      simpa only [inv_inv] using perm g⁻¹ k hk
    · exact perm g
    · intro k _
      simp [mul_assoc]
    · intro k _
      simp [mul_assoc]
    · intro k _
      rfl
  have he (k : G) : b g - π k (b g) = b k - π g (b (g⁻¹*k*g)) := by
    have hh := hb g (g⁻¹*k*g)
    rw [← mul_assoc, mul_inv_cancel_left, hb k g] at hh
    exact sub_eq_sub_iff_add_eq_add.mpr hh.symm
  simp_rw [he, sum_sub_distrib, ← map_sum, hp]

/-- Every element with a finite conjugacy class fixes all values of a
harmonic cocycle. No completeness or exponent assumption is needed. -/
theorem harmonic_fc_fixed (S : Finset G) (_hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) {h : G}
    (hfin : (Set.range (fun g : G => g*h*g⁻¹)).Finite) (g : G) : π h (b g) = b g := by
  let u := ∑ k ∈ hfin.toFinset, b k
  have hs : ∑ s ∈ S, (u - π s u) = 0 := by
    unfold u
    simp_rw [← sum_conjugates hb hfin]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [sum_sub_distrib, ← map_sum, hh, map_zero, sub_self]
  have hfix : π g u = u := by
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs' => exact fixed_of_sum π S u hs s hs'
    | one => simp
    | mul x y _ _ hx hy => rw [rep_mul, hy, hx]
    | inv x _ hx =>
      apply (π x).injective
      rw [← rep_mul, mul_inv_cancel, hx]
      simp
  refine fixed_of_sum π hfin.toFinset (b g) ?_ h (hfin.mem_toFinset.mpr ⟨1, by simp⟩)
  rw [sum_conjugates hb hfin]
  exact sub_eq_zero.mpr hfix.symm

/-- A torsion element with finite conjugacy class is killed by the cocycle. -/
theorem harmonic_fc_zero (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) {h : G}
    (hfin : (Set.range (fun g : G => g*h*g⁻¹)).Finite)
    {m : ℕ} (hm : 0 < m) (hp : h^m = 1) : b h = 0 := by
  have he (i : ℕ) : π (h^i) (b h) = b h := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', rep_mul, ih, harmonic_fc_fixed S hsym hgen hb hh hfin h]
  have hz := cyclic_sum hb hp
  simp_rw [he, sum_const, card_range] at hz
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by positivity)

end Burnside

