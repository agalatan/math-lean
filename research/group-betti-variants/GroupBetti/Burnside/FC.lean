-- group-betti/GroupBetti/Burnside/FC.lean
import GroupBetti.Burnside.Cyclic

/-! # Harmonic cocycles on finite conjugacy classes and periods of powers -/

noncomputable section

/-!
Harmonic cocycles on finite conjugacy classes. The sum of the increments on
a finite conjugacy class gives a canonical vector. The coboundary of this
vector is the sum of the linear differences on the cocycle. Taking the mean
over the generating set and using positivity gives two fixed-vector tests.
-/

namespace GroupBetti.Burnside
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

end GroupBetti.Burnside

/-!
The first positive power with finite conjugacy class. This permits stopping
the harmonic cyclic sum before the group power becomes the identity.
-/

namespace GroupBetti.Burnside
open Finset
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

private def returnsFC (w : G) (i : ℕ) : Prop :=
  0 < i ∧ (Set.range (fun g : G => g * w^i * g⁻¹)).Finite

/-- Least positive index with finite conjugacy class, or zero if none exists. -/
def r (w : G) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, returnsFC w i then Nat.find h else 0

private theorem returns_of_pow {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) :
    returnsFC w m := by
  refine ⟨hm, ?_⟩
  apply (Set.finite_singleton (1 : G)).subset
  rintro _ ⟨x, rfl⟩
  simp [hp]

private theorem r_spec {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) :
    returnsFC w (r w) := by
  classical
  have hex : ∃ i : ℕ, returnsFC w i := ⟨m, returns_of_pow hm hp⟩
  rw [r, dite_eq_left hex]
  exact Nat.find_spec hex

theorem r_positive {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) : 0 < r w :=
  (r_spec hm hp).1

theorem r_le {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) : r w ≤ m := by
  classical
  have hex : ∃ i : ℕ, returnsFC w i := ⟨m, returns_of_pow hm hp⟩
  rw [r, dite_eq_left hex]
  exact Nat.find_min' hex (returns_of_pow hm hp)

theorem r_finite {w : G} {m : ℕ} (hm : 0 < m) (hp : w^m = 1) :
    (Set.range (fun g : G => g * w^(r w) * g⁻¹)).Finite :=
  (r_spec hm hp).2

theorem r_infinite {w : G} {i : ℕ} (hi : 0 < i) (hlt : i < r w) :
    (Set.range (fun g : G => g * w^i * g⁻¹)).Infinite := by
  classical
  intro hf
  have hex : ∃ j : ℕ, returnsFC w j := ⟨i, hi, hf⟩
  rw [r, dite_eq_left hex] at hlt
  exact Nat.find_min hex hlt ⟨hi,hf⟩

theorem conj_class_infinite (s h : G)
    (hi : (Set.range (fun z : G => z*h*z⁻¹)).Infinite) :
    (Set.range (fun z : G => z*(s*h*s⁻¹)*z⁻¹)).Infinite := by
  apply hi.mono
  rintro _ ⟨x, rfl⟩
  exact ⟨x*s⁻¹, by simp [mul_assoc]⟩

/-- The positive-index translates in this cyclic sum use powers with infinite
conjugacy class. Completeness and properness of the action play no role. -/
theorem harmonic_split_sum (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0)
    (u v : G) {m : ℕ} (hm : 0 < m) (hp : (u*v⁻¹)^m = 1) :
    (∑ i ∈ range (r (u*v⁻¹)), π ((u*v⁻¹)^i) (b u - b v)) = 0 := by
  let g := u*v⁻¹
  have huv : b u = b g + π g (b v) := by
    rw [← hb, show g*v=u by simp [g]]
  have aux (n : ℕ) :
      (∑ i ∈ range n, π (g^i) (b u - b v)) = b (g^n) + π (g^n) (b v) - b v := by
    induction n with
    | zero => simp [cocycle_one hb]
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, hb, rep_mul, huv, map_sub, map_add]
      abel
  change (∑ i ∈ range (r g), π (g^i) (b u - b v)) = 0
  change g^m = 1 at hp
  have he : (g^(r g))^m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hp, one_pow]
  have hf := r_finite hm hp
  rw [aux, harmonic_fc_fixed S hsym hgen hb hh hf v,
    harmonic_fc_zero S hsym hgen hb hh hf hm he, zero_add, sub_self]

end GroupBetti.Burnside

end
