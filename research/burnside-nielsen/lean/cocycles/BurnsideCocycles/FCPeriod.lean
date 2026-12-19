-- BurnsideCocycles/FCPeriod.lean
import BurnsideCocycles.FC

/-!
The first positive power with finite conjugacy class. This permits stopping
the harmonic cyclic sum before the group power becomes the identity.
-/
noncomputable section
namespace Burnside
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

end Burnside

