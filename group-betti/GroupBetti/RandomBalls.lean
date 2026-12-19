-- group-betti/GroupBetti/RandomBalls.lean
import GroupBetti.GirthRates

/-! # Random substitutions on growing free product balls -/
noncomputable section
namespace GroupBetti.MW.Mixed
open Filter Finset Overlap Real
open scoped ENNReal Classical Topology

variable {G I : Type*} [Group G] {len : G → ℕ} {u : FP G I} {m : ℕ}

/-- The minimum cost of a spelling. -/
def freeLen (len : G → ℕ) (u : FP G I) := Nat.find (exists_cost len u)

theorem freeLen_cost (len : G → ℕ) (u : FP G I) :
    Cost len (freeLen len u) u := Nat.find_spec (exists_cost len u)

theorem freeLen_le : freeLen len u ≤ m ↔ u ∈ Ball len m := by
  constructor
  · exact fun h => ⟨_,h,freeLen_cost len u⟩
  · rintro ⟨r,hr,h⟩
    exact (Nat.find_min' (exists_cost len u) h).trans hr

theorem freeLength (I : Type*) (hl : Length len) :
    Length (freeLen (I:=I) len) := by
  have inv (v : FP G I) : freeLen len v⁻¹ ≤ freeLen len v :=
    freeLen_le.mpr ⟨_,le_rfl, (freeLen_cost len v).inv hl.inv⟩
  exact ⟨Nat.eq_zero_of_le_zero (freeLen_le.mpr ⟨_,le_rfl,Cost.empty⟩),
    fun v => le_antisymm (inv v) (by simpa using inv v⁻¹),
    fun a b => freeLen_le.mpr ⟨_,le_rfl,(freeLen_cost len a).mul (freeLen_cost len b)⟩⟩

variable {X : ℕ → I → G} {R : ℕ → ℕ}

/-- Eventual injectivity on the growing ball, and simultaneous radius
control on *all* source balls, for the same homomorphism. -/
theorem growing (hl : Length len) (hX : ∀ᶠ n in atTop, ∀ i, len (X n i) ≤ n)
    (ha : ∀ᶠ n in atTop, Avoid (X n) {g | len g ≤ 2*R n} (2*R n)) :
    ∀ᶠ n in atTop, Set.InjOn (subst (X n)) (Ball len (R n)) ∧
      ∀ m : ℕ, ∀ u ∈ Ball len m, len (subst (X n) u) ≤ m*n := by
  filter_upwards [hX,ha,eventually_ge_atTop 1] with n hx h hn
  refine ⟨injOn_ball hl.one hl.inv hl.mul (fun _ h => h) h,?_⟩
  rintro m u ⟨r,hr,hc⟩
  exact (hc.len_subst hl.one hl.inv hl.mul hx hn).trans (Nat.mul_le_mul_right _ hr)

end GroupBetti.MW.Mixed

namespace GroupBetti.MW.Mixed
open Filter Finset Overlap Real
open scoped ENNReal Classical Topology

variable {G I : Type*} [Group G] {len : G → ℕ} {X : ℕ → I → G} {a θ : ℝ}

/-- The radius can be halved without any asymptotic loss from rounding.
The resulting length function and injectivity control are the hypotheses
of the rapid decay norm comparison. -/
theorem rpow_growing (hl : Length len) (ha : 0 < a)
    (hX : ∀ᶠ n in atTop, ∀ i, len (X n i) ≤ n)
    (hv : ∀ᶠ n : ℕ in atTop,
      Avoid (X n) {g | len g ≤ ⌊a * (n:ℝ)^θ⌋₊} ⌊a * (n:ℝ)^θ⌋₊) :
    ∀ᶠ n : ℕ in atTop, Set.InjOn (subst (X n))
      {u | (freeLen len u : ℝ) ≤ a/2 * (n:ℝ)^θ} ∧
      ∀ u, len (subst (X n) u) ≤ freeLen len u*n := by
  let R (n : ℕ) := ⌊a/2 * (n:ℝ)^θ⌋₊
  have hh (n : ℕ) : 2*R n ≤ ⌊a * (n:ℝ)^θ⌋₊ := by
    apply Nat.le_floor
    push_cast
    have h : (R n : ℝ) ≤ a/2 * (n:ℝ)^θ := Nat.floor_le (by positivity)
    linarith
  have hb : ∀ᶠ n in atTop, Avoid (X n) {g | len g ≤ 2*R n} (2*R n) := by
    filter_upwards [hv] with n hn
    exact hn.mono (fun g hg => le_trans hg (hh n)) (hh n)
  filter_upwards [growing hl hX hb] with n hn
  exact ⟨hn.1.mono fun u hu => freeLen_le.mp (Nat.le_floor hu),
    fun u => hn.2 _ u (freeLen_le.mp le_rfl)⟩

end GroupBetti.MW.Mixed
