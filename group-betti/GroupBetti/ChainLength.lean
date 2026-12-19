-- group-betti/GroupBetti/ChainLength.lean
import GroupBetti.Chain

/-! # Length bounds for the vertices of a mixed word

No geometric hypothesis on the group length beyond the three usual
axioms is needed. A transition costs one intervening coefficient and
at most two walks, independently of the signs at its ends.
-/

namespace GroupBetti.MW.Chain

variable {G I : Type*} [Group G]
variable {P : I → ℕ → G} {A : Finset G} {n d : ℕ}

private theorem anchor_prefix (C : Chain P A n d) (len : G → ℕ) (T : ℕ)
    (h1 : len 1 = 0) (hi : ∀ g, len g⁻¹ = len g)
    (hm : ∀ g h, len (g*h) ≤ len g + len h)
    (ha : ∀ g ∈ A, len g ≤ T) (hp : ∀ u j, j ≤ n → len (P u j) ≤ n)
    (i : ℕ) (hl : 1 ≤ i) (h : i ≤ d) :
    len (C.anchor i) ≤ i * (2*n+T) := by
  induction i with
  | zero => omega
  | succ i ih =>
    let x := if i = 0 then (1 : G) else C.anchor i * P (C.who i) (C.leave i)
    let y := C.anchor (i+1)
    let z := P (C.who (i+1)) (C.enter (i+1))
    have hg : x⁻¹ * (y * z) ∈ A := by
      have hg := C.gap i (by omega)
      rw [ite_eq_right (show i + 1 ≠ d + 1 by omega)] at hg
      exact hg
    have hx : len x ≤ i * (2*n+T) + n := by
      dsimp only [x]
      split
      · rw [h1]; omega
      · have ho := C.orient i (by omega) (by omega)
        exact (hm _ _).trans (Nat.add_le_add (ih (by omega) (by omega))
          (hp _ _ (by omega)))
    have hz : len z ≤ n := by
      have ho := C.orient (i+1) hl h
      exact hp _ _ (by omega)
    have hy : y = x * (x⁻¹ * (y*z)) * z⁻¹ := by group
    calc
      len (C.anchor (i+1)) = len (x * (x⁻¹ * (y*z)) * z⁻¹) := congrArg len hy
      _ ≤ len (x * (x⁻¹ * (y*z))) + len z⁻¹ := hm _ _
      _ ≤ (len x + len (x⁻¹ * (y*z))) + len z⁻¹ := Nat.add_le_add_right (hm _ _) _
      _ ≤ (i+1)*(2*n+T) := by
        rw [hi, Nat.succ_mul]
        have := ha _ hg
        omega

/-- All positive beginnings of variable occurrences have bounded length. -/
theorem anchor_length (C : Chain P A n d) (len : G → ℕ) (T : ℕ)
    (h1 : len 1 = 0) (hi : ∀ g, len g⁻¹ = len g)
    (hm : ∀ g h, len (g*h) ≤ len g + len h)
    (ha : ∀ g ∈ A, len g ≤ T) (hp : ∀ u j, j ≤ n → len (P u j) ≤ n)
    (i : ℕ) (hl : 1 ≤ i) (h : i ≤ d) :
    len (C.anchor i) ≤ (d+1)*(2*n+T) :=
  (C.anchor_prefix len T h1 hi hm ha hp i hl h).trans
    (Nat.mul_le_mul_right _ (by omega))

/-- The estimate includes interior vertices and the two sentinels. -/
theorem vertex_length (C : Chain P A n d) (len : G → ℕ) (T : ℕ)
    (h1 : len 1 = 0) (hi : ∀ g, len g⁻¹ = len g)
    (hm : ∀ g h, len (g*h) ≤ len g + len h)
    (ha : ∀ g ∈ A, len g ≤ T) (hp : ∀ u j, j ≤ n → len (P u j) ≤ n)
    (i j : ℕ) (h : i ≤ d+1) (hj : j ≤ n) :
    len (C.vertex i j) ≤ (d+1)*(2*n+T) := by
  unfold vertex
  split
  · rw [h1]; omega
  · have hid : i ≤ d := by omega
    have hl := C.anchor_prefix len T h1 hi hm ha hp i (by omega) hid
    have hx := hl.trans (Nat.mul_le_mul_right _ hid)
    refine (hm _ _).trans ((Nat.add_le_add hx (hp _ _ hj)).trans ?_)
    rw [Nat.succ_mul d]; omega

/-- The prefix hypothesis in both length bounds follows from unit steps. -/
theorem prefix_of_steps (len : G → ℕ) (h1 : len 1 = 0)
    (hm : ∀ g h, len (g*h) ≤ len g + len h)
    (hstart : ∀ u, P u 0 = 1)
    (hstep : ∀ u i, i < n → len ((P u i)⁻¹ * P u (i+1)) ≤ 1) :
    ∀ u j, j ≤ n → len (P u j) ≤ n := by
  intro u j hj
  refine Nat.le_trans ?_ hj
  induction j with
  | zero => rw [hstart, h1]
  | succ j ih =>
    have hb := hm (P u j) ((P u j)⁻¹ * P u (j+1))
    rw [mul_inv_cancel_left] at hb
    exact hb.trans (Nat.add_le_add (ih (by omega)) (hstep u j hj))

end GroupBetti.MW.Chain
