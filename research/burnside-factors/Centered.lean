-- codex-8e3d, #447. From one collision to a finite family of common steps.
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Group

namespace Centered

variable {G : Type*} [Group G]

def cj (x y : G) : G := y⁻¹ * x * y

def path (ψ : G →* G) (t : G) : ℕ → G
  | 0 => 1
  | n+1 => t * ψ (path ψ t n)

/-- Follow a rotated path, starting with just one edge. -/
theorem follow (ψ : G →* G) {s t : G} (edge : cj s t = ψ s) (n : ℕ) :
    cj s (path ψ t n) = ψ^[n] s := by
  induction n with
  | zero => simp [path,cj]
  | succ n ih =>
    rw [path, Function.iterate_succ_apply', ← ih]
    have h : ∀ a b : G, cj s (a*b) = cj (cj s a) b := by
      intro a b
      unfold cj
      group
    rw [h,edge]
    simp only [cj, map_mul, map_inv]

def turn (σ : G →* G) (t : G) : G → G := fun y => t * σ y * t⁻¹

def norm (σ : G →* G) (t : G) := t * σ t * σ (σ t) * σ (σ (σ t)) * σ (σ (σ (σ t)))

theorem fifth (σ : G →* G) (t : G) (period : ∀ x : G, σ (σ (σ (σ (σ x)))) = x)
    (y : G) : (turn σ t)^[5] y = norm σ t * y * (norm σ t)⁻¹ := by
  change turn σ t (turn σ t (turn σ t (turn σ t (turn σ t y)))) = _
  simp only [turn, norm, map_mul, map_inv, period]
  group

/-- The reflection exchanges the steps and inverts them. A single
backward coincidence suffices for both neighbors and commutation.
The mixed-orbit theorem and the identification of the generated
subgroup are separate paper inputs. -/
theorem common (σ ε : G →* G) (t d s : G)
    (period : ∀ x : G, σ (σ (σ (σ (σ x)))) = x)
    (hs : norm σ t = s) (prev : σ d = t)
    (es : ε s = s⁻¹) (et : ε t = d⁻¹) (ed : ε d = t⁻¹)
    (back : cj s t⁻¹ = cj s d⁻¹) :
    Commute s (cj s t) ∧ ∀ i : ℕ,
      cj s ((turn σ t)^[i] t) = cj s t ∧
      cj s (((turn σ t)^[i] t)⁻¹) = cj s t⁻¹ := by
  have front : cj s d = cj s t := by
    have e := congrArg ε back
    simp only [cj, map_mul, map_inv, es, et, ed, inv_inv] at e
    simpa only [cj,mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv e
  have fix : turn σ t s = s := by
    rw [← hs]
    simp only [turn, norm, map_mul, period]
    group
  have step : turn σ t d = t := by simp [turn,prev]
  have move (y : G) : turn σ t (cj s y) = cj s (turn σ t y) := by
    have h : turn σ t (cj s y) = cj (turn σ t s) (turn σ t y) := by
      simp only [turn,cj,map_mul,map_inv]
      group
    rw [h,fix]
  have rev (y : G) : turn σ t y⁻¹ = (turn σ t y)⁻¹ := by
    simp only [turn,map_inv]
    group
  have f : turn σ t (cj s t) = cj s t := by
    calc
      _ = turn σ t (cj s d) := congrArg _ front.symm
      _ = _ := by rw [move,step]
  have b : turn σ t (cj s t⁻¹) = cj s t⁻¹ := by
    calc
      _ = turn σ t (cj s d⁻¹) := congrArg _ back
      _ = _ := by rw [move,rev,step]
  constructor
  · have h := fifth σ t period (cj s t)
    rw [hs, Function.iterate_fixed f] at h
    exact show s * cj s t = cj s t * s from by
      calc
        _ = s * cj s t * s⁻¹ * s := by group
        _ = _ := by rw [← h]
  · intro i
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← rev, ← move, ← move, ih.1, ih.2]
      exact ⟨f,b⟩

private theorem noCycle {Y : Type*} (g : Y → Y) (x y z : Y)
    (period : g^[25] x = x) (h : g x = y) (k : g y = z) (l : g z = x) :
    y = x := by
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, h, k, l] using period

private theorem noSwap {Y : Type*} (g : Y → Y) (x y : Y)
    (period : g^[25] x = x) (h : g x = y) (k : g y = x) :
    y = x := by
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, h, k] using period

/-- A reflected match cannot identify two different nonzero indices.
Here act k is the given map followed by rotation through k. -/
theorem separate {Y : Type*} (row : Fin 5 → Y) (inj : Function.Injective row)
    (act : Fin 5 → Y → Y) (period : ∀ k x, (act k)^[25] x = x)
    (i j : Fin 5) (hi : i ≠ 0) (hj : j ≠ 0)
    (zero : ∀ k, act k (row 0) = row k)
    (match₁ : ∀ k, act k (row j) = row (i+k))
    (match₂ : ∀ k, act k (row (-i)) = row (-j+k)) :
    i = j := by
  by_contra hn
  have split : ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → a ≠ b →
      a+b = 0 ∨ a+b = -a ∨ -b + -a = b := by decide
  have left : ∀ a : Fin 5, -a+a = 0 := by decide
  have right : ∀ a : Fin 5, a + -a = 0 := by decide
  have nz : ∀ a : Fin 5, -a = 0 → a = 0 := by decide
  rcases split i j hi hj hn with e|e|e
  · exact hj (inj (noSwap (act j) (row 0) (row j) (period _ _) (zero j)
      (by rw [match₁,e])))
  · exact hj (inj (noCycle (act j) (row 0) (row j) (row (-i)) (period _ _) (zero j)
      (by rw [match₁,e]) (by rw [match₂,left])))
  · have h := inj (noCycle (act (-i)) (row 0) (row (-i)) (row j) (period _ _)
      (zero _) (by rw [match₂,e]) (by rw [match₁,right]))
    exact hi (nz i h)

end Centered
