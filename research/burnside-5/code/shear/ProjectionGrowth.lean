-- codex-8e3d · #156. Local algebra for PROJECTION.md.
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Equiv.Defs

namespace ProjectionGrowth

variable {G : Type*} [Group G]

def cj (x y : G) := y⁻¹*x*y
def cm (x y : G) := x⁻¹*cj x y
def mid (x y : G) := (x*y⁻¹)^2*x

theorem shift (x y u : G) :
    mid (cj x u) (cj y u) = cj (mid x y) u := by
  simp only [cj, mid, pow_two]
  group

theorem equiv (t : G ≃* G) (x y : G) :
    t (mid x y) = mid (t x) (t y) := by
  simp only [mid, map_pow, map_mul, map_inv]

theorem trivial (x y : G) (five : ∀ a : G, a^5 = 1) :
    mid x y = 1 ↔ x = y⁻¹ := by
  constructor
  · intro h
    calc
      x = (x*y⁻¹)^5*x := by rw [five,one_mul]
      _ = mid x y * y⁻¹ * mid x y := by
        simp only [mid,pow_succ,pow_zero]
        group
      _ = y⁻¹ := by rw [h]; group
  · rintro rfl
    calc
      _ = (y⁻¹)^5 := by simp only [mid,pow_succ,pow_zero]; group
      _ = 1 := five _

theorem next (x y : G) :
    let d := x*y⁻¹
    let v := mid x y
    x = (d^2)⁻¹*v ∧ y = (d^3)⁻¹*v := by
  simp only [mid, pow_succ, pow_zero]
  exact ⟨by group,by group⟩

theorem inverted (d e : G) (five : ∀ a : G, a^5 = 1) :
    mid (cj d e) (cj d e⁻¹)⁻¹ = 1 ↔ cm d e = 1 := by
  rw [trivial _ _ five, inv_inv]
  constructor
  · intro h
    have h2 : cj d (e^2) = d := by
      calc
        _ = cj (cj d e) e := by simp only [cj,pow_two]; group
        _ = d := by rw [h]; unfold cj; group
    have h6 : cj d (e^5*e) = d := by
      calc
        _ = cj (cj (cj d (e^2)) (e^2)) (e^2) := by unfold cj; group
        _ = d := by rw [h2,h2,h2]
    rw [five, one_mul] at h6
    rw [cm, h6, inv_mul_cancel]
  · intro h
    have h1 : cj d e = d := inv_mul_eq_one.mp h |>.symm
    calc
      _ = d := h1
      _ = cj (cj d e) e⁻¹ := by unfold cj; group
      _ = cj d e⁻¹ := by rw [h1]

theorem difference (d u : G) :
    cj u d⁻¹ * (cj u d)⁻¹ = d * ((cj d u⁻¹)^2)⁻¹ * d := by
  simp only [cj,pow_two]
  group

theorem second (d u : G) :
    cm d (cm d u) = cm d (cj d u) := by unfold cm cj; group

-- Two evaluations at (b,n) and (b,b⁻¹ n). Here b = a^n.
theorem images (b n : G) :
    let a := cj b n⁻¹
    let c := cj b n
    let d := cj c n
    let t := b⁻¹*n
    cj b t⁻¹ = cj a b ∧ cj b t = c ∧ cj c t = cj d c⁻¹ := by
  simp only [cj]
  exact ⟨by group,by group,by group⟩

theorem comparison (a b c d h : G) :
    cj d c⁻¹ * h * (cj a b)⁻¹ = d * h * a⁻¹ ↔
      cj (cm d c⁻¹) h = cm a b := by
  constructor
  · intro he
    calc
      _ = h⁻¹*d⁻¹*(cj d c⁻¹ * h * (cj a b)⁻¹)*cj a b := by unfold cm cj; group
      _ = cm a b := by rw [he]; unfold cm cj; group
  · intro he
    calc
      _ = d*h*cj (cm d c⁻¹) h*(cj a b)⁻¹ := by unfold cm cj; group
      _ = d*h*a⁻¹ := by rw [he]; unfold cm cj; group

theorem conjugate (a n : G) :
    cj (cm a (cj a n)) (((n^2)⁻¹*a)⁻¹) = cm (cj a (n^3)) (cj a (n^2))⁻¹ := by
  unfold cm cj
  group

theorem agreement (b c a d : G) (h : cm a (b^2) = cm (d^2) c⁻¹) :
    let w := fun u v => v^2 * cm u (b^2) * b⁻¹ * (v^2)⁻¹
    w (cj a b) (cj d c⁻¹) = w a d := by
  have ha : cm (cj a b) (b^2) = cj (cm a (b^2)) b := by unfold cm cj; group
  dsimp only
  rw [ha,h]
  simp only [cm,cj,pow_two]
  group

#print axioms shift
#print axioms equiv
#print axioms trivial
#print axioms next
#print axioms inverted
#print axioms difference
#print axioms second
#print axioms images
#print axioms comparison
#print axioms conjugate
#print axioms agreement
end ProjectionGrowth
