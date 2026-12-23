import StatementAndAdjacency
import Mathlib.GroupTheory.Nilpotent

/- codex-2f29. The shear x ↦ y⁻¹ x fixes positive-depth Engel iterates.
   On the simultaneous inversion of an iterate it acts by conjugation by y. -/
namespace Wheel125.Mirror
open BurnsideFrontier Subgroup

variable {G H : Type*} [Group G] [Group H]

def cj (a b : G) : G := b⁻¹ * a * b
def E (x y : G) : ℕ → G
  | 0 => x
  | n+1 => (E x y n)⁻¹ * cj (E x y n) y

def mid (u v : G) : G := (u * v⁻¹)^2 * u
def entry (x y : G) (n i : ℕ) := cj (E x y n) (y^i)
def probe (x y : G) (n i : ℕ) :=
  mid (entry x y n i) (entry x⁻¹ y⁻¹ n i)

theorem recover (five : IsExponentFive G) (u v : G) :
    mid u v * u⁻¹ * mid u v = v := by
  calc
    _ = (u * v⁻¹)^5 * v := by
      unfold mid
      rw [show (5 : ℕ) = 4+1 from rfl, pow_succ (u*v⁻¹) 4]
      group
    _ = v := by rw [five,one_mul]

theorem left_fixed (x y : G) (n : ℕ) :
    E (y⁻¹*x) y (n+1) = E x y (n+1) := by
  induction n with
  | zero => simp only [E,cj]; group
  | succ n ih => rw [E,ih,← E]

theorem right_step (x y : G) (n : ℕ) :
    E (x*y) y⁻¹ (n+1) = cj (E x y⁻¹ (n+1)) y := by
  induction n with
  | zero => simp only [E,cj]; group
  | succ n ih =>
    rw [E,ih]
    conv_rhs => rw [E]
    unfold cj
    group

theorem commute_cj (u y : G) (i : ℕ) : cj (cj u y) (y^i) = cj (cj u (y^i)) y := by
  have h := (Commute.refl y).pow_right i
  calc
    _ = cj u (y * y^i) := by unfold cj; group
    _ = cj u (y^i * y) := by rw [h.eq]
    _ = _ := by unfold cj; group

theorem translate (x y : G) (n i : ℕ) :
    probe (y⁻¹*x) y (n+1) i =
      mid (entry x y (n+1) i) (cj (entry x⁻¹ y⁻¹ (n+1) i) y) := by
  unfold probe entry
  rw [left_fixed,mul_inv_rev,inv_inv,right_step,inv_pow]
  unfold cj
  group

theorem natural (f : G →* H) (x y : G) (n : ℕ) :
    f (E x y n) = E (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [E,cj,map_mul,map_inv,ih]

theorem mapProbe (f : G →* H) (x y : G) (n i : ℕ) :
    f (probe x y n i) = probe (f x) (f y) n i := by
  simp only [probe,mid,entry,cj,map_mul,map_inv,map_pow,natural]

theorem cj_inj (t : G) : Function.Injective (fun w : G => cj w t) := by
  intro u v h
  exact mul_left_cancel (mul_right_cancel (show t⁻¹*u*t=t⁻¹*v*t from h))

theorem same (five : IsExponentFive G) {x y : G} {n i : ℕ}
    (h : probe (y⁻¹*x) y (n+1) i = probe x y (n+1) i) :
    E x⁻¹ y⁻¹ (n+1+1) = 1 := by
  rw [translate] at h
  let u := entry x y (n+1) i
  let v := entry x⁻¹ y⁻¹ (n+1) i
  have a : cj v y = v := by
    calc
      _ = mid u (cj v y) * u⁻¹ * mid u (cj v y) := (recover five _ _).symm
      _ = v := by
        change mid u (cj v y) = mid u v at h
        rw [h,recover five]
  have b : cj v y⁻¹ = v := by
    calc
      _ = cj (cj v y) y⁻¹ := by rw [a]
      _ = _ := by unfold cj; group
  have d : cj (E x⁻¹ y⁻¹ (n+1)) y⁻¹ = E x⁻¹ y⁻¹ (n+1) := by
    apply cj_inj ((y⁻¹)^i)
    dsimp only
    rw [commute_cj]
    exact b
  rw [E,d,inv_mul_cancel]

#print axioms same
end Wheel125.Mirror
