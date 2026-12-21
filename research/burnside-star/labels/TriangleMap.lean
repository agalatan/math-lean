-- codex-2f29
import Rotation

namespace Burnside5.Burnside.Rotation
open Subgroup Free
variable {G : Type} [Group G]

def left (X Y Z : G) := Y * (Z⁻¹ * X) * (Y⁻¹ * Z)
def mid (X Y Z : G) := X * (Y⁻¹ * Z) * (X⁻¹ * Y)
def right (X Y Z : G) := Z * (X⁻¹ * Y) * (Z⁻¹ * X)

/-- The positive transposition of the triangle has the same product. -/
theorem triangle (h : Five G) (X Y Z : G) (e : X * Y * Z = 1) :
    left X Y Z * mid X Y Z * right X Y Z = 1 := by
  have ez : Z = (X*Y)⁻¹ := eq_inv_of_mul_eq_one_right e
  have cub (a : G) : (a⁻¹)^3 = a^2 := by
    calc
      _ = (a⁻¹)^3 * a^5 := by rw [h, mul_one]
      _ = _ := by rw [inv_pow, inv_mul_eq_iff_eq_mul, ← pow_add]
  have z : mid X Y Z * right X Y Z * left X Y Z = 1 := by
    calc
      _ = X * Y⁻¹ * Z * (X⁻¹)^3 * Y * (Z⁻¹)^3 * X * Y⁻¹ * Z := by
        unfold mid right left
        rw [ez]
        simp only [pow_succ,pow_zero,one_mul]
        group
      _ = X * (Y⁻¹)^4 * Z := by
        rw [cub, cub, ez]
        simp only [pow_succ,pow_zero,one_mul]
        group
      _ = 1 := by
        have u : (Y⁻¹)^4 = Y := by
          rw [inv_pow]
          exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact h Y)
        rwa [u]
  calc
    _ = left X Y Z * (mid X Y Z * right X Y Z * left X Y Z) * (left X Y Z)⁻¹ := by group
    _ = 1 := by rw [z]; group

def flip : B →* B :=
  let a := left (X x y) (Y x y) (Z x y)
  let b := mid (X x y) (Y x y) (Z x y)
  let c := right (X x y) (Y x y) (Z x y)
  lift five (U a b c) (V a b c)

theorem flip_triple :
    flip (X x y) = left (X x y) (Y x y) (Z x y) ∧
    flip (Y x y) = mid (X x y) (Y x y) (Z x y) ∧
    flip (Z x y) = right (X x y) (Y x y) (Z x y) := by
  have m := rebuild five _ _ _ (triangle five _ _ _ (triple five x y))
  unfold X Y Z step at *
  simp only [flip,map_mul,map_inv,map_pow,lift_x,lift_y]
  exact m

theorem flip_words :
    flip d₁ = (d₁ * d₂ * d₁⁻¹)⁻¹ * (d₂⁻¹ * d₁ * d₂) ∧
    flip d₂ = (d₁ * d₂ * d₁⁻¹)⁻¹ * d₂ * (d₁⁻¹ * (d₂⁻¹ * d₁)) := by
  unfold d₁ d₂
  rw [map_mul,map_mul,map_inv,flip_triple.1,flip_triple.2.1,flip_triple.2.2]
  unfold mid left right
  constructor <;> group

theorem flip_preserves : H.map flip ≤ H := by
  have d : H = closure ({d₁,d₂} : Set B) := (differences x y).symm
  have a : d₁ ∈ H := by rw [d]; exact subset_closure (by simp)
  have b : d₂ ∈ H := by rw [d]; exact subset_closure (by simp)
  have i := H.inv_mem a
  have j := H.inv_mem b
  have m := H.inv_mem (H.mul_mem (H.mul_mem a b) i)
  conv_lhs => rw [d, MonoidHom.map_closure, Set.image_pair,flip_words.1,flip_words.2]
  exact (closure_le _).mpr (Set.pair_subset_iff.mpr
    ⟨H.mul_mem m (H.mul_mem (H.mul_mem j a) b),
      H.mul_mem (H.mul_mem m b) (H.mul_mem i (H.mul_mem j a))⟩)

theorem flip_coset : x⁻¹ * flip x ∈ H := by
  have a : d₁ ∈ H := by
    rw [show H = closure ({d₁,d₂} : Set B) from (differences x y).symm]
    exact subset_closure (by simp)
  have b : d₂ ∈ H := by
    rw [show H = closure ({d₁,d₂} : Set B) from (differences x y).symm]
    exact subset_closure (by simp)
  have e : x⁻¹ * flip x = d₂⁻¹ * d₁ * flip d₁⁻¹ := by
    have m : x = Z x y * d₁⁻¹ := by unfold d₁ Z Y X; group
    calc
      _ = (Z x y * d₁⁻¹)⁻¹ * flip (Z x y * d₁⁻¹) := by rw [← m]
      _ = _ := by
        rw [map_mul,flip_triple.2.2]
        unfold right d₁ d₂
        group
  rw [e]
  exact H.mul_mem (H.mul_mem (H.inv_mem b) a)
    (flip_preserves (mem_map_of_mem flip (H.inv_mem a)))

#print axioms flip_coset
#print axioms triangle
#print axioms flip_triple
#print axioms flip_preserves
end Burnside5.Burnside.Rotation
