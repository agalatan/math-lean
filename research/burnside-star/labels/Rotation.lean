-- codex-2f29
import Burnside5.Core.Free

/-! A cyclic change of free Burnside generators preserving the step subgroup. -/
namespace Burnside5.Burnside.Rotation
open Subgroup
variable {G : Type} [Group G]

def step (t c : G) := t ^ 2 * c * t⁻¹
def X (t c : G) := t * c⁻¹ * step t c
def Y (t c : G) := t * c⁻¹
def Z (t c : G) := t * step t c
def U (x y z : G) := z * x⁻¹ * y
def V (x y z : G) := y⁻¹ * U x y z

theorem triple (h : Five G) (t c : G) : X t c * Y t c * Z t c = 1 := by
  calc
    _ = t * c⁻¹ * (t ^ 5) * c * t⁻¹ := by
      unfold X Y Z step
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [h]; group

theorem recover (t c : G) :
    U (X t c) (Y t c) (Z t c) = t ∧ V (X t c) (Y t c) (Z t c) = c := by
  unfold V U X Y Z
  constructor <;> group

theorem rebuild (h : Five G) (x y z : G) (r : x * y * z = 1) :
    X (U x y z) (V x y z) = x ∧ Y (U x y z) (V x y z) = y ∧
    Z (U x y z) (V x y z) = z := by
  have ez : z = (x*y)⁻¹ := eq_inv_of_mul_eq_one_right r
  have u : U x y z = y⁻¹ * (x⁻¹)^2 * y := by unfold U; rw [ez,pow_two]; group
  have e : step (U x y z) (V x y z) = y⁻¹ * x := by
    calc
      _ = y⁻¹ * (x^5)⁻¹ * x := by
        unfold step V
        rw [u]
        simp only [pow_succ,pow_zero,one_mul]
        group
      _ = _ := by rw [h]; group
  unfold X Y Z
  rw [e]
  unfold V U
  constructor
  · group
  constructor <;> group

theorem differences (t c : G) :
    closure ({(Y t c)⁻¹ * X t c, (Y t c)⁻¹ * Z t c} : Set G) =
      closure ({c,step t c} : Set G) := by
  rw [show (Y t c)⁻¹ * X t c = step t c by unfold X Y; group,
      show (Y t c)⁻¹ * Z t c = c * step t c by unfold Y Z; group]
  apply le_antisymm
  · apply (closure_le _).mpr
    exact Set.pair_subset_iff.mpr ⟨subset_closure (by simp),
      mul_mem (subset_closure (by simp)) (subset_closure (by simp))⟩
  · apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    let D := closure ({step t c, c * step t c} : Set G)
    have a : step t c ∈ D := subset_closure (by simp)
    have b : c * step t c ∈ D := subset_closure (by simp)
    exact ⟨by change c ∈ D; simpa only [mul_inv_cancel_right] using D.mul_mem b (D.inv_mem a), a⟩

open Free

/-- This endomorphism sends the ordered pair of generators to the first
two entries of the triple. Its inverse is explicit. -/
def basis : B →* B := lift five (X x y) (Y x y)
def unbasis : B →* B := lift five (U x y (x*y)⁻¹) (V x y (x*y)⁻¹)

theorem inverse : unbasis.comp basis = MonoidHom.id B ∧
    basis.comp unbasis = MonoidHom.id B := by
  have e := rebuild five x y (x*y)⁻¹ (mul_inv_cancel _)
  have f : (X x y * Y x y)⁻¹ = Z x y := (eq_inv_of_mul_eq_one_right (triple five x y)).symm
  have ux : unbasis x = U x y (x*y)⁻¹ := lift_x five _ _
  have uy : unbasis y = V x y (x*y)⁻¹ := lift_y five _ _
  have bx : basis x = X x y := lift_x five _ _
  have by' : basis y = Y x y := lift_y five _ _
  constructor
  · apply Free.hom_ext
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bx, X, step, map_mul, map_inv,
        map_pow, ux, uy]
      exact e.1
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, by', Y, map_mul, map_inv, ux, uy]
      exact e.2.1
  · apply Free.hom_ext
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ux, U, map_mul, map_inv, bx, by', f]
      exact (recover x y).1
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, uy, V, U, map_mul, map_inv, bx, by', f]
      exact (recover x y).2

def spin : B →* B := lift five (U (Y x y) (Z x y) (X x y)) (V (Y x y) (Z x y) (X x y))

theorem cycle : spin (X x y) = Y x y ∧ spin (Y x y) = Z x y ∧ spin (Z x y) = X x y := by
  have e : Y x y * Z x y * X x y = 1 := by
    calc
      _ = (X x y)⁻¹ * (X x y * Y x y * Z x y) * X x y := by group
      _ = 1 := by rw [triple five]; group
  have m := rebuild five _ _ _ e
  have sx : spin x = U (Y x y) (Z x y) (X x y) := lift_x five _ _
  have sy : spin y = V (Y x y) (Z x y) (X x y) := lift_y five _ _
  unfold X Y Z step at *
  simp only [map_mul,map_inv,map_pow,sx,sy]
  exact m

theorem cube : spin.comp (spin.comp spin) = MonoidHom.id B := by
  have e (w : B) : spin (spin (spin w)) = w → (spin.comp (spin.comp spin)) w = w :=
    fun h => h
  have a : spin (spin (spin (X x y))) = X x y := by rw [cycle.1,cycle.2.1,cycle.2.2]
  have b : spin (spin (spin (Y x y))) = Y x y := by rw [cycle.2.1,cycle.2.2,cycle.1]
  have d : spin (spin (spin (Z x y))) = Z x y := by rw [cycle.2.2,cycle.1,cycle.2.1]
  let f := spin.comp (spin.comp spin)
  have eu : f (U (X x y) (Y x y) (Z x y)) = U (X x y) (Y x y) (Z x y) := by
    unfold U
    simp only [map_mul,map_inv,e _ a,e _ b,e _ d,f]
  have ev : f (V (X x y) (Y x y) (Z x y)) = V (X x y) (Y x y) (Z x y) := by
    rw [V, map_mul,map_inv,eu]
    rw [show f (Y x y) = Y x y from e _ b]
  rw [(recover x y).1] at eu
  rw [(recover x y).2] at ev
  exact Free.hom_ext eu ev

/-- The order divides three by the calculation on the free basis. -/
def rotation : MulAut B where
  toFun := spin
  invFun := fun w => spin (spin w)
  left_inv := fun w => DFunLike.congr_fun cube w
  right_inv := fun w => DFunLike.congr_fun cube w
  map_mul' := map_mul spin

def H : Subgroup B := closure ({y, step x y} : Set B)
def d₁ : B := (Y x y)⁻¹ * X x y
def d₂ : B := (Y x y)⁻¹ * Z x y

theorem action : spin d₁ = d₂⁻¹ ∧ spin d₂ = d₂⁻¹ * d₁ := by
  unfold d₁ d₂
  rw [map_mul, map_mul, map_inv, cycle.1, cycle.2.1, cycle.2.2]
  constructor <;> group

theorem preserves : H.map spin = H := by
  have d : H = closure ({d₁,d₂} : Set B) := (differences x y).symm
  rw [d, MonoidHom.map_closure, Set.image_pair, action.1, action.2]
  apply le_antisymm
  · apply (closure_le _).mpr
    have e : d₂⁻¹ ∈ closure ({d₁,d₂} : Set B) := inv_mem (subset_closure (by simp))
    exact Set.pair_subset_iff.mpr ⟨e, mul_mem e (subset_closure (by simp))⟩
  · apply (closure_le _).mpr
    let L := closure ({d₂⁻¹,d₂⁻¹ * d₁} : Set B)
    have a : d₂ ∈ L := by
      simpa only [inv_inv] using L.inv_mem (show d₂⁻¹ ∈ L from subset_closure (by simp))
    have b : d₂⁻¹ * d₁ ∈ L := subset_closure (by simp)
    exact Set.pair_subset_iff.mpr ⟨by change d₁ ∈ L; simpa using L.mul_mem a b, a⟩

theorem same_coset : x⁻¹ * spin x ∈ H := by
  have a : y ∈ H := subset_closure (by simp)
  have b : step x y ∈ H := subset_closure (by simp)
  have e : x⁻¹ * spin x = y⁻¹ * step x y * y * step x y := by
    rw [spin, lift_x, U, X, Y, Z]
    group
  rw [e]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem a) b) a) b

#print axioms inverse
#print axioms rotation
#print axioms action
#print axioms preserves
#print axioms same_coset

end Burnside5.Burnside.Rotation
