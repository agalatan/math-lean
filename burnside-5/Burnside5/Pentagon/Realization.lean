-- Burnside5/Pentagon/Realization.lean
import Burnside5.Pentagon.Pentagon
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Burnside5

/-! A concrete shear extension of the two-generator free group of exponent five.
The construction of B and its universal property follow Burnside/Free.lean. -/
namespace Pentagon.Realization
def Five (G : Type*) [Group G] := ∀ g : G, g ^ 5 = 1
open Subgroup

/-- All fifth powers, with normal closure taken in the free group. -/
def relations : Subgroup (FreeGroup Bool) :=
  normalClosure (Set.range fun w : FreeGroup Bool => w ^ 5)

instance relations_normal : relations.Normal := by
  unfold relations
  infer_instance

abbrev B := FreeGroup Bool ⧸ relations

def π : FreeGroup Bool →* B := QuotientGroup.mk' relations

def x : B := π (FreeGroup.of false)
def y : B := π (FreeGroup.of true)

theorem five : Five B := by
  intro u
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective relations u
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact subset_normalClosure ⟨v, rfl⟩

theorem generated : closure ({x, y} : Set B) = ⊤ := by
  have ep : π '' (Set.range (FreeGroup.of : Bool → FreeGroup Bool)) = {x, y} := by
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨_, ⟨false, rfl⟩, rfl⟩
      · exact ⟨_, ⟨true, rfl⟩, rfl⟩
  rw [← ep, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)


variable {G : Type*} [Group G]

private def raw (u v : G) : FreeGroup Bool →* G :=
  FreeGroup.lift fun b => cond b v u

private theorem relations_le_ker (h : Five G) (u v : G) :
    relations ≤ (raw u v).ker := by
  apply normalClosure_le_normal
  rintro _ ⟨w, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, h]

/-- Every pair in a group of exponent dividing five admits an evaluation. -/
def lift (h : Five G) (u v : G) : B →* G :=
  QuotientGroup.lift relations (raw u v) (relations_le_ker h u v)

@[simp] theorem lift_x (h : Five G) (u v : G) : lift h u v x = u := by
  change raw u v (FreeGroup.of false) = u
  rw [raw, FreeGroup.lift_apply_of]
  rfl

@[simp] theorem lift_y (h : Five G) (u v : G) : lift h u v y = v := by
  change raw u v (FreeGroup.of true) = v
  rw [raw, FreeGroup.lift_apply_of]
  rfl

theorem hom_ext {f g : B →* G} (hx : f x = g x) (hy : f y = g y) : f = g := by
  apply MonoidHom.eq_of_eqOn_dense generated
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

theorem universal (h : Five G) (u v : G) :
    ∃! f : B →* G, f x = u ∧ f y = v := by
  refine ⟨lift h u v, ⟨lift_x h u v, lift_y h u v⟩, ?_⟩
  exact fun _ e => hom_ext (e.1.trans (lift_x h u v).symm)
    (e.2.trans (lift_y h u v).symm)

theorem range_lift (h : Five G) (u v : G) :
    (lift h u v).range = closure ({u, v} : Set G) := by
  rw [← Subgroup.map_top, ← generated, MonoidHom.map_closure, Set.image_pair, lift_x, lift_y]

/-- An endomorphism is determined by the two substituted words. -/
abbrev subst (u v : B) : B →* B := lift five u v
abbrev C := Multiplicative (ZMod 5)
def t : C := Multiplicative.ofAdd 1

theorem t_five : t^5 = 1 := by decide

theorem cyclic (z : C) : ∃ n : ℕ, z = t^n := by
  refine ⟨z.toAdd.val, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
  exact (mul_one _).symm

def powers (g : G) (hg : g ^ 5 = 1) : C →* G where
  toFun z := g ^ z.toAdd.val
  map_one' := by change g ^ (0 : ZMod 5).val = 1; simp
  map_mul' z z' := by
    change g ^ (z.toAdd + z'.toAdd).val = _
    rw [ZMod.val_add,← pow_add]
    let n := z.toAdd.val + z'.toAdd.val
    calc g ^ (n % 5) = g ^ (n % 5 + 5 * (n / 5)) := by
            rw [pow_add,pow_mul,hg,one_pow,mul_one]
         _ = _ := by rw [Nat.mod_add_div]

@[simp] theorem powers_t (g : G) (hg : g ^ 5 = 1) : powers g hg t = g := by
  change g ^ (1 : ZMod 5).val = g
  rw [show (1 : ZMod 5).val = 1 by rfl,pow_one]

def beta : MulAut B :=
  (subst (x*y⁻¹) y).toMulEquiv (subst (x*y) y)
    (by apply hom_ext <;> simp [subst]) (by apply hom_ext <;> simp [subst])

@[simp] theorem beta_x : beta x = x*y⁻¹ := by change subst (x*y⁻¹) y x = _; exact lift_x five _ _
@[simp] theorem beta_y : beta y = y := by change subst (x*y⁻¹) y y = _; exact lift_y five _ _

theorem beta_five : beta ^ 5 = 1 := by
  have H : (beta ^ 5).toMonoidHom = MonoidHom.id B := by
    apply hom_ext
    · change (beta ^ 5) x = x
      simp only [pow_succ,pow_zero,MulAut.one_apply,MulAut.mul_apply,beta_x,beta_y,
        map_mul,map_inv]
      rw [show x*y⁻¹*y⁻¹*y⁻¹*y⁻¹*y⁻¹ = x*(y⁻¹)^5 by simp [pow_succ,mul_assoc],
        five,mul_one]
    · change (beta ^ 5) y = y
      simp only [pow_succ,pow_zero,MulAut.one_apply,MulAut.mul_apply,beta_y]
  exact MulEquiv.ext (fun u => DFunLike.congr_fun H u)

def action : C →* MulAut B := powers beta beta_five
abbrev S := SemidirectProduct B C action
abbrev incl : B →* S := SemidirectProduct.inl
abbrev sec : C →* S := SemidirectProduct.inr
abbrev proj : S →* C := SemidirectProduct.rightHom
abbrev a : S := incl x
abbrev b : S := incl y
abbrev s : S := sec t

theorem cover : Cover proj a b s where
  x := by
    change MulAut.conj (SemidirectProduct.inr t : S) (SemidirectProduct.inl x) = _
    rw [MulAut.conj_apply,← map_inv,← SemidirectProduct.inl_aut]
    simp only [action,powers_t,beta_x]; rfl
  y := by
    change MulAut.conj (SemidirectProduct.inr t : S) (SemidirectProduct.inl y) = _
    rw [MulAut.conj_apply,← map_inv,← SemidirectProduct.inl_aut]
    simp only [action,powers_t,beta_y]; rfl
  torsion := by rw [s,← map_pow,t_five,map_one]
  ker w h := by
    have r : w.right = 1 := h
    have q := SemidirectProduct.inl_left_mul_inr_right w
    rw [r,map_one,mul_one] at q
    rw [← q,← map_pow,five,map_one]
  proj_a := rfl
  proj_b := rfl
  cyclic w := cyclic (proj w)

end Pentagon.Realization

end Burnside5
