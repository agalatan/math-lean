-- Burnside5/Core/Palindrome.lean
import Burnside5.Core.FortyTwo

/-! A fixed-point equation on a twelve-letter palindrome. -/
namespace Burnside.Palindrome
open Subgroup Residual
variable {G : Type*} [Group G]

/-- The spelling is aBAbbAAbbABa, with upper case denoting inverses. -/
def L (a b : G) := a*b⁻¹*a⁻¹*b*b*a⁻¹*a⁻¹*b*b*a⁻¹*b⁻¹*a
def marked (x y : G) := L x (cj x y)
def defect (x y : G) := marked x y * L (cj x y) x

theorem inverted (a b : G) : L a⁻¹ b⁻¹ = (L a b)⁻¹ := by
  simp only [L,mul_inv_rev,inv_inv,mul_assoc]

theorem natural {H : Type*} [Group H] (f : G →* H) (a b : G) :
    f (L a b) = L (f a) (f b) := by
  simp only [L,map_mul,map_inv]

theorem eq_iff (a b : G) : L a b = L b⁻¹ a⁻¹ ↔ L a b * L b a = 1 := by
  rw [inverted,mul_eq_one_iff_eq_inv]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The identity itself holds in the free group. -/
theorem rotation (x y : G) : defect x y = x * FortyTwo.word x y * x⁻¹ := by
  rw [FortyTwo.expansion]
  unfold defect marked L FortyTwo.r cm cj
  group

theorem defect_iff (x y : G) : defect x y = 1 ↔ FortyTwo.word x y = 1 := by
  rw [rotation,mul_inv_eq_one,mul_eq_left]

theorem equation (x y : G) :
    L x (cj x y) = L (cj x y)⁻¹ x⁻¹ ↔ FortyTwo.word x y = 1 :=
  (eq_iff _ _).trans (defect_iff _ _)

theorem finite_of_equation {x y : G} (h : Five G)
    (e : L x (cj x y) = L (cj x y)⁻¹ x⁻¹) : Finite (closure ({x,y} : Set G)) :=
  FortyTwo.finite_of_zero h ((equation _ _).mp e)

theorem finite_pair_iff {H : Type} [Group H] (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ L x (cj x y) = L (cj x y)⁻¹ x⁻¹ :=
  (FortyTwo.pair_iff h x y).trans (equation x y).symm

theorem finite_marked_iff {H : Type} [Group H] {x y : H} (h : Five H)
    (gen : closure ({x,y} : Set H) = ⊤) :
    Finite H ↔ L x (cj x y) = L (cj x y)⁻¹ x⁻¹ := by
  rw [← finite_pair_iff h,gen]
  exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective (⊤ : Subgroup H).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)⟩

theorem ordinary {H : Type} [Group H] {x y : H} (h : Five H)
    (gen : closure ({x,y} : Set H) = ⊤) :
    normalClosure ({defect x y} : Set H) = K H := by
  rw [← FortyTwo.ordinary h gen,rotation]
  apply le_antisymm <;> apply normalClosure_le_normal <;> apply Set.singleton_subset_iff.mpr
  · exact Normal.conj_mem _ (subset_normalClosure (Set.mem_singleton _)) x
  · let N := normalClosure ({x * FortyTwo.word x y * x⁻¹} : Set H)
    have h' : x * FortyTwo.word x y * x⁻¹ ∈ N := subset_normalClosure (Set.mem_singleton _)
    have t := (inferInstance : N.Normal).conj_mem' _ h' x
    rwa [show x⁻¹ * (x * FortyTwo.word x y * x⁻¹) * x = FortyTwo.word x y by group] at t

theorem mem {H : Type} [Group H] (h : Five H) (x y : H) : defect x y ∈ K H := by
  rw [rotation]
  exact Normal.conj_mem _ (FortyTwo.mem h _ _) _

theorem internal {H : Type} [Group H] {x y : H} (h : Five H)
    (gen : closure ({x,y} : Set H) = ⊤) :
    normalClosure ({⟨defect x y,mem h x y⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (JI.single_relation h _).mp
  change Finite (H ⧸ normalClosure ({defect x y} : Set H))
  exact finiteIndex_iff_finite_quotient.mp (by rw [ordinary h gen]; infer_instance)

open Free

theorem free_iff : Finite B ↔ L x (cj x y) = L (cj x y)⁻¹ x⁻¹ :=
  FortyTwo.free_finite_iff.trans (equation _ _).symm

/-- Invert y and send x to the inverse of its y-translate. -/
def flip : B →* B := lift five (cj x y)⁻¹ y⁻¹

@[simp] theorem flip_x : flip x = (cj x y)⁻¹ := lift_x ..
@[simp] theorem flip_y : flip y = y⁻¹ := lift_y ..
@[simp] theorem flip_t : flip (cj x y) = x⁻¹ := by
  simp only [cj,map_mul,map_inv,flip_x,flip_y]
  group

theorem involutive : Function.Involutive flip := by
  have hh : flip.comp flip = MonoidHom.id B := by
    apply hom_ext
    · simp
    · simp
  intro b
  exact DFunLike.congr_fun hh b

def involution : MulAut B where
  toFun := flip
  invFun := flip
  left_inv := involutive
  right_inv := involutive
  map_mul' := flip.map_mul

theorem fixed_iff : Finite B ↔ involution (marked x y) = marked x y := by
  change Finite B ↔ flip (L x (cj x y)) = L x (cj x y)
  rw [free_iff,natural,flip_x,flip_t,eq_comm]

/-- A list of fifth powers in the actual free group before passing to exponent five. -/
def target := defect (FreeGroup.of false) (FreeGroup.of true)
theorem free_iff_list : Finite B ↔
    ∃ l : List (FreeGroup Bool), Power42.powers l = target := by
  rw [free_iff,eq_iff]
  change defect x y = 1 ↔ target ∈ Power42.finiteProducts (FreeGroup Bool)
  have he : π target = defect x y := by
    simp only [target,defect,marked,natural,cj,map_inv,map_mul,x,y]
  rw [← he,Power42.eq_relations]
  exact QuotientGroup.eq_one_iff _

#print axioms rotation
#print axioms finite_of_equation
#print axioms finite_pair_iff
#print axioms fixed_iff
#print axioms internal
#print axioms free_iff_list
end Burnside.Palindrome
