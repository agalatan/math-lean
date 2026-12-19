-- Burnside5/Pentagon/Witness.lean
import Burnside5.Pentagon.Wreath

/-! The wreath model detects all 125 elements of the Heisenberg quotient. -/
namespace Pentagon.Wreath
open Realization
open Plane
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def X : H := ⟨1,0,0⟩
def Y : H := ⟨0,1,0⟩
def gen (i : F) : H := if i=0 ∨ i=1 then X else if i=3 then Y else 1

def A0 : W := ⟨1,t⟩
def S0 : W := ⟨gen,1⟩
def B0 : W := S0 * (A0⁻¹*S0*A0)⁻¹

theorem a_ok : OK A0 := ok_one

theorem b_ok : OK B0 := by
  unfold OK Bal
  decide +kernel

theorem model : Shear A0 B0 S0 where
  x := by
    apply SemidirectProduct.ext
    · funext i; revert i; decide +kernel
    · rfl
  y := by
    apply SemidirectProduct.ext
    · funext i; revert i; decide +kernel
    · rfl
  torsion := by
    change (SemidirectProduct.inl gen : W)^5 = 1
    rw [← map_pow,show gen^5 = 1 by funext i; exact h5 (gen i),map_one]

def fn : B →* W := Base.subtype.comp (lift base_five ⟨A0,a_ok⟩ ⟨B0,b_ok⟩)
def fg : C →* W := powers S0 model.torsion
theorem fn_x : fn x = A0 := by rw [fn,MonoidHom.comp_apply,lift_x]; rfl
theorem fn_y : fn y = B0 := by rw [fn,MonoidHom.comp_apply,lift_y]; rfl
theorem fg_t : fg t = S0 := powers_t _ _

theorem compat_gen : fn.comp (action t).toMonoidHom =
    (MulAut.conj (fg t)).toMonoidHom.comp fn := by
  apply Realization.hom_ext
  · change fn (action t x) = MulAut.conj (fg t) (fn x)
    simp only [action,powers_t,beta_x,map_mul,map_inv,fn_x,fn_y,fg_t,model.x]
  · change fn (action t y) = MulAut.conj (fg t) (fn y)
    simp only [action,powers_t,beta_y,fn_y,fg_t,model.y]

theorem compat (z : C) : fn.comp (action z).toMonoidHom =
    (MulAut.conj (fg z)).toMonoidHom.comp fn := by
  obtain ⟨n,rfl⟩ := cyclic z
  apply MonoidHom.ext
  intro w
  change fn (action (t^n) w) = MulAut.conj (fg (t^n)) (fn w)
  induction n with
  | zero => simp
  | succ n ih =>
    have u : fn (action t (action (t^n) w)) =
       MulAut.conj (fg t) (fn (action (t^n) w)) := DFunLike.congr_fun compat_gen _
    rw [pow_succ',map_mul,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,u,ih]

def send : S →* W := SemidirectProduct.lift fn fg compat
theorem send_a : send a = A0 := (SemidirectProduct.lift_inl fn fg compat x).trans fn_x
theorem send_s : send s = S0 := (SemidirectProduct.lift_inr fn fg compat t).trans fg_t

theorem send_u (i : ℤ) : send (u a s i) = u A0 S0 i := by
  rw [u,u,MulAut.conj_apply,MulAut.conj_apply]
  simp only [map_mul,map_inv,map_zpow,send_a,send_s]

theorem send_right (i : ℤ) :
    SemidirectProduct.rightHom (send (u a s i)) = (1:C) := by
  rw [send_u,u,MulAut.conj_apply,map_mul,map_mul,show SemidirectProduct.rightHom S0 = (1:C) by rfl,
      mul_one,inv_inv,map_inv,inv_mul_cancel]

theorem send_U (w : U a s) : (send w).right = 1 := by
  have t : U a s ≤ (SemidirectProduct.rightHom.comp send).ker := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact send_right _
  exact t w.property

def pick : U a s →* H where
  toFun w := (send w).left 0
  map_one' := by rw [Subgroup.coe_one,map_one]; rfl
  map_mul' w w' := by
    rw [Subgroup.coe_mul,map_mul,SemidirectProduct.mul_left,send_U,map_one,MulAut.one_apply]
    rfl

theorem pick_P : pick (P a s) = X := by
  change (send (u a s 0)).left 0 = X
  rw [send_u,u_zero]; rfl
theorem pick_Q : pick (Q a s) = X := by
  change (send (u a s 1)).left 0 = X
  rw [send_u]; decide +kernel
theorem pick_D : pick (Plane.D a s) = 1 := by
  change (send (u a s 2)).left 0 = 1
  rw [send_u]; decide +kernel
theorem pick_T : pick (Plane.T a s) = Y := by
  change (send (u a s 3)).left 0 = Y
  rw [send_u]; decide +kernel
theorem pick_R : pick (R a s) = 1 := by
  change (send (u a s 4)).left 0 = 1
  rw [send_u]; decide +kernel

theorem pick_kernel : (K a s).subgroupOf (U a s) ≤ pick.ker := by
  intro w hw
  change (w : S) ∈ K a s at hw
  refine Subgroup.closure_induction (k := {u a s 4,u a s 0*(u a s 1)⁻¹,u a s 2})
    (p := fun v hv => pick ⟨v,K_le_U hv⟩ = 1) ?_ ?_ ?_ ?_ hw
  · intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact pick_R
    · change pick (P a s * (Q a s)⁻¹) = 1
      rw [map_mul,map_inv,pick_P,pick_Q,mul_inv_cancel]
    · exact pick_D
  · exact map_one pick
  · intro v w hv hw ih jh
    change pick ((⟨v,K_le_U hv⟩ : U a s) * ⟨w,K_le_U hw⟩) = 1
    rw [map_mul,ih,jh,one_mul]
  · intro v hv ih
    change pick (⟨v,K_le_U hv⟩ : U a s)⁻¹ = 1
    rw [map_inv,ih,inv_one]

theorem heisenberg_words (x y z : F) :
    X^x.val * Y^y.val * Z X Y ^ ((z-x*y)*3).val = (⟨x,y,z⟩ : H) := by
  have tx : ∀ i : F, X^i.val = (⟨i,0,0⟩ : H) := by decide +kernel
  have ty : ∀ i : F, Y^i.val = (⟨0,i,0⟩ : H) := by decide +kernel
  have tz : ∀ i : F, Z X Y ^ (i*3).val = (⟨0,0,i⟩ : H) := by decide +kernel
  rw [tx,ty,tz]
  ext <;> simp

theorem pick_surj : Function.Surjective pick := by
  rintro ⟨x,y,z⟩
  refine ⟨P a s ^ x.val * Plane.T a s ^ y.val *
    Z (P a s) (Plane.T a s) ^ ((z-x*y)*3).val,?_⟩
  simp only [Z,map_mul,map_inv,map_pow,pick_P,pick_T]
  exact heisenberg_words x y z

theorem exact_index :
    letI := K_normal cover
    Nat.card ((U a s) ⧸ (K a s).subgroupOf (U a s)) = 125 := by
  let inst := K_normal cover
  let J := (K a s).subgroupOf (U a s)
  let f : (U a s) ⧸ J →* H := QuotientGroup.lift J pick pick_kernel
  have p : Function.Surjective f := by
    intro w
    obtain ⟨v,rfl⟩ := pick_surj w
    exact ⟨QuotientGroup.mk' J v,rfl⟩
  obtain ⟨fin,le⟩ := index_bound cover
  exact le_antisymm le (cardH ▸ Nat.card_le_card_of_surjective f p)

section
local instance : ((K a s).subgroupOf (U a s)).Normal := K_normal cover

def quotientMap : (U a s) ⧸ (K a s).subgroupOf (U a s) →* H :=
  QuotientGroup.lift _ pick pick_kernel

theorem quotient_bijective : Function.Bijective quotientMap := by
  obtain ⟨fin,_⟩ := index_bound cover
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,exact_index.trans cardH.symm⟩
  intro w
  obtain ⟨v,rfl⟩ := pick_surj w
  exact ⟨QuotientGroup.mk' _ v,rfl⟩

noncomputable def heisenbergIso : (U a s) ⧸ (K a s).subgroupOf (U a s) ≃* H :=
  MulEquiv.ofBijective quotientMap quotient_bijective

theorem kernel_eq : pick.ker = (K a s).subgroupOf (U a s) := by
  apply le_antisymm _ pick_kernel
  intro w hw
  apply (QuotientGroup.eq_one_iff _).mp
  apply quotient_bijective.1
  rw [map_one]
  exact hw

#print axioms exact_index
#print axioms heisenbergIso
#print axioms kernel_eq
end
end Pentagon.Wreath
