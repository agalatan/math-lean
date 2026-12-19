-- Burnside5/Pentagon/Phi.lean
import Burnside5.Pentagon.Realization

namespace Pentagon
section
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s : G}

def A (a b : G) := a*b*a
def D (a b : G) := (A a b ^ 2)⁻¹ * (b*a)⁻¹

theorem right_x (h : Shear a b s) : MulAut.conj s⁻¹ a = a*b := by
  apply (MulAut.conj s).injective
  rw [map_mul,h.x,h.y,MulAut.conj_apply,MulAut.conj_apply]
  group

theorem right_y (h : Shear a b s) : MulAut.conj s⁻¹ b = b := by
  apply (MulAut.conj s).injective
  rw [h.y,MulAut.conj_apply,MulAut.conj_apply]
  group

theorem A_shear (h : Cover π a b s) :
    MulAut.conj (fp a s 0)⁻¹ (A a b) = A a b * D a b := by
  have t : (b*a)^5 = 1 := h.ker _ (by rw [map_mul,h.proj_b,h.proj_a,one_mul])
  rw [fp_zero h.toShear]
  calc _ = MulAut.conj s⁻¹ ((Z a b)⁻¹ * A a b * Z a b) := by
            rw [MulAut.conj_apply,MulAut.conj_apply]; group
       _ = (b*a)^5 * (A a b * D a b) := by
            unfold Z A D
            simp only [map_mul (MulAut.conj s⁻¹),map_inv (MulAut.conj s⁻¹),
              right_x h.toShear,right_y h.toShear,pow_succ,pow_zero,one_mul,A]
            group
       _ = _ := by rw [t,one_mul]

theorem A_word (h : Shear a b s) :
    A a b = a^2 * ((u a s 2)⁻¹ * u a s 1) := by
  rw [u_two h,u_one h]
  calc _ = a^2 * MulAut.conj s⁻¹ ((a⁻¹*b⁻¹*a*b⁻¹)⁻¹ * b⁻¹) := by
            simp only [A,pow_two,map_mul (MulAut.conj s⁻¹),map_inv (MulAut.conj s⁻¹),
              right_x h,right_y h]; group
       _ = _ := by rw [MulAut.conj_apply,pow_two]; group

theorem shifted_A (h : Shear a b s) (g : G) :
    MulAut.conj (A a b)⁻¹ g =
      MulAut.conj ((u a s 2)⁻¹*u a s 1)⁻¹ (MulAut.conj (a^(2:ℤ))⁻¹ g) := by
  rw [A_word h,show (2:ℤ)=↑(2:ℕ) by rfl,zpow_natCast,mul_inv_rev,map_mul,MulAut.mul_apply]

theorem A_conj (h : Shear a b s) : MulAut.conj (A a b)⁻¹ (fp a s 0) = fm a s 2 := by
  rw [shifted_A h,shift_fp,zero_add,mul_inv_rev,inv_inv,map_mul,MulAut.mul_apply]
  have w : MulAut.conj (u a s 2) (fp a s 2) = fp a s 2 := by
    rw [MulAut.conj_apply,(outer_fp h 2).eq,mul_inv_cancel_right]
  rw [w,MulAut.conj_apply,fp,fm]
  change (u a s 1)⁻¹ * (u a s 1 * (u a s 2)⁻¹ * u a s 3) * _ =
    u a s 3 * (u a s 2)⁻¹ * u a s 1
  rw [show 3=(2:ℤ)+1 by rfl,← (adjacent h 2).inv_left.eq]
  group

theorem D_word (h : Cover π a b s) : D a b = (fm a s 2)⁻¹ * fp a s 0 := by
  rw [← A_conj h.toShear]
  have t := A_shear h
  rw [MulAut.conj_apply,inv_inv] at t
  calc _ = (A a b)⁻¹ * ((fp a s 0)⁻¹ * A a b * fp a s 0) := by rw [t,inv_mul_cancel_left]
       _ = _ := by rw [MulAut.conj_apply]; group

theorem new_shear (h : Cover π a b s) : Shear (A a b) (D a b) (fp a s 0) where
  x := by
    have d : Commute (fp a s 0) (D a b) := by
      rw [D_word h]
      exact (inner_base h).inv_right.mul_right (Commute.refl _)
    apply (MulAut.conj (fp a s 0)⁻¹).injective
    rw [map_mul,map_inv (MulAut.conj (fp a s 0)⁻¹),A_shear h]
    rw [MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply,d.inv_left.eq]
    group
  y := by
    have d : Commute (fp a s 0) (D a b) := by
      rw [D_word h]
      exact (inner_base h).inv_right.mul_right (Commute.refl _)
    rw [MulAut.conj_apply,d.eq,mul_inv_cancel_right]
  torsion := fp_torsion h 0

end
namespace Realization

def theta : MulAut B :=
  (subst (A x y) (D x y)).toMulEquiv
    (subst (x^3*y) ((x^2*y)⁻¹*(x^3*y)⁻¹))
    (by
      apply hom_ext <;>
        simp only [MonoidHom.comp_apply,MonoidHom.id_apply,subst,lift_x,lift_y,
          A,D,map_mul,map_inv,pow_succ,pow_zero,one_mul] <;> group)
    (by
      apply hom_ext <;>
        simp only [MonoidHom.comp_apply,MonoidHom.id_apply,subst,lift_x,lift_y,
          A,D,map_mul,map_inv,pow_succ,pow_zero,one_mul] <;> group)

def F : B →* S := incl.comp theta.toMonoidHom
def H : C →* S := powers (fp a s 0) (fp_torsion cover 0)

theorem F_x : F x = A a b := by
  change incl (subst (A x y) (D x y) x) = _
  rw [subst,lift_x,A,map_mul,map_mul]; rfl

theorem F_y : F y = D a b := by
  change incl (subst (A x y) (D x y) y) = _
  rw [subst,lift_y,D,map_mul,map_inv,map_inv,map_pow,A,map_mul,map_mul,map_mul]; rfl

theorem H_t : H t = fp a s 0 := powers_t _ _

theorem compat_gen : F.comp (action t).toMonoidHom =
    (MulAut.conj (H t)).toMonoidHom.comp F := by
  apply hom_ext
  · change F (action t x) = MulAut.conj (H t) (F x)
    simp only [action,powers_t,beta_x,map_mul,map_inv,F_x,F_y,H_t,(new_shear cover).x]
  · change F (action t y) = MulAut.conj (H t) (F y)
    simp only [action,powers_t,beta_y,F_y,H_t,(new_shear cover).y]

theorem compat (z : C) : F.comp (action z).toMonoidHom =
    (MulAut.conj (H z)).toMonoidHom.comp F := by
  obtain ⟨n,rfl⟩ := cyclic z
  apply MonoidHom.ext
  intro w
  change F (action (t^n) w) = MulAut.conj (H (t^n)) (F w)
  induction n with
  | zero => simp
  | succ n ih =>
    have u : F (action t (action (t^n) w)) =
       MulAut.conj (H t) (F (action (t^n) w)) := DFunLike.congr_fun compat_gen _
    rw [pow_succ',map_mul,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,u,ih]

def phi : S →* S := SemidirectProduct.lift F H compat

theorem phi_incl (w : B) : phi (incl w) = incl (theta w) :=
  SemidirectProduct.lift_inl F H compat w

theorem phi_sec (w : C) : phi (sec w) = H w := SemidirectProduct.lift_inr F H compat w

theorem proj_phi (g : S) : proj (phi g) = proj g := by
  have E : proj (H g.right) = g.right := by
    obtain ⟨n,hn⟩ := cyclic g.right
    have q : proj (fp a s 0) = t := by
      simp only [fp,map_mul,map_inv,proj_u cover,mul_inv_cancel,one_mul]
      rfl
    rw [hn,map_pow,H_t,map_pow,q]
  change proj (incl (theta g.left) * H g.right) = g.right
  rw [map_mul,E,show proj (incl (theta g.left)) = 1 from rfl,one_mul]

theorem phi_injective : Function.Injective phi := by
  intro g h eq
  have r : g.right = h.right := (proj_phi g).symm.trans ((congrArg proj eq).trans (proj_phi h))
  change incl (theta g.left) * H g.right = incl (theta h.left) * H h.right at eq
  rw [r] at eq
  exact SemidirectProduct.ext
    (theta.injective (SemidirectProduct.inl_injective (mul_right_cancel eq))) r

theorem phi_surjective : Function.Surjective phi := by
  intro g
  have E : g * (phi (sec (proj g)))⁻¹ ∈ incl.range := by
    rw [incl,SemidirectProduct.range_inl_eq_ker_rightHom,MonoidHom.mem_ker]
    change proj _ = 1
    rw [map_mul,map_inv,proj_phi,show proj (sec (proj g))=proj g by rfl,mul_inv_cancel]
  obtain ⟨z,hz⟩ := E
  obtain ⟨w,rfl⟩ := theta.surjective z
  exact ⟨incl w * sec (proj g), by rw [map_mul,phi_incl,hz,inv_mul_cancel_right]⟩

noncomputable def Phi : MulAut S := MulEquiv.ofBijective phi ⟨phi_injective,phi_surjective⟩

theorem Phi_incl (w : B) : Phi (incl w) = incl (theta w) := phi_incl w
theorem Phi_a : Phi a = A a b := (SemidirectProduct.lift_inl F H compat x).trans F_x
theorem Phi_b : Phi b = D a b := (SemidirectProduct.lift_inl F H compat y).trans F_y
theorem Phi_s : Phi s = fp a s 0 := (phi_sec t).trans H_t
theorem Phi_degree (w : S) : proj (Phi w) = proj w := proj_phi w

#print axioms Phi
#print axioms Phi_a
#print axioms Phi_b
#print axioms Phi_s

end Realization

section
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s : G}

theorem u_period (h : Cover π a b s) (i : ℤ) : u a s (i+5) = u a s i := by
  rw [u,u,zpow_add,show (5:ℤ)=↑(5:ℕ) by rfl,zpow_natCast,h.ker a h.proj_a,mul_one]

theorem fp_period (h : Cover π a b s) (i : ℤ) : fp a s (i+5) = fp a s i := by
  rw [fp,fp,show i+5-1=i-1+5 by omega,show i+5+1=i+1+5 by omega]
  rw [u_period h,u_period h,u_period h]

theorem A_conj2 (h : Cover π a b s) : MulAut.conj (A a b)⁻¹ (fm a s 2) = fp a s 4 := by
  have q := (reverse_inner h 4).inv_right
  rw [show (4:ℤ)+2=1+5 by rfl,fp_period h] at q
  have y : (u a s 2)⁻¹*u a s 1 = (fp a s 1)⁻¹ * u a s 0 := by
    change _ = (u a s 0 * (u a s 1)⁻¹ * u a s 2)⁻¹ * u a s 0
    group
  have z : MulAut.conj ((fp a s 1)⁻¹)⁻¹ (fm a s 4) = fm a s 4 := by
    rw [MulAut.conj_apply,← q.inv_right.eq,mul_inv_cancel_right]
  rw [shifted_A h.toShear,shift_fm,show (2:ℤ)+2=4 by rfl,y,mul_inv_rev,map_mul,
      MulAut.mul_apply,z]
  rw [MulAut.conj_apply,fp,fm,show (4:ℤ)+1=0+5 by rfl,u_period h]
  have w := (adjacent h.toShear (4-1)).inv_right.eq
  rw [sub_add_cancel] at w
  rw [w]
  group

theorem A_conj3 (h : Cover π a b s) : MulAut.conj (A a b)⁻¹ (fp a s 4) = fm a s 1 := by
  have q : Commute (u a s 2)⁻¹ (u a s 1) := (adjacent h.toShear 1).symm.inv_left
  have y : MulAut.conj (u a s 1)⁻¹ (fp a s 1) = fp a s 1 := by
    rw [MulAut.conj_apply,(outer_fp h.toShear 1).inv_left.eq,mul_inv_cancel_right]
  rw [shifted_A h.toShear,shift_fp,show (4:ℤ)+2=1+5 by rfl,fp_period h,q.eq,
      mul_inv_rev,map_mul,MulAut.mul_apply,y,inv_inv]
  rw [MulAut.conj_apply,fp,fm]
  have w := (adjacent h.toShear (1-1)).inv_right.eq
  rw [sub_add_cancel] at w
  rw [w]
  group

end

namespace Realization

theorem Phi_succ (i : ℤ) : Phi (u a s (i+1)) = MulAut.conj (A a b)⁻¹ (Phi (u a s i)) := by
  rw [← shift,MulAut.conj_apply,zpow_one,map_mul,map_mul,map_inv,map_inv,map_inv,Phi_a,MulAut.conj_apply]

theorem Phi_zero : Phi (u a s 0) = fp a s 0 := by rw [u_zero,Phi_s]

theorem Phi_one : Phi (u a s 1) = fm a s 2 := by
  rw [show (1:ℤ)=0+1 by rfl,Phi_succ,Phi_zero,A_conj cover.toShear]

theorem Phi_two : Phi (u a s 2) = fp a s 4 := by
  rw [show (2:ℤ)=1+1 by rfl,Phi_succ,Phi_one,A_conj2 cover]

theorem Phi_three : Phi (u a s 3) = fm a s 1 := by
  rw [show (3:ℤ)=2+1 by rfl,Phi_succ,Phi_two,A_conj3 cover]

#print axioms Phi_three
end Realization
end Pentagon
