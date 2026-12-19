-- Burnside5/Pentagon/Primitive.lean
import Burnside5.Pentagon.Commuting
import Burnside5.Pentagon.Identity

/-! The second signed word is primitive. Transport its commuting fifth
power to the centralizer of the second free generator. -/
namespace Pentagon.Primitive
open Realization Commuting

def p (x y : B) := y * x⁻¹ * y * x
def q (x y : B) := (y * (x^2)⁻¹)^3 * x

theorem p_alt (x y : B) : p x y = (y * x⁻¹)^2 * x^2 := by
  simp only [p,pow_two]; group

theorem pq (x y : B) : p x (q x y) = y := by
  rw [p_alt,q,mul_inv_cancel_right,← pow_mul,
      show (3:ℕ)*2=5+1 by rfl,pow_succ,five,one_mul,inv_mul_cancel_right]

theorem qp (x y : B) : q x (p x y) = y := by
  rw [q,p_alt,mul_inv_cancel_right,← pow_mul,
      show (2:ℕ)*3=5+1 by rfl,pow_succ,five,one_mul,inv_mul_cancel_right]

def P : MulAut B :=
  (subst x (p x y)).toMulEquiv (subst x (q x y))
    (by
      apply hom_ext
      · simp [subst]
      · simp only [MonoidHom.comp_apply,MonoidHom.id_apply,subst,lift_y,p,map_mul,map_inv,lift_x]
        exact pq _ _)
    (by
      apply hom_ext
      · simp [subst]
      · simp only [MonoidHom.comp_apply,MonoidHom.id_apply,subst,lift_y,q,map_mul,map_inv,lift_x,map_pow]
        exact qp _ _)

@[simp] theorem P_x : P x = x := by change subst x (p x y) x = _; exact lift_x _ _ _
@[simp] theorem P_y : P y = p x y := by change subst x (p x y) y = _; exact lift_y _ _ _
@[simp] theorem Pi_x : P⁻¹ x = x := by change subst x (q x y) x = _; exact lift_x _ _ _
@[simp] theorem Pi_y : P⁻¹ y = q x y := by change subst x (q x y) y = _; exact lift_y _ _ _

theorem p_conj (x y : B) : p x y = y * MulAut.conj x⁻¹ y := by
  rw [p,MulAut.conj_apply]; group

theorem base : incl y = u a s 0 * (u a s 1)⁻¹ := by
  rw [u_zero,u_one cover.toShear]
  change b = s * (b⁻¹ * s)⁻¹
  group

theorem shift (w : B) (i : ℤ)
    (e : incl w = u a s i * (u a s (i+1))⁻¹) :
    incl (MulAut.conj x⁻¹ w) = u a s (i+1) * (u a s (i+1+1))⁻¹ := by
  calc _ = MulAut.conj (a^(1:ℤ))⁻¹ (incl w) := by
            rw [MulAut.conj_apply,MulAut.conj_apply,zpow_one,map_mul,map_mul,map_inv,map_inv,map_inv]
       _ = _ := by rw [e,map_mul,map_inv (MulAut.conj (a^(1:ℤ))⁻¹),Pentagon.shift,Pentagon.shift]

def marked := MulAut.conj x⁻¹ ((P^2) y)

theorem marked_eq : incl marked = k a s := by
  let c := MulAut.conj x⁻¹
  have t1 : incl (c y) = u a s 1 * (u a s 2)⁻¹ := shift _ 0 base
  have t2 : incl (c (c y)) = u a s 2 * (u a s 3)⁻¹ := shift _ 1 t1
  have t3 : incl (c (c (c y))) = u a s 3 * (u a s 4)⁻¹ := shift _ 2 t2
  have E : marked = (c y * c (c y)) * (c (c y) * c (c (c y))) := by
    have H : P (p x y) = p x (p x y) := by
      simp only [p,map_mul,map_inv,P_x,P_y]
    rw [marked,pow_two,MulAut.mul_apply,P_y,H,p_conj,p_conj]
    unfold c
    simp only [map_mul]
  have R : Commute (u a s 2) (u a s 3) := adjacent cover.toShear 2
  rw [E,map_mul,map_mul,map_mul,t1,t2,t3,k]
  calc _ = u a s 1 * ((u a s 3)⁻¹ * u a s 2) * (u a s 4)⁻¹ := by group
       _ = _ := by rw [←R.inv_right.eq]; group

/-- Literal coefficient of the degree-one signed word. -/
def coeff {G : Type*} [Group G] (a b : G) := a*a*b*a⁻¹*b*a⁻¹*b*a⁻¹*b⁻¹*a*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹*b⁻¹*a*b⁻¹*a⁻¹

theorem g_form' : g a s = incl (coeff x y) * s := by
  rw [g_form cover]
  apply congrArg (· * s)
  simp only [gn,l2,l3,l4,map_mul (MulAut.conj s),map_inv (MulAut.conj s),cover.x,cover.y,coeff,
    map_mul incl,map_inv incl]
  change _ = coeff a b
  unfold coeff
  group

def norm (w : B) : B :=
  w * beta w * beta (beta w) * beta (beta (beta w)) * beta (beta (beta (beta w)))

def W := norm (coeff x y)

theorem incl_beta (w : B) : MulAut.conj s (incl w) = incl (beta w) := by
  change MulAut.conj (SemidirectProduct.inr t : S) (SemidirectProduct.inl w) = _
  rw [MulAut.conj_apply,← map_inv,← SemidirectProduct.inl_aut]
  simp only [action,powers_t]; rfl

theorem norm_eq : g a s ^ 5 = incl W := by
  rw [g_form',W,norm,map_mul,map_mul,map_mul,map_mul]
  exact expand5 _ _ _ _ _ s cover.torsion (incl_beta _) (incl_beta _) (incl_beta _) (incl_beta _)

theorem commutes : Commute W marked := by
  apply (show Function.Injective incl from SemidirectProduct.inl_injective)
  rw [map_mul,map_mul,marked_eq,←norm_eq]
  exact (signed_pair.pow_left 5).eq

def transport : MulAut B := (P⁻¹)^2 * MulAut.conj x

theorem transport_marked : transport marked = y := by
  have R : MulAut.conj x (MulAut.conj x⁻¹ ((P^2) y)) = (P^2) y := by
    rw [MulAut.conj_apply,MulAut.conj_apply]; group
  rw [transport,MulAut.mul_apply,marked,R,← MulAut.mul_apply,inv_pow,inv_mul_cancel,MulAut.one_apply]

def z := transport W

theorem centralizes : Commute z y := by
  have t := Commute.map commutes transport
  rwa [transport_marked] at t

theorem target : z = 1 ↔ g a s ^ 5 = 1 := by
  rw [z,map_eq_one_iff _ transport.injective,norm_eq]
  exact (map_eq_one_iff incl SemidirectProduct.inl_injective).symm

theorem transported : z = ((P⁻¹)^2) (x * (g a s ^ 5).left * x⁻¹) := by
  rw [norm_eq,z,transport,MulAut.mul_apply,MulAut.conj_apply,incl,SemidirectProduct.left_inl]

#print axioms marked_eq
#print axioms centralizes
#print axioms target
end Pentagon.Primitive
