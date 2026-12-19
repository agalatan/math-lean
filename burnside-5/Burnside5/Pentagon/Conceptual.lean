-- Burnside5/Pentagon/Conceptual.lean
import Burnside5.Pentagon.Identity
import Burnside5.Pentagon.Commuting

/-! A structural reduction to an ordered product of five conjugates.
All conjugations in the notation below are on the right. -/
namespace Pentagon.Edges
open Commuting
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s X v : G}

def rt (x y : G) := y⁻¹ * x * y
def t (a b : G) (i : ℕ) := rt a (b^i)
def prod (X a b : G) :=
  rt X (t a b 0) * rt X (t a b 1) * rt X (t a b 2) *
  rt X (t a b 3) * rt X (t a b 4)

theorem step (ra : rt a v = b⁻¹*b⁻¹*a*b) (rb : rt b v = b)
    (rx : rt X v = rt X b) (i : ℕ) :
    MulAut.conj v⁻¹ (rt X (t a b i)) = rt X (t a b (i+1)) := by
  have E (w : G) : MulAut.conj v⁻¹ w = rt w v := by rw [MulAut.conj_apply,rt,inv_inv]
  have e : MulAut.conj v⁻¹ (t a b i) = b⁻¹ * t a b (i+1) := by
    unfold t rt
    rw [map_mul,map_mul,map_inv (MulAut.conj v⁻¹),map_pow (MulAut.conj v⁻¹),E b,E a,ra,rb,
        pow_succ' b i]
    have p : Commute (b^i)⁻¹ b⁻¹ := ((Commute.refl b).pow_left i).inv_left.inv_right
    calc _ = ((b^i)⁻¹ * b⁻¹) * (b⁻¹*a*b*(b^i)) := by group
         _ = _ := by rw [p.eq,(Commute.refl b |>.pow_right i).eq]; group
  unfold rt
  rw [map_mul,map_mul,map_inv (MulAut.conj v⁻¹),e,E X,rx,rt]; group

/-- Only three conjugation equations and the order relation on v enter this norm formula. -/
theorem norm_formula (hv : v^5 = 1) (ra : rt a v = b⁻¹*b⁻¹*a*b) (rb : rt b v = b)
    (rx : rt X v = rt X b) : prod X a b = (rt X a * v⁻¹)^5 := by
  have e : rt X a = rt X (t a b 0) := by simp [t,rt]
  rw [prod,e]
  exact (expand5 _ _ _ _ _ v⁻¹ (by rw [inv_pow,hv,inv_one])
    (step ra rb rx 0) (step ra rb rx 1) (step ra rb rx 2) (step ra rb rx 3)).symm

def V (b s : G) := s⁻¹*b^2

theorem sb (h : Shear a b s) : Commute s b := by
  have e := h.y
  rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at e

theorem V_five (h : Cover π a b s) : V b s ^ 5 = 1 := by
  rw [V,(sb h.toShear).inv_left.pow_right 2 |>.mul_pow,inv_pow,h.torsion,inv_one,
      pow_right_comm b 2 5,h.ker b h.proj_b,one_pow,mul_one]

theorem V_a (h : Shear a b s) : rt a (V b s) = b⁻¹*b⁻¹*a*b := by
  calc _ = (b^2)⁻¹ * MulAut.conj s a * b^2 := by rw [V,rt,MulAut.conj_apply,pow_two]; group
       _ = _ := by rw [h.x,pow_two]; group

theorem V_b (h : Shear a b s) : rt b (V b s) = b := by
  have e : Commute b (V b s) := (sb h).symm.inv_right.mul_right ((Commute.refl _).pow_right _)
  rw [rt,e.inv_right.symm.eq,inv_mul_cancel_right]

theorem V_decomposition (h : Shear a b s) : V b s = (u a s 1)⁻¹*b := by
  rw [V,u_one h,pow_two]; group

theorem base (h : Shear a b s) : b = u a s 0 * (u a s 1)⁻¹ := by
  rw [u_zero,u_one h]; group

theorem t_succ (a b : G) (i : ℕ) : rt (t a b i) b = t a b (i+1) := by
  rw [t,t,pow_succ]; unfold rt; group

theorem b1 (h : Shear a b s) : t b a 1 = u a s 1 * (u a s 2)⁻¹ := by
  have e := congrArg (MulAut.conj (a^(1:ℤ))⁻¹) (base h)
  rw [map_mul,map_inv (MulAut.conj (a^(1:ℤ))⁻¹),shift,shift] at e
  rw [zpow_one,MulAut.conj_apply,inv_inv] at e
  rw [t,pow_one]
  exact e

theorem V_X (h : Shear a b s)
    (mem : X ∈ Subgroup.closure ({b,t b a 1} : Set G)) :
    rt X (V b s) = rt X b := by
  have c : Subgroup.closure ({b,t b a 1} : Set G) ≤
      Subgroup.centralizer ({u a s 1} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro w hw
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl
    · rw [base h]; exact (adjacent h 0).mul_left (Commute.refl _).inv_left
    · rw [b1 h]; exact (Commute.refl _).mul_left (adjacent h 1).symm.inv_left
  have e := Subgroup.mem_centralizer_singleton_iff.mp (c mem)
  rw [V_decomposition h,rt,rt,mul_inv_rev,inv_inv,mul_assoc b⁻¹ (u a s 1),e.symm.eq]
  group

theorem general (h : Cover π a b s)
    (mem : X ∈ Subgroup.closure ({b,t b a 1} : Set G)) :
    prod X a b = (rt X a * (V b s)⁻¹)^5 :=
  norm_formula (V_five h) (V_a h.toShear) (V_b h.toShear) (V_X h.toShear mem)

def alternating (a b : G) :=
  (t a b 0)⁻¹ * t a b 1 * (t a b 2)⁻¹ * t a b 3

theorem alternating_eq (h : Cover π a b s) :
    alternating a b = ((t b a 1)⁻¹ * b⁻¹)^2 * b⁻¹ := by
  have t3 : b*b*b=b⁻¹*b⁻¹ := by
    apply mul_right_cancel (b := b*b)
    calc _ = b^5 := by simp only [pow_succ,pow_zero,one_mul,mul_assoc]
         _ = _ := by rw [h.ker b h.proj_b]; group
  calc _ = a⁻¹*b⁻¹*a*b⁻¹*a⁻¹*b⁻¹*a*(b*b*b) := by
            simp only [alternating,t,rt,pow_succ,pow_zero,one_mul]; group
       _ = _ := by rw [t3,t,rt,pow_one,pow_two]; group

theorem alternating_mem (h : Cover π a b s) :
    alternating a b ∈ Subgroup.closure ({b,t b a 1} : Set G) := by
  let H := Subgroup.closure ({b,t b a 1} : Set G)
  have e : b⁻¹ ∈ H := H.inv_mem (Subgroup.subset_closure (by simp))
  have r : (t b a 1)⁻¹ ∈ H := H.inv_mem (Subgroup.subset_closure (by simp))
  rw [alternating_eq h]
  exact H.mul_mem (H.pow_mem (H.mul_mem r e) 2) e

theorem b2 (h : Shear a b s) : t b a 2 = u a s 2 * (u a s 3)⁻¹ := by
  have e := congrArg (MulAut.conj (a^(2:ℤ))⁻¹) (base h)
  rw [map_mul,map_inv (MulAut.conj (a^(2:ℤ))⁻¹),shift,shift] at e
  rw [show (2:ℤ) = ↑(2:ℕ) by rfl,zpow_natCast,MulAut.conj_apply,inv_inv] at e
  exact e

theorem middle (h : Cover π a b s) :
    rt (alternating a b) a = (u a s 3*(u a s 1)⁻¹)^2 * u a s 2 * (u a s 1)⁻¹ := by
  calc _ = ((t b a 2)⁻¹ * (t b a 1)⁻¹)^2 * (t b a 1)⁻¹ := by
            rw [alternating_eq h]
            simp only [t,rt,pow_two,pow_one]; group
       _ = _ := by rw [b1 h.toShear,b2 h.toShear,pow_two,pow_two]; group

theorem V_inv (h : Shear a b s) : (V b s)⁻¹ = (u a s 1)^2 * (u a s 0)⁻¹ := by
  have e : Commute (u a s 0) (u a s 1) := adjacent h 0
  rw [V_decomposition h,mul_inv_rev,inv_inv,base h,mul_inv_rev,inv_inv,mul_assoc,e.inv_left.eq,pow_two]
  group

def tail (a s : G) := u a s 3 * (u a s 1)⁻¹
def head (a s : G) := u a s 3 * u a s 2 * (u a s 0)⁻¹

theorem root_eq (h : Cover π a b s) :
    rt (alternating a b) a * (V b s)⁻¹ = tail a s * head a s := by
  have e : Commute (u a s 2) (u a s 1) := (adjacent h.toShear 1).symm
  rw [middle h,V_inv h.toShear,pow_two,pow_two]
  calc _ = tail a s * u a s 3 * (u a s 1)⁻¹ * (u a s 2 * u a s 1) * (u a s 0)⁻¹ := by
            unfold tail; group
       _ = _ := by rw [e.eq]; unfold head; group

theorem signed_eq (h : Shear a b s) :
    g a s * (k a s)⁻¹ = head a s * tail a s := by
  have e : Commute (u a s 2) (u a s 3) := adjacent h 2
  calc _ = head a s * (u a s 2 * u a s 3) * (u a s 2)⁻¹ * (u a s 1)⁻¹ := by
            unfold head g k; group
       _ = _ := by rw [e.eq]; unfold tail; group

/-- Exact conjugacy of the primitive product and the disputed fifth power. -/
theorem exact_reduction (h : Cover π a b s) :
    prod (alternating a b) a b = MulAut.conj (tail a s) (g a s ^ 5) := by
  have e : g a s ^ 5 = (g a s * (k a s)⁻¹)^5 := by
    rw [(commutation h).inv_right.mul_pow,inv_pow,k_five h,inv_one,mul_one]
  rw [general h (alternating_mem h),root_eq h,e,signed_eq h.toShear,map_pow,MulAut.conj_apply]
  congr 1; group

theorem criterion (h : Cover π a b s) :
    prod (alternating a b) a b = 1 ↔ g a s ^ 5 = 1 := by
  rw [exact_reduction h]
  exact map_eq_one_iff _ (MulAut.conj (tail a s)).injective

#print axioms general
#print axioms exact_reduction
end Pentagon.Edges
namespace Pentagon.Edges
open Realization Commuting

def test {G : Type*} [Group G] (u v : G) := prod (alternating v u) v u

theorem map_test {G H : Type*} [Group G] [Group H] (f : G →* H) (u v : G) :
    f (test u v) = test (f u) (f v) := by
  simp only [test,prod,alternating,t,rt,map_mul,map_inv,map_pow]

theorem actual : test y x = 1 ↔ g a s ^ 5 = 1 := by
  rw [← map_eq_one_iff incl SemidirectProduct.inl_injective,map_test]
  exact criterion cover

theorem both_orders : test x y = 1 ↔ g a s ^ 5 = 1 := by
  rw [←actual]
  constructor <;> intro H <;>
    simpa only [map_test,lift_x,lift_y,map_one] using congrArg (lift five y x) H

theorem universal {H : Type*} [Group H] (e : g a s ^ 5 = 1) (h : Five H) (u v : H) :
    test u v = 1 := by
  simpa only [map_test,lift_x,lift_y,map_one] using congrArg (lift h u v) (both_orders.mpr e)

theorem iff_universal : g a s ^ 5 = 1 ↔
    ∀ (H : Type) [Group H], Five H → ∀ u v : H, test u v = 1 := by
  constructor
  · intro H T _; exact universal H
  · intro H; exact both_orders.mp (H B five x y)

#print axioms both_orders
#print axioms iff_universal
end Pentagon.Edges
