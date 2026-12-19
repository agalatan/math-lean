-- burnside-5/Burnside5/Pentagon/RootInvariant.lean
import Burnside5.Pentagon.Cycles
import Burnside5.Pentagon.FirstNorm
import Burnside5.Pentagon.SecondNorm

/-! Two norm representatives are exchanged in one step by R.
This proves exact invariance even if the obstruction has a central part. -/

namespace Pentagon.Period
open Realization Primitive Commuting Function
set_option maxHeartbeats 1500000
variable {G : Type*} [Group G]

theorem R_commutes (h : Five G) : Function.Commute (R (G:=G)) F := by
  intro p
  obtain ⟨q,rfl⟩ := R_surj h p
  obtain ⟨r,rfl⟩ := R_surj h q
  rw [FR2 h, FR2 h, R_flip]

theorem evR (h : Five G) (p : G × G) :
    ev h (R p) = (ev h p).comp (ev five (R (x,y))) := by
  apply hom_ext <;> simp only [MonoidHom.comp_apply, ev_x, ev_y, R, map_mul, map_inv, map_pow]

private theorem expand_norm {L : Type*} [Group L] (v t : L) :
    v * (t⁻¹ * v * t) * ((t^2)⁻¹ * v * t^2) * ((t^3)⁻¹ * v * t^3) *
      ((t^4)⁻¹ * v * t^4) = (v*t⁻¹)^5 * t^5 := by
  simp only [pow_succ,pow_zero,one_mul]
  group

theorem norm_of_fifth (v : B) (hv : (emb v * c⁻¹)^5 = 1) :
    v * act^[1] v * act^[2] v * act^[3] v * act^[4] v = z := by
  apply em_inj
  simp only [map_mul emb,em_iter,em_z,pow_one]
  rw [expand_norm,hv,one_mul,c_five]

def rootMap := ev five (R (x,y))

theorem root_act : Function.Commute (⇑rootMap) (⇑act) := by
  have E : rootMap.comp act = act.comp rootMap := by
    change (ev five (R (x,y))).comp act = (ev five (F (x,y))).comp (ev five (R (x,y)))
    rw [← evF, ← evR, R_commutes five (x,y)]
  exact fun v => DFunLike.congr_fun E v

theorem invariant_of_norms (u v : B) (hu : (emb u * c⁻¹)^5 = 1)
    (hv : (emb v * c⁻¹)^5 = 1) (e : rootMap u = v) : rootMap z = z := by
  have a := congrArg rootMap (norm_of_fifth u hu)
  simp only [map_mul, root_act.iterate_right 1 u, root_act.iterate_right 2 u,
    root_act.iterate_right 3 u, root_act.iterate_right 4 u, e] at a
  exact a.symm.trans (norm_of_fifth v hv)

theorem root_u : rootMap (uWord x y) = vWord x y := by
  have power : (y^2)⁻¹ = y^3 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add]
    exact five y
  simp only [rootMap,uWord,map_mul,map_inv,map_pow,ev_x,ev_y,R,fourth five,inv_inv]
  rw [vWord,← power]
  group
  simp [pow_two, mul_assoc]

theorem root_fixed : rootMap z = z := by
  apply invariant_of_norms _ _ _ _ root_u
  · have u : emb (uWord x y) = uWord a (k a s) := by
      simp only [uWord,map_mul,map_inv,map_pow,em_x,em_y,marked_eq]
    rw [u]
    exact u_cancel
  · have v : emb (vWord x y) = vWord a (k a s) := by
      simp only [vWord,map_mul,map_inv,map_pow,em_x,em_y,marked_eq]
    rw [v]
    exact v_cancel

theorem root_invariant (h : Five G) (p : G × G) :
    ev h (R p) z = ev h p z := by
  rw [evR,MonoidHom.comp_apply]
  exact congrArg (ev h p) root_fixed

theorem T_invariant (h : Five G) (p : G × G) :
    ev h (rev (T p)) z = ev h (rev p) z := by
  have E : rev (T p) = R (rev p) := by
    have e := congrArg rev (change_R (rev p))
    rw [rev_ok h, undo h] at e
    exact e
  rw [E, root_invariant h]

#print axioms root_fixed
#print axioms T_invariant
end Pentagon.Period
