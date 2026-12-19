-- StarCover.lean
import J2
import Stars

/-! Discharge the star hypotheses and connect the product to the signed
42-letter test in the actual semidirect product. -/
namespace Pentagon.StarCover
open OppositeStars
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s : G}

theorem cubed (h : Cover π a b s) : Cover π a (b^3) (s^3) where
  x := by simp only [pow_succ,pow_zero,one_mul,map_mul,MulAut.mul_apply,h.x,h.y,map_inv]; group
  y := by simp only [pow_succ,pow_zero,one_mul,map_mul,MulAut.mul_apply,h.y]
  torsion := by rw [pow_right_comm,h.torsion,one_pow]
  ker := h.ker
  proj_a := h.proj_a
  proj_b := by rw [map_pow,h.proj_b,one_pow]
  cyclic := by
    intro x
    obtain ⟨n,hn⟩ := h.cyclic x
    refine ⟨2*n,?_⟩
    rw [pow_mul,← map_pow,← pow_mul,show (3:ℕ)*2=5+1 by rfl,pow_succ,h.torsion,one_mul,hn]

theorem norm_one (h : Cover π a b s) :
    (u a s 4 * (b⁻¹)^2)^5 = 1 := by
  have t : Commute s b := by
    have r := h.y
    rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at r
  have q := Plane.edge40 h
  rw [u_zero] at q
  exact centralizer_five π h.ker h.torsion h.cyclic (q.mul_left (t.symm.inv_left.pow_left 2))

theorem norm_four (h : Cover π a b s) :
    (u a s 4 * (b⁻¹)^2 * (u a s 2)^3)^5 = 1 := by
  have H := cubed h
  have p := (Plane.six_pairs H).2.2.2.1
  have t : ((u a (s^3) 4)^2 * fp a (s^3) 1)^5 = 1 := by
    apply p
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) 2)
      (Subgroup.subset_closure (by simp))
  have k (i : ℤ) : u a (s^3) i = (u a s i)^3 := by rw [u,u,map_pow]
  have z : b^3=(b⁻¹)^2 := by
    rw [inv_pow, ← mul_eq_one_iff_eq_inv, ← pow_add]
    exact h.ker b h.proj_b
  rw [(Plane.node_formulas H).2,Literal.c_form H.toShear,k,k,z,← pow_mul,
    show (3:ℕ)*2=5+1 by rfl,pow_succ (u a s 4) 5,u_torsion h.toShear,one_mul,← mul_assoc] at t
  exact t

theorem rotated (h : Cover π a b s) :
    a⁻¹ * Literal.J2 a b * a = (u a s 4 * (b⁻¹)^2 * u a s 2)^5 := by
  open Literal in
    rw [start h, expand5 _ (piece1 a b) (piece2 a b) (piece3 a b) (piece4 a b)]
  · rw [Literal.rotate]; group
  · rw [pow_right_comm,h.torsion,one_pow]
  · rw [pow_two,map_mul,MulAut.mul_apply,Literal.step0 h,Literal.step3 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,Literal.step1 h,Literal.step4 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,Literal.step2 h,Literal.step0 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,Literal.step3 h,Literal.step1 h]

def delta (v t : G) : G :=
  let a := row v t 1
  let b := row v t 2
  let c := row v t 3
  let d := row v t 4
  (triple a b (c*d))⁻¹ * act (triple c d (b*a)) (comm a b) *
    act (triple a d (b * (connector a b c d)⁻¹ * c⁻¹)) (c * connector a b c d)

theorem identity (h : Cover π a b s) :
    (a⁻¹ * Literal.J2 a b * a) * (u a s 4 * (b⁻¹)^2 * (u a s 2)^2)^5 =
    delta (u a s 4 * (b⁻¹)^2 * (u a s 2)⁻¹) (u a s 2) := by
  let v := u a s 4 * (b⁻¹)^2 * (u a s 2)⁻¹
  let t := u a s 2
  have e1 : v*t = u a s 4 * (b⁻¹)^2 := by unfold v t; group
  have e2 : v*t^2 = u a s 4 * (b⁻¹)^2 * u a s 2 := by unfold v t; group
  have e3 : v*t^3 = u a s 4 * (b⁻¹)^2 * (u a s 2)^2 := by unfold v t; group
  have e4 : v*t^4 = u a s 4 * (b⁻¹)^2 * (u a s 2)^3 := by unfold v t; group
  rw [rotated h, ← e2, ← e3]
  exact fifth_product v t (u_torsion h.toShear _) (by rw [e1,norm_one h]) (by rw [e4,norm_four h])
end Pentagon.StarCover

namespace Pentagon.Realization
open StarCover
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem literal_pair :
    (a⁻¹ * incl (Literal.J2 x y) * a) * (u a s 4 * (b⁻¹)^2 * (u a s 2)^2)^5 =
    delta (u a s 4 * (b⁻¹)^2 * (u a s 2)⁻¹) (u a s 2) := by
  simpa only [Literal.J2,map_mul,map_inv] using identity cover

#print axioms literal_pair
end Pentagon.Realization
