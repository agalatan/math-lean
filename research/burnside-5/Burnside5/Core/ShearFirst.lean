-- Burnside5/Core/ShearFirst.lean
import Burnside5.Core.FibonacciJI

namespace Burnside5

namespace Burnside.Row

structure Cycle {G : Type*} [Group G] (a b c d e y : G) : Prop where
  ab : cj a y = b
  bc : cj b y = c
  cd : cj c y = d
  de : cj d y = e
  ea : cj e y = a
  ua : Commute (cm a b) a
  ub : Commute (cm a b) b

end Burnside.Row

namespace Burnside.Row

variable {G : Type*} [Group G] {a b c d e y : G}

theorem Cycle.rot (r : Cycle a b c d e y) : Cycle b c d e a y := by
  refine ⟨r.bc,r.cd,r.de,r.ea,r.ab,?_,?_⟩
  · simpa only [Triangle.cj_cm,r.ab,r.bc] using Triangle.cj_comm r.ua y
  · simpa only [Triangle.cj_cm,r.ab,r.bc] using Triangle.cj_comm r.ub y

private theorem inv_step (p : cj a y = b) : cj b y⁻¹ = a := by
  rw [←p]; unfold cj; group

theorem Cycle.rev (r : Cycle a b c d e y) : Cycle e d c b a y⁻¹ := by
  refine ⟨inv_step r.de,inv_step r.cd,inv_step r.bc,inv_step r.ab,inv_step r.ea,?_,?_⟩
  · rw [Triangle.cm_swap]; exact r.rot.rot.rot.ub.inv_left
  · rw [Triangle.cm_swap]; exact r.rot.rot.rot.ua.inv_left

theorem Cycle.close (h : Five G)
    (ab : cj a y = b) (bc : cj b y = c) (cd : cj c y = d)
    (ea : cj e y = a) (ua : Commute (cm a b) a) (ub : Commute (cm a b) b) :
    Cycle a b c d e y := by
  refine ⟨ab,bc,cd,?_,ea,ua,ub⟩
  rw [←cd,←bc,←ab,←ea]
  calc
    _ = cj e (y^5) := by unfold cj; simp only [pow_succ,pow_zero,one_mul]; group
    _ = e := by simp [h y,cj]

private theorem raw_norm (h : Five G)
    (ab : cj a y = b) (bc : cj b y = c) (cd : cj c y = d)
    (de : cj d y = e) : (a*b)*(c*d) = e⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←de,←cd,←bc,←ab]
  calc
    _ = (a*y⁻¹)^5 * y^5 := by
      unfold cj
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [h,h,one_mul]

theorem Cycle.norm (r : Cycle a b c d e y) (h : Five G) :
    (a*b)*(c*d) = e⁻¹ := raw_norm h r.ab r.bc r.cd r.de

end Burnside.Row

namespace Burnside.Row

variable {G : Type*} [Group G] {a b c d e y : G}

private theorem sq_pair (ub : Commute (cm a b) b) :
    a^2*b^2 = (a*b)^2*cm a b := by
  calc
    _ = a * ((b*a) * cm a b) * b := by unfold cm cj; rw [pow_two,pow_two]; group
    _ = a * (b*a) * (cm a b * b) := by simp only [mul_assoc]
    _ = _ := by rw [ub.eq,pow_two]; simp only [mul_assoc]

private theorem inv_pair (u : Commute (cm a b) (a*b)) :
    a⁻¹*b⁻¹ = (a*b)⁻¹ * cm a b := by
  rw [←u.inv_right.eq]
  unfold cm cj
  group

private theorem sq_product {P Q u w : G} (up : Commute u P) (wq : Commute w Q)
    (hs : P^2*u * (Q^2*w) = (P*Q)^2) : Q*P = u*(P*Q)*w := by
  apply mul_left_cancel (a := P)
  apply mul_right_cancel (b := Q)
  calc
    _ = (P*Q)^2 := by rw [pow_two]; simp only [mul_assoc]
    _ = (P*P)*u * ((Q*Q)*w) := by rw [←hs,pow_two,pow_two]
    _ = P*(P*u)*Q*(Q*w) := by simp only [mul_assoc]
    _ = _ := by rw [←up.eq,←wq.eq]; simp only [mul_assoc]

private theorem inv_product {P Q u w : G} (up : Commute u P)
    (hs : P⁻¹*u * (Q⁻¹*w) = (P*Q)⁻¹) : Q*P = w*(P*Q)*u := by
  have t := congrArg Inv.inv hs
  rw [inv_inv,←up.inv_right.eq] at t
  rw [←t]
  group

theorem Cycle.products (r : Cycle a b c d e y) (h : Five G) :
    (c*d)*(a*b) = (cm a b)*e⁻¹*(cm c d) ∧ (c*d)*(a*b) = (cm c d)*e⁻¹*(cm a b) := by
  have up := r.ua.mul_right r.ub
  have wq := r.rot.rot.ua.mul_right r.rot.rot.ub
  rw [←r.norm h]
  constructor
  · have hs : (a^2*b^2)*(c^2*d^2) = (e^2)⁻¹ := by
      apply raw_norm (y := y) h <;> rw [Split.cj_sq] <;> simp only [r.ab,r.bc,r.cd,r.de]
    rw [sq_pair r.ub,sq_pair r.rot.rot.ub,←inv_pow,←r.norm h] at hs
    exact sq_product up wq hs
  · have hi : (a⁻¹*b⁻¹)*(c⁻¹*d⁻¹) = (e⁻¹)⁻¹ := by
      apply raw_norm (y := y) h <;> rw [Split.cj_inv] <;> simp only [r.ab,r.bc,r.cd,r.de]
    rw [inv_pair up,inv_pair wq,←r.norm h] at hi
    exact inv_product up hi

end Burnside.Row

namespace Burnside.Row

variable {G : Type*} [Group G] {a b c d e y : G}

private theorem shift_mul (a b c : G) : cj a (b*c) = cj (cj a b) c := by
  unfold cj; group

private theorem fixed_commutes (t : cj a b = a) : Commute b a := by
  unfold cj at t
  exact ((inv_mul_eq_iff_eq_mul.mp (show b⁻¹*(a*b) = a by rwa [←mul_assoc]))).symm

private theorem first_of (r : Cycle a b c d e y) (h : Five G)
    {p q : G} (pa : Commute p a) (pb : Commute p b) (qc : Commute q c)
    (pq : cj p y = q) :
    Commute (q*p) (c*d) ∧ Commute (q*p) (cm c d) := by
  have cc : cj c (q*p) = cj c p := by
    rw [shift_mul,Triangle.cj_fix qc.symm]
  have r' : Cycle a b (cj c (q*p)) (cj d (q*p)) e (y*p) := by
    refine Cycle.close h ?_ ?_ ?_ ?_ r.ua r.ub
    · rw [shift_mul,r.ab,Triangle.cj_fix pb.symm]
    · rw [shift_mul,r.bc,cc]
    · rw [cc,←r.cd,←pq]
      unfold cj
      group
    · rw [shift_mul,r.ea,Triangle.cj_fix pa.symm]
  have prod : cj c (q*p) * cj d (q*p) = c*d :=
    mul_left_cancel ((r'.norm h).trans (r.norm h).symm)
  have st := (r'.products h).1
  rw [prod,(r.products h).1] at st
  constructor
  · apply fixed_commutes
    have hh : cj (c*d) (q*p) = cj c (q*p) * cj d (q*p) := by unfold cj; group
    rw [hh,prod]
  · apply fixed_commutes
    rw [Triangle.cj_cm]
    exact (mul_left_cancel st).symm

theorem Cycle.first (r : Cycle a b c d e y) (h : Five G) :
    Commute (cm b c * cm a b) (c*d) ∧ Commute (cm b c * cm a b) (cm c d) ∧
    Commute (cm a b * cm b c) (cm c d) := by
  have pq : cj (cm a b) y = cm b c := by rw [Triangle.cj_cm,r.ab,r.bc]
  have pos := first_of r h r.ua r.ub r.rot.ub pq
  have neg := first_of r h r.ua.inv_left r.ub.inv_left r.rot.ub.inv_left
    (by rw [Split.cj_inv,pq])
  refine ⟨pos.1,pos.2,?_⟩
  simpa only [mul_inv_rev,inv_inv] using neg.2.inv_left

end Burnside.Row

end Burnside5
