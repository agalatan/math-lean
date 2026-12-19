-- codex-2f29. Two consecutive inner equations suffice.
import InnerLoop

namespace Burnside5.Burnside.InnerMatches
open Subgroup
variable {G : Type*} [Group G]

private theorem norm (five : Five G) (a t : G) :
    a * cj a t * cj (cj a t) t * cj (cj (cj a t) t) t *
      cj (cj (cj (cj a t) t) t) t = 1 := by
  calc
    _ = (a*t⁻¹)^5*t^5 := by unfold cj; simp only [pow_succ,pow_zero,one_mul]; group
    _ = _ := by rw [five,five,one_mul]

private theorem cmul (a b t : G) : cj (a*b) t = cj a t * cj b t := by unfold cj; group
private theorem cinv (a t : G) : cj a⁻¹ t = (cj a t)⁻¹ := by unfold cj; group

private theorem past (a n u : G) :
    cj u (q a n 1) = cj (cj (cj u n⁻¹) a⁻¹) n⁻¹ := by
  unfold q cj
  rw [pow_one,pow_two]
  group

private theorem future (a n u : G) :
    cj u (q a n 1)⁻¹ = cj (cj (cj u n) a) n := by
  unfold q cj
  rw [pow_one,pow_two]
  group

set_option maxHeartbeats 1600000 in
private theorem fixed (five : Five G) (a b c d e n : G)
    (ha : cj a n = b) (hb : cj b n = c) (hc : cj c n = d) (hd : cj d n = e) (he : cj e n = a)
    (u : Commute (cm a (b^2)) (q a n 1))
    (v : Commute (cm a (b^2)) (step b c 1 1)) :
    Commute (cm a (b^2)) b := by
  let A := cm a (b^2)
  let H := centralizer ({A} : Set G)
  let x := b⁻¹*c*b*b
  have back (z w : G) (h : cj z n = w) : cj w n⁻¹ = z := by rw [← h]; unfold cj; group
  have ba := back a b ha
  have ae := back e a he
  have ed := back d e hd
  have dc := back c d hc
  have cb := back b c hb
  have move (t : G) (ht : t ∈ H) (p : G) (hp : Commute A p) : cj t p ∈ H := by
    have m := Triangle.cj_comm (mem_centralizer_singleton_iff.mp ht) p
    rw [Triangle.cj_fix hp] at m
    exact mem_centralizer_singleton_iff.mpr m
  have hx : x ∈ H := by
    apply mem_centralizer_singleton_iff.mpr
    rw [show x = (step b c 1 1)⁻¹ by unfold x step cj; simp only [pow_one,mul_inv_rev,inv_inv,mul_assoc]]
    exact v.inv_right.symm
  have hy : a*e ∈ H := by
    have h := move x hx _ u
    rw [past] at h
    have l : cj x n⁻¹ = a⁻¹*b*a*a := by simp only [x,cmul,cinv,ba,cb]
    rw [l,show cj (a⁻¹*b*a*a) a⁻¹ = b*a by unfold cj; group,cmul,ba,ae] at h
    exact h
  have hz : b⁻¹*d⁻¹*e*d*d*b ∈ H := by
    have h := move x hx _ u.inv_right
    rw [future] at h
    have l : cj x n = c⁻¹*d*c*c := by simp only [x,cmul,cinv,hb,hc]
    rw [l,show cj (c⁻¹*d*c*c) a = a⁻¹*(c⁻¹*d*c*c)*a from rfl] at h
    simpa only [cmul,cinv,ha,hc,hd,mul_assoc] using h
  have hw : e*d*c*e⁻¹ ∈ H := by
    have h := move (a*e) hy _ u
    rw [past,cmul a e,ae,ed,show cj (e*d) a⁻¹ = a*(e*d)*a⁻¹ by unfold cj; group] at h
    simpa only [cmul,cinv,ae,ed,dc,mul_assoc] using h
  have hr : a⁻¹*b⁻¹*b⁻¹*a*b*d⁻¹*d⁻¹*c⁻¹*d*d*c*b = 1 := by
    have m := Triangle.cj_fix u.inv_right
    rw [future] at m
    have shift (x y : G) : cj (cm x (y^2)) n = cm (cj x n) ((cj y n)^2) := by
      change cj (x⁻¹ * (((y^2)⁻¹ * x) * y^2)) n = _
      rw [cmul,cinv,cmul,cmul,cinv,pow_two,cmul]
      rw [pow_two]
      rfl
    have l : cj (cm a (b^2)) n = cm b (c^2) := by rw [shift,ha,hb]
    have l' : cj (cm b (c^2)) n = cm c (d^2) := by rw [shift,hb,hc]
    rw [l,show cj (cm b (c^2)) a = a⁻¹*(cm b (c^2))*a from rfl,
        cmul,cmul,cinv,ha,l'] at m
    calc
      _ = cm a (b^2) * (b⁻¹*cm c (d^2)*b)⁻¹ := by
        simp only [cm,cj,pow_two,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
      _ = 1 := by rw [m,mul_inv_cancel]
  have h0 : a⁻¹*b⁻¹*b⁻¹*a*b*b ∈ H := by
    rw [show a⁻¹*b⁻¹*b⁻¹*a*b*b = A by
      simp only [A,cm,cj,pow_two,mul_inv_rev,mul_assoc]]
    exact mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have f := loop_b H a b c d e h0 hx hy hz hw
    (by simpa only [cinv,ha,hb,hc,hd] using norm five a⁻¹ n)
    (by simpa only [cmul,cinv,ae,ba,ed,dc,cb,mul_assoc] using norm five (a⁻¹*b) n⁻¹)
    (by simpa only [cmul,cinv,ha,hb,hc,hd,mul_assoc] using norm five (a⁻¹*a⁻¹) n)
    hr
  exact (mem_centralizer_singleton_iff.mp f).symm
private theorem first_two (five : Five G) (a n : G)
    (i : inner a n 1 = 1) (j : inner a n 2 = 1) :
    Finite (closure ({a,n} : Set G)) := by
  let b := cj a n
  let c := cj b n
  let d := cj c n
  let e := cj d n
  have he : cj e n = a := by
    calc
      _ = (n^5)⁻¹ * a * n^5 := by simp only [e,d,c,b,cj,pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc]
      _ = _ := by rw [five]; simp
  have eq : inner a n 1 = inner a n (1+1) := i.trans j.symm
  have v := (match_iff a n 1 1).mp eq
  have u := fixed five a b c d e n rfl rfl rfl rfl he (Triangle.cm_one_iff.mp i) v
  apply finite_of_matches five a n 1 1 1 (by decide) (by decide) eq
  apply (match_iff a n (1+1) 1).mpr
  rw [show step b c (1+1) 1 = cj (step b c 1 1) b by
    unfold step cj; rw [pow_succ b 1]; simp only [pow_one,mul_inv_rev,mul_assoc]]
  exact (u.inv_right.mul_right v).mul_right u

/-- Two consecutive inner values equal to one suffice at every marking. -/
theorem consecutive_zeros (five : Five G) (m n : G) (j : ℕ)
    (z : inner m n j = 1) (s : inner m n (j+1) = 1) :
    Finite (closure ({m,n} : Set G)) := by
  let t := (m^j * m⁻¹) * n
  have l : cj m t = cj m n := by unfold t cj; group
  have p : m^1 * t = m^j * n := by unfold t; rw [pow_one]; group
  have r : m^2 * t = m^(j+1) * n := by unfold t; rw [pow_succ m j]; group
  have i : inner m t 1 = 1 := by simpa only [inner,q,l,p] using z
  have k : inner m t 2 = 1 := by simpa only [inner,q,l,r] using s
  rw [← Single.adjacent five,← l,Single.adjacent five]
  exact first_two five m t i k

#print axioms consecutive_zeros
end Burnside5.Burnside.InnerMatches
