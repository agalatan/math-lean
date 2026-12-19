-- Burnside5/Core/Row.lean
import Burnside5.Core.Base
import Burnside5.Core.Mid
import Burnside5.Core.Words
import Burnside5.Core.Triangle
import Mathlib.Algebra.Group.Subgroup.Basic

namespace Burnside5

namespace Burnside.Row
open Burnside.Words
open Burnside.Triangle
variable {G : Type*} [Group G]

def ClassTwo (x y : G) : Prop :=
  ∃ H : Subgroup G, c x y ∈ H ∧ (∀ a ∈ H, cj a x ∈ H) ∧
    ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, Commute (cm a b) d

def hword (x y : G) : G := (cj x (y^2))⁻¹ * cj x (y^4)

def Kill (x y : G) : Prop :=
  ∀ v : G, (∀ m : ℕ, Commute v (cj (c x y) (x^m))) →
    (∀ m : ℕ, Commute v (hword x (x^m*y))) →
    (∀ m : ℕ, Commute v (cj (hword x (x^m*y)) (cj x ((x^m*y)^2)))) → v = 1

def step (x y : G) := cm (T x y) x

private theorem map_cj (r : G →* G) (a b : G) :
    r (cj a b) = cj (r a) (r b) := by simp [cj]

private theorem map_cm (r : G →* G) (a b : G) :
    r (cm a b) = cm (r a) (r b) := by simp [cm, map_cj]

private theorem map_mid (r : G →* G) (a b : G) :
    r (mid a b) = mid (r a) (r b) := by simp [mid]

private theorem commute_map (r : G →* G) {a b : G} (h : Commute a b) :
    Commute (r a) (r b) := by
  change r a * r b = r b * r a
  rw [← map_mul, ← map_mul, h.eq]

private theorem cj_prod (a b x : G) : cj (a*b) x = cj a x * cj b x := by
  unfold cj; group

private theorem cj_im (a x : G) : cj a⁻¹ x = (cj a x)⁻¹ := by
  unfold cj; group

private theorem cj_together (a b x : G) : cj (cj a b) x = cj a (b*x) := by
  unfold cj; group

private theorem cj_succ (a x : G) (m : ℕ) :
    cj a (x^(m+1)) = cj (cj a (x^m)) x := by rw [cj_together, pow_succ]

private theorem cj_cancel (a x : G) : cj (cj a x) x⁻¹ = a := by
  unfold cj; group

private theorem norm_rev (h : Five G) (a x : G) :
    cj a (x^4) * cj a (x^3) * cj a (x^2) * cj a x * a = 1 := by
  calc
    _ = (x^5)⁻¹ * (x*a)^5 := by
      unfold cj
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = 1 := by rw [h, h, inv_one, one_mul]

private theorem cm_prod (u v t : G) (h : Commute (cm u v) t) :
    cm u (v*t) = cm u t * cm u v := by
  calc
    _ = cm u t * cj (cm u v) t := by unfold cm cj; group
    _ = _ := by rw [cj_fix h]

private theorem cm_self_prod (u t : G) : cm u (u*t) = cm u t := by
  unfold cm cj; group

private theorem rotate (a b d e f : G) (H : Subgroup G)
    (ha : a ∈ H) (hb : b ∈ H) (hd : d ∈ H) (he : e ∈ H) (hf : f ∈ H)
    (cc : ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, Commute (cm a b) d)
    (norm : f*e*d*b*a=1) :
    (cm (b*a) (e*d))⁻¹ * cm (e*d) (a*f) = (cm f a)⁻¹ * cm a b := by
  have n : (e*d)*(b*a) = f⁻¹ := by
    apply mul_eq_one_iff_eq_inv'.mp
    simpa only [mul_assoc] using norm
  have n' : (b*a)*f = (e*d)⁻¹ := by
    apply mul_eq_one_iff_eq_inv'.mp
    rw [← mul_assoc, n, inv_mul_cancel]
  have hr := H.mul_mem hb ha
  have hs := H.mul_mem he hd
  have sf : cm (e*d) f = cm (b*a) (e*d) := by
    rw [← inv_inv f, ← n, cm_inv_right (cc _ hs _ (H.mul_mem hs hr) _ (H.mul_mem hs hr)),
        cm_self_prod, cm_swap (b*a), inv_inv]
  have sa : cm (e*d) a = (cm f a)⁻¹ * cm a b := by
    calc
      _ = cm a (e*d)⁻¹ := by rw [cm_inv_right (cc _ ha _ hs _ hs), cm_swap a]
      _ = _ := by
        rw [← n', cm_prod _ _ _ (cc _ ha _ hr _ hf), cm_swap f,
          cm_prod _ _ _ (cc _ ha _ hb _ ha)]
        simp [cm, cj, mul_assoc]
  rw [cm_prod _ _ _ (cc _ hs _ ha _ hf), sf, sa, inv_mul_cancel_left]

private theorem memb (H : Subgroup G) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    cm a b ∈ H :=
  H.mul_mem (H.inv_mem ha) (H.mul_mem (H.mul_mem (H.inv_mem hb) ha) hb)

/-- Exact action on the first difference of a commutator in a class-two row. -/
theorem square_step (h : Five G) (x y : G) (R : ClassTwo x y) :
    step (x^2) y = cj (step x y) (x^4) := by
  obtain ⟨H, ha, rot, cc⟩ := R
  let a := c x y
  let b := cj a x
  let d := cj a (x^2)
  let e := cj a (x^3)
  let f := cj a (x^4)
  have hb : b ∈ H := rot _ ha
  have hd : d ∈ H := by unfold d; rw [cj_succ, pow_one]; exact rot _ hb
  have he : e ∈ H := by unfold e; rw [cj_succ]; exact rot _ hd
  have hf : f ∈ H := by unfold f; rw [cj_succ]; exact rot _ he
  have ba : c (x^2) y = b*a := by unfold b a c cm cj; simp only [pow_two]; group
  have ed : D (x^2) y = e*d := by
    rw [D, ba, cj_prod]; unfold b d e; rw [cj_together]; congr 2; group
  have af : cj (e*d) (x^2) = a*f := by
    unfold e d f; rw [cj_prod, cj_together, cj_together,
      ← pow_add, ← pow_add, show 3+2=5 from rfl, h]
    simp [cj]
  have bc : cj b (x^4) = a := by
    unfold b; rw [cj_together, ← pow_succ', h]; simp [cj]
  have eq := rotate a b d e f H ha hb hd he hf cc (norm_rev h a x)
  change cm (cm (c (x^2) y) (D (x^2) y)) (x^2) = cj (cm (cm a b) x) (x^4)
  rw [ba, ed, cm, cj_cm, af, show cj (b*a) (x^2) = e*d from by rw [← ba]; exact ed]
  rw [eq, cj_cm, cj_cm, bc]
  change _ = cm (cm f a) (cj x (x^4))
  conv_rhs => rw [cm, cj_cm]
  have fx : cj f x = a := by
    unfold f; rw [cj_together, ← pow_succ, h]; simp [cj]
  rw [show cj x (x^4) = x by unfold cj; group, fx]

private def Cen (H : Subgroup G) (a : G) : Prop :=
  a ∈ H ∧ ∀ b ∈ H, Commute a b

private theorem Cen.mul {H : Subgroup G} {a b : G}
    (ha : Cen H a) (hb : Cen H b) : Cen H (a*b) :=
  ⟨H.mul_mem ha.1 hb.1, fun t ht => (ha.2 t ht).mul_left (hb.2 t ht)⟩

private theorem Cen.inv {H : Subgroup G} {a : G} (ha : Cen H a) :
    Cen H a⁻¹ := ⟨H.inv_mem ha.1, fun t ht => (ha.2 t ht).inv_left⟩

private theorem Cen.mid' {H : Subgroup G} {a b : G}
    (ha : Cen H a) (hb : Cen H b) : Cen H (mid a b) := by
  rw [mid, pow_two]
  exact ((ha.mul hb.inv).mul (ha.mul hb.inv)).mul ha

private theorem row_mem {H : Subgroup G} {x a : G}
    (rot : ∀ t ∈ H, cj t x ∈ H) (ha : a ∈ H) (k : ℕ) : cj a (x^k) ∈ H := by
  induction k with
  | zero => simpa [cj] using ha
  | succ k ih => rw [cj_succ]; exact rot _ ih

private theorem Cen.rot {H : Subgroup G} {x a : G} (ha : Cen H a)
    (h : Five G) (rot : ∀ t ∈ H, cj t x ∈ H) : Cen H (cj a x) := by
  refine ⟨rot _ ha.1, fun t ht => ?_⟩
  have eq := cj_comm (ha.2 _ (row_mem rot ht 4)) x
  rwa [cj_together, ← pow_succ, h, show cj t 1 = t by simp [cj]] at eq

private theorem Cen.rots {H : Subgroup G} {x a : G} (ha : Cen H a)
    (h : Five G) (rot : ∀ t ∈ H, cj t x ∈ H) (k : ℕ) : Cen H (cj a (x^k)) := by
  induction k with
  | zero => simpa [cj] using ha
  | succ k ih => rw [cj_succ]; exact ih.rot h rot

private theorem center_T {H : Subgroup G} {x y : G}
    (ha : c x y ∈ H) (rot : ∀ t ∈ H, cj t x ∈ H)
    (cc : ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, Commute (cm a b) d) : Cen H (T x y) :=
  ⟨memb H ha (rot _ ha), cc _ ha _ (rot _ ha)⟩

private theorem mid_sq (h : Five G) (a b : G) (ab : Commute a b) :
    mid a b ^ 2 = a*b := by
  have t' : Commute (a*b⁻¹) a := (Commute.refl a).mul_left ab.symm.inv_left
  rw [mid, (t'.pow_left 2).mul_pow, fourth h, mul_inv_rev, inv_inv,
    mul_assoc, show a⁻¹ * a^2 = a by group, ab.symm.eq]

private theorem proj_shift (h : Five G) (x u : G)
    (H : Subgroup G) (hu : Cen H u) (rot : ∀ t ∈ H, cj t x ∈ H) :
    mid (mid u (cj u (x^2))) (mid (cj u (x^4)) (cj u (x^3))) = cj u x := by
  have c2 := hu.rots h rot 2
  have c3 := hu.rots h rot 3
  have c4 := hu.rots h rot 4
  apply sq_root h
  apply sq_root h
  rw [mid_sq h _ _ ((hu.mid' c2).2 _ (c4.mid' c3).1),
    ((hu.mid' c2).2 _ (c4.mid' c3).1).mul_pow,
    mid_sq h _ _ (hu.2 _ c2.1), mid_sq h _ _ (c4.2 _ c3.1), fourth h,
    mul_assoc, (c2.2 _ (c4.mul c3).1).eq]
  apply mul_eq_one_iff_eq_inv.mp
  calc
    _ = u * (cj u (x^4) * cj u (x^3) * cj u (x^2) * cj u x * u) * u⁻¹ := by group
    _ = _ := by rw [norm_rev h, mul_one, mul_inv_cancel]

private theorem rstep {x y : G} (h : Five G) (R : ClassTwo x y)
    (r : G →* G) (rx : r x = x^2) (ry : r y = y) :
    r (step x y) = cj (step x y) (x^4) := by
  rw [← square_step h x y R]
  simp only [step, T, D, c, map_cm, map_cj, rx, ry]

/-- On the row difference the two projections act by conjugation by x. -/
theorem proj_step (h : Five G) (x y : G) (R : ClassTwo x y)
    (r : G →* G) (rx : r x = x^2) (ry : r y = y) :
    proj r (proj (r ∘ r) (step x y)) = cj (step x y) x := by
  have a := rstep h R r rx ry
  have b : r (r (step x y)) = cj (step x y) (x^2) := by
    conv_lhs => rw [a, map_cj, a, map_pow, rx, cj_together, ← pow_mul, ← pow_add]
    rw [show 4+2*4=5+5+2 from rfl, pow_add, pow_add, h, one_mul, one_mul]
  have e : r (cj (step x y) (x^2)) = cj (step x y) (x^3) := by
    rw [map_cj, a, map_pow, rx, cj_together, ← pow_mul, ← pow_add,
      show 4+2*2=5+3 from rfl, pow_add, h, one_mul]
  obtain ⟨H, hc, rot, cc⟩ := R
  have ct := center_T hc rot cc
  have cu : Cen H (step x y) := ct.inv.mul (ct.rot h rot)
  simp only [proj, Function.comp_apply]
  rw [b, map_mid, e, a]
  exact proj_shift h x _ H cu rot

private theorem cj_mid (a b t : G) : cj (mid a b) t = mid (cj a t) (cj b t) := by
  simp only [mid, pow_two, cj_prod, cj_im]

private theorem proj_cj {r : G → G} {t : G} (hr : ∀ a, r (cj a t) = cj (r a) t) (a : G) :
    proj r (cj a t) = cj (proj r a) t := by rw [proj, proj, hr, cj_mid]

private theorem inv_c {x y : G} (i : G →* G) (ix : i x = x) (iy : i y = y⁻¹) :
    cj (i (c x y)) y = (c x y)⁻¹ := by
  rw [c, map_cm, ix, iy]
  unfold cm cj; group

private theorem fixed_T {x y : G} (R : ClassTwo x y)
    (i : G →* G) (ix : i x = x) (iy : i y = y⁻¹) : cj (i (T x y)) y = T x y := by
  obtain ⟨H, hc, rot, cc⟩ := R
  have hd : D x y ∈ H := rot _ hc
  have adm : Adm (c x y) (D x y) := ⟨cc _ hc _ hd _ hc,cc _ hc _ hd _ hd⟩
  have gx : cj x y = x * c x y := by unfold c cm; group
  have ia := inv_c i ix iy
  have ib : cj (i (D x y)) y = cj (D x y)⁻¹ (c x y) := by
    rw [D, map_cj, ix, show cj (cj (i (c x y)) x) y = cj (cj (i (c x y)) y) (cj x y) by
      unfold cj; group, ia, gx, ← cj_together, cj_im]
  have aa : cj (c x y)⁻¹ (c x y) = (c x y)⁻¹ := by unfold cj; group
  rw [T, map_cm, cj_cm, ia, ib]
  calc
    _ = cm (cj (c x y)⁻¹ (c x y)) (cj (D x y)⁻¹ (c x y)) := by rw [aa]
    _ = _ := by rw [← cj_cm, adm.cm_inv, cj_fix adm.1]

def vword (x y : G) := cj (step x y) x

private theorem v_center {x y : G} (h : Five G) {H : Subgroup G}
    (hc : c x y ∈ H) (rot : ∀ t ∈ H, cj t x ∈ H)
    (cc : ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, Commute (cm a b) d) : Cen H (vword x y) := by
  have ct := center_T hc rot cc
  exact (ct.inv.mul (ct.rot h rot)).rot h rot

private theorem cj_shift (a t u : G) :
    cj (cj a t) u = cj (cj a u) (cj t u) := by unfold cj; group

theorem fixed_v (h : Five G) {x y : G} (R : ClassTwo x y)
    (i : G →* G) (ix : i x = x) (iy : i y = y⁻¹) :
    i (cj (vword x y) (y^2)) = cj (vword x y) (y^2) := by
  have ht := fixed_T R i ix iy
  obtain ⟨H, hc, rot, cc⟩ := R
  have ct := center_T hc rot cc
  have cv := v_center h hc rot cc
  have gx : cj x y = x * c x y := by unfold c cm; group
  have hw : cj (i (step x y)) y = step x y := by
    rw [step, map_cm, cj_cm, ht, ix, gx]
    unfold cm
    rw [← cj_together, cj_fix ((ct.rot h rot).2 _ hc)]
  have hv : cj (i (vword x y)) y = vword x y := by
    rw [vword, map_cj, ix, cj_shift, hw, gx, ← cj_together]
    exact cj_fix (cv.2 _ hc)
  have hy : (y⁻¹)^2 = y*y^2 := by
    rw [inv_pow]
    symm
    apply mul_eq_one_iff_eq_inv.mp
    rw [← pow_succ', ← pow_add]
    exact h y
  rw [map_cj, map_pow, iy, hy, ← cj_together, hv]

private def NatWord (f : G → G → G) : Prop :=
  ∀ (r : G →* G) (x y : G), r (f x y) = f (r x) (r y)

private theorem ncorr : NatWord (corr (G := G)) := by
  intro r a b
  simp only [corr, Ac, T, D, c, map_mul, map_cj, map_pow, map_inv, map_cm]

private theorem npj {f : G → G → G} (hf : NatWord f) : NatWord (pj f) := by
  intro r a b
  simp only [pj, map_mid, hf r, map_inv]

private theorem nprho {f : G → G → G} (hf : NatWord f) : NatWord (prho f) := by
  intro r a b
  simp only [prho, map_mid, hf r, map_pow]

private theorem npiY {f : G → G → G} (hf : NatWord f) : NatWord (piY f) := by
  intro r a b
  simp only [piY, map_mid, hf r, map_inv]

private theorem F_eq (h : Five G) (x y : G)
    (r s : G →* G) (rx : r x = x^2) (ry : r y = y)
    (sx : s x = x) (sy : s y = y^2) :
    F x y = proj s (proj (s ∘ s) (proj r (proj (r ∘ r) (corr x y)))) := by
  have e1 : pj corr x y = proj (r ∘ r) (corr x y) := by
    simp only [proj, Function.comp_apply, ncorr r, rx, ry, map_pow, fourth h, pj]
  have e2 : prho (pj corr) x y = proj r (pj corr x y) := by
    simp only [proj, npj ncorr r, rx, ry, prho]
  have e3 : piY (prho (pj corr)) x y = proj (s ∘ s) (prho (pj corr) x y) := by
    simp only [proj, Function.comp_apply, nprho (npj ncorr) s, sx, sy, map_pow, fourth h, piY]
  have e4 : F x y = proj s (piY (prho (pj corr)) x y) := by
    simp only [proj, npiY (nprho (npj ncorr)) s, sx, sy, F, piAll, psigma]
  rw [e4, e3, e2, e1]

theorem F_reduction (h : Five G) (x y : G) (R : ClassTwo x y)
    (r s t : G →* G) (rx : r x = x^2) (ry : r y = y)
    (sx : s x = x) (sy : s y = y^2) (tx : t x = y) (ty : t y = x) :
    F x y = proj s (cj (vword x y) (y^2)) := by
  have a : Ac x y = 1 := by
    obtain ⟨H,hc,rot,cc⟩ := R
    exact cm_one_iff.mpr ((center_T hc rot cc).2 _ hc)
  have b : Ac y x = 1 := by
    have e := congrArg t a
    simp only [Ac, T, D, c, map_cm, map_cj, tx, ty, map_one] at e
    exact e
  have ce : corr x y = cj (step x y) (y^2) := by rw [corr, a, b, inv_one, mul_one, mul_one]; rfl
  have rr : ∀ z, r (cj z (y^2)) = cj (r z) (y^2) := by
    intro z; rw [map_cj, map_pow, ry]
  have jj : ∀ z, (r ∘ r) (cj z (y^2)) = cj ((r ∘ r) z) (y^2) := by
    intro z; simp only [Function.comp_apply, rr]
  have ii : (s ∘ s) (cj (vword x y) (y^2)) = cj (vword x y) (y^2) := by
    apply fixed_v h R (s.comp s)
    · simp [sx]
    · simp only [MonoidHom.comp_apply, sy, map_pow, fourth h]
  rw [F_eq h x y r s rx ry sx sy, ce, proj_cj jj, proj_cj rr, proj_step h x y R r rx ry]
  change proj s (mid (cj (vword x y) (y^2)) ((s ∘ s) (cj (vword x y) (y^2)))) = _
  rw [ii, mid_same]

theorem shifted_sigma (h : Five G) {x y : G} (s : G →* G)
    (sy : s y = y^2) (he : proj s (cj (vword x y) (y^2)) = 1) :
    cj (s (vword x y)) (y^2) = (vword x y)⁻¹ := by
  have inv := (mid_one h _ _).mp he
  rw [map_cj, map_pow, sy, ← pow_mul, ← cj_im] at inv
  have e := congrArg (fun z => cj z (y^3)) inv
  rw [cj_together, cj_together, ← pow_add, ← pow_add,
    show 2*2+3=5+2 from rfl, pow_add, h, one_mul] at e
  simpa only [cj, inv_one, one_mul, mul_one] using e

private theorem fixed_shear {x y : G} (t : G →* G) (m : ℕ)
    (tx : t x = x) (ty : t y = x^m * y) : t (vword x y) = vword x y := by
  have a : t (c x y) = c x y := by
    rw [c, map_cm, tx, ty, cm, ← cj_together, cj_fix ((Commute.refl x).pow_right m)]
    rfl
  simp only [vword, step, T, D, map_cm, map_cj, a, tx]

theorem centralizer (h : Five G) {x y : G} (R : ClassTwo x y)
    (s : G →* G) (sx : s x = x) (sy : s y = y^2)
    (shears : ∀ m : ℕ, ∃ t : G →* G, t x = x ∧ t y = x^m * y)
    (he : proj s (cj (vword x y) (y^2)) = 1) :
    (∀ m : ℕ, Commute (vword x y) (cj (c x y) (x^m))) ∧
    (∀ m : ℕ, Commute (vword x y) (hword x (x^m*y))) ∧
    (∀ m : ℕ, Commute (vword x y) (cj (hword x (x^m*y)) (cj x ((x^m*y)^2)))) := by
  obtain ⟨H, hc, rot, cc⟩ := R
  have cv := v_center h hc rot cc
  have ev := shifted_sigma h s sy he
  have es : cj (s (c x y)) (y^2) = hword x y := by
    rw [c, map_cm, sx, sy, cm, cj_prod, cj_im, cj_together, ← pow_add]
    rfl
  have ed : cj (s (D x y)) (y^2) = cj (hword x y) (cj x (y^2)) := by
    rw [D, map_cj, sx, cj_shift, es]
  have c1 := cj_comm (commute_map s (cv.2 _ hc)) (y^2)
  have c2 := cj_comm (commute_map s (cv.2 _ (rot _ hc))) (y^2)
  rw [ev, es, Commute.inv_left_iff] at c1
  change Commute (cj (s (vword x y)) (y^2)) (cj (s (D x y)) (y^2)) at c2
  rw [ev, ed, Commute.inv_left_iff] at c2
  refine ⟨fun m => cv.2 _ (row_mem rot hc m), ?_, ?_⟩
  · intro m
    obtain ⟨t,tx,ty⟩ := shears m
    have e := commute_map t c1
    simp only [fixed_shear t m tx ty, hword, map_mul, map_inv, map_cj, map_pow, tx, ty] at e
    exact e
  · intro m
    obtain ⟨t,tx,ty⟩ := shears m
    have e := commute_map t c2
    simp only [fixed_shear t m tx ty, hword, map_mul, map_inv, map_cj, map_pow, tx, ty] at e
    exact e

/-- Removal of the torus projections under the row centralizer test. -/
theorem final (h : Five G) (x y : G) (R : ClassTwo x y)
    (ρ σ s : G →* G) (hx : ρ x=x^2) (hy : ρ y=y)
    (sx : σ x=x) (sy : σ y=y^2) (tx : s x=y) (ty : s y=x)
    (shears : ∀ m : ℕ, ∃ t : G →* G, t x=x ∧ t y=x^m*y)
    (kill : Kill x y) (hf : F x y=1) : cm (T x y) x=1 := by
  rw [F_reduction h x y R ρ σ s hx hy sx sy tx ty] at hf
  obtain ⟨a,b,c'⟩ := centralizer h R σ sx sy shears hf
  have e := kill _ a b c'
  change cj (step x y) x = 1 at e
  calc
    _ = cj (cj (step x y) x) x⁻¹ := (cj_cancel _ _).symm
    _ = 1 := by rw [e]; simp [cj]

end Burnside.Row

end Burnside5
