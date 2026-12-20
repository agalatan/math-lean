-- codex-2f29. A central commutator forces the positive unit identity.
import CubeBase

namespace Burnside5.Burnside.TwoUnits
open CubeBase Free Subgroup
noncomputable section

private def orbit (a x : A) :=
  x + a*x*a^4 + a^2*x*a^3 + a^3*x*a^2 + a^4*x*a

private theorem sum_five (x : A) : x+x+x+x+x = 0 := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro i
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.add_apply,
    Finsupp.zero_apply]
  exact (by decide : ∀ t : ZMod 5, t+t+t+t+t = 0) _

private theorem fixed_pow {d z : A} (h : d^5 = 1) (n k l : ℕ) (e : n*k = 5*l+1)
    (w : d^n * z = z) : d*z = z := by
  have p (i : ℕ) : (d^n)^i*z = z := by
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih => rw [pow_succ, mul_assoc, w, ih]
  have r := p k
  rwa [← pow_mul, e, pow_add, pow_mul, h, one_pow, one_mul, pow_one] at r

private theorem orbit_left {a b : A} (x : A) (h : Commute b a) :
    orbit a (b*x) = b * orbit a x := by
  simp only [orbit, mul_add, mul_assoc, h.left_comm, (h.pow_right 2).left_comm,
    (h.pow_right 3).left_comm, (h.pow_right 4).left_comm]

private theorem orbit_cyclic {a : A} (x : A) (h : a^5 = 1) :
    orbit a (x*a) = orbit a (a*x) := by
  have e : orbit a (x*a) - orbit a (a*x) =
      a*x*(a^5-1) - (a^5-1)*x*a := by
    unfold orbit
    noncomm_ring
  rw [h, sub_self, mul_zero, zero_mul, zero_mul, sub_self] at e
  exact sub_eq_zero.mp e

private theorem orbit_norm {a t d : A} (h : a^5 = 1) (hd : d^5 = 1)
    (ha : Commute d a) (hc : Commute d t) (hm : t*a = d*a*t) :
    d * orbit a (1+t+t^2+t^3+t^4) = orbit a (1+t+t^2+t^3+t^4) := by
  have q : SemiconjBy a (d*t) t := by
    change a*(d*t) = t*a
    rw [← mul_assoc, ha.symm.eq, hm]
  have fix (i : ℕ) : d^i * orbit a (t^i) = orbit a (t^i) := by
    have r := (q.pow_right i).eq
    rw [hc.mul_pow] at r
    have e := orbit_cyclic (t^i) h
    rw [← r, orbit_left _ (Commute.refl a), orbit_left _ (Commute.refl a),
      orbit_left _ (ha.pow_left i)] at e
    have v := congrArg (a^4 * ·) e
    rwa [← mul_assoc, ← pow_succ, h, one_mul, ← mul_assoc, ← pow_succ, h, one_mul] at v
  have one : orbit a 1 = 0 := by
    have q : orbit a 1 = 1+a^5+a^5+a^5+a^5 := by unfold orbit; noncomm_ring
    rw [q, h, sum_five]
  have f1 : d * orbit a t = orbit a t := by simpa only [pow_one] using fix 1
  have f2 := fixed_pow hd 2 3 1 (by decide) (fix 2)
  have f3 := fixed_pow hd 3 2 1 (by decide) (fix 3)
  have f4 := fixed_pow hd 4 4 3 (by decide) (fix 4)
  have add (x y : A) : orbit a (x+y) = orbit a x + orbit a y := by
    simp only [orbit, mul_add, add_mul]
    abel
  rw [add, add, add, add, one]
  simp only [mul_add, mul_zero, f1, f2, f3, f4]

private theorem orbit_annihilator {a t d N : A} (h : a^5 = 1) (hd : d^5 = 1)
    (ha : Commute d a) (hc : Commute d t) (hm : t*a = d*a*t)
    (e : N = 1+t+t^2+t^3+t^4) (tl : t*N = N) (tr : N*t = N) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ((t-1)*a*N) * a^i * ((t-1)*a*N) = 0 := by
  have dn : Commute d N := by
    rw [e]
    exact ((((Commute.one_right d).add_right hc).add_right (hc.pow_right 2)).add_right
      (hc.pow_right 3)).add_right (hc.pow_right 4)
  have f (i : ℕ) : d^i * (N*a^i*N) = N*a^i*N := by
    have q : SemiconjBy t a (d*a) := hm
    have r := (q.pow_right i).eq
    rw [ha.mul_pow] at r
    calc
      _ = N * (d^i*a^i*N) := by
        rw [← mul_assoc, ← mul_assoc, (dn.pow_left i).eq]
        simp only [mul_assoc]
      _ = N * (d^i*a^i*(t*N)) := by rw [tl]
      _ = _ := by rw [← mul_assoc (d^i*a^i), ← r, ← mul_assoc N, ← mul_assoc N, tr]
  have z : N*N = 0 := by
    have x (i : ℕ) : t^i*N = N := by
      induction i with
      | zero => rw [pow_zero, one_mul]
      | succ i ih => rw [pow_succ, mul_assoc, tl, ih]
    calc
      _ = (1+t+t^2+t^3+t^4)*N := by conv => lhs; lhs; rw [e]
      _ = 0 := by rw [add_mul,add_mul,add_mul,add_mul,one_mul,tl,x,x,x,sum_five]
  have fix (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 5) : d*(N*a^i*N) = N*a^i*N := by
    interval_cases i
    · simpa only [pow_one] using f 1
    · exact fixed_pow hd 2 3 1 (by decide) (f 2)
    · exact fixed_pow hd 3 2 1 (by decide) (f 3)
    · exact fixed_pow hd 4 4 3 (by decide) (f 4)
    · rw [h, mul_one, z, mul_zero]
  have k : (t-1)*a*N = (d-1)*a*N := by
    rw [sub_mul, hm, sub_mul, sub_mul, sub_mul, mul_assoc (d*a), tl]
  intro i lo hi
  have p := fix (i+1) (by omega) (by omega)
  rw [k]
  have y : Commute (d-1) (a*N*a^i) :=
    ((ha.mul_right dn).mul_right (ha.pow_right i)).sub_left (Commute.one_left _)
  have l : (d-1)*(N*a^(i+1)*N) = 0 := by rw [sub_mul,p,one_mul,sub_self]
  calc
    _ = (d-1) * ((a*N*a^i) * (d-1) * a * N) := by simp only [mul_assoc]
    _ = (d-1) * ((d-1)*a*(N*a^(i+1)*N)) := by
      rw [y.symm.eq, pow_succ]
      simp only [mul_assoc]
    _ = 0 := by
      rw [((ha.sub_left (Commute.one_left a))).eq,mul_assoc a,l,mul_zero,mul_zero]

private theorem orbit_expand {a b : A} (h : a^5 = 1)
    (ann : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → b*a^i*b = 0)
    (tr : orbit a b = 0) : ((1+b)*a)^5 = 1 := by
  let w := (1+b)*a
  have p (i : ℕ) (hi : i ≤ 4) : w^i*b = a^i*b := by
    induction i with
    | zero => rw [pow_zero,pow_zero]
    | succ i ih =>
      rw [pow_succ', mul_assoc, ih (by omega)]
      unfold w
      rw [mul_assoc (1+b), ← mul_assoc a, ← pow_succ', add_mul, one_mul,
        ← mul_assoc b, ann _ (by omega) hi, add_zero]
  have e : w^5 - a^5 = (w-a)*a^4 + w*(w-a)*a^3 + w^2*(w-a)*a^2 +
      w^3*(w-a)*a + w^4*(w-a) := by noncomm_ring
  have r : w-a = b*a := by unfold w; rw [add_mul,one_mul,add_sub_cancel_left]
  have q : w*b = a*b := by simpa only [pow_one] using p 1 (by decide)
  rw [r, ← mul_assoc w b, ← mul_assoc (w^2) b, ← mul_assoc (w^3) b, ← mul_assoc (w^4) b,
    q, p 2 (by decide), p 3 (by decide), p 4 (by decide), mul_assoc b, ← pow_succ',
    h, mul_one, mul_assoc (a*b), ← pow_succ', mul_assoc (a^2*b), ← pow_succ',
    mul_assoc (a^3*b), ← sq] at e
  exact sub_eq_zero.mp (e.trans tr)

theorem central_unit (u t : B) (h1 : Commute (cm u t) u) (h2 : Commute (cm u t) t) :
    ((1+((f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)))*f u)^5=1 := by
  let d := f (cm u t)⁻¹
  let N := 1 + f t + f t^2 + f t^3 + f t^4
  have ha : Commute d (f u) := h1.inv_left.map f
  have hc : Commute d (f t) := h2.inv_left.map f
  have hm : f t * f u = d * f u * f t := by
    rw [ha.eq, mul_assoc, hc.eq, ← mul_assoc]
    unfold d
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    unfold cm cj
    group
  have h (x : B) : f x ^ 5 = 1 := by rw [← map_pow,five,map_one]
  have hd : d^5 = 1 := h _
  have tl : f t*N = N := by
    have e : f t * N = N + (f t ^ 5 - 1) := by unfold N; noncomm_ring
    rw [e,h,sub_self,add_zero]
  have tr : N*f t = N := by
    have e : N * f t = f t * N := by unfold N; noncomm_ring
    rw [e,tl]
  refine orbit_expand (h u) (orbit_annihilator (h u) hd ha hc hm rfl tl tr) ?_
  have eq : (f t-1)*f u*N = (d-1)*(f u*N) := by
    rw [sub_mul,hm,sub_mul,sub_mul,mul_assoc (d*f u),tl,one_mul,one_mul,mul_assoc]
  have fix : d * orbit (f u) N = orbit (f u) N := orbit_norm (h u) hd ha hc hm
  change orbit (f u) ((f t-1)*f u*N) = 0
  rw [eq, orbit_left _ (ha.sub_left (Commute.one_left _)), orbit_left _ (Commute.refl _),
    (ha.sub_left (Commute.one_left _)).left_comm, sub_mul, fix, one_mul, sub_self, mul_zero]

#print axioms central_unit
end
end Burnside5.Burnside.TwoUnits
