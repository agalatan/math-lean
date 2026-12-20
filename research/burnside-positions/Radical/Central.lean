-- codex-2f29. A norm that is nonzero detects commutation in a prime image.
import Transfer
namespace Burnside5.Burnside.Corner
variable {R : Type*} [Ring R] {G : Type*} [Group G] {f : G →* R} {t : R}

def Spans (f : G →* R) : Prop :=
  ∀ P : R → Prop, P 0 → (∀ u v, P u → P v → P (u+v)) → (∀ g, P (f g)) → ∀ r, P r

private theorem kill (p : PrimeTest R) (H : Links f t) (u : G) (hu : N f u ≠ 0) :
    D f u * (ct f u t - t) = 0 := by
  have inv : f u * f u⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have e : D f u * f u * t = D f u * t * f u := by
    have h := (H u).self p hu
    have k : D f u + 1 = f u := sub_add_cancel _ _
    conv =>
      lhs; arg 1; rhs; rw [← k]
    conv =>
      rhs; rhs; rw [← k]
    rw [mul_add,mul_one,add_mul,mul_add,mul_one,h]
  rw [mul_sub,ct,← mul_assoc,← mul_assoc,e,mul_assoc (D f u * t),inv,mul_one,sub_self]

theorem Links.good (p : PrimeTest R) (span : Spans f) (H : Links f t) (u : G)
    (hu : N f u ≠ 0) : Commute t (f u) := by
  let S := ct f u t - t
  have z : D f u * S = 0 := kill p H u hu
  have h (g : G) : S * N f g = 0 := by
    by_cases v : D f u * N f g = 0
    · have l : f u * N f g = N f g := by simpa only [D,sub_mul,one_mul,sub_eq_zero] using v
      have m : f u⁻¹ * N f g = N f g := by
        calc
          _ = f u⁻¹ * (f u * N f g) := by rw [l]
          _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
      change (f u * t * f u⁻¹ - t) * N f g = 0
      rw [sub_mul,mul_assoc,m,mul_assoc,(H.commN p g).eq,← mul_assoc,l,sub_self]
    have a : D f g * S = 0 := by
      apply (p _ _ ?_).resolve_left v
      intro r
      have c : Commute S (N f g*r*D f g) :=
        (((H.conj u) g).corner p r).sub_left ((H g).corner p r)
      have e := congrArg (D f u * ·) c.eq.symm
      rw [← mul_assoc (D f u) S,z,zero_mul] at e
      simpa only [mul_assoc] using e
    have co : Commute S (N f g) := ((H.conj u).commN p g).sub_left (H.commN p g)
    rw [co.eq,N,pow_succ,mul_assoc,a,mul_zero]
  have hs : S = 0 := by
    apply (p _ _ ?_).resolve_right hu
    apply span (fun r => S*r*N f u = 0)
    · rw [mul_zero,zero_mul]
    · intro a b ha hb
      rw [mul_add,add_mul,ha,hb,add_zero]
    · intro g
      have e := congrArg (· * f g) (h (g*u*g⁻¹))
      rw [← ct_N,ct,mul_assoc,mul_assoc,mul_assoc,← map_mul,inv_mul_cancel,
        map_one,mul_one,zero_mul] at e
      simpa only [mul_assoc] using e
  have he : f u * t * f u⁻¹ = t := sub_eq_zero.mp hs
  have final := congrArg (· * f u) he
  rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at final
  exact final.symm
#print axioms Links.good

end Burnside5.Burnside.Corner
