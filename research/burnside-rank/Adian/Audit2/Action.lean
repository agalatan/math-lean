import Audit2.Period

namespace Wheel125.Polynomial
open BurnsideFrontier

theorem stepFive (u : Cost) (c : Bool) (x : Point) :
    step u c (step u c (step u c (step u c (step u c x)))) = x := by
  have eq : run u.d (append u c start) = step u c := by
    funext y
    rw [next,init]
  simpa only [eq] using period u.d (append u c start) x

def gen (u : Cost) (c : Bool) : Equiv.Perm Point where
  toFun := step u c
  invFun x := step u c (step u c (step u c (step u c x)))
  left_inv := stepFive u c
  right_inv := stepFive u c

def raw (u : Cost) : FreeGroup (Fin 2) →* Equiv.Perm Point :=
  FreeGroup.lift fun j => (gen u (decide (j = 1)))⁻¹

/-- Prepending an arbitrary polynomial map allows free multiplication in the
induction without a closure calculation for pairs of general polynomials. -/
theorem represented (u : Cost) (w : FreeGroup (Fin 2)) (z : Params) :
    ∃ z', ∀ x, (raw u w)⁻¹ (run u.d z x) = run u.d z' x := by
  induction w using FreeGroup.induction_on generalizing z with
  | one => exact ⟨z, by simp⟩
  | of i =>
    refine ⟨append u (decide (i = 1)) z,fun x => ?_⟩
    rw [raw,FreeGroup.lift_apply_of,inv_inv,next]
    rfl
  | inv_of i _ =>
    let t := append u (decide (i = 1))
    refine ⟨t (t (t (t z))),fun x => ?_⟩
    rw [map_inv,inv_inv,raw,FreeGroup.lift_apply_of]
    simp only [t,next]
    rfl
  | mul v w hv hw =>
    obtain ⟨p,hp⟩ := hv z
    obtain ⟨q,hq⟩ := hw p
    refine ⟨q,fun x => ?_⟩
    rw [map_mul,mul_inv_rev,Equiv.Perm.mul_apply,hp,hq]

theorem killed (u : Cost) : burnside25Relators ≤ (raw u).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨w,rfl⟩
  rw [SetLike.mem_coe,MonoidHom.mem_ker,map_pow]
  obtain ⟨z,hz⟩ := represented u w start
  simp only [init] at hz
  apply inv_eq_one.mp
  rw [← inv_pow]
  apply Equiv.ext
  intro x
  simp only [pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply,hz,period,Equiv.Perm.one_apply]

def lifted (u : Cost) : Burnside25 →* Equiv.Perm Point :=
  QuotientGroup.lift burnside25Relators (raw u) (killed u)

def act (u : Cost) (w : Burnside25) (x : Point) : Point := (lifted u w)⁻¹ x

theorem actOne (u : Cost) (x : Point) : act u 1 x = x := by simp [act]
theorem actMul (u : Cost) (v w : Burnside25) (x : Point) :
    act u (v*w) x = act u w (act u v x) := by
  simp only [act,map_mul,mul_inv_rev,Equiv.Perm.mul_apply]

theorem actLetter (u : Cost) (c : Bool) (x : Point) :
    act u (if c then b25B else b25A) x = step u c x := by
  cases c
  · change (raw u (FreeGroup.of 0))⁻¹ x = _
    rw [raw,FreeGroup.lift_apply_of,inv_inv]
    rfl
  · change (raw u (FreeGroup.of 1))⁻¹ x = _
    rw [raw,FreeGroup.lift_apply_of,inv_inv]
    rfl

#print axioms killed
end Wheel125.Polynomial
