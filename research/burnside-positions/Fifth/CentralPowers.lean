-- codex-2f29. Specialize the additive identity to the actual central subgroup.
import Bound
namespace Fifth
variable {E : Type*} [Group E]

open Subgroup

local instance : CommGroup (center E) where
  mul_comm u v := Subtype.ext (mem_center_iff.mp v.property u.val)

abbrev Z (E : Type*) [Group E] := Additive (center E)

def value (h : ∀ a x : E, Commute (a^5) x) (x : E) : Z E :=
  Additive.ofMul ⟨x^5,mem_center_iff.mpr (fun y => (h x y).eq.symm)⟩

def toE : Z E → E := fun z => z.toMul.val

theorem faithful : Function.Injective (toE (E := E)) := by
  intro u v huv
  exact Additive.toMul.injective (Subtype.ext huv)

theorem scalar (n : ℕ) (u : Z E) : toE (n • u) = (toE u)^n := by
  simp [toE]

def centralTrace (h : ∀ a x : E, Commute (a^5) x) : Trace E (Z E) where
  t := value h
  central := h
  rot a x := by
    apply faithful
    change (a*x)^5 = (x*a)^5
    apply mul_right_cancel (b := a)
    rw [(h (x*a) a).eq]
    simp only [pow_succ,pow_zero,one_mul,mul_assoc]
  inv x := by
    apply faithful
    change (x⁻¹)^5 = (x^5)⁻¹
    rw [inv_pow]
  shift a x := by
    apply faithful
    change (a^5*x)^5 = toE (5 • value h a) * x^5
    rw [scalar,(h a x).mul_pow]
    rfl
  pow x n := by
    apply faithful
    rw [scalar]
    change (x^n)^5 = (x^5)^n
    rw [← pow_mul,← pow_mul,Nat.mul_comm]

theorem power625 (h : ∀ a x : E, Commute (a^5) x) (x y : E) :
    (x*y)^625 = x^625 * y^625 := by
  have b := bound (centralTrace h) x y
  rw [smul_sub,smul_sub,sub_eq_zero,sub_eq_iff_eq_add'] at b
  have e := congrArg toE b
  change toE (125 • value h (x*y)) = toE (125 • value h x) * toE (125 • value h y) at e
  rw [scalar,scalar,scalar] at e
  change ((x*y)^5)^125 = (x^5)^125 * (y^5)^125 at e
  rw [← pow_mul,← pow_mul,← pow_mul] at e
  exact e

def powerHom (h : ∀ a x : E, Commute (a^5) x) : E →* E where
  toFun x := x^625
  map_one' := one_pow _
  map_mul' := power625 h

theorem bitPower (h : ∀ x : E, x^5 * x^5 = 1) (x : E) : x^625 = x^5 := by
  calc
    _ = (x^5*x^5)^62*x^5 := by rw [← sq,← pow_mul,← pow_mul,← pow_add]
    _ = _ := by rw [h,one_pow,one_mul]

theorem bitSplit (h : ∀ a x : E, Commute (a^5) x) (t : ∀ x : E, x^5 * x^5 = 1)
    (x y : E) : (x*y)^5 = x^5*y^5 := by
  rw [← bitPower t (x*y),power625 h,bitPower t,bitPower t]

/-- The extension from Chapter VII cannot specialize to five. -/
theorem noAdian {G : Type*} [Group G] (π : E →* G)
    (law : ∀ x : G, x^5 = 1) (a b d : E)
    (dd : d*d = 1) (cent : ∀ x, Commute x d) (ker : ∀ z, π z = 1 → z = 1 ∨ z = d)
    (ha : a^5 = 1) (hb : b^5 = 1) (hab : (a*b)^5 = d) : d = 1 := by
  have two (x : E) : x^5 = 1 ∨ x^5 = d := ker _ (by rw [map_pow,law])
  have central (x y : E) : Commute (x^5) y := by
    rcases two x with h|h
    · rw [h]; exact Commute.one_left _
    · rw [h]; exact (cent y).symm
  have order (x : E) : x^5*x^5 = 1 := by
    rcases two x with h|h
    · rw [h,one_mul]
    · rw [h,dd]
  rw [← hab,bitSplit central order,ha,hb,one_mul]

#print axioms faithful
#print axioms scalar
#print axioms power625
#print axioms bitPower
#print axioms bitSplit
#print axioms noAdian
end Fifth
