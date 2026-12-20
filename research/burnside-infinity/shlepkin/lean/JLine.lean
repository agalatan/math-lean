import Ratio
import FiveCommutators

/-! The ordered lines of step (2,-1) in the interleaving array.
Only the equivalence with the J₂ law is asserted. -/
namespace Burnside5.Burnside.Shlepkin.Ratio

variable {G : Type*} [Group G] (a b : G)

/-- Five entries with initial cell (d,e), multiplied in the order of the step
(2,-1). -/
def line (d e : ℤ) := entry a b d e * entry a b (d+2) (e-1) *
    entry a b (d+4) (e-2) * entry a b (d+6) (e-3) * entry a b (d+8) (e-4)

private theorem ypow (i : ℤ) :
    (a*b*a⁻¹)^i = a*b^i*a⁻¹ := by
  simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj a) b i).symm

/-- A cell is a conjugate of one of the five commutators. -/
theorem cell (i j : ℤ) : entry a b i j =
    (a*b*a⁻¹)^j * ImageComm.c a b (b^(i-j)) * ((a*b*a⁻¹)^j)⁻¹ := by
  have e : (a*b*a⁻¹)^i = (a*b*a⁻¹)^j * (a*b*a⁻¹)^(i-j) := by
    rw [← zpow_add,show j+(i-j)=i by omega]
  unfold entry orbit
  rw [e,ypow a b (i-j)]
  simp only [ImageComm.c,pow_two,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

private theorem period (h : Five G) {m n : ℤ} (e : m % 5 = n % 5) : b^m = b^n := by
  have p (t : ℤ) : b^(t % 5) = b^t := by
    have e5 : b^(5 : ℤ) = 1 := by exact_mod_cast h b
    calc
      _ = b^(t % 5 + 5 * (t / 5)) := by rw [zpow_add,zpow_mul,e5,one_zpow,mul_one]
      _ = _ := by rw [Int.emod_add_mul_ediv]
  rw [← p m,← p n,e]

private theorem seed (h : Five G) :
    line a b 0 (-1) =
    ((a*b*a⁻¹)⁻¹ * ImageComm.c a b b) *
    ((a*b*a⁻¹)⁻¹ * ImageComm.c a b b⁻¹) *
    ((a*b*a⁻¹)⁻¹ * ImageComm.c a b (b*b)) *
    ((a*b*a⁻¹)⁻¹ * ImageComm.c a b 1) *
    ((a*b*a⁻¹)⁻¹ * ImageComm.c a b (b⁻¹*b⁻¹)) := by
  have p : (a*b*a⁻¹)^(5 : ℤ) = 1 := by exact_mod_cast h (a*b*a⁻¹)
  unfold line
  simp only [cell]
  rw [period b h (m:=0-(-1)) (n:=1) (by decide),
      period b h (m:=0+2-(-1-1)) (n:=-1) (by decide),
      period b h (m:=0+4-(-1-2)) (n:=2) (by decide),
      period b h (m:=0+6-(-1-3)) (n:=0) (by decide),
      period b h (m:=0+8-(-1-4)) (n:=-2) (by decide)]
  rw [zpow_one,zpow_neg_one,zpow_zero,
      show b^(2 : ℤ) = b*b by rw [show (2 : ℤ) = ↑(2 : ℕ) by rfl,zpow_natCast,pow_two],
      show b^(-2 : ℤ) = b⁻¹*b⁻¹ by group]
  generalize a*b*a⁻¹ = y at p ⊢
  have finish (u v : G) (eq : u = v * y^(5 : ℤ)) : u = v := by
    rwa [p,mul_one] at eq
  apply finish
  group

theorem literal_iff (h : Five G) :
    J1Half.eval a b ImageComm.J2 = 1 ↔ line a b 0 (-1) = 1 := by
  rw [ImageComm.twist _ _ (h b),seed a b h]
  let t := (a*b*a⁻¹)⁻¹
  let p := ImageComm.c a b 1 * t * ImageComm.c a b (b⁻¹*b⁻¹)
  let q := (t * ImageComm.c a b b) * (t * ImageComm.c a b b⁻¹) *
    (t * ImageComm.c a b (b*b)) * t
  have h₁ : ImageComm.row a b (ImageComm.Y a b)⁻¹ = p*q := by
    simp only [p,q,t,ImageComm.row,ImageComm.Y,mul_assoc]
  rw [h₁,mul_eq_one_comm]
  simp only [p,q,t,mul_assoc]

theorem shear (r i j : ℤ) :
    entry (a*b^r) b i j = entry a b (i+r) j := by
  have y : a*b^r*b*(a*b^r)⁻¹ = a*b*a⁻¹ := by group
  have z : (a*b^r)^2*b*((a*b^r)^2)⁻¹ =
      (a*b*a⁻¹)^r * (a^2*b*(a^2)⁻¹) * ((a*b*a⁻¹)^r)⁻¹ := by
    rw [ypow,pow_two]
    group
  unfold entry orbit
  rw [y,z,zpow_add]
  simp only [mul_assoc,mul_inv_rev]

theorem translate (s i j : ℤ) :
    MulAut.conj ((a*b*a⁻¹)^s) (entry a b i j) = entry a b (s+i) (s+j) := by
  unfold entry orbit
  rw [MulAut.conj_apply,zpow_add,zpow_add]
  group

/-- A common translation is inner, and the difference between the two shifts
is the Nielsen substitution a ↦ a b^r. -/
theorem line_eq (d e : ℤ) :
    line a b d e = MulAut.conj ((a*b*a⁻¹)^(e+1))
      (line (a*b^(d-(e+1))) b 0 (-1)) := by
  simp only [line,map_mul,shear,translate]
  congr 1 <;> (repeat' first | omega | congr 1)

theorem line_iff (h : Five G) (d e : ℤ) :
    line a b d e = 1 ↔ J1Half.eval (a*b^(d-(e+1))) b ImageComm.J2 = 1 := by
  rw [line_eq, map_eq_one_iff _ (MulAut.conj _).injective,literal_iff _ _ h]

theorem law_iff (h : Five G) :
    (∀ x y : G, J1Half.eval x y ImageComm.J2 = 1) ↔
    (∀ (x y : G) (d e : ℤ), line x y d e = 1) := by
  constructor
  · intro j x y d e
    exact (line_iff x y h d e).mpr (j _ _)
  · intro l x y
    exact (literal_iff x y h).mpr (l x y 0 (-1))

private theorem evaluate (h : Five G) (w : J1Half.Word) :
    Free.lift h a b (J1Half.eval Free.x Free.y w) = J1Half.eval a b w := by
  induction w with
  | nil => rw [J1Half.eval_nil,J1Half.eval_nil,map_one]
  | cons c w ih =>
    rw [J1Half.eval_cons,J1Half.eval_cons,map_mul,ih]
    cases c <;> simp only [J1Half.val,Free.lift_x,Free.lift_y,map_inv]

/-- A proof at the free generators supplies all translates on every marking. -/
theorem all_lines (h : Five G) (j : J1Half.eval Free.x Free.y ImageComm.J2 = 1)
    (d e : ℤ) : line a b d e = 1 := by
  apply (law_iff h).mp _ a b d e
  intro u v
  rw [← evaluate u v h,j,map_one]

/-- For the free generators any one translate is equivalent to the literal
word. The reverse substitution removes the shear, even at a fixed shift. -/
theorem free_iff (d e : ℤ) :
    J1Half.eval Free.x Free.y ImageComm.J2 = 1 ↔ line Free.x Free.y d e = 1 := by
  constructor
  · intro j
    exact all_lines _ _ Free.five j d e
  · intro l
    let r := d-(e+1)
    let u := Free.x * (Free.y^r)⁻¹
    let f := Free.lift Free.five u Free.y
    have q := (line_iff _ _ Free.five d e).mp l
    have t : f (J1Half.eval (Free.x*Free.y^r) Free.y ImageComm.J2) = 1 :=
      (congrArg f q).trans (map_one f)
    have m (w : J1Half.Word) :
        f (J1Half.eval (Free.x*Free.y^r) Free.y w) = J1Half.eval Free.x Free.y w := by
      have ex : f (Free.x*Free.y^r) = Free.x := by
        unfold f u
        rw [map_mul,map_zpow,Free.lift_x,Free.lift_y,inv_mul_cancel_right]
      have ey : f Free.y = Free.y := Free.lift_y ..
      induction w with
      | nil => rw [J1Half.eval_nil,J1Half.eval_nil,map_one]
      | cons c w ih =>
        rw [J1Half.eval_cons,J1Half.eval_cons,map_mul,ih]
        cases c <;> simp only [J1Half.val,ex,ey,map_inv]
    rw [m] at t
    exact t

#print axioms law_iff
#print axioms free_iff
end Burnside5.Burnside.Shlepkin.Ratio
