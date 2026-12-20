-- codex-2f29. Every non-diagonal equality within a fixed class has the same truth value.
import Products
namespace Burnside5.Burnside.Cube
open Free Grade OneUnit
open scoped UniversalTrace
noncomputable section

def label (i : Index) : ℕ × ℕ :=
  ((i.1.val + i.2.1.val + i.2.2.val) % 5, (i.2.1.val + 2*i.2.2.val) % 5)

private theorem reduce_exp (g : B) (i : ℕ) : g^i = g^(i%5) := by
  conv => lhs; arg 2; rw [← Nat.mod_add_div i 5]
  rw [pow_add,pow_mul,five,one_pow,mul_one]

theorem collected (a t : B) (ca : Commute (cm a t) a) (ct : Commute (cm a t) t)
    (i : Index) : product a t i = a^(label i).1 * ((cm a t)⁻¹)^(label i).2 * t^3 := by
  let c := (cm a t)⁻¹
  have ha : Commute a c := ca.inv_left.symm
  have ht : Commute t c := ct.inv_left.symm
  have s : SemiconjBy t a (a*c) := by
    change t*a = a*c*t
    rw [mul_assoc,← ht.eq]
    unfold c cm cj
    group
  have q : SemiconjBy (t^2) a (a*c^2) := by
    change t^2*a = a*c^2*t^2
    rw [sq,sq,mul_assoc,s.eq,← mul_assoc,← mul_assoc,s.eq,
      mul_assoc _ t c,ht.eq]
    group
  rcases i with ⟨i,j,k⟩
  let m := i.val
  let n := j.val
  let l := k.val
  have sj : t * a^n = (a^n*c^n)*t := by rw [← ha.mul_pow]; exact (s.pow_right n).eq
  have qk : t^2 * a^l = (a^l*c^(2*l))*t^2 := by
    rw [pow_mul,← (ha.pow_right 2).mul_pow]
    exact (q.pow_right l).eq
  change a^m*t*a^n*t*a^l*t = a^((m+n+l)%5)*c^((n+2*l)%5)*t^3
  rw [← reduce_exp,← reduce_exp,pow_add,pow_add,pow_add,
    mul_assoc (a^m) t,sj,← mul_assoc (a^m),mul_assoc _ t t,← sq,
    mul_assoc _ (t^2),qk]
  rw [← mul_assoc (a^m) (a^n),← mul_assoc _ _ (t^2),← mul_assoc _ _ (c^(2*l)),
    mul_assoc _ (c^n) (a^l),(ha.symm.pow_pow n l).eq]
  group

theorem finite_of_collision (i j : Index) (ne : i ≠ j) (h : product U T i = product U T j) :
    Finite B := by
  by_contra hi
  exact ne (distinct U T (fun q => hi (finite_of_adjacent q)) h)

theorem collision (step : PC.Step) (i j : Index) (ne : i ≠ j) (same : label i = label j) :
    product U T i = product U T j ↔ Finite B := by
  refine ⟨finite_of_collision i j ne,fun h => ?_⟩
  obtain ⟨a,t⟩ := @pc step h
  rw [collected _ _ a t i,collected _ _ a t j,same]

theorem ordinary_collision (i j : Index) (ne : i ≠ j) (same : label i = label j) :
    product U T i = product U T j ↔ Finite B :=
  collision PC.step i j ne same

theorem concrete : product U T (0,0,0) = product U T (4,2,4) ↔ Finite B :=
  ordinary_collision _ _ (by decide) (by decide)

#print axioms collected
#print axioms finite_of_collision
#print axioms collision
#print axioms ordinary_collision
#print axioms concrete
end
end Burnside5.Burnside.Cube
