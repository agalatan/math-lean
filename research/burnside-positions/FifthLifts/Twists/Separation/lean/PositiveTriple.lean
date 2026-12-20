-- codex-2f29, a second relation on the adjacent commutator.
import TwistRow

namespace Burnside5.Burnside.TwistRow
open Triangle
variable {G : Type*} [Group G]

private theorem compareNorms (h : Five G) (a u : G) :
    let b := cj a u
    let c := cj b u
    let d := cj c u
    a * c * a⁻¹ = d⁻¹ * b⁻¹ * d * c * b := by
  let b := cj a u
  let c := cj b u
  let d := cj c u
  let e := cj d u
  have two : a * c * e * b * d = 1 := by
    calc
      _ = a * c * e * (cj b (u ^ 5)) * (cj d (u ^ 5)) := by rw [h]; simp [cj]
      _ = (a * (u ^ 2)⁻¹) ^ 5 * (u ^ 5) ^ 2 := by
        unfold e d c b cj
        have five (x : G) : x ^ 5 = x * x * x * x * x := by
          simp only [pow_succ, pow_zero, one_mul]
        rw [five (a * (u ^ 2)⁻¹)]
        group
      _ = 1 := by rw [h, h]; simp
  have back : a * e * d * c * b = 1 := by
    calc
      _ = cj a (u ^ 5) * e * d * c * b := by rw [h]; simp [cj]
      _ = (u ^ 5)⁻¹ * (a * u) ^ 5 := by
        unfold e d c b cj
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = 1 := by rw [h, h]; simp
  have ae : a * e = b⁻¹ * c⁻¹ * d⁻¹ := by
    calc
      _ = a * e * d * c * b * (b⁻¹ * c⁻¹ * d⁻¹) := by group
      _ = _ := by rw [back, one_mul]
  change a * c * a⁻¹ = d⁻¹ * b⁻¹ * d * c * b
  calc
    _ = a * c * e * b * d * (d⁻¹ * b⁻¹ * (a * e)⁻¹) := by group
    _ = _ := by rw [two, ae]; group

private theorem twistConj {a b c t : G} (ht : Commute a (b * t * c⁻¹)) :
    c⁻¹ * a * c = t⁻¹ * b⁻¹ * a * b * t := by
  calc
    _ = t⁻¹ * b⁻¹ * (b * t * c⁻¹ * a) * c := by group
    _ = _ := by rw [← ht.eq]; group

/-- All three factors are conjugates of the same commutator, with positive sign. -/
theorem positiveTriple (h : Five G) (a u : G) (k : ℕ) (ht : Twist a u k) :
    let b := cj a u
    let E := cm a b
    cj E (a ^ k * a⁻¹ * u⁻¹) * E * cj E (a ^ k * b) = 1 := by
  let b := cj a u
  let c := cj b u
  let d := cj c u
  let E := cm a b
  let V := cm b c
  have t : Commute a (b * a ^ k * c⁻¹) := ht
  have s : Commute b (c * b ^ k * d⁻¹) := by
    have r := t.map (MulAut.conj u⁻¹).toMonoidHom
    rw [map_mul, map_mul, map_pow, map_inv] at r
    simpa [MulAut.conj_apply, b, c, d, cj, mul_assoc] using r
  have f : cj E (a ^ k * a⁻¹) = c⁻¹ * (a * c * a⁻¹) := by
    calc
      _ = (c⁻¹ * a * c) * a⁻¹ := by rw [twistConj t]; unfold E cm cj; group
      _ = _ := by group
  have g : d⁻¹ * b⁻¹ * d = (b ^ k)⁻¹ * c⁻¹ * b⁻¹ * c * b ^ k := by
    simpa [mul_assoc] using congrArg Inv.inv (twistConj s)
  have r : cj E (a ^ k * a⁻¹) * V * cj V (b ^ k * c) = 1 := by
    have q : a * c * a⁻¹ = d⁻¹ * b⁻¹ * d * c * b := compareNorms h a u
    rw [f, q, g]
    unfold V cm cj
    group
  have j : cj V u⁻¹ = E := by unfold E V c b cm cj; group
  have l : cj (cj V (b ^ k * c)) u⁻¹ = cj E (a ^ k * b) := by
    rw [← j]
    have bk : b ^ k = u⁻¹ * a ^ k * u := by
      simpa [MulAut.conj_apply, b, cj] using (map_pow (MulAut.conj u⁻¹) a k).symm
    rw [bk]
    unfold c b cj
    group
  change cj E (a ^ k * a⁻¹ * u⁻¹) * E * cj E (a ^ k * b) = 1
  calc
    _ = cj (cj E (a ^ k * a⁻¹) * V * cj V (b ^ k * c)) u⁻¹ := by
      rw [← l, ← j]
      unfold cj
      group
    _ = 1 := by rw [r]; simp [cj]

/-- The inverse row gives a second product of three positive conjugates. -/
theorem inverseRowTriple (h : Five G) (a u : G) (k : ℕ) (ht : Twist a u k) :
    let b := cj a u
    let c := cj b u
    let E := cm a b
    cj E (a ^ k * b * u⁻¹) * E * cj E (a ^ k * c⁻¹) = 1 := by
  let b := cj a u
  let c := cj b u
  let d := cj c u
  let E := cm a b
  let V := cm b c
  have t : Commute a (b * a ^ k * c⁻¹) := ht
  have s : Commute b (c * b ^ k * d⁻¹) := by
    have r := t.map (MulAut.conj u⁻¹).toMonoidHom
    rw [map_mul, map_mul, map_pow, map_inv] at r
    simpa [MulAut.conj_apply, b, c, d, cj, mul_assoc] using r
  have f : cj E (a ^ k) = cm a c := by
    calc
      _ = a⁻¹ * (c⁻¹ * a * c) := by rw [twistConj t]; unfold E cm cj; group
      _ = _ := by unfold cm cj; group
  have g : cj V (b ^ k) = cm b d := by
    calc
      _ = b⁻¹ * (d⁻¹ * b * d) := by rw [twistConj s]; unfold V cm cj; group
      _ = _ := by unfold cm cj; group
  have q : a⁻¹ * c⁻¹ * a = d * b * d⁻¹ * c⁻¹ * b⁻¹ := by
    simpa [b,c,d,cj,mul_assoc] using compareNorms h a⁻¹ u
  have r : cj (cj E (a ^ k)) b * V * cj (cj V (b ^ k)) d⁻¹ = 1 := by
    rw [f, g]
    calc
      _ = b⁻¹ * (a⁻¹ * c⁻¹ * a) * b * c * d * b⁻¹ * d⁻¹ * b := by unfold V cm cj; group
      _ = 1 := by rw [q]; group
  have j : cj V u⁻¹ = E := by unfold E V c b cm cj; group
  have l : cj (cj (cj V (b ^ k)) d⁻¹) u⁻¹ = cj E (a ^ k * c⁻¹) := by
    rw [← j]
    have bk : b ^ k = u⁻¹ * a ^ k * u := by
      simpa [MulAut.conj_apply, b, cj] using (map_pow (MulAut.conj u⁻¹) a k).symm
    rw [bk]
    unfold d c b cj
    group
  change cj E (a ^ k * b * u⁻¹) * E * cj E (a ^ k * c⁻¹) = 1
  calc
    _ = cj (cj (cj E (a ^ k)) b * V * cj (cj V (b ^ k)) d⁻¹) u⁻¹ := by
      rw [← l, ← j]
      unfold cj
      group
    _ = 1 := by rw [r]; simp [cj]

#print axioms positiveTriple
#print axioms inverseRowTriple
end Burnside5.Burnside.TwistRow
