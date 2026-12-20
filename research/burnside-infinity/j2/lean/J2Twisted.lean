import J2NormGeneral

namespace Burnside5.Burnside.J2Orbit
open Free
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private abbrev K := ZMod 5
private theorem prodEq (u v : M) : u*v = prodM u v := rfl
private theorem unitEq : (1:M) = unitM := rfl
private def choose2 (u : K) := 3 * u * (u-1)
private def choose3 (u : K) := u * (u-1) * (u-2)

private def FitsShift (g : B) : Prop :=
  let v := Ψ g
  let w := Ψ (shift g)
  v.AA = choose2 v.A ∧ w.AA = v.AA ∧ w.A = v.A ∧ w.B = v.B - 2*v.A ∧
  w.AB = v.AB - v.A*v.A ∧ w.AAB = v.AAB - choose2 v.A - 2 * choose3 v.A

private theorem closeFits {g h : B} (p : FitsShift g) (q : FitsShift h) :
    FitsShift (g*h) := by
  simp only [FitsShift, map_mul, prodEq, prodM, choose2, choose3] at p q ⊢
  grind only

private theorem inv_eq (g : B) : g⁻¹ = g*g*g*g := by
  rw [inv_eq_iff_mul_eq_one]
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using five g

private theorem fits (g : B) : FitsShift g := by
  have hg : g ∈ Subgroup.closure ({x,y} : Set B) := by rw [generated]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · simp only [FitsShift, shift_x, Ψ, map_mul, map_inv, lift_x, lift_y]
      decide +kernel
    · simp only [FitsShift, shift_y, Ψ, lift_y]
      decide +kernel
  | one =>
    simp only [FitsShift, map_one, unitEq, unitM, choose2, choose3]
    decide +kernel
  | mul _ _ _ _ p q => exact closeFits p q
  | inv g _ p =>
    rw [inv_eq]
    exact closeFits (closeFits (closeFits p p) p) p

private def Row (s : K) (g : B) := (Ψ g).A = 0 ∧ (Ψ g).AAB + s*(Ψ g).AB = 0

private theorem closeRow {s : K} {g h : B} (p : Row s g) (q : Row s h) :
    Row s (g*h) := by
  have a := fits g
  simp only [FitsShift, Row, map_mul, prodEq, prodM, choose2] at p q a ⊢
  grind only

private theorem row {s : K} {u k : B} (p : Row s u)
    (h : k ∈ Subgroup.closure ({y,u} : Set B)) : Row s k := by
  induction h using Subgroup.closure_induction with
  | mem g e =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
    rcases e with rfl | rfl
    · simp [Row, Ψ, genB]
    · exact p
  | one => simp [Row, unitEq, unitM]
  | mul _ _ _ _ p q => exact closeRow p q
  | inv g _ p =>
    rw [inv_eq]
    exact closeRow (closeRow (closeRow p p) p) p

private theorem obstruction {s : K} (r : s = 0 ∨ s = 1) (v k : B) (p : Row s k)
    (e : v * term x y 0 = k * shift v) : False := by
  have u : Ψ (term x y 0) =
      ⟨0, 0, 0, 1, 4, 0, 1, 4, 2, 0, 0, 4, 1, 4, 0, 0, 1, 1, 4⟩ := by
    simp only [Ψ, term, map_mul, map_inv, map_pow, lift_x, lift_y]
    decide +kernel
  have l := congrArg Ψ e
  rw [map_mul, map_mul, u] at l
  have a := congrArg M.AB l
  have b := congrArg M.AAB l
  have c := fits k
  have d := fits v
  have z : ∀ t α : K, t = 0 ∨ t = 1 →
      1+α+choose2 α+2*choose3 α+t*(1+α*α) ≠ 0 := by decide +kernel
  apply z s (Ψ v).A r
  simp only [FitsShift, Row, prodEq, prodM, choose2, choose3] at p a b c d ⊢
  grind only

/-- Neither of the two neighbouring subgroups supplies the initial term by twisted conjugacy. -/
theorem noTwist (v k : B)
    (h : k ∈ Subgroup.closure ({y, x*y*x⁻¹} : Set B) ∨
         k ∈ Subgroup.closure ({y, x⁻¹*y*x} : Set B))
    (e : v * term x y 0 = k * shift v) : False := by
  rcases h with h | h
  · apply obstruction (s:=0) (Or.inl rfl) v k _ e
    apply row _ h
    simp only [Row, Ψ, map_mul, map_inv, lift_x, lift_y]
    decide +kernel
  · apply obstruction (s:=1) (Or.inr rfl) v k _ e
    apply row _ h
    simp only [Row, Ψ, map_mul, map_inv, lift_x, lift_y]
    decide +kernel

#print axioms noTwist
end Burnside5.Burnside.J2Orbit
