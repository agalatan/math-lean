import J2Automorphism

namespace Burnside5.Burnside.J2Orbit
open Free
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private abbrev F := ZMod 5
def Ψ := lift expFive genA genB
private theorem pm (u v : M) : u*v = prodM u v := rfl
private theorem pu : (1:M) = unitM := rfl
private def S (g : B) (i : ℕ) := Ψ ((shift^i) g)
private def c2 (u : F) := 3 * u * (u-1)

private def Fits (m : M) (i a b c d e f : F) : Prop :=
  m.A = a ∧ m.B = b-2*i*a ∧ m.BB = c2 (b-2*i*a) ∧ m.AB = c-i*a*a ∧ m.ABB = d+i*e+i*i*f

private def Good (g : B) := ∃ a b c d e f : F, ∀ i : ℕ, Fits (S g i) i a b c d e f

private theorem close {g h : B} (p : Good g) (q : Good h) : Good (g*h) := by
  obtain ⟨a,b,c,d,e,f,u⟩ := p
  obtain ⟨r,s,t,v,w,z,l⟩ := q
  refine ⟨a+r,b+s,c+t+a*s,d+v+a*c2 s+c*s,
      e+w+a*(r-2*r*s)-2*c*r-a*a*s, f+z+2*a*r*r+2*a*a*r, ?_⟩
  intro i
  have E := u i
  have D := l i
  have m : S (g*h) i = S g i * S h i := by simp only [S,map_mul]
  rw [m]
  simp only [Fits, pm, prodM, c2] at E D ⊢
  grind only

private theorem minus (i : ℕ) :
    (Ψ ((y^i)⁻¹)).A = 0 ∧ (Ψ ((y^i)⁻¹)).B = -(i:F) ∧
    (Ψ ((y^i)⁻¹)).BB = c2 (-(i:F)) ∧ (Ψ ((y^i)⁻¹)).AB = 0 ∧ (Ψ ((y^i)⁻¹)).ABB = 0 := by
  induction i with
  | zero =>
    simp only [pow_zero, inv_one, map_one, pu, unitM, c2, Nat.cast_zero]
    grind only
  | succ i ih =>
    rw [pow_succ', mul_inv_rev, map_mul, map_inv Ψ y, Ψ, lift_y]
    have e : genB⁻¹ = ⟨0,4,0,0,0,1,0,0,0,0,4,0,0,0,0,0,0,0,0⟩ := by decide +kernel
    simp only [e, Ψ, pm, prodM, c2, Nat.cast_succ] at ih ⊢
    grind only

private theorem good (g : B) : Good g := by
  have hg : g ∈ Subgroup.closure ({x,y} : Set B) := by rw [generated]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · refine ⟨1,0,0,0,3,3,?_⟩
      intro i
      have mul : (shift^i) x = (y^i)⁻¹*x*(y^i)⁻¹ := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, shift_y, shift_x]
          group
      have mx : Ψ x = genA := lift_x expFive genA genB
      have v := minus i
      unfold S
      rw [mul, map_mul, map_mul, mx]
      simp only [Fits, pm, prodM, genA, c2] at v ⊢
      grind only
    · refine ⟨0,1,0,0,0,0,?_⟩
      intro i
      have fix : (shift^i) y = y := by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ', MulAut.mul_apply, ih, shift_y]
      simp only [S,fix,Fits,Ψ,lift_y,genB,c2]
      grind only
  | one =>
    refine ⟨0,0,0,0,0,0,?_⟩
    intro i
    simp only [S, Fits, map_one, pu, unitM, c2]
    grind only
  | mul _ _ _ _ p q => exact close p q
  | inv g _ p =>
    have e : g⁻¹ = g*g*g*g := by
      rw [inv_eq_iff_mul_eq_one]
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using five g
    rw [e]
    exact close (close (close p p) p) p

/-- The XYY coefficient of the norm in terms of the a-exponent. -/
theorem norm_abb (g : B) : (Ψ (norm g)).ABB = 2 * (Ψ g).A^3 := by
  obtain ⟨a,b,c,d,e,f,h⟩ := good g
  have t : Ψ (norm g) = S g 0 * S g 1 * S g 2 * S g 3 * S g 4 := by
    simp only [S, norm, map_mul, pow_zero, pow_one, MulAut.one_apply]
  have z : Ψ g = S g 0 := by rw [S, pow_zero, MulAut.one_apply]
  rw [t,z]
  have l0 := h 0
  have l1 := h 1
  have l2 := h 2
  have l3 := h 3
  have l4 := h 4
  simp only [Fits, c2, pm, prodM, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at l0 l1 l2 l3 l4 ⊢
  grind only

/-- A trivial norm forces the a-exponent to vanish modulo five. -/
theorem norm_obstruction (g : B) (h : norm g = 1) : (Ψ g).A = 0 := by
  have t := norm_abb g
  rw [h, map_one, pu, unitM] at t
  exact (by decide : ∀ a : F, 0 = 2 * a^3 → a = 0) _ t

theorem norm_x_ne_one : norm x ≠ 1 := by
  intro e
  have d := norm_obstruction x e
  rw [Ψ, lift_x] at d
  exact (by decide : genA.A ≠ 0) d

#print axioms norm_abb
#print axioms norm_obstruction
#print axioms norm_x_ne_one
end Burnside5.Burnside.J2Orbit
