import J2Automorphism

namespace Burnside5.Burnside.J2Orbit
open Free
set_option maxHeartbeats 1500000

/-- The Heisenberg quotient of the modulus-five coefficient group. -/
@[ext] structure H where
  a : ZMod 5
  b : ZMod 5
  c : ZMod 5

instance : One H := ⟨⟨0, 0, 0⟩⟩
instance : Mul H := ⟨fun g h ↦ ⟨g.a+h.a, g.b+h.b, g.c+h.c+g.a*h.b⟩⟩

instance : Group H where
  one_mul g := by
    change (⟨0+g.a, 0+g.b, 0+g.c+0*g.b⟩ : H) = g
    simp
  mul_one g := by
    change (⟨g.a+0, g.b+0, g.c+0+g.a*0⟩ : H) = g
    simp
  mul_assoc g h k := by
    have mulH (r s : H) : r * s = ⟨r.a+s.a, r.b+s.b, r.c+s.c+r.a*s.b⟩ := rfl
    ext <;> simp only [mulH] <;> grind only
  inv g := ⟨-g.a, -g.b, g.a*g.b-g.c⟩
  inv_mul_cancel g := by
    change (⟨-g.a+g.a,-g.b+g.b,g.a*g.b-g.c+g.c+(-g.a)*g.b⟩ : H) = ⟨0,0,0⟩
    ext <;> grind only

def proj : M →* H := by
  exact {
    toFun := fun g ↦ ⟨g.A, g.B, g.AB⟩
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl
  }

private def φ : H →* H where
  toFun g := ⟨g.a, g.b - 2*g.a, g.c - g.a*g.a⟩
  map_one' := by
    change (⟨0, 0-2*0, 0-0*0⟩ : H) = ⟨0, 0, 0⟩
    simp
  map_mul' g h := by
    change (⟨g.a+h.a, g.b+h.b-2*(g.a+h.a), g.c+h.c+g.a*h.b-(g.a+h.a)*(g.a+h.a)⟩ : H) =
      ⟨g.a+h.a, g.b-2*g.a+(h.b-2*h.a), g.c-g.a*g.a+(h.c-h.a*h.a)+g.a*(h.b-2*h.a)⟩
    ext <;> grind only

private def L := proj.comp (lift expFive genA genB)

private theorem comm : L.comp shift.toMonoidHom = φ.comp L := by
  apply hom_ext
  · change L (shift x) = φ (L x)
    rw [shift_x, L]
    simp only [MonoidHom.comp_apply, map_mul, map_inv, lift_x, lift_y]
    ext <;> decide +kernel
  · change L (shift y) = φ (L y)
    rw [shift_y, L]
    simp only [MonoidHom.comp_apply, lift_y]
    ext <;> decide +kernel

/-- No element of B(2,5) telescopes the norm by this single coboundary formula. -/
theorem noCoboundary (v : B) (e : v * term x y 0 = shift v) : False := by
  have t : L (term x y 0) = ⟨0, 0, 1⟩ := by
    simp only [L, MonoidHom.comp_apply, term, map_mul, map_inv, map_pow, lift_x, lift_y]
    ext <;> decide +kernel
  have s : L (shift v) = φ (L v) := DFunLike.congr_fun comm v
  have z := congrArg L e
  rw [map_mul, t, s] at z
  have u := congrArg H.b z
  have w := congrArg H.c z
  change (L v).b + 0 = (L v).b - 2*(L v).a at u
  change (L v).c + 1 + (L v).a*0 = (L v).c - (L v).a*(L v).a at w
  clear e z t s
  grind only

#print axioms noCoboundary
end Burnside5.Burnside.J2Orbit
