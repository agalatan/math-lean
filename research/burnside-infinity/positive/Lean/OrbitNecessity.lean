import OrbitColor
/-! An arbitrary permutation group of exponent five has a certifying coloring. -/
namespace OrbitColor
open Burnside5.Burnside
variable {X : Type}
def orbit (H : Subgroup (Equiv.Perm X)) : Color X (Set (X × X × X × X × X)) :=
  fun a b c d e => {u | ∃ g ∈ H, u = (g a,g b,g c,g d,g e)}

theorem orbit_invariant (H : Subgroup (Equiv.Perm X)) {g} (hg : g ∈ H) : Keeps (orbit H) g := by
  intro a b c d e
  ext u
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact ⟨h*g,H.mul_mem hh hg,rfl⟩
  · rintro ⟨h,hh,rfl⟩
    refine ⟨h*g⁻¹,H.mul_mem hh (H.inv_mem hg),?_⟩
    simp

theorem orbit_closes (H : Subgroup (Equiv.Perm X)) (h : Five H) : Closes (orbit H) := by
  intro a b c d e f he
  have mem : (b,c,d,e,f) ∈ orbit H b c d e f := ⟨1,H.one_mem,rfl⟩
  rw [← he] at mem
  obtain ⟨g,hg,e⟩ := mem
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
  have gx : g^5 = 1 := congrArg Subtype.val (h ⟨g,hg⟩)
  exact congrArg (fun q : Equiv.Perm X => q a) gx

#print axioms orbit_invariant
#print axioms orbit_closes
end OrbitColor
