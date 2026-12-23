-- codex-2f29
import Audit7.Corners

/-! Three short equations at one marking force a finite pair. -/
namespace Wheel125.Corners
open BurnsideFrontier Wheel125.Ordinary Wheel125.One

variable {G : Type*} [Group G]

theorem square_comm {A B C D : G}
    (i : Commute A C) (j : Commute A D)
    (l : Commute (D*A) B) (r : Commute (B*C) D) :
    Commute A (B⁻¹*A*B) := by
  have p : A⁻¹ * B⁻¹ * A * B = D * B⁻¹ * D⁻¹ * B := by
    calc
      _ = A⁻¹ * (B⁻¹*(D*A)) * D⁻¹ * B := by rw [j.symm.eq];group
      _ = _ := by rw [← l.inv_right.eq,j.symm.eq];group
  have q : B⁻¹ * D⁻¹ * B = C * D⁻¹ * C⁻¹ := by
    calc
      _ = B⁻¹ * (D⁻¹ * (B*C)) * C⁻¹ := by group
      _ = _ := by rw [← r.inv_right.eq];group
  rw [mul_assoc D, mul_assoc D] at p
  have g : Commute A (A⁻¹ * B⁻¹ * A * B) := by
    rw [p,q]
    exact j.mul_right ((i.mul_right j.inv_right).mul_right i.inv_right)
  have f := (Commute.refl A).mul_right g
  simpa only [← mul_assoc,mul_inv_cancel,one_mul] using f

theorem conjugates (h : IsExponentFive G) {s v u : G} (c : test s v u) :
    Commute v ((u*v*u⁻¹)⁻¹ * v * (u*v*u⁻¹)) := by
  have i := switched c
  have k : test s⁻¹ (shift s⁻¹ v) (shift s⁻¹ u) :=
    ⟨i.1.map (shift s⁻¹),i.2.1.map (shift s⁻¹),i.2.2.map (shift s⁻¹)⟩
  have rr := corner h (inverted k)
  simp only [inv_inv,map_mul,map_inv,undo'] at rr
  have l := corner h c
  simp only [map_mul,map_inv] at l
  exact square_comm i.1 ((i.2.1.inv_right.mul_right i.1).mul_right i.2.1) l rr

theorem finite_pair (h : IsExponentFive G) {s v u : G} (c : test s v u) :
    Finite (pair v u) := by
  have f : Finite (pair v (u*v*u⁻¹)) :=
    exponent_five_commute_adjacent_finite h (conjugates h c)
  have e : pair v u = pair v u⁻¹ := by
    apply le_antisymm
    · apply pair_le (genpair v u⁻¹).1
      simpa only [inv_inv] using (pair v u⁻¹).inv_mem (genpair v u⁻¹).2
    · exact pair_le (genpair v u).1 ((pair v u).inv_mem (genpair v u).2)
  rw [e]
  apply (exponent_five_adjacent_finite_iff h v u⁻¹).mp
  rw [inv_inv]
  exact f

#print axioms square_comm
#print axioms conjugates
#print axioms finite_pair
end Wheel125.Corners
