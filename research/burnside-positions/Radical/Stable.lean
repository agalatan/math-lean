-- codex-2f29. An invariant finitely supported function forces finite index here.
import Twenty
namespace Burnside5.Burnside.TwoUnits
open Twenty Free Subgroup
noncomputable section

def stab (z : A) : Subgroup B where
  carrier := {g | z * f g = z}
  one_mem' := by change z * f 1 = z; rw [map_one,mul_one]
  mul_mem' := by
    intro g h hg hh
    change z * f g = z at hg
    change z * f (g*h) = z
    rw [map_mul,← mul_assoc,hg]
    exact hh
  inv_mem' := by
    intro g hg
    change z * f g = z at hg
    change z * f g⁻¹ = z
    calc
      _ = z * f g * f g⁻¹ := by rw [hg]
      _ = z := by rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem finite_stab (z : A) (ne : z ≠ 0) : Finite (stab z) := by
  classical
  have v : ∃ a : B, z.coeff a ≠ 0 := by
    by_contra! h
    apply ne
    apply MonoidAlgebra.coeff_injective
    ext a
    exact h a
  obtain ⟨a,ha⟩ := v
  have k (g : stab z) : a*g.val⁻¹ ∈ z.coeff.support := by
    have e : z*f g.val = z := g.property
    have u := congrArg (fun w : A => w.coeff a) e
    simp only [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,mul_one] at u
    rw [Finsupp.mem_support_iff,u]
    exact ha
  apply Finite.of_injective (fun g : stab z => (⟨a*g.val⁻¹,k g⟩ : ↥z.coeff.support))
  intro i j h
  exact Subtype.ext (inv_injective (mul_left_cancel (congrArg Subtype.val h)))

theorem finite_stable (z : A) (u : B) (ne : z ≠ 0)
    (comm : Commute z (f u)) (fix : z * f y = z) :
    Finite (closure ({u,y} : Set B)) := by
  have first : z * f u⁻¹ = f u⁻¹ * z := by
    have e := congrArg (fun a => f u⁻¹ * a * f u⁻¹) comm.eq
    have l : f u⁻¹ * f u = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    have r : f u * f u⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    rw [← mul_assoc,← mul_assoc,l,one_mul,mul_assoc,r,mul_one] at e
    exact e.symm
  have h : z * f (cj y u) = z := by
    rw [cj,map_mul,map_mul,← mul_assoc,← mul_assoc,first,mul_assoc (f u⁻¹) z (f y),fix,
        mul_assoc,comm.eq,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have sub : closure ({y,cj y u} : Set B) ≤ stab z :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨fix,h⟩)
  have := finite_stab z ne
  rw [Set.pair_comm]
  apply (Single.adjacent five y u).mp
  exact Finite.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)

#print axioms finite_stab
#print axioms finite_stable

end
end Burnside5.Burnside.TwoUnits
