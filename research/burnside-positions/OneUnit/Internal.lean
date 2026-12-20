-- codex-2f29. A 125-element family separated by every nontrivial image of the residual.
import Products
import Burnside5.Core.Cascade
namespace Burnside5.Burnside.Cube
open Free Residual Subgroup
noncomputable section

def family (n : ℕ) (i : Index) : K B :=
  product (Cascade.term five x y n) (Cascade.term five x y (n+1)) i

private theorem kfive : Five (K B) := fun g => Subtype.ext (five g.val)

theorem maps (n : ℕ) {G : Type} [Group G] (f : K B →* G)
    (ne : f.ker ≠ ⊤) : Function.Injective (fun i => f (family n i)) := by
  let p := f.rangeRestrict
  have hp : p.ker ≠ ⊤ := by
    intro e
    apply ne
    apply top_unique
    intro z _
    have h : p z = 1 := MonoidHom.mem_ker.mp (show z ∈ p.ker by rw [e];exact mem_top _)
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val h)
  let law : Fact (Five f.range) :=
    ⟨five_of_surjective kfive p f.rangeRestrict_surjective⟩
  have inf := Cascade.infinite_image five generated p hp n
  intro i j h
  have e : p (family n i) = p (family n j) := Subtype.ext h
  simp only [family,product,map_mul,map_pow] at e
  exact distinct _ _ inf e

def difference (n : ℕ) (i j : Index) := family n i * (family n j)⁻¹

theorem internal (n : ℕ) (i j : Index) (ne : i ≠ j) :
    normalClosure ({difference n i j} : Set (K B)) = ⊤ := by
  let L := normalClosure ({difference n i j} : Set (K B))
  let p := QuotientGroup.mk' L
  by_contra hn
  have hp : p.ker ≠ ⊤ := by
    rw [show p.ker = L from QuotientGroup.ker_mk' L]
    exact hn
  have eq : p (difference n i j) = 1 := (QuotientGroup.eq_one_iff _).mpr
    (subset_normalClosure (Set.mem_singleton _))
  change p (family n i * (family n j)⁻¹) = 1 at eq
  rw [map_mul,map_inv,mul_inv_eq_one] at eq
  exact ne (maps n p hp eq)

#print axioms maps
#print axioms internal
end
end Burnside5.Burnside.Cube
