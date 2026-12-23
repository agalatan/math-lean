import Audit4.Inclusion
import Audit4.Swept
import Audit4.Point
import Audit4.Orbit

namespace Wheel125.Cubic
open BurnsideFrontier Wheel125.Polynomial Subgroup

/-- Profinite closure inside the ordinary group. -/
def closedOver {G : Type*} [Group G] (P : Subgroup G) : Subgroup G :=
  sInf {L | P ≤ L ∧ L.FiniteIndex}

theorem finitePoint : Finite Point := by
  apply Finite.of_injective (fun x : Point => (x.i,x.j,x.k,x.l))
  rintro ⟨i,j,k,l⟩ ⟨a,b,c,d⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem finiteTarget (M : Subgroup Burnside25)
    (le : J b25A b25B ≤ M) [M.FiniteIndex]
    {g : Burnside25} (hg : g ∈ lines b25A b25B)
    (fixes : act lam g (base 0) = base 0) : g ∈ M := by
  have : Finite Point := finitePoint
  let N := M.normalCore ⊓ (lifted lam).ker
  have : N.Normal := by unfold N; infer_instance
  have : N.FiniteIndex := by unfold N; infer_instance
  have : (D b25A b25B ⊔ N).FiniteIndex :=
    finiteIndex_of_le (show N ≤ D b25A b25B ⊔ N from le_sup_right)
  have incl : lines b25A b25B ≤ D b25A b25B ⊔ N :=
    included burnside25_exponent_five swept _ (show D b25A b25B ≤ _ from le_sup_left)
  obtain ⟨d,hd,z,hz,rfl⟩ := mem_sup_of_normal_right.mp (incl hg)
  have e : lifted lam z = 1 := MonoidHom.mem_ker.mp hz.2
  rw [actMul] at fixes
  have hz0 (p : Point) : act lam z p = p := by simp [act,e]
  rw [hz0] at fixes
  exact M.mul_mem (le (inJ hd fixes)) (M.normalCore_le hz.1)

theorem forcedEdge (R : ℕ → W) (hR : ∀ p, walk high 0 (R p) = p % 3125)
    (n : ℕ) : edge b25A b25B high R n ∈ closedOver (J b25A b25B) := by
  apply mem_sInf.mpr
  rintro M ⟨le,fi⟩
  exact finiteTarget M le (over b25A b25B R hR n) (edgeFixes R hR n)

#print axioms forcedEdge
end Wheel125.Cubic
