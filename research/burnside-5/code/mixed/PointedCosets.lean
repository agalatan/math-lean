-- codex-8e3d · #171
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-! The four observed cosets in FOLDS.md determine a central coset.
The argument uses only the marked shear and interchange, as in ShearTest.lean. -/

namespace PointedCosets

open Subgroup

variable {G : Type*} [Group G]

def row (x y : G) : Subgroup G := closure ({x, y⁻¹*x*y} : Set G)

private theorem paired {x y : G} (α : G →* G) (hx : α x = x) (hy : α y = x*y)
    (g h : G) (c : (g : G ⧸ row x y) = h)
    (d : ((g*y : G) : G ⧸ row x y) = (h*y : G)) :
    x * (g⁻¹*h) = (g⁻¹*h) * x := by
  have fixed (v : G) (hv : v ∈ row x y) : α v = v := by
    unfold row at hv
    induction hv using Subgroup.closure_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hx
      · rw [Set.mem_singleton_iff.mp ha, map_mul, map_mul, map_inv, hx, hy]
        group
    | one => exact map_one α
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    | inv a _ ha => rw [map_inv, ha]
  have e := fixed _ (QuotientGroup.eq.mp c)
  have f : y⁻¹*(g⁻¹*h)*y ∈ row x y := by
    convert QuotientGroup.eq.mp d using 1
    group
  have a := fixed _ f
  rw [map_mul, map_mul, map_inv, e, hy] at a
  calc
    _ = x*y*(y⁻¹*(g⁻¹*h)*y)*y⁻¹ := by group
    _ = _ := by rw [← a]; group

/-- Two cosets and their analogues after interchanging generators suffice. -/
theorem fourCosets {x y : G} (gen : closure ({x, y} : Set G) = ⊤)
    (α : G →* G) (hx : α x = x) (hy : α y = x*y)
    (σ : G ≃* G) (sy : σ y = x) (g h : G)
    (c : (g : G ⧸ row x y) = h)
    (d : ((g*y : G) : G ⧸ row x y) = (h*y : G))
    (e : ((σ g : G) : G ⧸ row x y) = (σ h : G))
    (f : ((σ g*y : G) : G ⧸ row x y) = (σ h*y : G)) :
    (g : G ⧸ center G) = h := by
  have cx := paired α hx hy g h c d
  have cy : y * (g⁻¹*h) = (g⁻¹*h) * y := by
    apply σ.injective
    simp only [map_mul, map_inv, sy]
    exact paired α hx hy _ _ e f
  apply QuotientGroup.eq.mpr
  rw [mem_center_iff]
  intro z
  have hz : z ∈ closure ({x, y} : Set G) := by rw [gen]; exact mem_top _
  induction hz using Subgroup.closure_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact cx
    · rw [Set.mem_singleton_iff.mp ha]
      exact cy
  | one => simp
  | mul a b _ _ ha hb => exact (Commute.mul_left ha hb).eq
  | inv a _ ha => exact (Commute.inv_left ha).eq

#print axioms fourCosets

end PointedCosets
