-- group-betti/GroupBetti/DimBase.lean
import GroupBetti.BPSpaces
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The standard two-column module and its canonical trace -/
noncomputable section
namespace GroupBetti.MW.BP
open Burnside
open scoped lp RealInnerProductSpace Classical

abbrev E (G : Type*) := WithLp 2 (H G × H G)
abbrev Op (G : Type*) := E G →L[ℝ] E G
abbrev Sub (G : Type*) := Submodule ℝ (E G)
variable {G : Type*} [Group G]
def δ (G : Type*) [Group G] : H G := lp.single 2 (1:G) 1
def d₁ (G : Type*) [Group G] : E G := WithLp.toLp 2 (δ G,0)
def d₂ (G : Type*) [Group G] : E G := WithLp.toLp 2 (0,δ G)
def tr (T : Op G) : ℝ := ⟪T (d₁ G),d₁ G⟫ + ⟪T (d₂ G),d₂ G⟫

def π (U : Sub G) : Op G := by
  have : IsClosed (U.topologicalClosure : Set (E G)) := U.isClosed_topologicalClosure
  let : CompleteSpace U.topologicalClosure :=
    IsClosed.completeSpace_coe
  exact U.topologicalClosure.starProjection

def dim (U : Sub G) : ℝ := tr (π U)


def shift (x : G) (v : H G) : H G :=
  ⟨fun y => v (y*x), memℓp_gen
    (((lp.memℓp v).summable (by norm_num)).comp_injective (Equiv.mulRight x).injective)⟩
def R (x : G) (v : E G) : E G :=
  WithLp.toLp 2 (shift x v.ofLp.1,shift x v.ofLp.2)
def Eqv (T : Op G) := ∀ x v, T (R x v) = R x (T v)
def Inv (U : Sub G) := ∀ (x : G) ⦃v : E G⦄, v ∈ U → R x v ∈ U
end GroupBetti.MW.BP
