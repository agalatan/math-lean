-- group-betti/GroupBetti/Statement/Groups.lean
import Mathlib.Algebra.Group.Conj
import Mathlib.Basic.Finite.Prod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-! # The FC-centre and its quotient

The conjugacy class is expressed as a range so that its members carry
explicit conjugators. The quotient uses Mathlib's ordinary quotient group.
-/

noncomputable section
namespace GroupBetti.MW.FC

variable {G : Type*} [Group G]

/-- The conjugacy class of an element. -/
def orbit (h : G) : Set G := Set.range fun g => g * h * g⁻¹

theorem mem_orbit (h : G) : h ∈ orbit h := ⟨1, by simp⟩

theorem conj_orbit {h k : G} (hk : k ∈ orbit h) (s : G) :
    s * k * s⁻¹ ∈ orbit h := by
  obtain ⟨g, rfl⟩ := hk
  exact ⟨s * g, by group⟩

/-- The subgroup of all elements with finite conjugacy class. -/
def centre (G : Type*) [Group G] : Subgroup G where
  carrier := {h | (orbit h).Finite}
  one_mem' := by
    refine (Set.finite_singleton (1 : G)).subset ?_
    rintro _ ⟨x, rfl⟩
    simp
  mul_mem' := by
    intro x y hx hy
    change (orbit x).Finite at hx
    change (orbit y).Finite at hy
    refine ((hx.prod hy).image (fun p : G × G => p.1 * p.2)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨(g * x * g⁻¹, g * y * g⁻¹), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, by dsimp; group⟩
  inv_mem' := by
    intro x hx
    change (orbit x).Finite at hx
    refine (hx.image (fun g => g⁻¹)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨g * x * g⁻¹, ⟨g, rfl⟩, by dsimp; group⟩

instance centre_normal : (centre G).Normal := by
  constructor
  intro h hh g
  change (orbit h).Finite at hh
  refine hh.subset ?_
  rintro _ ⟨k, rfl⟩
  exact conj_orbit (conj_orbit (mem_orbit h) g) k

/-- The quotient by the FC-centre. -/
abbrev Q (G : Type*) [Group G] := G ⧸ centre G

/-- The canonical projection onto the quotient by the FC-centre. -/
def proj (G : Type*) [Group G] : G →* Q G := QuotientGroup.mk' _

end GroupBetti.MW.FC
