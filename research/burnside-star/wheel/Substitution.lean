-- codex-2f29
import Burnside5.Core.Free
import Burnside5.Core.LiftGenerating

namespace Burnside5.Burnside.Last.Wheel
open Subgroup
variable {G : Type} [Group G]

def step (b t : G) := t * (b⁻¹ * t * b) * t⁻¹

def orbit (b a : G) : ℕ → G
  | 0 => a
  | i+1 => step b (orbit b a i)


theorem step_map {H : Type} [Group H] (f : G →* H) (b t : G) :
    f (step b t) = step (f b) (f t) := by simp only [step, map_mul, map_inv]

/-- A collision at two specified inputs is exactly a split relation. -/
theorem collision (d r s : G) :
    step s (r * s⁻¹ * d * s) = step s r ↔ cj d r * cj d s = d := by
  let L := r * s⁻¹ * r
  let R := d⁻¹ * s * r⁻¹
  have e : step s (r * s⁻¹ * d * s) = L * (cj d r * cj d s) * R := by
    unfold L R step cj
    group
  have f : step s r = L * d * R := by unfold L R step; group
  rw [e, f, mul_left_inj, mul_right_inj]

theorem collision_iff (s : G) :
    Function.Injective (step s) ↔ ∀ d r : G, cj d r * cj d s = d → d = 1 := by
  constructor
  · intro inj d r e
    have eq := inj ((collision d r s).mpr e)
    convert congrArg (fun z => s * r⁻¹ * z * s⁻¹) eq using 1 <;> group
  · intro noSplit u v e
    let d := s * v⁻¹ * u * s⁻¹
    have m : v * s⁻¹ * d * s = u := by unfold d; group
    have hd := noSplit d v ((collision _ _ _).mp (m ▸ e : step s (v * s⁻¹ * d * s) = step s v))
    rw [hd, mul_one, inv_mul_cancel_right] at m
    exact m.symm

open Free
/-- The subgroup in the ordinary free group of exponent five. -/
def D := closure ({y, step y x} : Set B)

theorem injective_of_mem (h : Five G) (mem : x ∈ D) (b : G) :
    Function.Injective (step b) := by
  intro u v e
  let f := lift h u b
  let g := lift h v b
  have sub : D ≤ f.eqLocus g := by
    apply (closure_le _).mpr
    intro w hw
    change f w = g w
    rcases (show w = y ∨ w = step y x by simpa using hw) with rfl | rfl
    · simp [f,g]
    · simpa only [step_map,lift_y,lift_x, f,g] using e
  have eq : f x = g x := sub mem
  simpa [f,g] using eq

theorem missing_of_split (h : Five G) (d r s : G)
    (e : cj d r * cj d s = d) (ne : d ≠ 1) : x ∉ D :=
  fun mem => ne ((collision_iff s).mp (injective_of_mem h mem s) d r e)

theorem full_ab : D ⊔ _root_.commutator B = ⊤ := by
  let π := Group.Abelianization.of (G := B)
  have gen := Residual.generated_of_surjective generated π (Group.Abelianization.surjective_of B)
  have eq : π (step y x) = π x := by
    simp only [step, map_mul, map_inv]
    rw [mul_comm (π y)⁻¹ (π x)]
    group
  have sur : D.map π = ⊤ := by
    rw [D, MonoidHom.map_closure, Set.image_pair, eq, Set.pair_comm]
    exact gen
  rw [← Group.Abelianization.ker_of, ← Subgroup.comap_map_eq]
  exact (congrArg (Subgroup.comap π) sur).trans (Subgroup.comap_top _)

/-- Every finite-index overgroup is the whole group. -/
theorem dense (H : Subgroup B) [H.FiniteIndex] (sub : D ≤ H) : H = ⊤ := by
  let q := QuotientGroup.mk' H.normalCore
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have g : D.map q ⊔ _root_.commutator (B ⧸ H.normalCore) = ⊤ := by
    have ht := congrArg (Subgroup.map q) full_ab
    rw [Subgroup.map_sup, _root_.map_commutator_eq, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hq] at ht
    exact ht
  have e := Residual.finite_frattini (Residual.five_of_surjective five q hq) g
  have t := congrArg (Subgroup.comap q) e
  rw [Subgroup.comap_map_eq, Subgroup.comap_top,
    show q.ker = H.normalCore from QuotientGroup.ker_mk' _] at t
  exact top_unique (t ▸ sup_le sub H.normalCore_le)

theorem infinite_of_missing (miss : x ∉ D) : Infinite B := by
  apply not_finite_iff_infinite.mp
  intro fin
  exact miss ((dense D le_rfl).symm ▸ (mem_top x : x ∈ (⊤ : Subgroup B)))

#print axioms missing_of_split
#print axioms infinite_of_missing
end Burnside5.Burnside.Last.Wheel
