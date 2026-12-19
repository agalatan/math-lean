-- codex-2f29. Simultaneous separation of translates modulo the locally finite radical.
import InnerFC
import InnerCyclic
import Burnside5.Core.LFOrbit
import Mathlib.GroupTheory.CosetCover

namespace Burnside5.Burnside.InnerMatches
open Subgroup
open scoped Pointwise Fin.NatCast
variable {G : Type*} [Group G]

/-- Two matches in the quotient by the locally finite radical suffice. -/
theorem finite_of_local (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j k h : ℕ) (hk : k % 5 ≠ 0) (hh : h % 5 ≠ 0)
    (a : diff m n j h ∈ LF.radical G)
    (b : diff m n (j+k) h ∈ LF.radical G) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  apply LF.finite_of_quotient
  let L := normalClosure ({diff m n j h,diff m n (j+k) h} : Set G)
  have le : L ≤ LF.radical G := normalClosure_le_normal (Set.pair_subset_iff.mpr ⟨a,b⟩)
  have : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr (finite_quotient five gen j k h hk hh)
  exact finiteIndex_iff_finite_quotient.mp (finiteIndex_of_le le)

abbrev Q := Free.B ⧸ LF.radical Free.B
def π := QuotientGroup.mk' (LF.radical Free.B)
def row (i : Fin 5) : Q := π (value Free.x Free.y i)

theorem free_local_iff (j h : ℕ) (hh : h % 5 ≠ 0) :
    Finite Free.B ↔ diff Free.x Free.y j h ∈ LF.radical Free.B := by
  constructor
  · intro _
    exact LF.le_radical (H := ⊤) (LF.local_of_finite _) (mem_top _)
  intro fc
  let f := Free.lift Free.five Free.x (Free.x * Free.y)
  have fx : f Free.x = Free.x := Free.lift_x _ _ _
  have fy : f Free.y = Free.x * Free.y := Free.lift_y _ _ _
  have sur : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← Free.generated]
    apply (closure_le _).mpr
    exact Set.pair_subset_iff.mpr
      ⟨⟨Free.x,fx⟩,⟨Free.x⁻¹ * Free.y,by rw [map_mul,map_inv,fx,fy,inv_mul_cancel_left]⟩⟩
  have g : f (diff Free.x Free.y j h) ∈ LF.radical Free.B :=
    LF.map_radical_le f sur (mem_map.mpr ⟨_,fc,rfl⟩)
  rw [natural,fx,fy,show Free.x * Free.y = Free.x^1 * Free.y by rw [pow_one],translate] at g
  exact finite_of_local Free.five Free.generated j 1 h (by decide) hh fc g

theorem row_injective (inf : ¬Finite Free.B) : Function.Injective row := by
  have ordered (i j : Fin 5) (lt : i < j) (e : row i = row j) : False := by
    apply inf
    apply (free_local_iff i.val (j.val-i.val) (by omega)).mpr
    apply (QuotientGroup.eq_one_iff _).mp
    change π (diff Free.x Free.y i.val (j.val-i.val)) = 1
    rw [diff, Nat.add_sub_of_le (show i.val ≤ j.val by omega),
        map_mul,map_inv,inv_mul_eq_one]
    exact e
  intro i j eq
  rcases lt_trichotomy i j with l | l | l
  · exact (ordered i j l eq).elim
  · exact l
  · exact (ordered j i l eq.symm).elim

/-- No prescribed finite list of conjugation equations with nonidentity
left inputs can cover a coset of a finite-index subgroup. -/
theorem avoid {ι : Type*} [Finite ι] (V : Subgroup Free.B) [V.FiniteIndex]
    (p : Free.B) (a b : ι → Q) (ha : ∀ i, a i ≠ 1) :
    ∃ g : V, ∀ i, π (p * g.val) * a i * (π (p * g.val))⁻¹ ≠ b i := by
  classical
  let := Fintype.ofFinite ι
  let f := π.comp V.subtype
  let H (i : ι) := (centralizer ({a i} : Set Q)).comap f
  let test (i : ι) (g : V) := π (p * g.val) * a i * (π (p * g.val))⁻¹ = b i
  let c (i : ι) := if h : ∃ g, test i g then Classical.choose h else 1
  by_contra! h
  have covers : (⋃ i ∈ Finset.univ, c i • (H i : Set V)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨i,hi⟩ := h g
    have hex : ∃ t, test i t := ⟨g,hi⟩
    have hc : test i (c i) := by
      unfold c
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    refine Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,(mem_leftCoset_iff _).mpr ?_⟩
    apply mem_centralizer_singleton_iff.mpr
    change f ((c i)⁻¹ * g) * a i = a i * f ((c i)⁻¹ * g)
    have e : f g * a i * (f g)⁻¹ = f (c i) * a i * (f (c i))⁻¹ := by
      have t := hi.trans hc.symm
      rw [map_mul, map_mul π p] at t
      change π p * f g * a i * (π p * f g)⁻¹ = π p * f (c i) * a i * (π p * f (c i))⁻¹ at t
      calc
        _ = (π p)⁻¹ * (π p * f g * a i * (π p * f g)⁻¹) * π p := by group
        _ = _ := by rw [t]; group
    rw [map_mul,map_inv]
    calc
      _ = (f (c i))⁻¹ * (f g * a i * (f g)⁻¹) * f g := by group
      _ = _ := by rw [e]; group
  obtain ⟨i,_,idx⟩ := exists_finiteIndex_of_leftCoset_cover covers
  have : ((H i).map V.subtype).FiniteIndex := by
    rw [finiteIndex_iff,index_map_subtype]
    exact mul_ne_zero (finiteIndex_iff.mp idx) (finiteIndex_iff.mp inferInstance)
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  have := FiniteIndex.map_of_surjective ((H i).map V.subtype) sur
  apply ha i
  apply LF.rigid Free.five (((H i).map V.subtype).map π)
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  have m : Commute (f g) (a i) := mem_centralizer_singleton_iff.mp hg
  exact Triangle.cm_one_iff.mpr m.symm

#print axioms finite_of_local
#print axioms free_local_iff
#print axioms row_injective
#print axioms avoid
end Burnside5.Burnside.InnerMatches
