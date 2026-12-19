-- Burnside5/Core/SquareNil.lean
import Burnside5.Core.Square
import Burnside5.Core.Fourth
import Mathlib.GroupTheory.Nilpotent

namespace Burnside5

/-!
Pass from a finite square to its class-four quotient. Vanishing of fourth
commutators in this quotient gives equality of two consecutive terms of
the original lower central series. Nilpotence then gives class at most three.
-/
namespace Burnside.Square
open Subgroup
open scoped commutatorElement

variable {G D : Type*} [Group G] [Group D]
variable {a b d e : G}

private theorem map_cm' (f : G →* D) (u v : G) : f (cm u v) = cm (f u) (f v) := by
  simp [cm, cj]

private theorem map_adm (f : G →* D) (h : Triangle.Adm a b) :
    Triangle.Adm (f a) (f b) := by
  exact ⟨by simpa only [map_cm'] using h.1.map f, by simpa only [map_cm'] using h.2.map f⟩

private theorem map_tri (f : G →* D) (h : Triangle.Tri a b d) :
    Triangle.Tri (f a) (f b) (f d) := by
  exact ⟨map_adm f h.uv, map_adm f h.vw, map_adm f h.wu,
    by simpa only [map_cm'] using h.uv_vw.map f, by simpa only [map_cm'] using h.vw_wu.map f,
    by simpa only [map_cm'] using h.wu_uv.map f⟩

theorem map_square (f : G →* D) (h : Triangle.Square a b d e) :
    Triangle.Square (f a) (f b) (f d) (f e) := by
  refine ⟨map_tri f h.abd, map_tri f h.abe, map_tri f h.ade, ?_, ?_, ?_⟩
  · simpa only [cj, map_mul, map_inv] using map_tri f h.fde
  · simpa only [map_mul] using map_adm f h.hor
  · simpa only [cj, map_mul, map_inv] using map_adm f h.ver

section Subtype
variable {H : Subgroup G} {u v w t : H}

private theorem subcomm (h : Commute (u:G) (v:G)) : Commute u v :=
  Subtype.ext h.eq

private theorem subadm (h : Triangle.Adm (u:G) (v:G)) : Triangle.Adm u v :=
  ⟨subcomm h.1, subcomm h.2⟩

private theorem subtri (h : Triangle.Tri (u:G) (v:G) (w:G)) : Triangle.Tri u v w :=
  ⟨subadm h.uv, subadm h.vw, subadm h.wu, subcomm h.uv_vw, subcomm h.vw_wu, subcomm h.wu_uv⟩

theorem sub_square (h : Triangle.Square (u:G) (v:G) (w:G) (t:G)) :
    Triangle.Square u v w t :=
  ⟨subtri h.abd, subtri h.abe, subtri h.ade, subtri h.fde, subadm h.hor, subadm h.ver⟩

end Subtype

private theorem cm_convention (u v : G) : cm u v = ⁅u⁻¹,v⁻¹⁆ := by
  simp [cm, cj, commutatorElement_def, mul_assoc]

private theorem upper_step {n : ℕ} {u : G} (h : ∀ v, cm u v ∈ upperCentralSeries G n) :
    u ∈ upperCentralSeries G (n+1) := by
  apply (Subgroup.inv_mem_iff _).mp
  apply mem_upperCentralSeries_succ_iff.mpr
  intro v
  simpa only [cm_convention, inv_inv] using h v⁻¹

/-- Fourth commutators vanish exactly as required to bound the lower series. -/
theorem lower_of_fourfold (h : ∀ i j k l : G, cm (cm (cm i j) k) l = 1) :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
  apply lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr
  apply top_unique
  intro i _
  apply upper_step
  intro j
  apply upper_step
  intro k
  apply upper_step
  intro l
  rw [h, upperCentralSeries_zero, mem_bot]

private theorem next_cm {H : Subgroup G} {n : ℕ} {u v : G}
    (hu : u ∈ H.lowerCentralSeries n) (hv : v ∈ H) :
    cm u v ∈ H.lowerCentralSeries (n+1) := by
  rw [lowerCentralSeries_succ, cm_convention]
  exact commutator_mem_commutator ((H.lowerCentralSeries n).inv_mem hu) (H.inv_mem hv)

theorem central_fourfold (h : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
    (i j k l m : G) : Commute (cm (cm (cm i j) k) l) m := by
  have hi : i ∈ (⊤ : Subgroup G).lowerCentralSeries 0 := mem_top i
  have hv := next_cm (next_cm (next_cm (next_cm hi (mem_top j))
    (mem_top k)) (mem_top l)) (mem_top m)
  rw [h, mem_bot] at hv
  exact cm_eq_one.mp hv

/-- The universal class-four quotient. Mathlib counts the group itself as term zero. -/
abbrev Trunc (G : Type*) [Group G] := G ⧸ (⊤ : Subgroup G).lowerCentralSeries 4

def truncMap (G : Type*) [Group G] : G →* Trunc G := QuotientGroup.mk' _

theorem trunc_surjective (G : Type*) [Group G] : Function.Surjective (truncMap G) :=
  QuotientGroup.mk'_surjective _

theorem trunc_lower (G : Type*) [Group G] :
    (⊤ : Subgroup (Trunc G)).lowerCentralSeries 4 = ⊥ := by
  have h : ((⊤ : Subgroup G).lowerCentralSeries 4).map (truncMap G) = ⊥ := by
    apply (Subgroup.map_eq_bot_iff _).mpr
    rw [truncMap, QuotientGroup.ker_mk']
  rwa [map_lowerCentralSeries, Subgroup.map_top, MonoidHom.range_eq_top.mpr (trunc_surjective G)] at h

theorem trunc_five (five : Five G) : Five (Trunc G) := by
  intro w
  obtain ⟨u, rfl⟩ := trunc_surjective G w
  rw [← map_pow, five, map_one]

theorem truncate_generators
    (gen : closure ({a,b,d,e} : Set G) = ⊤) :
    closure ({truncMap G a, truncMap G b, truncMap G d, truncMap G e} : Set (Trunc G)) = ⊤ := by
  have hm := (truncMap G).map_closure ({a,b,d,e} : Set G)
  rw [gen, Subgroup.map_top, MonoidHom.range_eq_top.mpr (trunc_surjective G),
    Set.image_insert_eq, Set.image_insert_eq, Set.image_pair] at hm
  exact hm.symm

/-- Equality of consecutive terms of a finite 5-group's lower central series
    forces that term to vanish. -/
theorem descend_class [Finite G] (five : Five G)
    (h : ∀ i j k l : Trunc G, cm (cm (cm i j) k) l = 1) :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
  have hp : IsPGroup 5 G := fun g => ⟨1, by simpa only [pow_one] using five g⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨k,hk⟩ := nilpotent_iff_lowerCentralSeries.mp hp.isNilpotent
  let L := (⊤ : Subgroup G).lowerCentralSeries
  have eq : L 3 = L 4 := by
    have hm : (L 3).map (truncMap G) = ⊥ := by
      unfold L
      rw [map_lowerCentralSeries, Subgroup.map_top, MonoidHom.range_eq_top.mpr (trunc_surjective G)]
      exact lower_of_fourfold h
    have hl := (Subgroup.map_eq_bot_iff _).mp hm
    rw [truncMap, QuotientGroup.ker_mk'] at hl
    exact le_antisymm hl (lowerCentralSeries_antitone ⊤ (by decide : 3 ≤ 4))
  have stationary : ∀ n : ℕ, L (3+n) = L 3 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change ⁅L (3+n), ⊤⁆ = L 3
      rw [ih]
      exact eq.symm
  apply bot_unique
  change L 3 ≤ ⊥
  calc
    L 3 = L (3+k) := (stationary k).symm
    _ ≤ L k := lowerCentralSeries_antitone ⊤ (Nat.le_add_left k 3)
    _ = ⊥ := hk


/-- The four triangles and the two product pairs force class at most three
    in every finite group of exponent dividing five generated by the vertices. -/
theorem finite_square [Finite G] (five : Five G)
    (sq : Triangle.Square a b d e) (gen : closure ({a,b,d,e} : Set G) = ⊤) :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
  apply descend_class five
  exact (map_square (truncMap G) sq).class_three (trunc_five five)
    (truncate_generators gen) (central_fourfold (trunc_lower G))

/-- The ambient group need not be finite. Only the subgroup on the four
    vertices is required to be finite. -/
theorem class_three_of_finite (five : Five G)
    (sq : Triangle.Square a b d e) (fin : Finite (closure ({a,b,d,e} : Set G))) :
    (closure ({a,b,d,e} : Set G)).lowerCentralSeries 3 = ⊥ := by
  let S := closure ({a,b,d,e} : Set G)
  let u : S := ⟨a,subset_closure (by simp)⟩
  let v : S := ⟨b,subset_closure (by simp)⟩
  let w : S := ⟨d,subset_closure (by simp)⟩
  let t : S := ⟨e,subset_closure (by simp)⟩
  have gen : closure ({u,v,w,t} : Set S) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq, Set.image_pair,
      Subgroup.map_top, range_subtype]
    rfl
  have hs : Triangle.Square u v w t := sub_square sq
  have five' : Five S := by
    intro z
    apply Subtype.ext
    exact five (z : G)
  have fS : Finite S := fin
  have hc := finite_square five' hs gen
  change S.lowerCentralSeries 3 = ⊥
  rw [← top_subtype_lowerCentralSeries S 3, hc, Subgroup.map_bot]

/-- Class bound for the marked square in the centralizer quotient. -/
theorem marked_class {x y : G} (five : Five G)
    (sq : Triangle.Square (cm x y) (cj (cm x y) x) (cj (cm x y) y) (cj (cm x y) (x*y)))
    (fin : Finite (squareSubgroup x y)) :
    (squareSubgroup x y).lowerCentralSeries 3 = ⊥ :=
  class_three_of_finite five sq fin

end Burnside.Square

end Burnside5
