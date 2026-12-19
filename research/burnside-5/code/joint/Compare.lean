-- codex-8e3d, #74
import Burnside5.Core.ShiftCentralizer

/-! Comparison in any group, then descent under the exponent-five law. -/
namespace Burnside5.Burnside.Joint

variable {G : Type*} [Group G]

/-- Feed the already sheared operands E₁,V₁ and the proposed correction Z. -/
def J (E V Z : G) : G := cm E (V * cm (cj E V) Z)

theorem cancellation (E V Z : G) :
    E * J E V Z = cj (cj E V) (cj (cj E V) Z) := by
  unfold J cm cj
  group

theorem compare (E V g Z h : G) :
    J E V (g * Z * h⁻¹) = J E V (Z * h⁻¹) ↔
      Commute (cj (cj (cj E V) g * (cj E V)⁻¹) Z) (cj (cj E V) h) := by
  rw [← mul_right_inj E, cancellation, cancellation]
  generalize cj E V = P
  let a := cj P (g * Z * h⁻¹)
  let b := cj P (Z * h⁻¹)
  have aux : cj P a = cj P b ↔ Commute (a * b⁻¹) P := by
    constructor
    · intro he
      change _ * _ = _ * _
      calc
        _ = a * cj P b * b⁻¹ := by unfold cj; group
        _ = _ := by rw [← he]; unfold cj; group
    · intro he
      calc
        _ = a⁻¹ * (P * (a * b⁻¹)) * b := by unfold cj; group
        _ = _ := by rw [← he.eq]; unfold cj; group
  rw [aux]
  have e : a * b⁻¹ = cj (cj (cj P g * P⁻¹) Z) h⁻¹ := by
    unfold a b cj
    group
  rw [e]
  constructor
  · intro p
    have q := Triangle.cj_comm p h
    rwa [show ∀ x : G, cj (cj x h⁻¹) h = x by intro x; unfold cj; group] at q
  · intro p
    have q := Triangle.cj_comm p h⁻¹
    rwa [show cj (cj P h) h⁻¹ = P by unfold cj; group] at q

/-- Two comparisons provide both inputs of the commuting-conjugate theorem
with x = r, b = P, t = Z. -/
theorem two (E V g Z : G)
    (first : J E V (g * Z) = J E V Z)
    (second : J E V (g * Z * g⁻¹) = J E V (Z * g⁻¹)) :
    let P := cj E V
    let r := cj P g * P⁻¹
    Commute (cj r Z) P ∧ Commute (cj r Z) r := by
  have p := (compare E V g Z 1).mp (by simpa using first)
  rw [show cj (cj E V) (1 : G) = cj E V by simp [cj]] at p
  have q := (compare E V g Z g).mp second
  exact ⟨p,q.mul_right p.inv_right⟩

open Subgroup

/-- Two comparisons, with an arbitrary correction Z, force the pair P,g
to generate a finite subgroup. -/
theorem finite_pair (five : Five G) (E V g Z : G)
    (first : J E V (g * Z) = J E V Z)
    (second : J E V (g * Z * g⁻¹) = J E V (Z * g⁻¹)) :
    Finite (closure ({cj E V,g} : Set G)) := by
  let P := cj E V
  let r := cj P g * P⁻¹
  obtain ⟨p,q⟩ := two E V g Z first second
  have fin := ShiftCentralizer.finite five r P Z p q
  apply (Single.adjacent five P g).mp
  have hp : P ∈ closure ({r,P} : Set G) := subset_closure (by simp)
  have hr : r ∈ closure ({r,P} : Set G) := subset_closure (by simp)
  have le : closure ({P,cj P g} : Set G) ≤ closure ({r,P} : Set G) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hp,by
      have hm := mul_mem hr hp
      rw [show r * P = cj P g by exact inv_mul_cancel_right _ _] at hm
      exact hm⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

private theorem rise (five : Five G) {u v : G}
    (fin : Finite (closure ({v,cm u v} : Set G))) :
    Finite (closure ({v,u} : Set G)) := by
  apply (Single.adjacent five v u).mp
  have hv : v ∈ closure ({v,cm u v} : Set G) := subset_closure (by simp)
  have hc : cm u v ∈ closure ({v,cm u v} : Set G) := subset_closure (by simp)
  have eq : cj v u = v * (cm u v)⁻¹ := by unfold cm cj; group
  have le : closure ({v,cj v u} : Set G) ≤ closure ({v,cm u v} : Set G) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hv,by rw [eq]; exact mul_mem hv (inv_mem hc)⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

/-- The marked descent. Take t = s h in Joint, or any other common conjugator. -/
theorem marked (five : Five G) (x y t Z : G) :
    let q := cm (cm y x) x
    let d := cj q (x^3)
    let c := cj d x⁻¹
    let E := cj d t
    let V := E⁻¹ * cj c⁻¹ t
    let P := cj E V
    let g := cm (cm (cj x (c⁻¹ * t)) P) P
    J E V (g * Z) = J E V Z →
      J E V (g * Z * g⁻¹) = J E V (Z * g⁻¹) →
        Finite (closure ({x,y} : Set G)) := by
  intro q d c E V P g first second
  let k := c⁻¹ * t
  have f : Finite (closure ({P,g} : Set G)) := finite_pair five E V g Z first second
  have ff : Finite (closure ({P,cj x k} : Set G)) :=
    rise five (rise (u := cm (cj x k) P) five f)
  let m := (MulAut.conj (x^3 * k)).toMonoidHom
  have mp : m P = q := by
    have pe : P = cj d k := by unfold P V E k cj; group
    rw [pe]
    change x^3 * k * cj (cj q (x^3)) k * (x^3 * k)⁻¹ = q
    unfold cj
    group
  have mx : m (cj x k) = x := by
    change x^3 * k * cj x k * (x^3 * k)⁻¹ = x
    unfold cj
    group
  have fm := Finite.of_surjective _ (m.subgroupMap_surjective (closure ({P,cj x k} : Set G)))
  rw [MonoidHom.map_closure, Set.image_pair, mp, mx, Set.pair_comm] at fm
  exact rise five (rise (u := cm y x) five fm)

end Burnside5.Burnside.Joint

#print axioms Burnside5.Burnside.Joint.cancellation
#print axioms Burnside5.Burnside.Joint.compare
#print axioms Burnside5.Burnside.Joint.two
#print axioms Burnside5.Burnside.Joint.finite_pair
#print axioms Burnside5.Burnside.Joint.marked
