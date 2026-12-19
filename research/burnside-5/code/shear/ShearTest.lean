-- codex-8e3d, #59. Research lemma on commutation with a shear.
import Burnside5.Core.Free
import Backtracks

namespace BurnsideReturns

open Subgroup Burnside5.Burnside
open scoped commutatorElement

variable {G : Type} [Group G]

/-- Polarize the commutation on u, v, uv. Brackets here use Mathlib's convention. -/
theorem polar (s : G ≃* G) (H : Subgroup G) (test : ∀ a ∈ H, Commute a (s a))
    {u v : G} (hu : u ∈ H) (hv : v ∈ H) :
    ⁅(s u)⁻¹, v⁆ = ⁅u⁻¹, s v⁆ := by
  have huv := (test _ (H.mul_mem hu hv)).eq
  rw [map_mul] at huv
  rw [commutatorElement_def, commutatorElement_def]
  calc
    _ = (u * s u)⁻¹ * (u * v * (s u * s v)) * (v * s v)⁻¹ := by group
    _ = (s u * u)⁻¹ * (s u * s v * (u * v)) * (s v * v)⁻¹ := by
      rw [huv, (test _ hu).eq, (test _ hv).eq]
    _ = _ := by group

/-- All differences between s and the identity centralize a common subgroup. -/
theorem central (s : G ≃* G) (H : Subgroup G) (test : ∀ a ∈ H, Commute a (s a))
    (L : Subgroup G) (left : L ≤ H) (right : L ≤ H.comap s.symm.toMonoidHom)
    {v : G} (hv : v ∈ H) :
    (s v)⁻¹ * v ∈ centralizer (↑(⁅L, L⁆ : Subgroup G) : Set G) := by
  let d := (s v)⁻¹ * v
  have le : ⁅L, L⁆ ≤ centralizer ({d} : Set G) := by
    apply commutator_le.mpr
    intro a ha b hb
    let u := s.symm a⁻¹
    have hu : u ∈ H := right (L.inv_mem ha)
    have su : (s u)⁻¹ = a := by simp [u]
    have eq := polar s H test hu (H.mul_mem hv (left hb))
    rw [map_mul, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_mul_right_eq_mul_conj, ← polar s H test hu hv,
      ← polar s H test hu (left hb), su, mul_assoc ⁅a, v⁆, mul_assoc ⁅a, v⁆,
      mul_assoc ⁅a, v⁆, mul_assoc ⁅a, v⁆] at eq
    have e : v * ⁅a, b⁆ * v⁻¹ = s v * ⁅a, b⁆ * (s v)⁻¹ := by
      exact mul_left_cancel eq
    rw [mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    change (s v)⁻¹ * v * ⁅a, b⁆ = ⁅a, b⁆ * ((s v)⁻¹ * v)
    calc
      _ = (s v)⁻¹ * (v * ⁅a, b⁆ * v⁻¹) * v := by group
      _ = _ := by rw [e]; group
  exact mem_centralizer_iff.mpr fun g hg ↦
    (mem_centralizer_iff.mp (le hg) d (Set.mem_singleton d)).symm

/-- A finite-index subgroup of a finitely generated group of exponent five
has finite abelianization. -/
theorem derived_finite [Group.FG G] (five : Five G) (L : Subgroup G) [L.FiniteIndex] :
    (⁅L, L⁆ : Subgroup G).FiniteIndex := by
  have sur := Group.Abelianization.surjective_of L
  have : Group.FG (Group.Abelianization L) := Group.fg_of_surjective sur
  have : Finite (L ⧸ _root_.commutator L) :=
    CommGroup.finite_of_fg_isMulTorsion (Group.Abelianization L)
      (IsMulTorsion.of_surjective sur ((Residual.torsion_of_five five).subgroup L))
  have fi : (_root_.commutator L).FiniteIndex := finiteIndex_of_finite_quotient
  rw [← map_subtype_commutator, finiteIndex_iff, index_map_subtype]
  exact mul_ne_zero fi.index_ne_zero L.index_ne_zero

/-- The automorphism is the identity on the derived group of a smaller subgroup. -/
theorem fixed_finite [Group.FG G] (five : Five G) (s : G ≃* G)
    (H : Subgroup G) [H.FiniteIndex] (test : ∀ a ∈ H, Commute a (s a)) :
    ∃ U : Subgroup G, U.FiniteIndex ∧ ∀ u ∈ U, s u = u := by
  let L := H ⊓ H.comap s.symm.toMonoidHom
  let C : Subgroup G := ⁅L, L⁆
  have : C.FiniteIndex := derived_finite five L
  let P := H ⊓ C ⊓ C.comap s.toMonoidHom
  have fixed : ⁅P, P⁆ ≤ s.toMonoidHom.eqLocus (MonoidHom.id G) := by
    apply commutator_le.mpr
    intro a ha b hb
    change s ⁅a, b⁆ = ⁅a, b⁆
    rw [map_commutatorElement]
    have diff {v : G} (hv : v ∈ P) : (s v)⁻¹ * v ∈ centralizer (C : Set G) :=
      central s H test L inf_le_left inf_le_right hv.1.1
    have hx : Commute ((s a)⁻¹ * a) b :=
      (show Commute b _ from mem_centralizer_iff.mp (diff ha) b hb.1.2).symm
    have hy : Commute (s a) ((s b)⁻¹ * b) :=
      mem_centralizer_iff.mp (diff hb) (s a) ha.2
    have ex := commutatorElement_mul_left_eq_conj_mul (s a) ((s a)⁻¹ * a) b
    have ey := commutatorElement_mul_right_eq_mul_conj (s a) (s b) ((s b)⁻¹ * b)
    rw [hx.commutator_eq, mul_inv_cancel_left, mul_one, mul_inv_cancel, one_mul] at ex
    rw [hy.commutator_eq, mul_inv_cancel_left, mul_one, mul_inv_cancel_right] at ey
    exact ey.symm.trans ex.symm
  exact ⟨⁅P, P⁆, derived_finite five P, fun _ hg ↦ fixed hg⟩

namespace Ordinary

open Burnside5.Burnside.Free

/-- The right shear in the S5 marking. The archived Free.shear fixes x instead. -/
def rightShear : B ≃* B :=
  (subst (x*y) y).toMulEquiv (subst (x*y⁻¹) y)
    (by apply hom_ext <;> simp [subst]) (by apply hom_ext <;> simp [subst])

theorem on_x : rightShear x = x * y := lift_x five (x*y) y
theorem on_y : rightShear y = y := lift_y five (x*y) y

/-- A finite-index domain of pointwise commutation with the shear forces finiteness. -/
theorem finite_of_commuting (H : Subgroup B) [H.FiniteIndex]
    (test : ∀ a ∈ H, Commute a (rightShear a)) : Finite B := by
  obtain ⟨U, fi, fixed⟩ := fixed_finite five rightShear H test
  let V := U ⊓ U.comap (MulAut.conj x).toMonoidHom
  have cy (v : B) (hv : v ∈ V) : y * v = v * y := by
    have e := fixed (x * v * x⁻¹) hv.2
    rw [map_mul, map_mul, map_inv, fixed v hv.1, on_x] at e
    calc
      _ = x⁻¹ * (x * y * v * (x * y)⁻¹) * (x * y) := by group
      _ = _ := by rw [e]; group
  have centerIndex : (center B).FiniteIndex := by
    apply finiteIndex_of_le (H := V ⊓ V.comap swap.toMonoidHom)
    intro v hv
    have cx : x * v = v * x := by
      apply swap.injective
      rw [map_mul, map_mul, swap_x]
      exact cy _ hv.2
    rw [mem_center_iff]
    intro g
    have gen : g ∈ closure ({x, y} : Set B) := by rw [generated]; exact mem_top _
    induction gen using Subgroup.closure_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact cx
      · rw [Set.mem_singleton_iff.mp ha]
        exact cy _ hv.1
    | one => simp
    | mul a b _ _ ha hb => exact (Commute.mul_left ha hb).eq
    | inv a _ ha => exact (Commute.inv_left ha).eq
  have d := derived_finite five (center B)
  have e : ⁅center B, center B⁆ = (⊥ : Subgroup B) := by
    apply commutator_eq_bot_iff_le_centralizer.mpr
    exact fun a ha ↦ mem_centralizer_iff.mpr fun b _ ↦ mem_center_iff.mp ha b
  rw [e] at d
  exact finiteIndex_bot_iff.mp d

/-- Generator choice, then inverse flag. -/
def read (a : Bool × Bool) : B :=
  let g := if a.1 then y else x
  if a.2 then g⁻¹ else g

def bar (a : Bool × Bool) : Bool × Bool := (a.1, !a.2)

theorem inv_read (a : Bool × Bool) : read (bar a) = (read a)⁻¹ := by
  obtain ⟨i, j⟩ := a
  cases j <;> simp [read, bar]

theorem onto : Function.Surjective (val read) := by
  intro g
  have gen : g ∈ closure ({x, y} : Set B) := by rw [generated]; exact mem_top _
  induction gen using Subgroup.closure_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact ⟨[(false, false)], by simp [val, read]⟩
    · rw [Set.mem_singleton_iff.mp ha]
      exact ⟨[(true, false)], by simp [val, read]⟩
  | one => exact ⟨[], rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p ++ q, app _ _ _⟩
  | inv a _ ha =>
    obtain ⟨p, rfl⟩ := ha
    exact ⟨p.reverse.map bar, eq_inv_of_mul_eq_one_right (by
      rw [← app]
      exact back read bar inv_read p)⟩

/-- The entire criterion on the ordinary quotient by all fifth powers.
The reverse implication makes no assumption on the restricted Burnside quotient. -/
theorem finite_iff_machine :
    Finite B ↔ ∃ (T : Type) (_ : Finite T) (D : DFA (Bool × Bool) T),
      returns D bar ∧ ∀ w ∈ D.accepts, Commute (val read w) (rightShear (val read w)) := by
  constructor
  · intro fin
    let H : Subgroup B := ⊥
    have test : ∀ a ∈ H, Commute a (rightShear a) := by
      intro a ha
      rw [mem_bot.mp ha]
      exact Commute.one_left _
    obtain ⟨T, finT, D, _, ret, good⟩ :=
      (bounded_iff read onto bar inv_read five (fun a ↦ Commute a (rightShear a))
        H.index).mpr ⟨H, inferInstance, le_rfl, test⟩
    exact ⟨T, finT, D, ret, good⟩
  · rintro ⟨T, finT, D, ret, good⟩
    obtain ⟨H, fi, _, law⟩ :=
      (bounded_iff read onto bar inv_read five (fun a ↦ Commute a (rightShear a))
        (Nat.card T)).mp ⟨T, finT, D, le_rfl, ret, good⟩
    exact finite_of_commuting H law

end Ordinary

end BurnsideReturns

#print axioms BurnsideReturns.fixed_finite
#print axioms BurnsideReturns.Ordinary.finite_of_commuting
#print axioms BurnsideReturns.Ordinary.finite_iff_machine
