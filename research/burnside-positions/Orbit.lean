-- codex-2f29, math-lean, research on the ordinary Burnside problem
import Membership
import Burnside5.Core.FC

/-!
# A free action in the quotient by the FC-centre

Let a,t be the images of the ordinary generators in B(2,5) modulo its FC-centre.
Write b = a^t, c = b^t. An element of ⟨b,c⟩ which commutes with a is trivial.
Thus u ↦ a^u is injective on the entire subgroup ⟨b,c⟩ in this quotient.

The argument also works for a marked group with a single shear endomorphism,
as long as every element with a finite conjugacy class is trivial.
-/

namespace Burnside5.Burnside.TwoPositions

open Subgroup Residual

variable {G : Type} [Group G] {a t z : G}

/-- First centralize a and its neighbor, then use the finite-index core. -/
private theorem adjacent_rigid (h : Five G) (gen : closure ({a, t} : Set G) = ⊤)
    (rig : Recover.Rigid G) (p : Commute z a) (q : Commute z (cj a t)) : z = 1 := by
  obtain ⟨L, _, _, hl⟩ := Triple.central_core h gen p q
  exact rig L z (fun b hb ↦ cm_eq_one_iff.mpr (mem_centralizer_iff.mp hl b hb))

/-- The two-position theorem gives a finite pair. Descending its Engel sequence
keeps us inside the centralizer of a by the shear. -/
theorem trivial_of_shear (h : Five G) (gen : closure ({a, t} : Set G) = ⊤)
    (rig : Recover.Rigid G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ closure ({cj a t, cj (cj a t) t} : Set G))
    (p : Commute z a) : z = 1 := by
  let b := cj a t
  let c := cj b t
  let E := closure ({b, c} : Set G)
  have q := shear_of_map f fa ft hz p
  have pair : Finite (closure ({z, b} : Set G)) := by
    apply finite_of_two h (a := a) (t := t) (i := 0) (j := 1) (by decide) hz
    · simpa [cj] using p
    · simpa only [pow_one] using q
  have le : closure ({z, b⁻¹} : Set G) ≤ closure ({z, b} : Set G) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨subset_closure (by simp), inv_mem (subset_closure (by simp))⟩)
  obtain ⟨n, hn⟩ := engel_of_finite h z b⁻¹
    (Finite.of_injective _ (Subgroup.inclusion_injective le))
  let u (k : ℕ) := Engel.seq z b⁻¹ k
  have ha (k : ℕ) : u k ∈ E ∧ Commute (u k) a := by
    induction k with
    | zero => exact ⟨hz, p⟩
    | succ k ih =>
      have hb : b⁻¹ ∈ E := E.inv_mem (subset_closure (by simp))
      have e := Triangle.cj_comm (shear_of_map f fa ft ih.1 ih.2) b⁻¹
      rw [show cj (cj a b) b⁻¹ = a by unfold cj; group] at e
      exact ⟨E.mul_mem (E.inv_mem ih.1)
        (E.mul_mem (E.mul_mem (E.inv_mem hb) ih.1) hb), ih.2.inv_left.mul_left e⟩
  change u n = 1 at hn
  induction n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    have e : Commute b⁻¹ (u k) := cm_eq_one_iff.mp hn
    exact adjacent_rigid h gen rig (ha k).2 (by simpa only [inv_inv] using e.symm.inv_right)

abbrev Q := Free.B ⧸ FC.radical Free.B

def project : Free.B →* Q := QuotientGroup.mk' _

def first : Q := project Free.x
def shift : Q := project Free.y
def edge : Subgroup Q := closure ({cj first shift, cj (cj first shift) shift} : Set Q)

private theorem qfive : Five Q :=
  five_of_surjective Free.five project (QuotientGroup.mk'_surjective _)

private theorem qgen : closure ({first, shift} : Set Q) = ⊤ :=
  generated_of_surjective Free.generated project (QuotientGroup.mk'_surjective _)

private theorem fgFree : Group.FG Free.B := Group.fg_iff.mpr ⟨_, Free.generated, by simp⟩

private theorem quotient_shear :
    ∃ f : Q →* Q, f first = first ∧ f shift = first⁻¹ * shift := by
  have := fgFree
  let L := closure ({first, first⁻¹ * shift} : Set Q)
  have gen : L = ⊤ := by
    have h₁ : first ∈ L := subset_closure (by simp)
    have h₂ : first⁻¹ * shift ∈ L := subset_closure (by simp)
    have ht : shift ∈ L := by simpa only [mul_inv_cancel_left] using L.mul_mem h₁ h₂
    exact top_of_contains_pair qgen L h₁ ht
  exact FC.pairLifts Free.five (FC.rigid Free.five) Free.free _ _ gen

/-- The centralizer meets the entire next edge trivially. -/
theorem edge_centralizer {u : Q} (hu : u ∈ edge) (p : Commute u first) : u = 1 := by
  have := fgFree
  obtain ⟨f, fa, ft⟩ := quotient_shear
  exact trivial_of_shear qfive qgen (FC.rigid Free.five) f fa ft hu p

/-- All edge elements give different conjugates of the first generator. -/
theorem orbit_injective : Function.Injective (fun v : edge ↦ cj first v.val) := by
  intro u v e
  have he : Commute (u.val * v.val⁻¹) first := by
    change cj first u.val = cj first v.val at e
    change u.val * v.val⁻¹ * first = first * (u.val * v.val⁻¹)
    calc
      _ = u.val * cj first v.val * v.val⁻¹ := by unfold cj; group
      _ = _ := by rw [← e]; unfold cj; group
  exact Subtype.ext (mul_inv_eq_one.mp
    (edge_centralizer (edge.mul_mem u.property (edge.inv_mem v.property)) he))

def originalEdge : Subgroup Free.B :=
  closure ({cj Free.x Free.y, cj (cj Free.x Free.y) Free.y} : Set Free.B)

theorem project_edge : originalEdge.map project = edge := by
  rw [originalEdge, MonoidHom.map_closure, Set.image_pair]
  simp only [edge, first, shift, cj, map_inv, map_mul]

/-- In the ordinary free group a commutator with the first generator has
finite conjugacy class exactly when its input from the next edge does. -/
theorem commutator_fc_iff {z : Free.B} (hz : z ∈ originalEdge) :
    cm Free.x z ∈ FC.radical Free.B ↔ z ∈ FC.radical Free.B := by
  have he : project z ∈ edge := project_edge ▸ mem_map_of_mem project hz
  have eq (w : Free.B) : w ∈ FC.radical Free.B ↔ project w = 1 :=
    (QuotientGroup.eq_one_iff w).symm
  rw [eq, eq]
  have e : project (cm Free.x z) = cm first (project z) := by
    simp only [cm, first, cj, map_inv, map_mul]
  rw [e, cm_eq_one_iff]
  exact ⟨fun p ↦ edge_centralizer he p, fun p ↦ by rw [p, one_mul, mul_one]⟩

/-- A collision modulo the FC-centre is exactly equality of the inputs
modulo that same subgroup. -/
theorem collision_fc_iff {u v : Free.B} (hu : u ∈ originalEdge) (hv : v ∈ originalEdge) :
    project (cj Free.x u) = project (cj Free.x v) ↔ project u = project v := by
  have eu : project u ∈ edge := project_edge ▸ mem_map_of_mem project hu
  have ev : project v ∈ edge := project_edge ▸ mem_map_of_mem project hv
  have nat (w : Free.B) : project (cj Free.x w) = cj first (project w) := by
    simp only [first, cj, map_inv, map_mul]
  rw [nat, nat]
  exact ⟨fun e ↦ congrArg edge.subtype
    (orbit_injective (a₁ := ⟨_, eu⟩) (a₂ := ⟨_, ev⟩) e), fun e ↦ by rw [e]⟩

private theorem trivial_of_finite (fin : Finite Free.B) (w : Q) : w = 1 := by
  have := fgFree
  exact FC.rigid Free.five ⊥ w (by
    intro x hx
    rw [mem_bot.mp hx]
    simp [cm, cj])

/-- For *each* positive depth, a collision modulo the FC-centre forces finiteness.
Conversely, if the original group is finite its FC quotient is trivial at every depth.
No use is made of the rank certificate for either direction. -/
theorem cosets_fc_iff (n : ℕ) (hn : 0 < n) :
    Finite Free.B ↔ ¬ Function.Injective (cosets first shift n) := by
  constructor
  · intro fin inj
    have eq (r s) : cosets first shift n r = cosets first shift n s := by
      apply (cosets_eq_iff _ _ _ _ _).mpr
      rw [trivial_of_finite fin (cj _ _)]
      exact one_mem _
    exact (by decide : ((0, 0) : Fin 5 × Fin 5) ≠ (1, 0)) (inj (eq _ _))
  · intro fail
    obtain ⟨f, fa, ft⟩ := quotient_shear
    have := fgFree
    apply FC.finite_of_trivial
    by_contra nontriv
    apply fail
    intro r s e
    by_contra ne
    have fin := finite_of_cosets qfive f fa ft hn ne e
    rw [qgen] at fin
    have : Finite Q := Finite.of_surjective (⊤ : Subgroup Q).subtype
      (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)
    exact nontriv fun z ↦ FC.rigid Free.five ⊥ z (by
      intro x hx
      rw [mem_bot.mp hx]
      simp [cm, cj])

/-- Any chosen positive depth suffices if the membership is taken modulo the
FC-centre. Depth four gives an explicit subgroup test with no compiler fact. -/
theorem membership_fc_iff (n : ℕ) (hn : 0 < n) :
    Finite Free.B ↔ project (cj (testWord Free.x Free.y n) Free.x) ∈ edge := by
  constructor
  · intro fin
    rw [trivial_of_finite fin (project _)]
    exact one_mem _
  · intro he
    apply (cosets_fc_iff n hn).mpr
    intro inj
    have eq : cosets first shift n (1, 0) = cosets first shift n (0, 0) := by
      apply (cosets_eq_iff _ _ _ _ _).mpr
      simpa [cell, first, shift, edge, nextEdge, testWord, cj, Engel.naturality] using he
    exact (by decide : ((1, 0) : Fin 5 × Fin 5) ≠ (0, 0)) (inj eq)

end Burnside5.Burnside.TwoPositions
