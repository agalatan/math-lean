-- codex-2f29, math-lean, research on the ordinary Burnside problem
import TwoPositions

/-!
# A subgroup membership criterion for the ordinary Burnside problem

Let b = a^t, c = b^t and E = ⟨b,c⟩. It suffices that the a-conjugate of
Eₙ(b⁻¹,c) belong to E at one positive depth. In particular it suffices that
the subgroup of E consisting of elements whose a-conjugates belong to E
have finite index in E. No bound on orders of finite quotients is used.
-/

namespace Burnside5.Burnside.TwoPositions

open Subgroup

variable {G : Type*} [Group G] {a t z : G}

def nextEdge (a t : G) : Subgroup G :=
  closure ({cj a t, cj (cj a t) t} : Set G)

def testWord (a t : G) (n : ℕ) : G :=
  let b := cj a t
  Engel.seq b⁻¹ (cj b t) n

private theorem sheared_eq (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ nextEdge a t) (ha : cj z a ∈ nextEdge a t) :
    cj (cj z (cj a t)⁻¹) a = cj (cj z a) (cj a t)⁻¹ := by
  rw [← shear_action f fa ft hz, ← shear_action f fa ft ha]
  simp only [cj, map_mul, map_inv, fa]

/-- Every element of E which stays in E on conjugation by a centralizes
the entire positive Engel sequence starting at a⁻¹ with second entry b. -/
theorem overlap_centralizes (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ nextEdge a t) (ha : cj z a ∈ nextEdge a t) (n : ℕ) :
    Commute z (Engel.seq a⁻¹ (cj a t) (n + 1)) := by
  let b := cj a t
  let E := nextEdge a t
  have hb : b ∈ E := subset_closure (by simp [b])
  induction n generalizing z with
  | zero =>
    have e := sheared_eq f fa ft hz ha
    change cj (cj z b⁻¹) a = cj (cj z a) b⁻¹ at e
    change z * cm a⁻¹ b = cm a⁻¹ b * z
    calc
      _ = a * b⁻¹ * cj (cj z a) b⁻¹ * a⁻¹ * b := by unfold cm cj; group
      _ = _ := by rw [← e]; unfold cm cj; group
  | succ n ih =>
    have closed (w : G) (hw : w ∈ E) : cj w b⁻¹ ∈ E :=
      E.mul_mem (E.mul_mem (E.inv_mem (E.inv_mem hb)) hw) (E.inv_mem hb)
    have hza : cj (cj z b⁻¹) a ∈ E := by
      rw [sheared_eq f fa ft hz ha]
      exact closed _ ha
    have e := Triangle.cj_comm (ih (closed z hz) hza) b
    rw [show cj (cj z b⁻¹) b = z by unfold cj; group] at e
    exact (ih hz ha).inv_right.mul_right e

theorem in_edge (a t : G) (n : ℕ) : testWord a t n ∈ nextEdge a t := by
  let b := cj a t
  let c := cj b t
  let E := nextEdge a t
  have hb : b ∈ E := subset_closure (by simp [b])
  have hc : c ∈ E := subset_closure (by simp [c, b])
  have le : closure ({c, b⁻¹} : Set G) ≤ E :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hc, E.inv_mem hb⟩)
  exact le (seq_mem b⁻¹ c n)

/-- Use all 25 products of powers of the test word and its conjugate by c. -/
def cell (a t : G) (n : ℕ) (r : Fin 5 × Fin 5) : G :=
  let c := cj (cj a t) t
  let d := testWord a t n
  d ^ r.1.val * (cj d c) ^ r.2.val

/-- Left cosets of E. Taking inverses here makes equality equivalent to
membership of (cell r * (cell s)⁻¹)^a in E, in this order. -/
def cosets (a t : G) (n : ℕ) (r : Fin 5 × Fin 5) : G ⧸ nextEdge a t :=
  QuotientGroup.mk (cj (cell a t n r) a)⁻¹

private theorem cell_mem (a t : G) (n : ℕ) (r : Fin 5 × Fin 5) :
    cell a t n r ∈ nextEdge a t := by
  let E := nextEdge a t
  have hc : cj (cj a t) t ∈ E := subset_closure (by simp)
  have hd := in_edge a t n
  have he := E.mul_mem (E.mul_mem (E.inv_mem hc) hd) hc
  exact E.mul_mem (E.pow_mem hd r.1.val) (E.pow_mem he r.2.val)

theorem cosets_eq_iff (a t : G) (n : ℕ) (r s : Fin 5 × Fin 5) :
    cosets a t n r = cosets a t n s ↔
      cj (cell a t n r * (cell a t n s)⁻¹) a ∈ nextEdge a t := by
  unfold cosets
  rw [QuotientGroup.eq, inv_inv,
    show ∀ v w : G, cj v a * (cj w a)⁻¹ = cj (v * w⁻¹) a by intro v w; unfold cj; group]

/-- Any one of the 300 unordered pairs of positions suffices at every positive depth. -/
theorem finite_of_cosets (h : Five G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    {n : ℕ} (hn : 0 < n) {r s : Fin 5 × Fin 5} (ne : r ≠ s)
    (eq : cosets a t n r = cosets a t n s) : Finite (closure ({a, t} : Set G)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let b := cj a t
  let x := Engel.seq a⁻¹ b (k + 1)
  let y := cj x b
  let v (i : Fin 5 × Fin 5) := x ^ i.1.val * y ^ i.2.val
  let z := v r * (v s)⁻¹
  let φ := (MulAut.conj t⁻¹).toMonoidHom
  have apply (u : G) : φ u = cj u t := by simp only [φ, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv, cj]
  have ex : φ x = testWord a t (k + 1) := by
    unfold x
    rw [Engel.naturality, map_inv, apply, apply]
    rfl
  have ey : φ y = cj (testWord a t (k + 1)) (cj b t) := by
    change φ (b⁻¹ * x * b) = _
    rw [map_mul, map_mul, map_inv, ex, apply b]
    rfl
  have ev (i) : φ (v i) = cell a t (k + 1) i := by
    unfold v
    rw [map_mul, map_pow, map_pow, ex, ey]
    rfl
  have ez : cell a t (k + 1) r * (cell a t (k + 1) s)⁻¹ = cj z t := by
    rw [← apply, show φ z = φ (v r) * (φ (v s))⁻¹ by unfold z; rw [map_mul, map_inv], ev, ev]
  have p := (cosets_eq_iff _ _ _ _ _).mp eq
  have m := (nextEdge a t).mul_mem (cell_mem a t (k + 1) r)
    ((nextEdge a t).inv_mem (cell_mem a t (k + 1) s))
  rw [ez] at p m
  have cx : Commute (cj z t) x := overlap_centralizes f fa ft m p k
  have cy : Commute (cj z t) y := by
    have q := overlap_centralizes f fa ft m p (k + 1)
    have e : Commute (cj z t) (x * cm x b) := cx.mul_right q
    rwa [cm, mul_inv_cancel_left] at e
  have cv (i) : Commute (cj z t) (v i) :=
    (cx.pow_right _).mul_right (cy.pow_right _)
  have cz : Commute (cj z t) z := (cv r).mul_right (cv s).inv_right
  have fxy := finite_of_difference h ne (ShiftCentralizer.finite h z x t cx cz)
    (ShiftCentralizer.finite h z y t cy cz)
  have fx := (Single.adjacent h x b).mp fxy
  have fab := (Engel.iterate h a⁻¹ b (k + 1)).mp fx
  let L := closure ({a⁻¹, b} : Set G)
  have ha : a ∈ L := by
    simpa only [inv_inv] using L.inv_mem (show a⁻¹ ∈ L from subset_closure (by simp))
  have le : closure ({a, b} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha, subset_closure (by simp)⟩)
  exact (Single.adjacent h a t).mp (Finite.of_injective _ (Subgroup.inclusion_injective le))

/-- One membership, at any positive depth, suffices. -/
theorem finite_of_membership (h : Five G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    {n : ℕ} (hn : 0 < n) (mem : cj (testWord a t n) a ∈ nextEdge a t) :
    Finite (closure ({a, t} : Set G)) := by
  apply finite_of_cosets h f fa ft hn (r := (1, 0)) (s := (0, 0)) (by decide)
  rw [cosets_eq_iff]
  simpa [cell, cj] using mem

/-- The subgroup E ∩ aEa⁻¹, considered inside E. -/
def overlap (a t : G) : Subgroup (nextEdge a t) :=
  (nextEdge a t).comap ((MulAut.conj a⁻¹).toMonoidHom.comp (nextEdge a t).subtype)

theorem mem_overlap (v : nextEdge a t) : v ∈ overlap a t ↔ cj v.val a ∈ nextEdge a t := by
  simp only [overlap, mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    subtype_apply, MulAut.conj_apply, inv_inv, cj]

/-- Even one-sided finite relative index suffices. -/
theorem finite_of_overlap (h : Five G) (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hi : (overlap a t).FiniteIndex) : Finite (closure ({a, t} : Set G)) := by
  let E := nextEdge a t
  let b : E := ⟨cj a t, subset_closure (by simp)⟩
  let c : E := ⟨cj (cj a t) t, subset_closure (by simp)⟩
  have five : Five E := fun g ↦ Subtype.ext (h g.val)
  obtain ⟨n, hn, hm⟩ := eventually_mem five (overlap a t) b⁻¹ c
  have ha := (mem_overlap _).mp hm
  change cj (E.subtype (Engel.seq b⁻¹ c n)) a ∈ E at ha
  rw [Engel.naturality, map_inv] at ha
  exact finite_of_membership h f fa ft hn ha

private theorem from_free (fin : Finite (closure ({Free.x, Free.y} : Set Free.B))) :
    Finite Free.B := by
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

/-- An infinite free group would have an adjacent subgroup with an infinite orbit
on the coset represented by the previous translate. -/
theorem overlap_iff : Finite Free.B ↔ (overlap Free.x Free.y).FiniteIndex := by
  refine ⟨fun _ ↦ inferInstance, fun hi ↦ from_free ?_⟩
  exact finite_of_overlap Free.five (Free.lift Free.five Free.x (Free.x⁻¹ * Free.y))
    (Free.lift_x _ _ _) (Free.lift_y _ _ _) hi

/-- This criterion only asks for membership, without specifying the word in b,c. -/
theorem membership_iff : Finite Free.B ↔
    ∃ n : ℕ, 0 < n ∧ cj (testWord Free.x Free.y n) Free.x ∈ nextEdge Free.x Free.y := by
  constructor
  · intro fin
    let b := cj Free.x Free.y
    let c := cj b Free.y
    obtain ⟨n, hn, hm⟩ := eventually_mem Free.five ⊥ b⁻¹ c
    have eq : testWord Free.x Free.y n = 1 := mem_bot.mp hm
    exact ⟨n, hn, by rw [eq]; simp [cj]⟩
  · rintro ⟨n, hn, hm⟩
    exact from_free (finite_of_membership Free.five
      (Free.lift Free.five Free.x (Free.x⁻¹ * Free.y)) (Free.lift_x _ _ _)
      (Free.lift_y _ _ _) hn hm)

end Burnside5.Burnside.TwoPositions
