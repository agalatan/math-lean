-- group-betti/GroupBetti/LODetect.lean
import GroupBetti.LOBase
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic

/-! # Reduction of real cocycles modulo prime powers

A cocycle on a marked finite model has only finitely many generator
coordinates. All values lie in their integral span. One integral basis
coordinate followed by reduction modulo a prime power suffices to detect
any prescribed nonzero value.
-/
namespace GroupBetti.MW.LO

theorem detect {l : ℕ} (hp : l.Prime) (A : AddSubgroup ℝ) (ha : A.FG)
    {u : A} (hu : u ≠ 0) : ∃ k : ℕ, ∃ f : A →+ ZMod (l^k), f u ≠ 0 := by
  let : AddGroup.FG A := (AddGroup.fg_iff_addSubgroup_fg A).mpr ha
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  let B := Module.Free.chooseBasis ℤ A
  have hn : ∃ i, (B.coord i) u ≠ 0 := by
    by_contra! h
    apply hu
    apply B.ext_elem
    intro i
    simpa [Module.Basis.coord_apply] using h i
  obtain ⟨i,hi⟩ := hn
  let m := B.coord i u
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt m.natAbs hp.one_lt
  let f := (Int.castRingHom (ZMod (l^k))).toAddMonoidHom.comp (B.coord i).toAddMonoidHom
  refine ⟨k,f,fun he => ?_⟩
  have hd : (↑(l^k : ℕ) : ℤ) ∣ m :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd m (l^k)).mp he
  have hd' : l^k ∣ m.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact hk.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hd')

theorem coc_fg {Q : Type} [Group Q] [Finite Q] {φ : F →* Q} {c : F → BP.H Q}
    (hc : Coc φ c) : ∃ A : AddSubgroup ℝ, A.FG ∧ ∀ u x, c u x ∈ A := by
  let d (p : Bool × Q) := c (FreeGroup.of p.1) p.2
  let A := AddSubgroup.closure (Set.range d)
  refine ⟨A, (AddSubgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range d⟩, ?_⟩
  have h1 (x : Q) : c 1 x = 0 := by
    have h := hc 1 1 x
    simpa using h
  intro u
  induction u using FreeGroup.induction_on with
  | one => intro x; rw [h1]; exact A.zero_mem
  | of i => intro x; exact AddSubgroup.subset_closure ⟨(i,x),rfl⟩
  | inv_of i ih =>
    intro x
    have h := hc (FreeGroup.of i)⁻¹ (FreeGroup.of i) x
    rw [inv_mul_cancel,h1] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact A.neg_mem (ih _)
  | mul u v hu hv =>
    intro x
    rw [hc]
    exact A.add_mem (hu _) (hv _)

end GroupBetti.MW.LO
