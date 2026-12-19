-- Burnside5/Core/EdgeCore.lean
import Burnside5.Core.Single
import Burnside5.Core.FC

namespace Burnside5

/-! A cyclic action on the centralizer of the shear translates. -/
namespace Burnside.Edge
open Subgroup
variable {G : Type} [Group G]

def inn (y : G) : G →* G := (MulAut.conj y⁻¹).toMonoidHom
theorem ev (y u : G) : inn y u = cj u y := by
  change MulAut.conj y⁻¹ _ = _
  rw [MulAut.conj_apply,inv_inv,cj]

theorem act (u v w : G) : cj (cj u v) w = cj u (v*w) := by unfold cj; group
theorem same {u v : G} : Commute u v ↔ cj u v = u := by
  rw [Commute,SemiconjBy,cj,mul_assoc,inv_mul_eq_iff_eq_mul]

def C (t s : G) (r : ℤ) := centralizer (Set.range (fun n : ℤ => cj (s * t^r) (t^n)))

variable {t s : G} {r : ℤ} {u : G}
theorem C_iff : u ∈ C t s r ↔ ∀ n : ℤ, Commute u (cj (s*t^r) (t^n)) := by
  rw [C,mem_centralizer_iff]
  constructor
  · intro h n; exact (h _ ⟨n,rfl⟩).symm
  · rintro h _ ⟨n,rfl⟩; exact (h n).symm.eq

theorem shift (hu : u ∈ C t s r) (m : ℤ) : cj u (t^m) ∈ C t s r := by
  apply C_iff.mpr
  intro n
  have e := (C_iff.mp hu (n-m)).map (inn (t^m))
  rw [ev,ev,act,← zpow_add,sub_add_cancel] at e
  exact e

theorem step (hu : u ∈ C t s r) : cj u t ∈ C t s r := by
  simpa only [zpow_one] using shift hu 1

theorem slide (hu : u ∈ C t s r) : cj u s = cj u (t^(-r)) := by
  have e := C_iff.mp hu 0
  rw [zpow_zero,show cj (s*t^r) 1 = s*t^r by simp [cj],same] at e
  conv => rhs; lhs; rw [← e]
  rw [act,zpow_neg,mul_assoc,mul_inv_cancel,mul_one]

theorem acts (t s : G) (r : ℤ) {z : G} (hz : z ∈ closure ({t,s} : Set G)) :
    ∃ k : ℤ, ∀ u ∈ C t s r, cj u z = cj u (t^k) := by
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with h | h
    · subst z; exact ⟨1,fun u _ => by rw [zpow_one]⟩
    · have : z = s := Set.mem_singleton_iff.mp h
      subst z; exact ⟨-r,fun _ hu => slide hu⟩
  | one => exact ⟨0,fun _ _ => by rw [zpow_zero]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨i+j,?_⟩
    intro w hw
    rw [← act,hi w hw,hj _ (shift hw i),act,zpow_add]
  | inv a _ ha =>
    obtain ⟨i,hi⟩ := ha
    refine ⟨-i,?_⟩
    intro w hw
    have e := hi _ (shift hw (-i))
    rw [act w (t^(-i)) (t^i),← zpow_add,neg_add_cancel,zpow_zero,
      show cj w 1 = w by simp [cj]] at e
    exact (show cj w a⁻¹ = cj (cj (cj w (t^(-i))) a) a⁻¹ by rw [e]).trans
      (by rw [act (cj w (t^(-i))),mul_inv_cancel]; simp [cj])

def A (t y : G) (r : ℤ) :=
  C t (cj t y) r ⊓ (centralizer (C t (cj t y) r : Set G)).comap (inn y)

theorem A_iff {t y : G} : u ∈ A t y r ↔
    u ∈ C t (cj t y) r ∧ ∀ v ∈ C t (cj t y) r, Commute v (cj u y) := by
  rw [A,mem_inf,mem_comap,ev,mem_centralizer_iff]
  rfl

theorem stable {t y : G} (hu : u ∈ A t y r) : cj u t ∈ A t y r := by
  let s := cj t y
  obtain ⟨hc,hn⟩ := A_iff.mp hu
  refine A_iff.mpr ⟨step hc,?_⟩
  intro v hv
  have e := (hn _ (shift hv r)).map (inn s)
  have f : cj (cj v (t^r)) s = v := by
    rw [slide (shift hv r),act,← zpow_add,add_neg_cancel,zpow_zero]; simp [cj]
  rw [ev,ev,f,show cj (cj u y) s = cj (cj u t) y by unfold s cj; group] at e
  exact e

theorem diff {x y : G} (hu : u ∈ C (cj x y) (cj (cj x y) y) r)
    (hx : u ∈ closure ({x,cj x y} : Set G)) : cm u (cj x y) ∈ A (cj x y) y r := by
  let t := cj x y
  let s := cj t y
  have hz : cj u y ∈ closure ({t,s} : Set G) := by
    rw [← ev]
    have sub : closure ({x,cj x y} : Set G) ≤ (closure ({t,s} : Set G)).comap (inn y) := by
      apply (closure_le _).mpr
      apply Set.pair_subset_iff.mpr
      change inn y x ∈ closure ({t,s} : Set G) ∧ inn y (cj x y) ∈ closure ({t,s} : Set G)
      rw [ev,ev]
      exact ⟨subset_closure (Set.mem_insert _ _),subset_closure (Set.mem_insert_of_mem _ rfl)⟩
    exact sub hx
  obtain ⟨k,hk⟩ := acts t s r hz
  refine A_iff.mpr ⟨(C t s r).mul_mem ((C t s r).inv_mem hu) (step hu),?_⟩
  intro v hv
  -- Equality of actions gives commutation with a commutator on the translated point.
  have e (w : G) (hw : w ∈ C t s r) :
      cj w ((cj u y)*s) = cj w (s*(cj u y)) := by
    rw [← act,← act,hk w hw,slide (shift hw k),slide hw,hk _ (shift hw _),
      act,act,← zpow_add,← zpow_add,add_comm]
  have hs : s ∈ closure ({t,s} : Set G) := subset_closure (by simp)
  obtain ⟨j,hj⟩ := acts t s r (show (s*cj u y)⁻¹ ∈ closure ({t,s} : Set G) from
    (closure _).inv_mem ((closure _).mul_mem hs hz))
  have mem : cj v ((s*cj u y)⁻¹) ∈ C t s r := by rw [hj v hv]; exact shift hv _
  have g := e _ mem
  rw [act,act,inv_mul_cancel,show cj v 1 = v by simp [cj]] at g
  apply same.mpr
  rw [show cj (cm u (cj x y)) y = (s*cj u y)⁻¹*(cj u y*s) by unfold s t cm cj; group]
  exact g

end Burnside.Edge

end Burnside5
