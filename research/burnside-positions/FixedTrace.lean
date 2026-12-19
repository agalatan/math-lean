-- codex-2f29, a common value of the four nonzero shear traces.
import Mathlib.Algebra.Ring.Aut
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel

namespace Burnside5.Burnside.FixedTrace

variable {R : Type*} [Ring R]

def tr (s : R ≃+* R) (a : R) : R :=
  a + s a + s (s a) + s (s (s a)) + s (s (s (s a)))

theorem invariant {y : R ≃+* R} (five : ∀ a, y (y (y (y (y a)))) = a) (a : R) :
    y (tr y a) = tr y a := by
  simp only [tr, map_add, five]
  ac_rfl

theorem commute_tr (s y : R ≃+* R) (comm : ∀ a, s (y a) = y (s a)) (a : R) :
    s (tr y a) = tr y (s a) := by
  simp only [tr, map_add, comm]

theorem fixed_right (s y : R ≃+* R) (a b : R) (hb : y b = b)
    (hs : s a = a) (hsb : s b = b) :
    tr y (a*b) = tr y a * b ∧ s (a*b) = a*b := by
  simp only [tr, map_mul, hb, hs, hsb, add_mul, and_self]

theorem same_four (s y : R ≃+* R) (comm : ∀ a, s (y a) = y (s a))
    (five : ∀ a, y (y (y (y (y a)))) = a) {a : R} (hs : s a = a) :
    tr (y.trans s) a = tr y a ∧
    tr ((y.trans y).trans s) a = tr y a ∧
    tr (((y.trans y).trans y).trans s) a = tr y a ∧
    tr ((((y.trans y).trans y).trans y).trans s) a = tr y a := by
  simp only [tr, RingEquiv.trans_apply, comm, hs, five]
  repeat' first | constructor | ac_rfl

theorem plane (s y : R ≃+* R) (comm : ∀ a, s (y a) = y (s a))
    (five : ∀ a, y (y (y (y (y a)))) = a) (a : R) :
    tr (y.trans s) (tr y a) = tr s (tr y a) := by
  have inv := invariant five a
  have rev : ∀ z, y (s z) = s (y z) := fun z => (comm z).symm
  unfold tr at *
  simp only [RingEquiv.trans_apply, rev, inv]

theorem no_inverse {d : R} (bad : ¬∃ b : R, b * (1-d) = 1) (e : R) :
    ¬∃ b : R, b * (1-(d+e-e*d)) = 1 := by
  rintro ⟨b,hb⟩
  apply bad
  refine ⟨b*(1-e), ?_⟩
  rw [mul_assoc, show (1-e)*(1-d)=1-(d+e-e*d) by noncomm_ring]
  exact hb


theorem equal_plane (s y : R ≃+* R) (comm : ∀ a, s (y a) = y (s a))
    (five : ∀ a, y (y (y (y (y a)))) = a) (a : R) :
    let b := tr y a
    tr (y.trans s) b = tr s b ∧
    tr ((y.trans y).trans s) b = tr s b ∧
    tr (((y.trans y).trans y).trans s) b = tr s b ∧
    tr ((((y.trans y).trans y).trans y).trans s) b = tr s b := by
  have inv := invariant five a
  have rev : ∀ z, y (s z) = s (y z) := fun z => (comm z).symm
  dsimp only
  unfold tr at *
  simp only [RingEquiv.trans_apply, rev, inv, and_self]

theorem exchange (s y : R ≃+* R) (comm : ∀ a, s (y a) = y (s a)) (a : R) :
    tr s (tr y a) = tr y (tr s a) := by
  simp only [tr, map_add, comm]
  ac_rfl

theorem fixed_output (s y : R ≃+* R) (comm : ∀ a, s (y a) = y (s a))
    (five : ∀ a, y (y (y (y (y a)))) = a) {c : R} (hc : s c = c) :
    s (tr y c) = tr y c ∧ y (tr y c) = tr y c :=
  ⟨(commute_tr s y comm c).trans (congrArg (tr y) hc), invariant five c⟩

variable [StarRing R]

theorem symmetric_defect {s y : R ≃+* R} (comm : ∀ a, s (y a) = y (s a))
    (five : ∀ a, y (y (y (y (y a)))) = a)
    (ss : ∀ a, s (star a) = star (s a)) (ys : ∀ a, y (star a) = star (y a))
    {c : R} (hc : s c = c) (bad : ¬∃ b : R, b * (1-tr y c) = 1) :
    ∃ r : R, s r = r ∧ star (tr y r) = tr y r ∧ ¬∃ b : R, b * (1-tr y r) = 1 := by
  obtain ⟨u,v⟩ := fixed_output s y comm five hc
  have ts : tr y (star c) = star (tr y c) := by
    simp only [tr,ys,star_add]
  have prod := (fixed_right s y (star c) (tr y c) v (by rw [ss, hc]) u).1
  have eq : tr y (c + star c - star c * tr y c) =
      tr y c + star (tr y c) - star (tr y c) * tr y c := by
    rw [← ts, ← prod]
    simp only [tr,map_sub,map_add]
    abel
  refine ⟨c + star c - star c * tr y c, ?_, ?_, ?_⟩
  · exact show s (c + star c - star c * tr y c) = c + star c - star c * tr y c by
      rw [map_sub,map_add,map_mul,u,ss,hc]
  · rw [eq,star_sub,star_add,star_mul,star_star,add_comm]
  · rw [eq]
    exact no_inverse bad _

end Burnside5.Burnside.FixedTrace
