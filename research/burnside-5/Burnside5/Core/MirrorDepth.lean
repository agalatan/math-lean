-- Burnside5/Core/MirrorDepth.lean
import Burnside5.Core.MirrorNorm

namespace Burnside5

/-! Control of the transformed word by the fourth Engel word. -/
namespace Burnside.Mirror
open Subgroup
variable {G : Type*} [Group G]

abbrev LCS (G : Type*) [Group G] (i : ℕ) := (⊤ : Subgroup G).lowerCentralSeries i

def Follows (n : ℕ) (u v : G) : Prop :=
  ∀ N : Subgroup G, N.Normal → LCS G (n+1) ≤ N → v ∈ N → u ∈ N

private theorem comm_mod {a b : G} {N : Subgroup G} [N.Normal] :
    cm a b ∈ N ↔ Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := by
  rw [← Triangle.cm_one_iff,← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' N (cm a b) = 1 ↔ _
  simp only [cm,cj,map_mul,map_inv]

theorem M_normal (h : Five G) {a b : G} {N : Subgroup G} [hn : N.Normal]
    (e : cm a b ∈ N) : M a b ∈ N := by
  apply (QuotientGroup.eq_one_iff _).mp
  let f := QuotientGroup.mk' N
  change f (M a b) = 1
  have hf := Residual.five_of_surjective h f (QuotientGroup.mk'_surjective N)
  have he := M_vanish hf (comm_mod.mp e)
  simpa only [M,z,root,map_inv,map_mul,map_pow,f] using he

theorem D_normal {a b : G} {N : Subgroup G} [hn : N.Normal]
    (e : cm a b ∈ N) : D a b ∈ N := by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' N (D a b) = 1
  have he := D_vanish (comm_mod.mp e)
  simpa only [D,cj,map_inv,map_mul] using he

/-- Propagate membership of an element in the image of a cyclic normal
    closure on one lower central factor to the next factor. -/
theorem Follows.bracket {i : ℕ} {u v : G}
    (hu : Follows i u v) (hv : Depth.At i v) (b : G) :
    Follows (i+1) (cm u b) (cm v b) := by
  intro N hn hl he
  let f := QuotientGroup.mk' N
  let C := (centralizer ({f b} : Set (G ⧸ N))).comap f
  have test (w : G) : w ∈ C ↔ cm w b ∈ N := by
    rw [comm_mod]
    exact mem_centralizer_singleton_iff
  have hi : LCS G (i+1) ≤ C := by
    intro w hw
    apply (test _).mpr
    exact hl (Depth.cm_mem (i:=i+1) (j:=0) hw (Depth.at_zero _))
  let A := LCS G i ⊓ C
  have ha : A.Normal := by
    constructor
    intro n h g
    refine ⟨Subgroup.Normal.conj_mem _ h.1 _,?_⟩
    have d : cm n g⁻¹ ∈ C := hi (Depth.cm_mem (i:=i) (j:=0) h.1 (Depth.at_zero _))
    have l := C.mul_mem h.2 d
    rwa [cm,mul_inv_cancel_left,cj,inv_inv] at l
  have ha' : LCS G (i+1) ≤ A := le_inf
    ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ i)) hi
  exact (test _).mp (hu A ha ha' ⟨hv,(test _).mpr he⟩).2

theorem E_depth (x y : G) (n : ℕ) : Depth.At n (Engel.seq x y n) := by
  induction n with
  | zero => exact Depth.at_zero _
  | succ n ih =>
    have e := ih.bracket (Depth.at_zero y)
    simp only [Nat.add_zero] at e
    rw [Engel.seq]
    exact e

theorem P_follows (h : Five G) (x y : G) : Follows 2 (P x y) (Engel.seq y⁻¹ (T x y) 2) := by
  intro N hn _ he
  apply M_normal h
  have rel : Engel.seq y⁻¹ (T x y) 1 = x⁻¹ * T x y := by
    simp only [Engel.seq,cm,T,cj]
    group
  rw [Engel.seq,rel] at he
  let f := QuotientGroup.mk' N
  have hc : Commute (f (x⁻¹ * T x y)) (f (T x y)) := comm_mod.mp he
  have d := hc.mul_left (Commute.refl (f (T x y))).inv_left
  apply comm_mod.mpr
  simpa only [map_mul,map_inv,mul_inv_cancel_right,inv_inv,f] using d.inv_left

theorem Q_follows (h : Five G) (x y : G) : Follows 3 (Q x y) (Engel.seq y⁻¹ (T x y) 3) := by
  intro N hn hl he
  exact D_normal ((P_follows h x y).bracket (E_depth ..) (T x y) N hn hl he)

theorem W_follows (h : Five G) (x y : G) : Follows 4 (W x y) (Engel.seq y⁻¹ (T x y) 4) := by
  intro N hn hl he
  exact M_normal h ((Q_follows h x y).bracket (E_depth ..) (T x y) N hn hl he)

end Burnside.Mirror

end Burnside5
