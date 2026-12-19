-- Burnside5/Directions/Assemble.lean
import Burnside5.Directions.ThreeSupports
namespace Burnside.BoundaryReduction
open Magnus
namespace Connection
variable {H : Type}
structure Presentation (D : Data H) (Z : H) where
  lift : H → G
  x : ∀ g, D.x g = vector 12 (lift g) false
  y : ∀ g, D.y g = vector 12 (lift g) true
  law : ∀ l, D.value l = Z → rel 12 (l.map lift)

variable {D : Data H} {Z : H}
def idx (p : Fin 5) : Fin 6 := ⟨p.val, by omega⟩
theorem linear (b : Bool) (g : G) : Positive.c b g = vector 12 g b := by
  simp [Positive.c,vector,SignedLog.aug,E,Positive.ρ]

theorem missing (P : Presentation D Z) (l : List H) (m : Fin 5)
    (exc : ∀ s ∈ D.profile l, s.slope ≠ m) : Positive.misses (l.map P.lift) (idx m) := by
  intro g h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  rw [linear,linear,← P.x,← P.y]
  cases e : D.site v with
  | none =>
    rw [(D.none_iff v).mp e]
    exact (by decide +kernel : ∀ x p : Fin 5, Positive.avoids (idx p) x 0 = true) _ _
  | some s =>
    have u : D.y v ≠ 0 := by
      intro q
      rw [(D.none_iff v).mpr q] at e
      contradiction
    have ne := exc s (List.mem_filterMap.mpr ⟨v,hv,e⟩)
    rw [D.slope_eq v s e]
    exact (by decide +kernel : ∀ p y m : Fin 5, y ≠ 0 → p ≠ m →
      Positive.avoids (idx m) (p*y) y = true) _ _ _ u ne

theorem noH (P : Presentation D Z) (l : List H) (h : D.nH l = 0) :
    Positive.misses (l.map P.lift) 5 := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  rw [linear,linear,← P.x,← P.y]
  have z : ¬ D.isH v = true := by
    intro q
    have t : 0 < (l.filter D.isH).length :=
      List.length_pos_iff_exists_mem.mpr ⟨v,List.mem_filter.mpr ⟨hv,q⟩⟩
    rw [← List.countP_eq_length_filter] at t
    exact (Nat.ne_of_gt t) h
  simp only [Data.isH,decide_eq_true_eq] at z
  by_cases k : D.y v = 0
  · have h0 : D.x v = 0 := by by_contra e; exact z ⟨k,e⟩
    rw [k,h0]
    decide +kernel
  · have t (x y : Positive.K) (ny : y ≠ 0) : Positive.avoids 5 x y = true := by
      simp [Positive.avoids,show Positive.normal 5 = (0,1) by rfl,ny]
    exact t _ _ k

set_option maxHeartbeats 1600000 in
theorem degree_twelve (P : Presentation D Z) (p : Fin 3 → Positive.Weights)
    (ok : Positive.Certificates p) : DegreeTwelve D Z := by
  have uniq (l : List H) (hz : D.value l = Z) :=
    Positive.five_directions p ok _ (P.law l hz)
  constructor
  · intro l hz j t
    have e := uniq l hz _ _ (missing P l (2-j) (fun s hs =>
      (by decide : ∀ x j : Fin 5, x+j=1 ∨ x+j=4 ∨ x+j=0 → x ≠ 2-j) _ _ (t s hs)))
      (missing P l (3-j) (fun s hs =>
      (by decide : ∀ x j : Fin 5, x+j=1 ∨ x+j=4 ∨ x+j=0 → x ≠ 3-j) _ _ (t s hs)))
    exact (by decide : ∀ j : Fin 5, idx (2-j) ≠ idx (3-j)) j e
  · intro l hz j t
    have e := uniq l hz _ _ (missing P l (0-j) (fun s hs =>
      (by decide : ∀ x j : Fin 5, x+j=1 ∨ x+j=4 ∨ x+j=3 → x ≠ 0-j) _ _ (t s hs)))
      (missing P l (2-j) (fun s hs =>
      (by decide : ∀ x j : Fin 5, x+j=1 ∨ x+j=4 ∨ x+j=3 → x ≠ 2-j) _ _ (t s hs)))
    exact (by decide : ∀ j : Fin 5, idx (0-j) ≠ idx (2-j)) j e
  · intro l hz h j t
    have e := uniq l hz _ _ (missing P l (0-j) (fun s hs =>
      (by decide : ∀ x j : Fin 5, x+j ≠ 0 → x ≠ 0-j) _ _ (t s hs))) (noH P l h)
    exact (by decide : ∀ j : Fin 5, idx (0-j) ≠ 5) j e
  · intro l hz
    exact lift_tensor D P.lift (by decide) (by decide) P.x P.y l (P.law l hz)

theorem assembled (P : Presentation D Z) (p : Fin 3 → Positive.Weights)
    (ok : Positive.Certificates p) (F : Frame)
    (plane : PlaneRestrictions D Z F) (elim : Eliminations D Z)
    (l : List H) (h : D.value l = Z) (w : l.length ≤ 24) : Conclusions D l :=
  theorem_two D Z F (degree_twelve P p ok) plane elim l h w
end Connection
end Burnside.BoundaryReduction
#print axioms Burnside.BoundaryReduction.Connection.assembled
