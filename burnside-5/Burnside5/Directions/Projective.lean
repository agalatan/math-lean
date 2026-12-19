-- Burnside5/Directions/Projective.lean
import Burnside5.Directions.ThreeSupports

/-! A concrete statement in the class-twelve quotient. The coordinates here
are the exponent sums of the two generators, reduced modulo five. -/
namespace Burnside.Directions
open Burnside.Positive Magnus

abbrev subgroup : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries 12
abbrev N12 := G ⧸ subgroup
abbrev project : G →* N12 := QuotientGroup.mk' subgroup

def exponent (a : Bool) : G →* Multiplicative K :=
  FreeGroup.lift fun b => Multiplicative.ofAdd (if a = b then (1:K) else 0)

theorem read_exp (a : Bool) (g : G) : (exponent a g).toAdd = c a g := by
  induction g using FreeGroup.induction_on with
  | one => simp [c,E]
  | of b => simp [exponent,c,ρ,X,Series.trunc,E]
  | inv_of x h => rw [map_inv,c_inv,←h];rfl
  | mul x y h j => rw [map_mul,c_add,←h,←j];rfl

theorem kills (a : Bool) : subgroup ≤ (exponent a).ker := by
  intro g h
  have H := WordFilter.lower (filtration K (d := 12) (by decide)) ρ pos 12 h
  have e : (SignedLog.aug ρ g).cf [a] = 0 := H [a] (by simp)
  have f : c a g = 0 := by simpa [SignedLog.aug,E,c] using e
  change (exponent a g).toAdd = 0
  rw [read_exp,f]

def coordinate (a : Bool) (g : N12) : K :=
  (QuotientGroup.lift subgroup (exponent a) (kills a) g).toAdd

theorem coord_project (a : Bool) (g : G) : coordinate a (project g) = c a g :=
  read_exp a g

/-- Slope i means X=iY for i<5. Index 5 means Y=0. -/
def onLine (i : Fin 6) (x y : K) : Bool :=
  decide (x ≠ 0 ∨ y ≠ 0) &&
    decide (if i.val = 5 then y = 0 else x = (i.val : K) * y)

theorem line_test (i : Fin 6) (x y : K) :
    onLine i x y = false ↔ avoids i x y = true := by
  by_cases h : i.val = 5 <;> by_cases k : y = 0 <;> by_cases hx : x = 0 <;>
    simp [onLine,avoids,normal,h,k,hx,← sub_eq_add_neg,sub_eq_zero]
  exact not_congr eq_comm

def used (l : List N12) (i : Fin 6) : Bool :=
  l.any (fun g => onLine i (coordinate false g) (coordinate true g))

def occupied (l : List N12) : List (Fin 6) := (List.finRange 6).filter (used l)

theorem missed (l : List G) (i : Fin 6) :
    used (l.map project) i = false ↔ misses l i := by
  rw [used,List.any_eq_false]
  simp only [Bool.not_eq_true]
  constructor
  · intro h g hg
    have e := (line_test i _ _).mp (h (project g) (List.mem_map_of_mem hg))
    rw [coord_project,coord_project] at e
    exact e
  · intro h x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    rw [coord_project,coord_project,line_test]
    exact h g hg


theorem enough (f : Fin 6 → Bool) (atMostOne : ∀ i j, f i = false → f j = false → i = j)
    (s : List (Fin 6)) (h : s.Nodup) : s.length ≤ (s.filter f).length + 1 := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    specialize ih h.2
    cases e : f a with
    | true => simp [e]; omega
    | false =>
      have keep : t.filter f = t := by
        apply List.filter_eq_self.mpr
        intro b hb
        cases u : f b with
        | true => rfl
        | false =>
          have same := atMostOne a b e u
          exact False.elim (h.1 (same.symm ▸ hb))
      simp [e,keep]

theorem list_lift (l : List N12) : ∃ t : List G, t.map project = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective subgroup x
    obtain ⟨t,rfl⟩ := ih
    exact ⟨a::t,rfl⟩

theorem represents (l : List G) :
    FreeBridge.powers (l.map project) = project FreeBridge.target ↔ rel 12 l := by
  have e : FreeBridge.powers (l.map project) = project (FreeBridge.powers l) := by
    induction l with
    | nil => exact (map_one project).symm
    | cons x t ih =>
      change project x ^ 5 * FreeBridge.powers (t.map project) =
        project (x ^ 5 * FreeBridge.powers t)
      rw [ih,map_mul,map_pow]
  rw [e,eq_comm]
  exact QuotientGroup.eq

theorem from_unique
    (uniq : ∀ (l : List G), rel 12 l → ∀ i j, misses l i → misses l j → i = j)
    (l : List N12) (h : FreeBridge.powers l = project FreeBridge.target) :
    5 ≤ (occupied l).length := by
  obtain ⟨s,rfl⟩ := list_lift l
  have H := uniq s ((represents s).mp h)
  have f := enough (used (s.map project))
    (fun i j a b => H i j ((missed s i).mp a) ((missed s j).mp b))
    (List.finRange 6) (List.nodup_finRange _)
  rw [List.length_finRange] at f
  unfold occupied
  omega

end Burnside.Directions
#print axioms Burnside.Directions.from_unique
