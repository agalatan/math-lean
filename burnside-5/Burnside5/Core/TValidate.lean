-- Burnside5/Core/TValidate.lean
import Burnside5.Core.TLocal
import Burnside5.Core.DIndex

namespace Burnside5

/-!
Semantic validation for the square certificates. The numbering of the three
subgroups is 0 for (a,b), 1 for (a,d), and 2 for (a,e). The four square
generators are encoded by even letters 0, 2, 4 and 6 respectively.
-/

namespace Burnside.TC
open Validation Subgroup
variable {G : Type*} [Group G]

def squareMap (a b d e : G) : ℕ → G
  | 0 => a
  | 1 => b
  | 2 => d
  | _ => e

def squareSub (which : ℕ) (a b d e : G) : Subgroup G :=
  match which with
  | 0 => Triangle.D a b d e
  | 1 => Triangle.D a d b e
  | _ => Triangle.D a e b d

namespace Validation

def pairW (u v : Word) : List Word := [commW (commW u v) u, commW (commW u v) v]
def turnW (u v w : Word) : List Word := pairW u v ++ pairW (conjW u v) w
def triW (u v w : Word) : List Word :=
  turnW u v w ++ turnW v w u ++ turnW w u v ++
  turnW v u w ++ turnW u w v ++ turnW w v u

def sqBase : List Word :=
  triW [0] [2] [4] ++ triW [0] [2] [6] ++ triW [0] [4] [6] ++
  triW (conjW [2] [0]) [4] [6] ++ pairW ([2] ++ [0]) ([6] ++ [4]) ++
  pairW ([0] ++ [4]) ([2] ++ conjW [6] (inverse [0]))

def sSubCore (u v w z : Word) : List Word :=
  [u,v,commW u w,commW u z,commW v w,commW v z]

def sSub : ℕ → List Word
  | 0 => sSubCore [0] [2] [4] [6]
  | 1 => sSubCore [0] [4] [2] [6]
  | _ => sSubCore [0] [6] [2] [4]

def Good (f : ℕ → G) (ws : List Word) := ∀ w ∈ ws, eval f w = 1

variable {f : ℕ → G} {u v w : Word}

theorem Good.cat {U V : List Word} (h : Good f U) (k : Good f V) : Good f (U ++ V) :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

theorem good_pair (h : Triangle.Adm (eval f u) (eval f v)) : Good f (pairW u v) := by
  intro t ht
  simp only [pairW,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · simp only [ev_comm]; exact Triangle.cm_one_iff.mpr h.1
  · simp only [ev_comm]; exact Triangle.cm_one_iff.mpr h.2

theorem good_turn (h : Triangle.Tri (eval f u) (eval f v) (eval f w)) :
    Good f (turnW u v w) := by
  exact (good_pair h.uv).cat (good_pair (by rw [ev_conj]; exact h.shift.wu.symm))

theorem good_tri (h : Triangle.Tri (eval f u) (eval f v) (eval f w)) :
    Good f (triW u v w) :=
  (((((good_turn h).cat (good_turn h.rotate)).cat (good_turn h.rotate.rotate)).cat
    (good_turn h.flip)).cat (good_turn h.flip.rotate)).cat (good_turn h.flip.rotate.rotate)

theorem ev_sqBase {a b d e : G} (h : Triangle.Square a b d e) :
    Good (squareMap a b d e) sqBase := by
  have ha : letter (squareMap a b d e) 0 = a := rfl
  have hb : letter (squareMap a b d e) 2 = b := rfl
  have hd : letter (squareMap a b d e) 4 = d := rfl
  have he : letter (squareMap a b d e) 6 = e := rfl
  unfold sqBase
  refine Good.cat (Good.cat (Good.cat (Good.cat (Good.cat
    (good_tri ?_) (good_tri ?_)) (good_tri ?_)) (good_tri ?_)) (good_pair ?_)) (good_pair ?_)
  all_goals simp only [ev_conj,ev_inv,ev_append,ev_single,ha,hb,hd,he]
  · exact h.abd
  · exact h.abe
  · exact h.ade
  · exact h.fde
  · exact h.hor
  · exact h.ver

theorem ev_sSubCore (f : ℕ → G) (u v w z : Word) :
    ∀ t ∈ sSubCore u v w z, eval f t ∈
      Triangle.D (eval f u) (eval f v) (eval f w) (eval f z) := by
  intro t ht
  apply subset_closure
  simp only [sSubCore,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ev_comm]

theorem ev_sSub (which : ℕ) (a b d e : G) :
    ∀ t ∈ sSub which, eval (squareMap a b d e) t ∈ squareSub which a b d e := by
  have ha : letter (squareMap a b d e) 0 = a := rfl
  have hb : letter (squareMap a b d e) 2 = b := rfl
  have hd : letter (squareMap a b d e) 4 = d := rfl
  have he : letter (squareMap a b d e) 6 = e := rfl
  match which with
  | 0 => simpa only [sSub,squareSub,ev_single,ha,hb,hd,he] using ev_sSubCore (squareMap a b d e) [0] [2] [4] [6]
  | 1 => simpa only [sSub,squareSub,ev_single,ha,hb,hd,he] using ev_sSubCore (squareMap a b d e) [0] [4] [2] [6]
  | _+2 => simpa only [sSub,squareSub,ev_single,ha,hb,hd,he] using ev_sSubCore (squareMap a b d e) [0] [6] [2] [4]

end Validation

def squareOK (which : ℕ) (rels : Array Word) (sub : List Word) : Bool :=
  rels.toList.all (allowed (allRels false sqBase)) && sub == sSub which

theorem squareOK_sound {which : ℕ} {rels : Array Word} {sub : List Word}
    (ok : squareOK which rels sub = true) (five : Five G) (a b d e : G)
    (sq : Triangle.Square a b d e) :
    (∀ w ∈ rels, eval (squareMap a b d e) w = 1) ∧
    (∀ w ∈ sub, eval (squareMap a b d e) w ∈ squareSub which a b d e) := by
  simp only [squareOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨h,rfl⟩ := ok
  refine ⟨fun w hw => allowed_sound five _ (ev_sqBase sq) (h w ?_),ev_sSub which a b d e⟩
  simpa using hw

end Burnside.TC

end Burnside5
