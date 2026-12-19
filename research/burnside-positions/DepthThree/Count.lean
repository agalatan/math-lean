-- codex-2f29. Three disjoint lines, each carrying at least two roots.
import Moments
namespace Burnside5.Burnside.Cover
open InnerMatches

def direction (w : F) : Option K := if ey w = 0 then none else some (-(ex w) / ey w)
def amplitude (w : F) : K := if ey w = 0 then ex w else ey w
def part (d : Option K) (w : F) := if direction w = d then amplitude w else 0
def count (f : F → K) (L : List F) := (L.map (fun w => if f w = 0 then (0:ℕ) else 1)).sum

private theorem plus (f g : F → K) (L : List F) :
    (L.map (fun w => f w + g w)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons w t ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ac_rfl

private theorem all_zero (z : Bool) (j : Fin 2) (L : List F)
    (eq : third x y j.val = fifths L) : (L.map (val z)).sum = 0 := by
  have e : contribution (cond z 0 1) (cond z 1 0) z = val z := by
    funext w
    cases z <;> simp [contribution,lin,val] <;> exact Eq.symm
  rw [← e]
  exact off_zero _ _ _ j L eq

private theorem split_part (d : Option K) :
    ∃ (a b : K) (z : Bool), (fun w => part d w + contribution a b z w) = val z := by
  cases d with
  | none =>
    refine ⟨0,1,false,?_⟩
    funext w
    simp only [part,direction,amplitude,contribution,lin,val,Bool.cond_false,zero_mul,zero_add,one_mul]
    by_cases h : ey w = 0 <;> simp [h]
  | some k =>
    refine ⟨1,k,true,?_⟩
    funext w
    simp only [part,direction,amplitude,contribution,lin,val,Bool.cond_true,one_mul]
    by_cases h : ey w = 0
    · simp [h]
    have e : -ex w / ey w = k ↔ ex w + k*ey w = 0 := by
      rw [div_eq_iff h]
      constructor <;> intro t <;> linear_combination -t
    by_cases g : ex w + k*ey w = 0 <;> simp [h,e,g]

theorem part_zero (d : Option K) (j : Fin 2) (L : List F)
    (eq : third x y j.val = fifths L) : (L.map (part d)).sum = 0 := by
  obtain ⟨a,b,z,h⟩ := split_part d
  have e := all_zero z j L eq
  rw [← h,plus,off_zero a b z j L eq,add_zero] at e
  exact e

private theorem count_bound (f : F → K) (L : List F) (w : F) (hw : w ∈ L) (hn : f w ≠ 0) :
    1 ≤ count f L ∧ (count f L = 1 → (L.map f).sum = f w) := by
  have empty (t : List F) (ht : count f t = 0) : (t.map f).sum = 0 := by
    induction t with
    | nil => rfl
    | cons b s ih =>
      simp only [count,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at ht
      have h : f b = 0 := by by_contra hb; simp [hb] at ht
      simp [h,ih ht.2]
  induction L with
  | nil => simp at hw
  | cons a t ih =>
    change 1 ≤ (if f a = 0 then 0 else 1) + count f t ∧
      ((if f a = 0 then 0 else 1) + count f t = 1 → f a + (t.map f).sum = f w)
    rcases List.mem_cons.mp hw with rfl|e
    · rw [ite_eq_right hn]
      exact ⟨by omega,fun he => by rw [empty t (by omega),add_zero]⟩
    obtain ⟨p,q⟩ := ih e
    by_cases ha : f a = 0
    · rw [ite_eq_left ha,ha,zero_add,zero_add]; exact ⟨p,q⟩
    rw [ite_eq_right ha]
    exact ⟨by omega,fun he => by omega⟩

theorem two_per_direction (j : Fin 2) (L : List F) (eq : third x y j.val = fifths L)
    {w : F} (h : w ∈ L) (hn : amplitude w ≠ 0) : 2 ≤ count (part (direction w)) L := by
  have n : part (direction w) w ≠ 0 := by simpa [part] using hn
  obtain ⟨p,q⟩ := count_bound _ L w h n
  by_contra! hlt
  exact n ((q (by omega)).symm.trans (part_zero _ j L eq))

#print axioms part_zero
#print axioms two_per_direction
end Burnside5.Burnside.Cover
