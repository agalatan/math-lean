-- codex-2f29. Binary substitution, its values and a finite-pair test at every scale.
import Burnside5.Core.EngelCriterion

namespace Burnside5.Burnside.Morse
open Subgroup Free

def expand (w : List Bool) := w.flatMap fun i => [i,!i]

def grow (w : List Bool) : ℕ → List Bool
  | 0 => w
  | n+1 => expand (grow w n)

abbrev word := grow [false]

variable {G : Type*} [Group G]

def stage (a b : G) : ℕ → G × G
  | 0 => (a,b)
  | n+1 => let (c,d) := stage a b n; (c*d,d*c)

def ev (a b : G) (w : List Bool) := (w.map fun i => if i then b else a).prod

theorem cat (a b : G) (u v : List Bool) :
    ev a b (u++v) = ev a b u * ev a b v := by simp [ev]

theorem expand_ev (a b : G) (w : List Bool) :
    ev a b (expand w) = ev (a*b) (b*a) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change ev a b ([i,!i] ++ expand w) = _
    rw [cat,ih]
    cases i <;> simp [ev]

theorem step (a b : G) (n : ℕ) :
    stage a b (n+1) = stage (a*b) (b*a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stage,ih]; rfl

theorem read (a b : G) (w : List Bool) (n : ℕ) :
    ev a b (grow w n) = ev (stage a b n).1 (stage a b n).2 w := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [grow,expand_ev,ih,step]

abbrev Small (a b : G) := Finite (closure ({a,b} : Set G))

theorem back (h : Five G) {a b : G} (f : Small (a*b) (b*a)) : Small a b := by
  have e : cj (a*b) a = b*a := by simp [cj]
  rw [← e] at f
  have := (Single.adjacent h (a*b) a).mp f
  let L := closure ({a*b,a} : Set G)
  have c : a*b ∈ L := subset_closure (by simp)
  have d : a ∈ L := subset_closure (by simp)
  have sub : closure ({a,b} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨d,by simpa using L.mul_mem (L.inv_mem d) c⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective sub)

theorem descend (h : Five G) {a b : G} (n : ℕ)
    (f : Small (stage a b n).1 (stage a b n).2) : Small a b := by
  induction n with
  | zero => exact f
  | succ n ih => exact ih (back h f)

private theorem comm (h : Five G) {a b : G} (e : Commute a b) : Small a b := by
  apply Fibonacci.finite_pair h
  rw [cj, mul_assoc, e.eq, inv_mul_cancel_left]

/-- The first five tiles in the fixed point. -/
def test (a b : G) := a*b*b*a*b

theorem five_tiles (h : Five G) {a b : G} (e : test a b = 1) : a = b := by
  let s := a*b*b
  have w : s^2 = b := by
    change test a b = 1 at e
    calc
      _ = test a b * b := by unfold s test; rw [sq]; simp only [mul_assoc]
      _ = b := by rw [e,one_mul]
  have z : a * (b*b) = b * (b*b) := by
    rw [← mul_assoc]
    change s = b * (b*b)
    rw [← w, ← pow_add, ← pow_add, show 2+(2+2)=(5:ℕ)+1 by decide, pow_succ, h, one_mul]
  exact mul_right_cancel z

theorem finite_at (h : Five G) {a b : G} (n : ℕ)
    (e : test (stage a b n).1 (stage a b n).2 = 1) : Small a b := by
  apply descend h n
  apply comm h
  rw [five_tiles h e]

theorem at_free (h : Small x y) : Finite B := by
  unfold Small at h
  rw [generated] at h
  exact Finite.of_surjective (⊤ : Subgroup B).subtype fun z => ⟨⟨z,mem_top z⟩,rfl⟩

#print axioms cat
#print axioms expand_ev
#print axioms step
#print axioms read
#print axioms back
#print axioms descend
#print axioms five_tiles
#print axioms finite_at
#print axioms at_free
end Burnside5.Burnside.Morse
