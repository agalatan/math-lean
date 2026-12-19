-- Burnside5/Core/Collect.lean
import Burnside5.Core.HWWData

namespace Burnside5

namespace Burnside.PC
abbrev W := List ℕ
abbrev Rules := ℕ → ℕ → W

variable {G : Type*} [Group G]
def value (g : ℕ → G) (w : W) := (w.map g).prod
def Matches (g : ℕ → G) (r : Rules) : Prop :=
  ∀ a b, b < a → cm (g a) (g b) = value g (r a b)

theorem vcat (g : ℕ → G) (u v : W) : value g (u++v) = value g u * value g v := by
  simp [value]
theorem vcons (g : ℕ → G) (u : ℕ) (v : W) :
    value g (u :: v) = g u * value g v := by simp [value]

def push (i : ℕ) (s : W) : W :=
  match s with
  | a :: b :: c :: d :: rest =>
    if i = a ∧ i = b ∧ i = c ∧ i = d then rest else i :: s
  | _ => i :: s

theorem push_ok (five : Five G) (g : ℕ → G) (i : ℕ) (s : W) :
    value g (push i s).reverse = value g s.reverse * g i := by
  have t (w : W) : value g (i::w).reverse = value g w.reverse * g i := by
    simp [value]
  unfold push
  split
  next a b c d rest =>
    split
    next h =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      simpa only [List.reverse_cons,vcat,show value g [i] = g i by simp [value],
          pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using
        congrArg (value g rest.reverse * ·) (five (g i)).symm
    exact t _
  exact t _

/-- Unfinished computation returns its residual word, so the correctness
proof is independent of every performance bound. -/
def collect (r : Rules) : ℕ → W → W → W
  | 0, l, w => l.reverse ++ w
  | _+1, l, [] => l.reverse
  | n+1, [], i :: u => collect r n [i] u
  | n+1, a::l, i :: u =>
    if i < a then collect r n l (i :: a :: (r a i ++ u))
    else collect r n (push i (a::l)) u

theorem collect_ok {g : ℕ → G} {r : Rules} (five : Five G) (m : Matches g r)
    (n : ℕ) (l w : W) :
    value g (collect r n l w) = value g l.reverse * value g w := by
  induction n generalizing l w with
  | zero => exact vcat _ _ _
  | succ n ih =>
    cases w with
    | nil => simp [collect,value]
    | cons i u =>
      cases l with
      | nil => rw [collect, ih]; simp [value]
      | cons a l =>
        rw [collect]
        split
        next h =>
          rw [ih,vcons,vcons,vcat,← m a i h,List.reverse_cons,vcat,vcons]
          simp only [vcons,show value g [] = 1 by rfl, mul_one,cm,cj]
          group
        rw [ih,push_ok five,vcons,mul_assoc]

def rows : Array (Array W) := (Array.range 35).map fun a =>
  (Array.range 35).map fun b => (table.lookup (a,b)).getD []

def entry (a b : ℕ) : W := ((rows[a]?.getD #[])[b]?).getD []

def pcMul (a b : W) : W := collect entry 2000000 a.reverse b

theorem pcMul_ok {g : ℕ → G} (five : Five G) (m : Matches g entry) (a b : W) :
    value g (pcMul a b) = value g a * value g b := by
  rw [pcMul,collect_ok five m,List.reverse_reverse]

end Burnside.PC

end Burnside5
