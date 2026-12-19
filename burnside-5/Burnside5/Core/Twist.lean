-- Burnside5/Core/Twist.lean
import Burnside5.Core.Collect
import Burnside5.Core.Residual

namespace Burnside5

namespace Burnside.PC
open Subgroup
variable {G : Type*} [Group G]

def key (a b : ℕ) := if a ≤ 34 then a*35+b else 0

def discrepancy (g : ℕ → G) (t : ℕ) : G :=
  let a := t / 35
  let b := t % 35
  if b < a then (value g (entry a b))⁻¹ * cm (g a) (g b) else 1

theorem discrepancy_zero (g : ℕ → G) : discrepancy g 0 = 1 := by rfl

theorem discrepancy_central {g : ℕ → G}
    (c : ∀ a b, b < a → (value g (entry a b))⁻¹ * cm (g a) (g b) ∈ center G)
    (t : ℕ) : discrepancy g t ∈ center G := by
  simp only [discrepancy]
  split
  · exact c _ _ ‹_›
  · exact one_mem _

theorem entry_above (a b : ℕ) (h : 34 < a) : entry a b = [] := by
  have hn : rows.size ≤ a := le_trans (show rows.size ≤ 35 by simp [rows]) h
  simp [entry, Array.getElem?_eq_none hn]

theorem discrepancy_eq {g : ℕ → G} (extra : ∀ i, 34 < i → g i = 1)
    (a b : ℕ) (h : b < a) :
    cm (g a) (g b) = value g (entry a b) * discrepancy g (key a b) := by
  by_cases u : a ≤ 34
  · have u₁ : (a*35+b)/35 = a := by omega
    have u₂ : (a*35+b)%35 = b := by omega
    simp [key,u,discrepancy,u₁,u₂,h]
  · have h' := Nat.lt_of_not_ge u
    rw [key,ite_eq_right u,discrepancy_zero,entry_above a b h',extra a h']
    simp [cm,cj,value]


def twisted : ℕ → W → W → W → W × W
  | 0, l, w, t => (l.reverse ++ w,t)
  | _+1, l, [], t => (l.reverse,t)
  | n+1, [], i::u, t => twisted n [i] u t
  | n+1, a::l, i::u, t =>
    if i < a then twisted n l (i :: a :: (entry a i ++ u)) (key a i :: t)
    else twisted n (push i (a::l)) u t

def eval2 (g e : ℕ → G) (p : W × W) := value g p.1 * value e p.2

structure Correct (g e : ℕ → G) : Prop where
  five : Five G
  central : ∀ t, e t ∈ center G
  rel : ∀ a b, b < a → cm (g a) (g b) = value g (entry a b) * e (key a b)

variable {g e : ℕ → G}

theorem Correct.swap (h : Correct g e) {a b : ℕ} (u : b < a) (w : W) :
    value g (b::a::(entry a b ++ w)) * e (key a b) = value g (a::b::w) := by
  simp only [vcons,vcat, mul_assoc]
  rw [mem_center_iff.mp (h.central _) (value g w), ← mul_assoc (value g (entry a b)), ← h.rel a b u]
  simp only [cm,cj]
  group

theorem Correct.twist (h : Correct g e) (n : ℕ) (l w t : W) :
    eval2 g e (twisted n l w t) = value g l.reverse * value g w * value e t := by
  induction n generalizing l w t with
  | zero => simp [twisted,eval2,vcat]
  | succ n ih =>
    cases w with
    | nil => simp [twisted,eval2,value]
    | cons i u =>
      cases l with
      | nil => rw [twisted, ih]; simp [value]
      | cons a l =>
        rw [twisted]
        split
        next u' =>
          rw [ih,vcons e,← mul_assoc, mul_assoc (value g l.reverse),h.swap u',
            List.reverse_cons,vcat,vcons g a]
          simp [value, mul_assoc]
        rw [ih,push_ok h.five,vcons,mul_assoc (value g (a::l).reverse)]


def diff (s t : W × W) : W × W := if s.1 = t.1 then (s.2,t.2) else ([],[])

def Valid (e : ℕ → G) (r : W × W) : Prop := value e r.1 = value e r.2

theorem diff_ok {s t : W × W} (h : eval2 g e s = eval2 g e t) : Valid e (diff s t) := by
  simp only [Valid,diff]
  split
  next v =>
    simp only [eval2,v] at h
    exact mul_left_cancel h
  rfl

def derive (n : ℕ) (u v t : W) : W × W := diff (twisted n [] u []) (twisted n [] v t)

theorem Correct.derive_ok (h : Correct g e) (n : ℕ) {u v t : W}
    (p : value g u = value g v * value e t) : Valid e (derive n u v t) := by
  apply diff_ok (g:=g)
  rw [h.twist,h.twist,p]
  simp [value]

def tripleRow (n a b c : ℕ) :=
  if c < b then derive n [a,b,c] (a::c::b::entry b c) [key b c] else ([],[])

theorem Correct.triple (h : Correct g e) (n a b c : ℕ) : Valid e (tripleRow n a b c) := by
  unfold tripleRow
  split
  next u =>
    apply h.derive_ok
    simpa only [vcons, List.append_nil, show value g [] = 1 by rfl,
      show value e [] = 1 by rfl, mul_one, mul_assoc] using
        congrArg (g a * ·) (h.swap u []).symm
  rfl

def powerRow (n : ℕ) (p w : W) := derive n (p++w++w++w++w++w) p []

theorem Correct.power (h : Correct g e) (n : ℕ) (p w : W) : Valid e (powerRow n p w) := by
  apply h.derive_ok
  simpa only [pow_succ,pow_zero,one_mul,vcat,mul_assoc,show value e [] = 1 by rfl] using
    congrArg (value g p * ·) (h.five (value g w))

def witness (ps : List (ℕ × ℕ)) (n : ℕ) (data : W) : W × W :=
  match data with
  | [0,a,b] => if (a,b) ∈ ps ∧ b < a then ([key a b],[]) else ([],[])
  | [1,a,b,c] => tripleRow n a b c
  | 2 :: t => powerRow n (t.takeWhile (· != 0)) ((t.dropWhile (· != 0)).drop 1)
  | _ => ([],[])

theorem Correct.row (h : Correct g e) {ps : List (ℕ × ℕ)}
    (par : ∀ a b, (a,b) ∈ ps → cm (g a) (g b) = value g (entry a b))
    (n : ℕ) (data : W) : Valid e (witness ps n data) := by
  unfold witness
  split
  next a b =>
    split
    next t =>
      have q := h.rel a b t.2
      rw [par _ _ t.1] at q
      simpa [Valid,value] using (mul_left_cancel ((mul_one _).trans q)).symm
    rfl
  · exact h.triple _ _ _ _
  · exact h.power _ _ _
  · rfl

end Burnside.PC

end Burnside5
