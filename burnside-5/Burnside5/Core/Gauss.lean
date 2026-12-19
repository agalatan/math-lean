-- Burnside5/Core/Gauss.lean
import Burnside5.Core.Collect
import Mathlib.GroupTheory.Subgroup.Center

namespace Burnside5

/-!
Verified sparse elimination of equations in central elements of exponent five.
The computation may discard unusable rows. The final test independently checks
every diagonal coefficient and the support of every triangular remainder.
-/
namespace Burnside.PC
open Subgroup

namespace Gauss

/-- A list of terms (column number, coefficient), generally in descending order. -/
abbrev Lin := List (ℕ × ℕ)
abbrev DB := Array Lin

variable {G : Type*} [Group G] {e : ℕ → G}

def eval (e : ℕ → G) : Lin → G
  | [] => 1
  | (i,c)::r => e i ^ c * eval e r

private theorem comm (cen : ∀ i, e i ∈ center G) (i n : ℕ) (g : G) :
    Commute (e i ^ n) g :=
  ((show Commute (e i) g from (mem_center_iff.mp (cen i) g).symm).pow_left n)

private theorem fifth (five : Five G) (g : G) (n : ℕ) : g ^ (n % 5) = g ^ n := by
  calc
    _ = g ^ (n % 5) * (g ^ 5) ^ (n / 5) := by rw [five,one_pow,mul_one]
    _ = g ^ n := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

def adjoin (i c : ℕ) (r : Lin) : Lin :=
  let v := c % 5
  if v = 0 then r else (i,v)::r

theorem eval_adjoin (five : Five G) (e : ℕ → G) (i c : ℕ) (r : Lin) :
    eval e (adjoin i c r) = e i ^ c * eval e r := by
  rw [← fifth five (e i) c]
  simp only [adjoin]
  split
  next h => rw [h,pow_zero,one_mul]
  rfl

def scale (s : ℕ) (r : Lin) : Lin :=
  r.map fun p => (p.1, p.2 * s % 5)

theorem eval_scale (five : Five G) (cen : ∀ i, e i ∈ center G) (s : ℕ) (r : Lin) :
    eval e (scale s r) = eval e r ^ s := by
  induction r with
  | nil => simp [scale,eval]
  | cons p r ih =>
    obtain ⟨i,c⟩ := p
    change eval e ((i,c*s%5)::scale s r) = _
    rw [eval,eval,ih,fifth five,pow_mul,(comm cen i c (eval e r)).mul_pow]

theorem eval_append (e : ℕ → G) (r s : Lin) :
    eval e (r ++ s) = eval e r * eval e s := by
  induction r with
  | nil => simp [eval]
  | cons p r ih =>
    obtain ⟨i,c⟩ := p
    rw [List.cons_append,eval,eval.eq_2 e i c r,ih,mul_assoc]

/-- At the fuel limit ordinary concatenation remains sound. -/
def merge : ℕ → Lin → Lin → Lin
  | 0, r, s => r ++ s
  | _+1, [], s => s
  | _+1, r, [] => r
  | n+1, (i,c)::r, (j,d)::s =>
    if i = j then adjoin i (c+d) (merge n r s)
    else if i > j then (i,c)::merge n r ((j,d)::s)
    else (j,d)::merge n ((i,c)::r) s

theorem eval_merge (five : Five G) (cen : ∀ i, e i ∈ center G) (n : ℕ) (r s : Lin) :
    eval e (merge n r s) = eval e r * eval e s := by
  induction n generalizing r s with
  | zero => exact eval_append e r s
  | succ n ih =>
    cases r with
    | nil => simp [merge,eval]
    | cons p r =>
      obtain ⟨i,c⟩ := p
      cases s with
      | nil => simp [merge,eval]
      | cons q s =>
        obtain ⟨j,d⟩ := q
        rw [merge]
        split
        next h =>
          subst j
          rw [eval_adjoin five,ih,pow_add,eval,eval,mul_assoc,mul_assoc,
            ← mul_assoc (e i ^ d),(comm cen i d (eval e r)).eq,mul_assoc (eval e r)]
        split
        · rw [eval,ih,eval.eq_2 e i c r,mul_assoc]
        · rw [eval,ih,eval.eq_2 e j d s,← mul_assoc,(comm cen j d _).eq,mul_assoc]

/-- Convert an array of multiplicities to a sparse row. -/
def pack (a : Array ℕ) : ℕ → Lin
  | 0 => []
  | n+1 => adjoin n (a[n]?.getD 0) (pack a n)

theorem pack_empty (five : Five G) (e : ℕ → G) (k n : ℕ) :
    eval e (pack (Array.replicate k 0) n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack,eval_adjoin five,ih,Array.getElem?_replicate]
    split <;> simp

theorem pack_inc (five : Five G) (cen : ∀ i, e i ∈ center G)
    (a : Array ℕ) (i s n : ℕ) (hi : i < a.size) :
    let b := a.setIfInBounds i (a[i]?.getD 0 + s)
    eval e (pack b n) = (if i < n then e i ^ s else 1) * eval e (pack a n) := by
  induction n with
  | zero => simp [pack,eval]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [pack,pack.eq_2 a n,eval_adjoin five,eval_adjoin five,ih,Array.getElem?_setIfInBounds]
    by_cases h : i = n
    · subst n
      simp only [ite_eq_left hi,ite_true,ite_eq_right (Nat.lt_irrefl i),
        ite_eq_left (Nat.lt_succ_self i),one_mul,Option.getD_some]
      rw [Nat.add_comm,pow_add,mul_assoc]
    · simp only [ite_eq_right h,show (i < n+1) = (i < n) by apply propext; omega]
      split
      · rw [← mul_assoc,(comm cen n _ _).eq,mul_assoc]
      · simp

/-- Out-of-range input invalidates this equation, including the rest of the word. -/
def gather (s : ℕ) : W → Array ℕ → Array ℕ
  | [], a => a
  | i::w, a =>
    if i = 0 then gather s w a
    else if i < 1225 ∧ i < a.size then
      gather s w (a.setIfInBounds i (a[i]?.getD 0 + s))
    else #[]

theorem gather_ok (five : Five G) (cen : ∀ i, e i ∈ center G) (zero : e 0 = 1)
    (s : ℕ) (w : W) (a : Array ℕ) (h : (gather s w a).size = 1225) :
    eval e (pack (gather s w a) 1225) = value e w ^ s * eval e (pack a 1225) := by
  induction w generalizing a with
  | nil => simp [value,gather]
  | cons i w ih =>
    rw [gather] at h ⊢
    split at h
    next hi =>
      subst i
      rw [ite_eq_left rfl,ih _ h,vcons,zero,one_mul]
    next hi =>
      rw [ite_eq_right hi]
      split at h
      next h' =>
        rw [ite_eq_left h',ih _ h,pack_inc five cen a i s 1225 h'.2,ite_eq_left h'.1,vcons]
        have c : Commute (e i) (value e w) := (mem_center_iff.mp (cen i) _).symm
        rw [c.mul_pow,← mul_assoc,(comm cen i s _).eq]
      next => simp at h

def row (t : W × W) : Lin :=
  let b := gather 4 t.2 (Array.replicate 1225 0)
  if b.size = 1225 then
    let a := gather 1 t.1 b
    if a.size = 1225 then pack a 1225 else []
  else []

theorem row_ok (five : Five G) (cen : ∀ i, e i ∈ center G) (zero : e 0 = 1)
    (t : W × W) (valid : value e t.1 = value e t.2) : eval e (row t) = 1 := by
  simp only [row]
  split
  next hb =>
    split
    next ha =>
      rw [gather_ok five cen zero _ _ _ ha,gather_ok five cen zero _ _ _ hb,
        pack_empty five,valid,pow_one,mul_one,← pow_succ',five]
    rfl
  rfl

def read (d : DB) (i : ℕ) : Lin := d[i]?.getD []

def Valid (e : ℕ → G) (d : DB) : Prop := ∀ i, eval e (read d i) = 1

theorem Valid.set {d : DB} (h : Valid e d) (i : ℕ) {r : Lin} (hr : eval e r = 1) :
    Valid e (d.setIfInBounds i r) := by
  intro j
  rw [read,Array.getElem?_setIfInBounds]
  split
  · split
    · exact hr
    · rfl
  exact h j

/-- Eliminate a leading column using its stored row, or install a normalized
row when the column has no pivot. Over F₅ the inverse of nonzero c is c³. -/
def insert : ℕ → DB → Lin → DB
  | 0, d, _ => d
  | _+1, d, [] => d
  | n+1, d, (i,c)::r =>
    let p := read d i
    if p.isEmpty then d.setIfInBounds i (scale (c*c*c%5) ((i,c)::r))
    else insert n d (merge 2450 ((i,c)::r) (scale (4*c%5) p))

theorem insert_ok (five : Five G) (cen : ∀ i, e i ∈ center G)
    {d : DB} (h : Valid e d) (n : ℕ) (r : Lin) (hr : eval e r = 1) :
    Valid e (insert n d r) := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih =>
    cases r with
    | nil => exact h
    | cons p r =>
      obtain ⟨i,c⟩ := p
      simp only [insert]
      split
      · apply h.set
        rw [eval_scale five cen,hr,one_pow]
      · apply ih
        rw [eval_merge five cen,eval_scale five cen,hr,h i,one_pow,mul_one]

def reduce (rs : List (W × W)) : DB :=
  rs.foldl (fun d t => insert 1225 d (row t)) (Array.replicate 1225 [])

theorem reduce_ok (five : Five G) (cen : ∀ i, e i ∈ center G) (zero : e 0 = 1)
    (rs : List (W × W)) (valid : ∀ t ∈ rs, value e t.1 = value e t.2) :
    Valid e (reduce rs) := by
  have empty : Valid e (Array.replicate 1225 []) := by
    intro i
    rw [read,Array.getElem?_replicate]
    split <;> rfl
  unfold reduce
  generalize Array.replicate 1225 ([] : Lin) = d at empty ⊢
  induction rs generalizing d with
  | nil => exact empty
  | cons t rs ih =>
    rw [List.foldl_cons]
    apply ih
    · intro u hu
      exact valid u (List.mem_cons_of_mem _ hu)
    · apply insert_ok five cen empty
      exact row_ok five cen zero _ (valid t (List.mem_cons_self ..))

def target (i : ℕ) : Bool := 0 < i%35 && i%35 < i/35

def triangular (d : DB) (i : ℕ) : Bool :=
  if target i then
    match read d i with
    | [] => false
    | (j,c)::r => j == i && c == 1 && r.all fun p => p.1 < i && target p.1
  else true

theorem solve {d : DB} (hd : Valid e d)
    (test : (List.range 1225).all (triangular d) = true)
    (i : ℕ) (hi : i < 1225) (ht : target i = true) : e i = 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have t := List.all_eq_true.mp test i (List.mem_range.mpr hi)
    have h := hd i
    rw [triangular,ite_eq_left ht] at t
    cases hp : read d i with
    | nil => simp [hp] at t
    | cons p r =>
      obtain ⟨j,c⟩ := p
      simp only [hp,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at t
      obtain ⟨⟨rfl,rfl⟩,tails⟩ := t
      have z (s : Lin) (hs : ∀ p ∈ s, p.1 < j ∧ target p.1 = true) : eval e s = 1 := by
        induction s with
        | nil => rfl
        | cons p l il =>
          obtain ⟨k,v⟩ := p
          obtain ⟨hk,th⟩ := hs (k,v) (List.mem_cons_self ..)
          rw [eval,ih k hk (lt_trans hk hi) th,one_pow,one_mul]
          exact il (fun p h => hs p (List.mem_cons_of_mem _ h))
      rw [hp,eval,pow_one,z r tails,mul_one] at h
      exact h

end Gauss

def fullRank (rs : List (W × W)) : Bool :=
  let d := Gauss.reduce rs
  (List.range 1225).all (Gauss.triangular d)

theorem fullRank_sound {G : Type*} [Group G] {e : ℕ → G} {rs : List (W × W)}
    (five : Five G) (central : ∀ i, e i ∈ Subgroup.center G) (zero : e 0 = 1)
    (valid : ∀ r ∈ rs, value e r.1 = value e r.2) (ok : fullRank rs = true)
    (a b : ℕ) (hb : 1 ≤ b) (hba : b < a) (ha : a ≤ 34) : e (a*35+b) = 1 := by
  apply Gauss.solve (Gauss.reduce_ok five central zero rs valid) ok
  · omega
  · simp only [Gauss.target,Bool.and_eq_true,decide_eq_true_eq]
    omega

end Burnside.PC

end Burnside5
