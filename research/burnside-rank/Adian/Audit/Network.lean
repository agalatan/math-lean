-- codex-2f29. A sparse certificate for the character test on the 125 vertices.
import Audit.Paths125
import Audit.CharacterIndex
import Audit.Pack125
import Mathlib.Data.ZMod.Basic

namespace Wheel125
open Subgroup
abbrev C := Multiplicative (ZMod 5)
variable {G : Type*} [Group G]

structure Network where
  move : ℕ → Bool → ℕ
  word : ℕ → W
  mark : ℕ → W
  root : ℕ → W

namespace Network
def step (D : Network) (n : ℕ) := D.move (n % 125)
def rep (D : Network) (n : ℕ) := D.word (n % 125)

def basis (D : Network) (x y : G) := edge x y D.step D.rep
def T (D : Network) (x y : G) := closure (Set.range (D.basis x y))
def lab (D : Network) (x y : G) (i : ℕ) : D.T x y :=
  ⟨D.basis x y i,subset_closure ⟨i,rfl⟩⟩

def quint {α : Type*} (w : List α) := w ++ w ++ w ++ w ++ w
theorem prod_quint {α : Type*} (f : α → G) (w : List α) :
    ((quint w).map f).prod = (w.map f).prod ^ 5 := by
  simp [quint, pow_succ,mul_assoc]
theorem eval_quint (x y : G) (w : W) :
    eval x y (quint w) = eval x y w ^ 5 := by
  simp [quint, pow_succ,mul_assoc]

variable (D : Network) (x y : G)

theorem loop (u : ℕ) (w : W) (hw : walk D.step u w = u) :
    ((route D.step u w).map (D.lab x y)).prod.val =
      eval x y (D.rep u) * eval x y w * (eval x y (D.rep u))⁻¹ := by
  have t := map_list_prod (D.T x y).subtype ((route D.step u w).map (D.lab x y))
  rw [List.map_map] at t
  exact t.trans ((route_prod x y D.step D.rep u w).trans (by rw [hw]))

theorem markMem (zero : D.rep 0 = []) (j : ℕ) (hj : walk D.step 0 (D.mark j) = 0) :
    eval x y (D.mark j) ∈ D.T x y := by
  have t := D.loop x y 0 (D.mark j) hj
  rw [zero,eval_nil,one_mul,inv_one,mul_one] at t
  exact t ▸ ((route D.step 0 (D.mark j)).map (D.lab x y)).prod.property

def tree (n : ℕ) : Bool :=
  let u := n/2
  let b := decide (n%2 = 1)
  decide (D.rep (D.step u b) = D.rep u ++ [b])

theorem branch (n : ℕ) (h : D.tree n = true) : D.lab x y n = 1 := by
  have e : D.rep (D.step (n/2) (decide (n%2 = 1))) =
      D.rep (n/2) ++ [decide (n%2 = 1)] := of_decide_eq_true h
  apply Subtype.ext
  change edge x y D.step D.rep n = (1:G)
  unfold edge
  rw [e,eval_append,eval_cons,eval_nil,mul_one]
  rcases Nat.mod_two_eq_zero_or_one n with a|a <;> simp [a]

def row (j : ℕ) : List ℕ :=
  if j < 1125 then
    let u := j%125
    let w := quint (D.root (j/125))
    if walk D.step u w = u then route D.step u w else []
  else
    let k := j-1125
    if k < 4 ∧ walk D.step 0 (D.mark k) = 0 then route D.step 0 (D.mark k) else []

def trivialOn (χ : D.T x y →* C) :=
  ∀ j < 4, ∀ e : D.T x y, e.val = eval x y (D.mark j) → χ e = 1

theorem rel (five : ∀ g : G, g ^ 5 = 1) (zero : D.rep 0 = [])
    (χ : D.T x y →* C) (hχ : D.trivialOn x y χ) (j : ℕ) :
    ((D.row j).map (χ ∘ D.lab x y)).prod = 1 := by
  rw [←List.map_map,←map_list_prod]
  unfold row
  split
  · dsimp only
    split
    · rename_i h
      rw [show ((route D.step (j%125) (quint (D.root (j/125)))).map (D.lab x y)).prod = 1 from
          Subtype.ext ((D.loop x y _ _ h).trans (by rw [eval_quint,five]; simp)),map_one]
    · simp
  · dsimp only
    split
    · rename_i h
      apply hχ (j-1125) h.1
      rw [D.loop x y _ _ h.2,zero]
      simp
    · simp

theorem periodic (i : ℕ) : D.lab x y i = D.lab x y (i % 250) := by
  apply Subtype.ext
  change edge x y D.step D.rep i = edge x y D.step D.rep (i % 250)
  have a : i%250%2 = i%2 := by omega
  have b : i%250/2%125 = i/2%125 := by omega
  simp only [edge,step,rep,a,b]

abbrev Ticket := List ℕ × List ℕ × List ℕ

def packed (f : ℕ → List ℕ) : List ℕ → ℕ
  | [] => 0
  | j::js => code (f j) + packed f js
def sizeSum (f : ℕ → List ℕ) : List ℕ → ℕ
  | [] => 0
  | j::js => (f j).length + sizeSum f js

theorem code_add (p q : List ℕ) : code (p++q) = code p + code q := by
  induction p with
  | nil => simp [code]
  | cons a p ih => simp [code,ih,Nat.add_assoc]

theorem pack (f : ℕ → List ℕ) (js : List ℕ) :
    code (js.flatMap f) = packed f js ∧ (js.flatMap f).length = sizeSum f js := by
  induction js with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    rw [List.flatMap_cons,code_add,List.length_append,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def good (i : ℕ) (t : Ticket) : Bool :=
  let (rows,known,pad) := t
  known.all (fun k => decide (i < k ∧ k < 250) || D.tree k) &&
    decide (sizeSum D.row rows + known.length < 65536 ∧ 1 + 5 * pad.length < 65536 ∧
      packed D.row rows + code known = 65536 ^ i + 5 * code pad)

theorem one (five : ∀ g : G, g ^ 5 = 1) (zero : D.rep 0 = [])
    (χ : D.T x y →* C) (hχ : D.trivialOn x y χ)
    (i : ℕ) (t : Ticket) (test : D.good i t = true)
    (ih : ∀ j, i < j → j < 250 → χ (D.lab x y j) = 1) :
    χ (D.lab x y i) = 1 := by
  obtain ⟨rows,known,pad⟩ := t
  simp only [good,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨a,b,c,d⟩ := test
  let f := χ ∘ D.lab x y
  have rest : (known.map f).prod = 1 := by
    apply List.prod_eq_one
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    rcases a k hk with h|h
    · exact ih k h.1 h.2
    · exact (congrArg χ (D.branch x y k h)).trans (map_one χ)
  have first : ((rows.flatMap D.row).map f).prod = 1 := by
    clear b d
    induction rows with
    | nil => rfl
    | cons j js hj =>
      rw [List.flatMap_cons,List.map_append,List.prod_append,hj,mul_one]
      exact D.rel x y five zero χ hχ j
  have p := pack D.row rows
  have e := equalCode f (rows.flatMap D.row ++ known) (i::quint pad)
    (by rwa [List.length_append,p.2])
    (by simp only [List.length_cons,quint,List.length_append]; omega)
    (by rw [code_add,p.1,d,code]; simp only [quint,code_add]; omega)
  have cp : (pad.map f).prod ^ 5 = 1 := by
    have q := five ((pad.map (D.lab x y)).prod.val)
    have l := congrArg χ (show (pad.map (D.lab x y)).prod ^ 5 = 1 from Subtype.ext q)
    rw [map_pow,map_one,map_list_prod,List.map_map] at l
    exact l
  rw [List.map_append,List.prod_append,first,rest,List.map_cons,List.prod_cons,
    prod_quint,cp,mul_one,mul_one] at e
  exact e.symm

def passes (D : Network) : ℕ → List Ticket → Bool
  | _, [] => true
  | i, u::us => D.good i u && D.passes (i+1) us

def spanOK (l r : ℕ) := ∀ i, l ≤ i → i < r → ∃ t, D.good i t = true

theorem batch (l r : ℕ) (rows : List Ticket)
    (test : D.passes l rows = true) (tot : l + rows.length = r) : D.spanOK l r := by
  intro i
  induction rows generalizing l with
  | nil => simp at tot; omega
  | cons u us ih =>
    rw [passes,Bool.and_eq_true] at test
    rw [List.length_cons] at tot
    intro lo hi
    by_cases h : i = l
    · exact ⟨u,h.symm ▸ test.1⟩
    exact ih (l+1) test.2 (by omega) (by omega) hi

theorem spanOK.join {D : Network} {i j k : ℕ} (a : D.spanOK i j) (b : D.spanOK j k) :
    D.spanOK i k := by
  intro u l h
  rcases Nat.lt_or_ge u j with c|c
  · exact a u l c
  · exact b u c h

theorem vanish (five : ∀ g : G, g ^ 5 = 1) (zero : D.rep 0 = [])
    (valid : D.spanOK 0 250)
    (χ : D.T x y →* C) (hχ : D.trivialOn x y χ) : χ = 1 := by
  have work (n i : ℕ) (bound : 250 ≤ i+n) (small : i < 250) :
      χ (D.lab x y i) = 1 := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      obtain ⟨t,ht⟩ := valid i (Nat.zero_le i) small
      apply D.one x y five zero χ hχ i t ht
      intro j hj sj
      exact ih j (by omega) sj
  have incl : D.T x y ≤ χ.ker.map (D.T x y).subtype := by
    apply (closure_le _).mpr
    rintro g ⟨n,rfl⟩
    refine ⟨D.lab x y n,?_,rfl⟩
    change χ (D.lab x y n) = 1
    rw [D.periodic x y n]
    exact work 250 _ (by omega) (Nat.mod_lt n (by decide))
  ext1 u
  obtain ⟨v,hv,he⟩ := incl u.property
  have e : v = u := Subtype.ext he
  exact e ▸ (MonoidHom.mem_ker.mp hv)

def initial := closure {u : G | ∃ i < 4, u = eval x y (D.mark i)}

theorem inside (five : ∀ g : G, g ^ 5 = 1) (zero : D.rep 0 = [])
    (valid : D.spanOK 0 250) (loops : ∀ i < 4, walk D.step 0 (D.mark i) = 0)
    (M : Subgroup G) [M.FiniteIndex] (hM : ∀ i < 4, eval x y (D.mark i) ∈ M) :
    D.T x y ≤ M := by
  have le : D.initial x y ≤ D.T x y := by
    apply (closure_le _).mpr
    rintro _ ⟨i,hi,rfl⟩
    exact D.markMem x y zero i (loops i hi)
  apply Sweep.le_finiteIndex_of_characters five le _ M
  · apply (closure_le _).mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hM i hi
  intro χ hχ
  apply D.vanish x y five zero valid χ
  intro i hi e he
  exact hχ ⟨e.val,subset_closure ⟨i,hi,he⟩⟩

#print axioms inside
#print axioms vanish

end Network
end Wheel125
