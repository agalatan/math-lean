import Audit.Network

namespace Wheel125.Cubic
open Network

abbrev Seq := List ℕ

def dot (f : ℕ → C) (ns : Seq) : C := (ns.map f).prod
def kills (f : ℕ → C) (ns : Seq) := dot f ns = 1

theorem powFive (c : C) : c ^ 5 = 1 := by
  revert c
  decide +kernel

theorem flat {f : ℕ → C} (rows : ℕ → Seq) (js : Seq)
    (h : ∀ j ∈ js, kills f (rows j)) : kills f (js.flatMap rows) := by
  induction js with
  | nil => simp [kills,dot]
  | cons j js ih =>
    have u := h j (by simp)
    have v := ih (fun i hi => h i (by simp [hi]))
    simp only [kills,dot] at *
    rw [List.flatMap_cons,List.map_append,List.prod_append,u,v,mul_one]

structure Cert where
  useRows : Seq
  pad : Seq

def accurate (rows : ℕ → Seq) (endRow : Seq) (t : Cert) : Bool :=
  decide (sizeSum rows t.useRows < 65536 ∧ endRow.length + 5*t.pad.length < 65536 ∧
    packed rows t.useRows = code endRow + 5*code t.pad)

theorem check {f : ℕ → C} (rows : ℕ → Seq) (endRow : Seq) (t : Cert)
    (h : accurate rows endRow t = true)
    (ok : ∀ j ∈ t.useRows, kills f (rows j)) :
    kills f endRow := by
  unfold accurate at h
  obtain ⟨hl,hr,he⟩ := of_decide_eq_true h
  have p := pack rows t.useRows
  have e := equalCode f (t.useRows.flatMap rows) (endRow ++ quint t.pad)
    (by rwa [p.2])
    (by simp only [List.length_append,quint]; omega)
    (by rw [p.1,he,code_add]; simp only [quint,code_add]; omega)
  have a := flat rows t.useRows ok
  unfold kills dot at a
  rw [List.map_append,List.prod_append,prod_quint,powFive,mul_one,a] at e
  exact e.symm

structure Table where
  key : ℕ → ℕ
  deps : ℕ → Seq
  start : ℕ → Seq
  bound : ℕ
  offset : ℕ

namespace Table
variable (T : Table)
def block (i : ℕ) := T.key i :: (T.deps i).map T.key
def row (j : ℕ) := if j < T.offset then T.start j else T.block (j-T.offset)
def test (i : ℕ) (c : Cert) : Bool :=
  c.useRows.all (fun j => decide (j < T.offset+i)) &&
    (T.deps i).all (fun k => decide (i < k ∧ k < T.bound)) &&
      accurate T.row (T.block i) c

def valid (l r : ℕ) := ∀ i, l ≤ i → i < r → ∃ t, T.test i t = true
def run : ℕ → List Cert → Bool
  | _, [] => true
  | i, c::cs => T.test i c && run (i+1) cs

theorem batch (l r : ℕ) (cs : List Cert) (h : T.run l cs = true)
    (s : l + cs.length = r) : T.valid l r := by
  intro i
  induction cs generalizing l with
  | nil => simp at s; omega
  | cons u us ih =>
    rw [run,Bool.and_eq_true] at h
    rw [List.length_cons] at s
    intro lo hi
    by_cases v : i=l
    · exact ⟨u,v.symm ▸ h.1⟩
    exact ih (l+1) h.2 (by omega) (by omega) hi

theorem join {T : Table} {i j k : ℕ} (a : T.valid i j) (b : T.valid j k) : T.valid i k := by
  intro n hn hm
  rcases Nat.lt_or_ge n j with h|h
  · exact a n hn h
  exact b n h hm

variable {T} {f : ℕ → C}
theorem forward (h : T.valid 0 T.bound) (ok : ∀ j, kills f (T.start j))
    (i : ℕ) (hi : i < T.bound) : kills f (T.block i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨t,ht⟩ := h i (Nat.zero_le i) hi
    simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
    apply check T.row (T.block i) t ht.2
    intro j hj
    have := ht.1.1 j hj
    unfold row
    split
    · exact ok _
    exact ih _ (by omega) (by omega)

theorem vanish (h : T.valid 0 T.bound) (ok : ∀ j, kills f (T.start j))
    (i : ℕ) (hi : i < T.bound) : f (T.key i) = 1 := by
  suffices all : ∀ n j : ℕ, T.bound ≤ j+n → j < T.bound → f (T.key j) = 1 from
    all T.bound i (by omega) hi
  intro n
  induction n with
  | zero => intro j hj hj'; omega
  | succ n ih =>
    intro i hb hi
    obtain ⟨t,ht⟩ := h i (Nat.zero_le i) hi
    simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
    have e := forward h ok i hi
    simp only [kills,dot,block,List.map_cons,List.prod_cons] at e
    have hh : (((T.deps i).map T.key).map f).prod = 1 := by
      apply List.prod_eq_one
      intro v hv
      obtain ⟨_,hk,rfl⟩ := List.mem_map.mp hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
      obtain ⟨a,b⟩ := ht.1.2 j hj
      exact ih j (by omega) b
    rwa [hh,mul_one] at e
end Table
#print axioms Table.vanish
end Wheel125.Cubic
