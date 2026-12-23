import Audit4.Actions
namespace Wheel125.Cubic
open Network
def unwide : ℕ → ℕ → Seq
  | 0, _ => []
  | n+1, z => (z%65536) :: unwide n (z >>> 16)

def wide (j : ℕ) := if j<34375 then start high 3125 j else quint [j-34375]
def unitRow (j : ℕ) : Seq := [j]

def Piece (rows : ℕ → Seq) (p l : ℕ) :=
  ∃ js : Seq, packed rows js = p ∧ sizeSum rows js = l

theorem piece {rows : ℕ → Seq} {p l : ℕ} (js : Seq)
    (h : packed rows js = p ∧ sizeSum rows js = l) : Piece rows p l := ⟨js,h⟩

theorem combine {rows : ℕ → Seq} {p l q m : ℕ}
    (a : Piece rows p l) (b : Piece rows q m) : Piece rows (p+q) (l+m) := by
  obtain ⟨i,rfl,rfl⟩ := a
  obtain ⟨j,rfl,rfl⟩ := b
  refine ⟨i++j,?_⟩
  have x := pack rows (i++j)
  rw [← x.1,← x.2,List.flatMap_append,code_add,List.length_append,
    (pack rows i).1,(pack rows j).1,(pack rows i).2,(pack rows j).2]
  exact ⟨rfl,rfl⟩

theorem stitch {p l q m : ℕ} (a : Piece wide p l) (b : Piece unitRow q m)
    (h : l < 65536 ∧ (route high 0 rho).length + 5*m < 65536 ∧
        p = code (route high 0 rho) + 5*q) :
    ∃ t, accurate wide (route high 0 rho) t = true := by
  obtain ⟨i,rfl,rfl⟩ := a
  obtain ⟨j,rfl,rfl⟩ := b
  have e : j.flatMap unitRow = j := by
    clear h
    induction j with
    | nil => rfl
    | cons i js ih => rw [List.flatMap_cons,ih]; rfl
  have z := pack unitRow j
  rw [e] at z
  refine ⟨⟨i,j⟩,?_⟩
  rw [accurate,decide_eq_true_eq]
  rw [← z.1,← z.2] at h
  exact h
#print axioms stitch
end Wheel125.Cubic
