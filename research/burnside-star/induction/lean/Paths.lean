-- codex-2f29
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! Star. Incidence cancellation by a local voltage of rank at most one. -/
namespace Star

abbrev k := ZMod 5

variable {V E I : Type}

structure Graph (V E : Type) where
  src : E → V
  dst : E → V

abbrev Walk (E : Type) := List (E × Bool)

def start (g : Graph V E) (e : E × Bool) : V :=
  if e.2 then g.src e.1 else g.dst e.1

def stop (g : Graph V E) (e : E × Bool) : V :=
  if e.2 then g.dst e.1 else g.src e.1

def val (x : E → k) (e : E × Bool) : k := if e.2 then x e.1 else -x e.1

def follows (g : Graph V E) (a b : V) : Walk E → Prop
  | [] => a = b
  | e :: l => a = start g e ∧ follows g (stop g e) b l

def total (x : E → k) : Walk E → k
  | [] => 0
  | e :: l => val x e + total x l

def area (x y : E → k) : Walk E → k
  | [] => 0
  | e :: l => val x e * total y l - val y e * total x l + area x y l

def adjusted (g : Graph V E) (p : V → k) (y : E → k) (i : E) : k :=
  (p (g.src i) + p (g.dst i)) * y i

theorem adjusted_val (g : Graph V E) (p : V → k) (y : E → k) (e : E × Bool) :
    val (adjusted g p y) e = (p (start g e) + p (stop g e)) * val y e := by
  rcases e with ⟨i, _ | _⟩ <;> simp [val, adjusted, start, stop, add_comm]

/-- A potential is needed only on the support of the given walk. -/
def along (g : Graph V E) (p : V → k) (m : k) (x y : E → k) (l : Walk E) :=
  ∀ e ∈ l, val x e = m * val y e + p (stop g e) - p (start g e)

theorem telescope (g : Graph V E) (p : V → k) (m : k) (x y : E → k)
    (l : Walk E) (a b : V) (path : follows g a b l) (h : along g p m x y l) :
    total x l = m * total y l + p b - p a ∧
    area x y l = total (adjusted g p y) l - (p a + p b) * total y l := by
  induction l generalizing a with
  | nil =>
    change a = b at path
    simp [path, total, area]
  | cons e l ih =>
    obtain ⟨rfl, ht⟩ := (show a = start g e ∧ follows g (stop g e) b l from path)
    obtain ⟨h₁, h₂⟩ := ih (stop g e) ht (fun i hi ↦ h i (List.mem_cons_of_mem _ hi))
    simp only [total, area, h₁, h₂, h e List.mem_cons_self, adjusted_val]
    constructor <;> ring

theorem swap_area (x y : E → k) (l : Walk E) : area y x l = -area x y l := by
  induction l with
  | nil => simp [area]
  | cons e l ih => simp only [area, ih]; ring

/-- A dependency is a functional on the rows killing every edge incidence column. -/
def balanced (walk : I → Walk E) (c : (I → k) →ₗ[k] k) :=
  ∀ z : E → k, c (fun i ↦ total z (walk i)) = 0

def small (g : Graph V E) (walk : I → Walk E) (x y : E → k) :=
  ∃ (m : k) (p : V → k), ∀ i, along g p m x y (walk i)

/-- The graph can be a resolution of the original paths, with split vertices. -/
theorem cancel (g : Graph V E) (walk : I → Walk E) (x y : E → k)
    (paths : ∀ i, ∃ a b, follows g a b (walk i))
    (endpoints : ∀ i, total x (walk i) = 0 ∧ total y (walk i) = 0)
    (c : (I → k) →ₗ[k] k) (dep : balanced walk c)
    (line : small g walk x y ∨ small g walk y x) :
    c (fun i ↦ area x y (walk i)) = 0 := by
  have oriented (X Y : E → k) (zero : ∀ i, total Y (walk i) = 0)
      (h : small g walk X Y) : c (fun i ↦ area X Y (walk i)) = 0 := by
    obtain ⟨m, p, hm⟩ := h
    suffices (fun i ↦ area X Y (walk i)) = (fun i ↦ total (adjusted g p Y) (walk i)) by
      rw [this, dep]
    funext i
    obtain ⟨a, b, hi⟩ := paths i
    rw [(telescope g p m X Y (walk i) a b hi (hm i)).2, zero, mul_zero, sub_zero]
  rcases line with h | h
  · exact oriented x y (fun i ↦ (endpoints i).2) h
  · have eq : (fun i ↦ area x y (walk i)) = -(fun i ↦ area y x (walk i)) := by
      funext i
      exact swap_area y x (walk i)
    rw [eq, map_neg, oriented y x (fun i ↦ (endpoints i).1) h, neg_zero]

end Star
