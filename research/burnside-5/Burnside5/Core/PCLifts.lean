-- Burnside5/Core/PCLifts.lean
import Burnside5.Core.PCInduction

namespace Burnside5

/-!
Choose lifts of the two marked elements. For every other index in the
table, take the commutator of arbitrary lifts of its two parents.
The choice of those lifts has no effect on a commutator, since the kernel
is central. This enforces all parent relations simultaneously.
-/
namespace Burnside.PC
open Subgroup

/-- In order of output indices 3 through 34, from the left-normed
basis in one-embed/HWW.mjs. -/
def parents : List (ℕ × ℕ) :=
  [(2,1),(3,1),(3,2),(4,1),(5,1),(5,2),(7,1),(8,1),
   (9,1),(9,2),(10,1),(10,2),(12,1),(13,1),(13,2),(14,1),
   (15,1),(17,1),(18,1),(18,2),(19,1),(20,1),(21,1),(21,2),
   (22,1),(22,2),(24,1),(27,1),(28,1),(30,1),(31,1),(33,1)]

def LiftTest : Prop :=
  ∀ {G : Type} [Group G] (_ : Five G) (g : ℕ → G)
    (_ : g 0 = 1 ∧ ∀ i, 34 < i → g i = 1)
    (_ : ∀ a b, b < a → (value g (entry a b))⁻¹ * Burnside.cm (g a) (g b) ∈ center G)
    (_ : ∀ a b, (a,b) ∈ parents → Burnside.cm (g a) (g b) = value g (entry a b)),
    Matches g entry

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem parent_entries : ∀ i : Fin 32,
    let p := (parents[i.val]?).getD (0,0)
    p.2 < p.1 ∧ entry p.1 p.2 = [i.val+3] := by decide +kernel

theorem parent_entry {a b i : ℕ} (e : parents[i]? = some (a,b)) :
    b < a ∧ entry a b = [i+3] := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp e
  have t := parent_entries ⟨i,hi⟩
  simpa only [e, Option.getD_some] using t

variable {G : Type} [Group G]

def basisLift (x y : G) (l : ℕ → G) : ℕ → G
  | 0 => 1
  | 1 => x
  | 2 => y
  | i+3 =>
    match parents[i]? with
    | none => 1
    | some (a,b) => Burnside.cm (l a) (l b)

theorem basisLift_high (x y : G) (l : ℕ → G) (i : ℕ) (hi : 34 < i) :
    basisLift x y l i = 1 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n + 3 := ⟨i-3, by omega⟩
  have hn : parents.length ≤ n := by rw [show parents.length = 32 from rfl]; omega
  rw [basisLift, List.getElem?_eq_none hn]

private theorem map_cm_pc {T : Type} [Group T] (f : G →* T) (x y : G) :
    f (Burnside.cm x y) = Burnside.cm (f x) (f y) := by simp only [Burnside.cm,Burnside.cj,map_mul,map_inv]

private theorem map_value_pc {T : Type} [Group T] (f : G →* T) (g : ℕ → G) (w : W) :
    f (value g w) = value (f ∘ g) w := (List.prod_map_hom w g f).symm

private theorem cm_lift_left {a b : G}
    (h : QuotientGroup.mk' (center G) a = QuotientGroup.mk' (center G) b) (t : G) :
    Burnside.cm a t = Burnside.cm b t := by
  let z := a⁻¹ * b
  have hz : z ∈ center G := QuotientGroup.eq.mp h
  have c := mem_center_iff.mp hz (Burnside.cm a t)
  have e : b = a * z := by unfold z; group
  calc
    Burnside.cm a t = z⁻¹ * Burnside.cm a t * z := by rw [mul_assoc, c, inv_mul_cancel_left]
    _ = Burnside.cm b t := by
      rw [e]
      have h' := mem_center_iff.mp hz t
      unfold Burnside.cm Burnside.cj
      simp only [mul_inv_rev, mul_assoc,h']

theorem cm_lift {a b u v : G}
    (h : QuotientGroup.mk' (center G) a = QuotientGroup.mk' (center G) b)
    (k : QuotientGroup.mk' (center G) u = QuotientGroup.mk' (center G) v) :
    Burnside.cm a u = Burnside.cm b v := by
  rw [cm_lift_left h]
  have e := congrArg Inv.inv (cm_lift_left k b)
  simpa only [Burnside.cm,Burnside.cj,mul_inv_rev,inv_inv,mul_assoc] using e

theorem basisLift_projects (x y : G) (l : ℕ → G) (u : ℕ → G ⧸ center G)
    (lu : ∀ i, QuotientGroup.mk' (center G) (l i) = u i)
    (ux : u 1 = QuotientGroup.mk' (center G) x)
    (uy : u 2 = QuotientGroup.mk' (center G) y)
    (uz : u 0 = 1) (uh : ∀ i, 34 < i → u i = 1)
    (m : Matches u entry) : ∀ i, QuotientGroup.mk' (center G) (basisLift x y l i) = u i := by
  intro i
  match i with
  | 0 => rw [basisLift, map_one, uz]
  | 1 => exact ux.symm
  | 2 => exact uy.symm
  | i+3 =>
    rw [basisLift]
    cases h : parents[i]? with
    | none =>
      have hi := List.getElem?_eq_none_iff.mp h
      rw [show parents.length = 32 from rfl] at hi
      rw [uh _ (by omega)]
      exact map_one _
    | some p =>
      obtain ⟨a,b⟩ := p
      obtain ⟨lt, e⟩ := parent_entry h
      change QuotientGroup.mk' _ (Burnside.cm (l a) (l b)) = _
      rw [map_cm_pc,lu,lu,m a b lt,e]
      simp [value]

theorem basisLift_exact (x y : G) (l : ℕ → G)
    (eq : ∀ i, QuotientGroup.mk' (center G) (basisLift x y l i) =
      QuotientGroup.mk' (center G) (l i))
    (a b : ℕ) (h : (a,b) ∈ parents) :
    Burnside.cm (basisLift x y l a) (basisLift x y l b) = value (basisLift x y l) (entry a b) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  rw [cm_lift (eq a) (eq b), (parent_entry hi).2]
  rw [vcons, basisLift, hi]
  exact (mul_one _).symm

theorem basisLift_central (g : ℕ → G) (u : ℕ → G ⧸ center G)
    (e : ∀ i, QuotientGroup.mk' (center G) (g i) = u i)
    (m : Matches u entry) (a b : ℕ) (lt : b < a) :
    (value g (entry a b))⁻¹ * Burnside.cm (g a) (g b) ∈ center G := by
  apply QuotientGroup.eq.mp
  let π := QuotientGroup.mk' (center G)
  have f : π ∘ g = u := funext e
  change π (value g (entry a b)) = π (Burnside.cm (g a) (g b))
  rw [map_value_pc, f, map_cm_pc]
  exact ((congrArg₂ Burnside.cm (e a) (e b)).trans (m a b lt)).symm

/-- It suffices to eliminate central errors when the 32 parent rows of
the commutator table hold on the nose. -/
theorem step_of_liftTest : LiftTest → Step := by
  intro test G inst five x y good
  obtain ⟨u,ux,uy,uz,uh,m⟩ := good
  choose l hl using fun i => QuotientGroup.mk'_surjective (center G) (u i)
  have e := basisLift_projects x y l u hl ux uy uz uh m
  refine ⟨basisLift x y l,rfl,rfl,rfl,basisLift_high x y l,?_⟩
  exact test five _ ⟨rfl,basisLift_high x y l⟩ (basisLift_central _ u e m)
    (basisLift_exact x y l (fun i => (e i).trans (hl i).symm))

end Burnside.PC

end Burnside5
