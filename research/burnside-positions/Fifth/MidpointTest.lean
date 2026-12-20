-- codex-2f29. Midpoint descent and adjacent commutation.
import Burnside5.Core.EngelCriterion
namespace Burnside5.Burnside.Descent
open Free Subgroup
variable {G : Type*} [Group G]

abbrev small (a b : G) := Finite (closure ({a,b} : Set G))

def next (x y : G) : G × G :=
  let u := x*y⁻¹
  let v := u^2*x
  (cj v u⁻¹, cj v u)

def stage (x y : G) : ℕ → G × G
  | 0 => (x,(cj x y)⁻¹)
  | n+1 => next (stage x y n).1 (stage x y n).2

def diff (p : G × G) := p.1*p.2⁻¹
def u (x y : G) (n : ℕ) := diff (stage x y n)

theorem subpair {a b x y : G} (fin : small a b)
    (hx : x ∈ closure ({a,b} : Set G)) (hy : y ∈ closure ({a,b} : Set G)) :
    small x y := by
  let L := closure ({a,b} : Set G)
  have : Finite L := fin
  have sub : closure ({x,y} : Set G) ≤ L := (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hx,hy⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective sub)

theorem undo (x y : G) (fin : small (x*y⁻¹) ((x*y⁻¹)^2*x)) : small x y := by
  let L := closure ({x*y⁻¹,(x*y⁻¹)^2*x} : Set G)
  have t : x*y⁻¹ ∈ L := subset_closure (by simp)
  have v : (x*y⁻¹)^2*x ∈ L := subset_closure (by simp)
  have i : x ∈ L := by simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (L.pow_mem t 2)) v
  exact subpair fin i (by simpa using L.mul_mem (L.inv_mem t) i)

theorem pull (law : Five G) (x y : G) (f : small (next x y).1 (next x y).2) : small x y := by
  let t := x*y⁻¹
  let v := t^2*x
  have e : cj v t = cj (cj v t⁻¹) (t^2) := by unfold cj; rw [sq]; group
  change small (cj v t⁻¹) (cj v t) at f
  rw [e] at f
  have g := (Single.adjacent law _ _).mp f
  let L := closure ({cj v t⁻¹,t^2} : Set G)
  have d : t^2 ∈ L := subset_closure (by simp)
  have i : t ∈ L := by
    have j := L.pow_mem d 3
    rw [← pow_mul,show 2*3=(5:ℕ)+1 from rfl,pow_succ,law,one_mul] at j
    exact j
  have k : cj v t⁻¹ ∈ L := subset_closure (by simp)
  apply undo
  exact subpair g i (by change v ∈ L; simpa [cj,mul_assoc] using L.mul_mem (L.inv_mem i) (L.mul_mem k i))

theorem adjacent (law : Five G) (x y : G)
    (e : Commute (x*y⁻¹) (diff (next x y))) : small x y := by
  let t := x*y⁻¹
  let v := t^2*x
  let w := cj t v⁻¹
  have r : diff (next x y) = t*(w⁻¹)^2*t := by
    change cj v t⁻¹*(cj v t)⁻¹ = t*((cj t v⁻¹)⁻¹)^2*t
    unfold cj
    rw [sq]
    group
  rw [r] at e
  have c := ((Commute.refl t).inv_right.mul_right e).mul_right (Commute.refl t).inv_right
  have d : Commute t (w⁻¹^2) := by
    simpa only [← mul_assoc,mul_inv_cancel,inv_mul_cancel,one_mul,mul_one,
      mul_inv_cancel_right] using c
  have j := d.pow_right 3
  rw [← pow_mul,show 2*3=(5:ℕ)+1 from rfl,pow_succ,law,one_mul] at j
  have k : Commute t (cj t v⁻¹) := by simpa only [inv_inv] using j.inv_right
  have g := Fibonacci.finite_pair law k
  apply undo
  have z : v⁻¹ ∈ closure ({t,v⁻¹} : Set G) := subset_closure (by simp)
  have f := (closure ({t,v⁻¹} : Set G)).inv_mem z
  rw [inv_inv] at f
  exact subpair g (subset_closure (Set.mem_insert _ _)) f

theorem descend (law : Five G) (x y : G) (n : ℕ)
    (f : small (stage x y n).1 (stage x y n).2) : small x y := by
  induction n with
  | zero =>
    change small x (cj x y)⁻¹ at f
    apply (Single.adjacent law x y).mp
    let L := closure ({x,(cj x y)⁻¹} : Set G)
    have z : (cj x y)⁻¹ ∈ L := subset_closure (by simp)
    have w := L.inv_mem z
    rw [inv_inv] at w
    exact subpair f (subset_closure (by simp)) w
  | succ n ih => exact ih (pull law _ _ f)

theorem oneCommutes (law : Five G) (x y : G) (n : ℕ)
    (h : Commute (u x y n) (u x y (n+1))) : small x y :=
  descend law x y n (adjacent law _ _ h)

theorem oneVanishes (law : Five G) (x y : G) (n : ℕ)
    (h : u x y n = 1) : small x y :=
  oneCommutes law x y n (by rw [h]; exact Commute.one_left _)

#print axioms subpair
#print axioms undo
#print axioms pull
#print axioms adjacent
#print axioms descend
#print axioms oneCommutes
#print axioms oneVanishes
end Burnside5.Burnside.Descent
