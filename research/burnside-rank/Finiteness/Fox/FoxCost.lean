import Mathlib.GroupTheory.Index

/-!
For a right walk action with all fifths closing, the integral of a weight
along a product of based conjugate fifths is bounded by the sum of the
prices of its cells. The application supplies the finite directed edge
table, its price bound and the evaluation of the target externally.
-/
namespace FoxCost

variable {G X : Type*} [Group G]

structure Walk (G X : Type*) [Group G] where
  go : X → G → X
  val : X → G → ℤ
  one : ∀ x, go x 1 = x
  mul : ∀ x g h, go x (g*h) = go (go x g) h
  fifth : ∀ x g, go x (g^5) = x
  zero : ∀ x, val x 1 = 0
  add : ∀ x g h, val x (g*h) = val x g + val (go x g) h

def cell (p : G × G) : G := p.1 * p.2^5 * p.1⁻¹

theorem translate (W : Walk G X) (x : X) (p : G × G) :
    W.val x (cell p) = W.val (W.go x p.1) (p.2^5) := by
  have hh := W.add x p.1 p.1⁻¹
  rw [mul_inv_cancel, W.zero] at hh
  rw [cell,W.add,W.add,W.mul,W.fifth]
  omega

theorem charge (W : Walk G X) (cost : G → ℤ) (ok : G → Prop)
    (test : ∀ y v, ok v → W.val y (v^5) ≤ cost v)
    (l : List (G × G)) (roots : ∀ p ∈ l, ok p.2) (x : X) :
    W.val x (l.map cell).prod ≤ (l.map (fun p ↦ cost p.2)).sum := by
  induction l generalizing x with
  | nil => simp [W.zero]
  | cons p l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,W.add,translate]
    exact add_le_add (test _ _ (roots p (List.mem_cons_self ..)))
      (ih (fun t ht ↦ roots t (List.mem_cons_of_mem _ ht)) _)

theorem no_short_proof (W : Walk G X) (ok : G → Prop) (x : X) (target : G)
    (bound : ℤ) (n : ℕ) (hb : 0 ≤ bound)
    (test : ∀ y v, ok v → W.val y (v^5) ≤ bound)
    (high : (n : ℤ)*bound < W.val x target)
    (l : List (G × G)) (roots : ∀ p ∈ l, ok p.2)
    (proof : (l.map cell).prod = target) :
    n < l.length := by
  have h := charge W (fun _ ↦ bound) ok test l roots x
  rw [proof] at h
  have he : (l.map (fun _ ↦ bound)).sum = (l.length : ℤ)*bound := by
    clear h proof roots
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
  rw [he] at h
  by_contra! hle
  have le : (l.length : ℤ) ≤ n := by exact_mod_cast hle
  exact (not_lt_of_ge (h.trans (Int.mul_le_mul_of_nonneg_right le hb))) high

#print axioms no_short_proof
end FoxCost
