-- codex-2f29. Products of conjugates with five independent choices in each position.
import InnerEscape

namespace Burnside5.Burnside.InnerMatches
open Subgroup

def letter (i : Fin 5) : Q := (row 0)⁻¹ * row i
def block (g : Free.B) (i : Fin 5) : Q := π g * letter i * (π g)⁻¹

/-- Adjoin a new factor to any finite injective family. Its conjugator
may be restricted to a prescribed coset of a finite-index subgroup. -/
theorem extend (inf : ¬Finite Free.B) (V : Subgroup Free.B) [V.FiniteIndex] (p : Free.B)
    {α : Type*} [Finite α] (f : α → Q) (inj : Function.Injective f) :
    ∃ g : V, Function.Injective (fun t : α × Fin 5 => f t.1 * block (p * g.val) t.2) := by
  let P := {ij : Fin 5 × Fin 5 // ij.1 ≠ ij.2}
  let a (t : P × α × α) := letter t.1.val.1 * (letter t.1.val.2)⁻¹
  let b (t : P × α × α) := (f t.2.1)⁻¹ * f t.2.2
  have ha (t) : a t ≠ 1 := by
    intro e
    unfold a letter at e
    rw [mul_inv_eq_one, mul_right_inj] at e
    exact t.1.property (row_injective inf e)
  obtain ⟨g,hg⟩ := avoid V p a b ha
  refine ⟨g, ?_⟩
  rintro ⟨s,i⟩ ⟨t,j⟩ eq
  let w := p * g.val
  change f s * block w i = f t * block w j at eq
  by_cases h : i = j
  · subst j
    exact Prod.ext (inj (mul_right_cancel eq)) rfl
  · exfalso
    apply hg (⟨(i,j),h⟩,s,t)
    change π w * (letter i * (letter j)⁻¹) * (π w)⁻¹ = (f s)⁻¹ * f t
    calc
      _ = (f s)⁻¹ * (f s * block w i) * (block w j)⁻¹ := by unfold block; group
      _ = _ := by rw [eq]; group

def product : (n : ℕ) → (Fin n → Free.B) → (Fin n → Fin 5) → Q
  | 0, _, _ => 1
  | n+1, g, i => product n (fun r => g r.succ) (fun r => i r.succ) * block (g 0) (i 0)

/-- At every prescribed length all 5^n choices give distinct products
modulo the locally finite radical. Each position has its own constraint. -/
theorem products (inf : ¬Finite Free.B) (n : ℕ) (V : Fin n → Subgroup Free.B)
    (idx : ∀ i, (V i).FiniteIndex) (p : Fin n → Free.B) :
    ∃ g : Fin n → Free.B, (∀ i, (p i)⁻¹ * g i ∈ V i) ∧ Function.Injective (product n g) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨g,vg,hg⟩ := ih (fun i => V i.succ) (fun i => idx i.succ) (fun i => p i.succ)
    have := idx 0
    obtain ⟨z,hz⟩ := extend inf (V 0) (p 0) _ hg
    let u : Fin (n+1) → Free.B := Fin.cons (p 0 * z.val) g
    refine ⟨u,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [u]
      | succ i => simpa [u] using vg i
    · intro i j e
      have eq : ((fun k : Fin n => i k.succ),i 0) = ((fun k : Fin n => j k.succ),j 0) := by
        apply hz
        simpa [product,u] using e
      funext k
      cases k using Fin.cases with
      | zero => exact congrArg Prod.snd eq
      | succ k => exact congrFun (congrArg Prod.fst eq) k

#print axioms extend
#print axioms products
end Burnside5.Burnside.InnerMatches
