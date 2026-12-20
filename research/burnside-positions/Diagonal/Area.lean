-- codex-2f29. Algebra for exact commutator and square lengths.
import CycleSpace
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace Burnside5.Burnside.Cycles
open Module

variable {G : Type} [Group G]

def bracket (x y : G) := x*y*x⁻¹*y⁻¹

/-- Deleting a crossing pair in the boundary of the single polygon. -/
theorem crossing (x a y b c d : G) :
    let t := c*b*a
    x*a*y*b*x⁻¹*c*y⁻¹*d = bracket (x*a*t⁻¹) (t*(y*b*a)*t⁻¹) * (t*d) := by
  dsimp only [bracket]
  group

theorem threeSquares (t x y : G) :
    let v := t*x
    t^2 * bracket x y = (v*(x⁻¹*v*y)*v⁻¹)^2 * (v*(y⁻¹*v⁻¹)*v⁻¹)^2 * v^2 := by
  simp only [bracket,sq]
  group

def handles (L : List (G × G)) := (L.map (fun p => bracket p.1 p.2)).prod
def squares (L : List G) := (L.map (fun w => w^2)).prod

theorem convertHandles (L : List (G × G)) (t : G) :
    ∃ S : List G, S.length = 2*L.length+1 ∧ squares S = t^2 * handles L := by
  induction L generalizing t with
  | nil => exact ⟨[t],rfl,by simp [squares,handles]⟩
  | cons p l ih =>
    let v := t*p.1
    obtain ⟨S,hS,kS⟩ := ih v
    refine ⟨v*(p.1⁻¹*v*p.2)*v⁻¹ :: v*(p.2⁻¹*v⁻¹)*v⁻¹ :: S,?_,?_⟩
    · simp only [List.length_cons,hS]
      omega
    · change _ * (_ * squares S) = t^2 * (bracket p.1 p.2 * handles l)
      rw [kS,← mul_assoc (t^2),threeSquares]
      simp only [v,mul_assoc]

theorem squareUpper (L : List (G × G)) :
    ∃ S : List G, S.length = 2*L.length+1 ∧ squares S = handles L := by
  simpa only [one_pow,one_mul] using convertHandles L 1

variable {V : Type} [AddCommGroup V] [Module Bit V] {ι : Type} [Fintype ι]

theorem testRank (q : V → V → Bit) (nondeg : ∀ u, (∀ v, q u v = 0) → u = 0)
    (test : V →ₗ[Bit] (ι → Bit)) (cover : ∀ u, test u = 0 → ∀ v, q u v = 0) :
    finrank Bit V ≤ Fintype.card ι := by
  have hi : Function.Injective test := by
    intro x y he
    exact sub_eq_zero.mp (nondeg _ (cover _ (by rw [map_sub,he,sub_self])))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

variable (q : V → V → Bit) (nondeg : ∀ u, (∀ v, q u v = 0) → u = 0)
variable (a b : ι → V →ₗ[Bit] Bit)
include nondeg

theorem commLower
    (e : ∀ u v, q u v = ∑ i, (a i u * b i v + b i u * a i v)) :
    finrank Bit V ≤ 2 * Fintype.card ι := by
  let t : V →ₗ[Bit] ((ι ⊕ ι) → Bit) := LinearMap.pi (Sum.elim a b)
  rw [two_mul,← Fintype.card_sum]
  apply testRank q nondeg t
  intro u h v
  have ha (i : ι) : a i u = 0 := congrFun h (Sum.inl i)
  have hb (i : ι) : b i u = 0 := congrFun h (Sum.inr i)
  simp [e u v,ha,hb]

/-- At least one square contributes. The diagonal of the alternating
    pairing makes one of the recorded coordinates redundant. -/
theorem mixedLower {n : ℕ} (s : Fin (n+1) → V →ₗ[Bit] Bit) (alt : ∀ u, q u u = 0)
    (e : ∀ u v, q u v = (∑ i, (a i u * b i v + b i u * a i v)) +
                         ∑ j, s j u * s j v) :
    finrank Bit V + 1 ≤ 2 * Fintype.card ι + (n+1) := by
  let t : V →ₗ[Bit] (((ι ⊕ ι) ⊕ Fin n) → Bit) :=
    LinearMap.pi (Sum.elim (Sum.elim a b) (fun j => s j.succ))
  have p := testRank q nondeg t (by
    intro u h v
    have ha (i : ι) : a i u = 0 := congrFun h (Sum.inl (Sum.inl i))
    have hb (i : ι) : b i u = 0 := congrFun h (Sum.inl (Sum.inr i))
    have hs (j : Fin n) : s j.succ u = 0 := congrFun h (Sum.inr j)
    have h0 := alt u
    rw [e,Fin.sum_univ_succ (f := fun j => s j u * s j u)] at h0
    simp [ha,hb,hs] at h0
    rw [e,Fin.sum_univ_succ (f := fun j => s j u * s j v)]
    simp [ha,hb,hs,h0])
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin] at p
  omega

#print axioms crossing
#print axioms threeSquares
#print axioms convertHandles
#print axioms squareUpper
#print axioms testRank
#print axioms commLower
#print axioms mixedLower
end Burnside5.Burnside.Cycles
