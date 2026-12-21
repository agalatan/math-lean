-- codex-8e3d, #341
import Triple

/-!
One shifted word in the actual FC quotient of the ordinary Burnside group.
Use free basis (z,a), with y = z^a and b = y^a.
-/
namespace Burnside5.Burnside.OneShift
open Subgroup TwoPositions Residual

variable {G : Type} [Group G]

def square (x v : G) : G :=
  let p := x * v⁻¹
  let q := v⁻¹ * x
  p * q * p⁻¹ * q⁻¹

def test (x y : G) := square x (cj x y⁻¹)

theorem spelling (b y : G) :
    test b y = b*y*b⁻¹*b⁻¹*y⁻¹*b*y*b*y⁻¹*b⁻¹*b⁻¹*y*b*y⁻¹ := by
  unfold test square cj
  group

theorem finite_pair (h : Five G) {x y : G} (e : test x y = 1) :
    Finite (closure ({x,y} : Set G)) := by
  let v := cj x y⁻¹
  let p := x * v⁻¹
  let q := v⁻¹ * x
  change p * q * p⁻¹ * q⁻¹ = 1 at e
  have c : Commute p (cj p v) := by
    rw [show cj p v = q by unfold cj p q; group]
    change p * q = q * p
    have e' : p * q * (q * p)⁻¹ = 1 := by rw [mul_inv_rev, ← mul_assoc]; exact e
    exact mul_inv_eq_one.mp e'
  have small := Fibonacci.finite_pair h c
  let M := closure ({p,v} : Set G)
  have hp : p ∈ M := subset_closure (by simp)
  have hv : v ∈ M := subset_closure (by simp)
  have hx : x ∈ M := by simpa only [p,inv_mul_cancel_right] using M.mul_mem hp hv
  have le : closure ({x,v} : Set G) ≤ M :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hx,hv⟩)
  have ff := (Single.adjacent h x y⁻¹).mp
    (Finite.of_injective _ (Subgroup.inclusion_injective le))
  let N := closure ({x,y⁻¹} : Set G)
  have hy : y ∈ N := by
    simpa only [inv_inv] using N.inv_mem (show y⁻¹ ∈ N from subset_closure (by simp))
  have sub : closure ({x,y} : Set G) ≤ N :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨subset_closure (by simp),hy⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective sub)

def y : Q := cj first shift
def b : Q := cj y shift
def v : Q := cj b y⁻¹
def u : Q := test b y

private theorem qfive : Five Q :=
  five_of_surjective Free.five project (QuotientGroup.mk'_surjective _)

private theorem qgen : closure ({first, shift} : Set Q) = ⊤ :=
  generated_of_surjective Free.generated project (QuotientGroup.mk'_surjective _)

private theorem fgFree : Group.FG Free.B := Group.fg_iff.mpr ⟨_, Free.generated, by simp⟩

private theorem hy : y ∈ edge := subset_closure (by simp [y])
private theorem hb : b ∈ edge := subset_closure (by simp [b,y])
private theorem hv : v ∈ edge :=
  edge.mul_mem (edge.mul_mem (edge.inv_mem (edge.inv_mem hy)) hb) (edge.inv_mem hy)

private theorem hu : u ∈ edge := by
  have p := edge.mul_mem hb (edge.inv_mem hv)
  have q := edge.mul_mem (edge.inv_mem hv) hb
  exact edge.mul_mem (edge.mul_mem (edge.mul_mem p q) (edge.inv_mem p)) (edge.inv_mem q)

/-- Inverting z and multiplying a by z⁻¹ on the left swaps the two factors. -/
theorem reflection :
    ∃ f : Q →* Q, f first = first⁻¹ ∧ edge ≤ edge.comap f ∧ f u = u⁻¹ := by
  have := fgFree
  let L := closure ({first⁻¹, first⁻¹ * shift} : Set Q)
  have hz : first ∈ L := by
    simpa only [inv_inv] using L.inv_mem (show first⁻¹ ∈ L from subset_closure (by simp))
  have ht : shift ∈ L := by
    simpa only [mul_inv_cancel_left] using L.mul_mem hz
      (show first⁻¹ * shift ∈ L from subset_closure (by simp))
  obtain ⟨f,fe,ft⟩ := FC.pairLifts Free.five (FC.rigid Free.five) Free.free _ _
    (top_of_contains_pair qgen L hz ht)
  change f first = first⁻¹ at fe
  change f shift = first⁻¹ * shift at ft
  have fy : f y = y⁻¹ := by
    unfold y cj
    rw [map_mul,map_mul,map_inv,fe,ft]
    group
  have fb : f b = v⁻¹ := by
    unfold v b
    simp only [cj,map_mul,map_inv,fy,ft]
    unfold y cj
    group
  have fv : f v = b⁻¹ := by
    unfold v
    simp only [cj,map_mul,map_inv,fb,fy]
    unfold v cj
    group
  refine ⟨f,fe,?_,?_⟩
  · change closure ({y,b} : Set Q) ≤ edge.comap f
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    change f y ∈ edge ∧ f b ∈ edge
    rw [fy,fb]
    exact ⟨edge.inv_mem hy,edge.inv_mem hv⟩
  · change f (square b v) = (square b v)⁻¹
    simp only [square,map_mul,map_inv,fb,fv,mul_inv_rev,inv_inv,mul_assoc]

theorem trivial_of_membership (k : ℕ) (hk : k % 5 ≠ 0)
    (m : cj u (first ^ k) ∈ edge) : u = 1 := by
  obtain ⟨f,fe,sub,fu⟩ := reflection
  have l : f (cj u (first ^ k)) ∈ edge := sub m
  rw [show f (cj u (first ^ k)) = (cj u (first ^ k)⁻¹)⁻¹ by
    simp only [cj,map_mul,map_inv,map_pow,fe,fu,inv_pow]
    group] at l
  exact TripleEdge.stride k hk (by simpa only [inv_inv] using edge.inv_mem l) hu m

theorem finite_iff (k : ℕ) (hk : k % 5 ≠ 0) :
    Finite Free.B ↔ cj u (first ^ k) ∈ edge := by
  have := fgFree
  constructor
  · intro fin
    have trivial (w : Q) : w = 1 := FC.rigid Free.five ⊥ w (by
      intro x hx
      rw [mem_bot.mp hx]
      simp [cm,cj])
    rw [trivial (cj _ _)]
    exact edge.one_mem
  · intro m
    have small : Finite (closure ({b,y} : Set Q)) :=
      finite_pair qfive (trivial_of_membership k hk m)
    rw [Set.pair_comm] at small
    have mid := (Single.adjacent qfive y shift).mp small
    let L := closure ({y,shift} : Set Q)
    have h₁ : y ∈ L := subset_closure (by simp)
    have h₂ : shift ∈ L := subset_closure (by simp)
    have h₃ : first ∈ L := by
      have eq : shift * y * shift⁻¹ = first := by unfold y cj; group
      rw [← eq]
      exact L.mul_mem (L.mul_mem h₂ h₁) (L.inv_mem h₂)
    rw [show closure ({y,shift} : Set Q) = ⊤ from top_of_contains_pair qgen L h₃ h₂] at mid
    have : Finite Q := Finite.of_surjective (⊤ : Subgroup Q).subtype
      (fun z ↦ ⟨⟨z,mem_top z⟩,rfl⟩)
    apply FC.finite_of_trivial
    exact fun w ↦ FC.rigid Free.five ⊥ w (by
      intro x hx
      rw [mem_bot.mp hx]
      simp [cm,cj])

#print axioms spelling
#print axioms finite_pair
#print axioms reflection
#print axioms trivial_of_membership
#print axioms finite_iff

end Burnside5.Burnside.OneShift
