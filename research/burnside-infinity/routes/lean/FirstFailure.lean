import RadiusThree

/-! Upper bounds for the first failure if B is infinite. Independent of the search. -/
namespace Burnside5.Burnside.FirstFailure
open Residual
abbrev B := Free.B

def pieces := ["x","X","xx","XX","y","Y","yy","YY"]

def read (s : List String) : B :=
  (((s.map String.toList).flatten).map (Short.letter Free.x Free.y)).prod

/-- Syllable and signed-letter budgets, allowing either direction of traversal. -/
def ball (n m : ℕ) : Set B := {z | ∃ s : List String,
    s.length ≤ n ∧ (s.map String.toList).flatten.length ≤ m ∧
    (∀ a ∈ s, a ∈ pieces) ∧ (z = read s ∨ z = (read s)⁻¹)}

/-- The quotient with kernel the finite residual is injective on S. -/
def separates (S : Set B) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u * v⁻¹ ∈ K B → u = v

def left := ["Y","X","y","X","Y","xx","y","XX","Y","xx","y","X","Y","X","y","x","Y","x"]
def right := ["y","X","Y","X","y","xx","Y","XX","y","xx","Y","X","y","X","Y","x","y","x"]

theorem witness :
    read left ∈ ball 18 21 ∧ (read right)⁻¹ ∈ ball 18 21 ∧
    read left * read right = FortyTwo.word Free.x Free.y := by
  refine ⟨⟨left,by decide,by decide,by decide,Or.inl rfl⟩,
    ⟨right,by decide,by decide,by decide,Or.inr rfl⟩,?_⟩
  have t : FortyTwo.letters.toList =
      (left.map String.toList).flatten ++ (right.map String.toList).flatten := by decide
  rw [FortyTwo.word,t,List.map_append,List.prod_append]
  rfl

theorem finite_separates (fin : Finite B) (S : Set B) : separates S := by
  intro u _ v _ h
  have z := MonoidHom.mem_ker.mp (finite_image_kills_K (MonoidHom.id B) h)
  exact mul_inv_eq_one.mp z

theorem free_iff : Finite B ↔ separates (ball 18 21) := by
  refine ⟨fun h => finite_separates h _,fun sep => ?_⟩
  obtain ⟨l,r,e⟩ := witness
  have hm : read left * ((read right)⁻¹)⁻¹ ∈ K B := by
    rw [inv_inv,e]
    exact FortyTwo.mem Free.five _ _
  have f := sep _ l _ r hm
  apply FortyTwo.free_finite_iff.mpr
  rw [← e,f,inv_mul_cancel]

#print axioms witness
#print axioms free_iff
end Burnside5.Burnside.FirstFailure
