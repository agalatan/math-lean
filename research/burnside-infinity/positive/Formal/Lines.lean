-- codex-2f29
import Mark
namespace Six
def lines : List Code :=
 [code 0 0 1 0 0 0, code 0 1 1 2 2 4, code 0 1 2 2 2 0,
  code 0 1 4 2 2 1, code 1 0 2 4 4 2, code 1 0 4 3 4 0,
  code 1 1 2 4 4 1, code 1 3 1 3 2 2, code 1 4 1 3 2 2,
  code 1 4 4 0 1 1]
def inThree (x y z c : Code) := ∃ i j k : K, c = i • x + j • y + k • z

def values : List Code := lines.flatMap fun x ↦ ([0,1,2,3,4] : List K).map (· • x)

theorem values_mem (x : Code) (hx : x ∈ lines) (i : K) : i • x ∈ values := by
  refine List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨i,?_,rfl⟩⟩
  have h : ∀ j : K, j ∈ ([0,1,2,3,4] : List K) := by native_decide
  exact h i

def noSums : Bool := values.all fun x ↦ values.all fun y ↦ values.all fun z ↦
    decide (target ≠ x + y + z)
theorem noSums_ok : noSums = true := by native_decide

theorem noThree {x y z : Code} (hx : x ∈ lines) (hy : y ∈ lines) (hz : z ∈ lines) :
    ¬inThree x y z target := by
  rintro ⟨i,j,k,h⟩
  have h₁ := List.all_eq_true.mp noSums_ok _ (values_mem _ hx i)
  have h₂ := List.all_eq_true.mp h₁ _ (values_mem _ hy j)
  exact of_decide_eq_true (List.all_eq_true.mp h₂ _ (values_mem _ hz k)) h
#print axioms noThree
end Six
