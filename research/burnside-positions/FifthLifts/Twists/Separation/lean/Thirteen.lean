-- codex-2f29, #167. One omitted test, with four choices of which to omit.
import OmitFour

namespace Fifth.Omit
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Kernel (conjugate words testElement checkedWord)
open Table (starts)

def name (i : ℕ) := (words false)[(starts false).idxOf i]?.getD ""

def keep (i : ℕ) := (starts false).filter (· != i)
def tests (i : ℕ) := (keep i).map name

theorem spellings : choices.map name =
    ["XYXYXXyyx","yxyyxYX","XYXYXYYXyyxy","yxYx"] := by decide

private theorem names : (starts false).map name = words false := by decide

private theorem same (i : ℕ) (hi : i ∈ starts false) :
    mark i = testElement false (name i) := by
  have m := Marks.matching false
  rw [← names,List.map_map] at m
  rw [mark,ite_eq_left hi]
  exact List.map_inj_left.mp m i hi

private theorem subset (i : ℕ) (hi : i ∈ ten) : i ∈ starts false :=
  (show ∀ j ∈ ten, j ∈ starts false by decide) i hi

private theorem cover (i : ℕ) (hi : i ∈ choices) (H : Subgroup T)
    (all : ∀ s ∈ tests i, testElement false s ∈ H) :
    ∀ s ∈ words false, testElement false s ∈ H := by
  have rest (j : ℕ) (hj : j ∈ starts false) (ne : j ≠ i) : mark j ∈ H := by
    rw [same j hj]
    apply all
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,by simpa using ne⟩,rfl⟩
  intro s hs
  rw [← names] at hs
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  rw [← same j hj]
  by_cases e : j = i
  · rw [e]
    exact recover i hi H (fun k hk ↦ rest k (subset k hk))
  · exact rest j hj e

theorem thirteen (i : ℕ) (hi : i ∈ choices) :
    (tests i).length = 13 ∧
    closure {g | g ∈ (tests i).map (testElement false)} =
      Residual.K (TwistGroup (Syllable.exponent false)) := by
  refine ⟨(show ∀ j ∈ choices, (tests j).length = 13 by decide) i hi,?_⟩
  rw [← Marks.alone false]
  apply le_antisymm
  · apply closure_mono
    intro g hg
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    rw [← names]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,(List.mem_filter.mp hj).1,rfl⟩,rfl⟩
  · apply (closure_le _).mpr
    intro g hg
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
    exact cover i hi _ (fun t ht ↦ subset_closure (List.mem_map.mpr ⟨t,ht,rfl⟩)) s hs

/-- The reduction works in any marked negative pair and for any centralizing element. -/
theorem extend_tests {G : Type} [Group G] (i : ℕ) (hi : i ∈ choices)
    (h : Five G) (u a w : G) (ht : TwistTest a u (-2))
    (pass : ∀ s ∈ tests i, Commute w (checkedWord u a s)) :
    ∀ s ∈ words false, Commute w (checkedWord u a s) := by
  let f := twistGroupLift (-2) h a u ht
  have my : f y = a := (twistGroup_lift_spec (-2) h a u ht).1
  have mx : f x = u := (twistGroup_lift_spec (-2) h a u ht).2.1
  have eval (s : String) : f (testElement false s) = checkedWord u a s := by
    have t : f ∘ Short.letter x y = Short.letter u a := by
      funext c
      simp only [Function.comp_apply]
      unfold Short.letter
      split_ifs <;> simp [mx,my]
    change f (checkedWord x y s) = _
    simp only [checkedWord,cm,cj,map_mul,map_inv,map_list_prod,List.map_map,t,mx,my]
  let H := (centralizer ({w} : Set G)).comap f
  have eq (s : String) : testElement false s ∈ H ↔ Commute w (checkedWord u a s) := by
    change f (testElement false s) ∈ centralizer ({w} : Set G) ↔ _
    rw [eval,mem_centralizer_iff]
    exact ⟨fun h ↦ h w (Set.mem_singleton _),fun h ↦ by rintro _ rfl; exact h.eq⟩
  intro s hs
  exact (eq s).mp (cover i hi H (fun t ht ↦ (eq t).mpr (pass t ht)) s hs)

theorem criterion {G : Type} [Group G] (i : ℕ) (hi : i ∈ choices)
    (h : Five G) (u a : G) (ht : TwistTest a u (-2)) :
    Finite (closure ({u,a} : Set G)) ↔
      ∀ s ∈ tests i, Commute (FortyTwo.word u a) (checkedWord u a s) := by
  constructor
  · intro fin s _
    rw [(FortyTwo.pair_iff h u a).mp fin]
    exact Commute.one_left _
  · intro pass
    exact (Kernel.test_pair false h u a ht).mpr (extend_tests i hi h u a _ ht pass)

#print axioms spellings
#print axioms thirteen
#print axioms extend_tests
#print axioms criterion

end Fifth.Omit
