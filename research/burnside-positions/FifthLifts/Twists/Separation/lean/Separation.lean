-- codex-2f29. A finite stage tests conjugators as well as fifth roots.
import PairTest

namespace Fifth.Separation
open Subgroup Kernel Syllable Burnside5.Burnside
open Burnside5.Burnside.TwistTwoResidualAndQuotients

abbrev F := FreeGroup Bool
def x : F := FreeGroup.of true
def y : F := FreeGroup.of false

def test (s : String) : F := cm (FortyTwo.word x y) (checkedWord x y s)
def twist (pos : Bool) : F :=
  cm y (cj y x * y ^ exponent pos * (cj y (x ^ 2))⁻¹)

def ball (n : ℕ) (g : F) : Prop :=
  ∃ l : List (Bool × Bool), l.length ≤ n ∧ g = FreeGroup.mk l

theorem exhaust (g : F) : ∃ n, ball n g := by
  refine Quot.inductionOn g ?_
  intro l
  exact ⟨l.length,l,le_rfl,rfl⟩

/-- The extra relations can be empty, or all the other commutations. -/
def laws (pos : Bool) (extra : Set String) : Set F :=
  insert (twist pos) (test '' extra)

def stage (pos : Bool) (extra : Set String) (n : ℕ) : Subgroup F :=
  closure {w | ∃ g, ball n g ∧
    (w = g^5 ∨ ∃ r ∈ laws pos extra, w = g * r * g⁻¹)}

def full (pos : Bool) (extra : Set String) : Subgroup F :=
  normalClosure (Set.range (fun g : F => g^5) ∪ laws pos extra)

variable (pos : Bool) (extra : Set String)

theorem grows : Monotone (stage pos extra) := by
  intro m n h
  apply closure_mono
  rintro _ ⟨g,⟨l,hl,e⟩,hr⟩
  exact ⟨g,⟨l,hl.trans h,e⟩,hr⟩

theorem stages : (⨆ n, stage pos extra n) = full pos extra := by
  apply le_antisymm
  · apply iSup_le
    intro n
    apply (closure_le _).mpr
    rintro w ⟨g,_,rfl|⟨r,hr,rfl⟩⟩
    · exact subset_normalClosure (Or.inl ⟨g,rfl⟩)
    · exact (inferInstance : (normalClosure _).Normal).conj_mem _
        (subset_normalClosure (Or.inr hr)) g
  · unfold full
    rw [normalClosure]
    apply (closure_le _).mpr
    intro z hz
    obtain ⟨v,hv,hz'⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨g,rfl⟩ := isConj_iff.mp hz'
    rcases hv with ⟨w,rfl⟩ | h
    · obtain ⟨n,hn⟩ := exhaust (g*w*g⁻¹)
      apply le_iSup (stage pos extra) n
      apply subset_closure
      refine ⟨_,hn,Or.inl ?_⟩
      exact map_pow (MulAut.conj g) w 5
    · obtain ⟨n,hn⟩ := exhaust g
      exact le_iSup (stage pos extra) n (subset_closure ⟨_,hn,Or.inr ⟨_,h,rfl⟩⟩)

theorem stage_iff (z : F) : z ∈ full pos extra ↔ ∃ n, z ∈ stage pos extra n := by
  rw [← stages]
  exact mem_iSup_of_directed (grows pos extra).directed_le

local notation "j" => exponent pos
local notation "T" => TwistGroup j

def proj : F →* T := (twistProj j).comp Free.π

theorem proj_test (s : String) :
    proj pos (test s) = cm (FortyTwo.word (twistU j) (twistA j)) (testElement pos s) := by
  have t : proj pos ∘ Short.letter x y = Short.letter (twistU j) (twistA j) := by
    funext c
    simp only [Function.comp_apply]
    unfold Short.letter
    split_ifs <;> rfl
  unfold test cm cj checkedWord testElement
  simp only [map_inv,map_mul,FortyTwo.naturality,map_list_prod,List.map_map,t]
  rfl

theorem quotient_test (z : F) :
    z ∈ full pos extra ↔ proj pos z ∈ normalClosure ((proj pos ∘ test) '' extra) := by
  let L := full pos extra
  have hn : L.Normal := by unfold L full; infer_instance
  let N := normalClosure ((proj pos ∘ test) '' extra)
  have sur : Function.Surjective (proj pos) :=
    (QuotientGroup.mk'_surjective (TwistRel j)).comp
      (QuotientGroup.mk'_surjective Free.relations)
  have sub : (proj pos).ker ≤ L := by
    have r : Free.π.ker ≤ L := by
      change (QuotientGroup.mk' Free.relations).ker ≤ _
      rw [QuotientGroup.ker_mk']
      exact normalClosure_mono Set.subset_union_left
    have a : (TwistRel j) ≤ L.map Free.π := by
      have n : (L.map Free.π).Normal :=
        Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective Free.relations)
      apply normalClosure_le_normal
      apply Set.singleton_subset_iff.mpr
      refine ⟨twist pos,subset_normalClosure (Or.inr (Set.mem_insert _ _)),?_⟩
      simp only [twist,twistRelWord,cm,cj,map_inv,map_mul,map_zpow,map_pow]
      rfl
    intro w hw
    have b : Free.π w ∈ TwistRel j := (QuotientGroup.eq_one_iff _).mp hw
    have c : w ∈ (L.map Free.π).comap Free.π := a b
    rwa [comap_map_eq,sup_eq_left.mpr r] at c
  have image : L.map (proj pos) = N := by
    unfold L full
    rw [map_normalClosure _ _ sur]
    apply le_antisymm
    · apply normalClosure_le_normal
      rintro _ ⟨w,⟨v,rfl⟩|h,rfl⟩
      · rw [map_pow,twistGroup_five]
        exact one_mem _
      rcases h with rfl | ⟨s,hs,rfl⟩
      · have ht : proj pos (twist pos) = 1 := by
          simp only [twist,cm,cj,map_inv,map_mul,map_zpow,map_pow]
          exact Triangle.cm_one_iff.mpr (twistGroup_twistTest j)
        rw [ht]
        exact one_mem _
      · exact subset_normalClosure ⟨s,hs,rfl⟩
    · apply normalClosure_mono
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨test s,Or.inr (Or.inr ⟨s,hs,rfl⟩),rfl⟩
  change z ∈ L ↔ z ∈ N.comap (proj pos)
  rw [← image,comap_map_eq,sup_eq_left.mpr sub]

/-- For an individual commutation, the bounded test is exact in the limit.
The extra relations may be all the other entries of its list. -/
theorem isolate (s : String) :
    (∀ n, test s ∉ stage pos extra n) ↔
      proj pos (test s) ∉ normalClosure ((proj pos ∘ test) '' extra) := by
  rw [← quotient_test, stage_iff, not_exists]

theorem fails (s : String) (h : ∀ n, test s ∉ stage pos extra n) :
    ¬ Commute (FortyTwo.word (twistU j) (twistA j)) (testElement pos s) := by
  intro eq
  apply (isolate pos extra s).mp h
  rw [proj_test,Triangle.cm_one_iff.mpr eq]
  exact one_mem _

/-- No compiled finite group table is needed for this implication. -/
theorem infinite_of_failure (s : String)
    (h : ¬ Commute (FortyTwo.word (twistU j) (twistA j)) (testElement pos s)) :
    Infinite Free.B := by
  rw [← not_finite_iff_infinite]
  apply (free_infinite_of_twistGroup_infinite j).1
  intro fin
  have he := Triangle.cm_one_iff.mpr ((twistGroup_finiteness_equiv j).2.1.mp fin)
  apply h
  dsimp only [testElement]
  rw [he,mul_one,mul_inv_cancel]
  exact Commute.one_right _

theorem infinite_of_stages (s : String) (h : ∀ n, test s ∉ stage pos extra n) :
    Infinite Free.B := infinite_of_failure pos s (fails pos extra s h)

/-- A finite family of targets can be searched without fixing a surviving index. -/
theorem infinite_of_any (h : ∀ n, ∃ s ∈ words pos, test s ∉ stage pos extra n) :
    Infinite Free.B := by
  suffices ∃ s ∈ words pos, ∀ n, test s ∉ stage pos extra n by
    obtain ⟨s,_,hs⟩ := this
    exact infinite_of_stages pos extra s hs
  by_contra! hno
  have compact (l : List String) (h : ∀ s ∈ l, ∃ n, test s ∈ stage pos extra n) :
      ∃ n, ∀ s ∈ l, test s ∈ stage pos extra n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons s l ih =>
      obtain ⟨m,hm⟩ := h s (List.mem_cons_self ..)
      obtain ⟨n,hn⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      refine ⟨max m n,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact grows pos extra (le_max_left m n) hm
      · exact grows pos extra (le_max_right m n) (hn _ ht)
  obtain ⟨n,hn⟩ := compact _ hno
  obtain ⟨s,hs,hf⟩ := h n
  exact hf (hn s hs)

#print axioms exhaust
#print axioms grows
#print axioms stages
#print axioms stage_iff
#print axioms proj_test
#print axioms quotient_test
#print axioms isolate
#print axioms fails
#print axioms infinite_of_failure
#print axioms infinite_of_stages
#print axioms infinite_of_any

end Fifth.Separation
