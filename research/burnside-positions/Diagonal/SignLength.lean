-- codex-2f29. Two tests for the ordinary question in the free group itself.
import FlipResidual
import Area
namespace Burnside5.Burnside.Cycles
open Subgroup Free
abbrev Words := FreeGroup Bool

def fa : Words := FreeGroup.of false
def fb : Words := FreeGroup.of true
def centralWord : Words := (fa*fb)^5

def baseLaws : Set Words :=
  {fa^5,fb^5,centralWord^2} ∪ Set.range (fun w : Words => bracket centralWord w)

def fifthWords : Subgroup Words := closure (Set.range fun w : Words => w^5)

def pairLaws : Set Words :=
  Set.range fun p : Words × Words => bracket (p.1^5) (p.2^5)

def squareLaws : Set Words := Set.range fun w : fifthWords => w.val^2

private theorem commEq {G : Type} [Group G] (x y : G) : bracket x y = 1 ↔ Commute x y := by
  rw [bracket,commute_iff_eq,mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

theorem finiteKills (fin : Finite B) : centralWord ∈ normalClosure (baseLaws ∪ pairLaws) := by
  let L := normalClosure (baseLaws ∪ pairLaws)
  let f := QuotientGroup.mk' L
  have sur := QuotientGroup.mk'_surjective L
  have kills (w : Words) (h : w ∈ baseLaws ∪ pairLaws) : f w = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure h)
  have gen : closure ({f fa, f fb} : Set (Words ⧸ L)) = ⊤ := by
    have eq : Set.range (FreeGroup.of : Bool → Words) = {fa,fb} := by
      ext w
      constructor
      · rintro ⟨b,rfl⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        rintro (rfl|rfl)
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
    rw [← Set.image_pair,← eq,← MonoidHom.map_closure,FreeGroup.closure_range_of,
      Subgroup.map_top,MonoidHom.range_eq_top.mpr sur]
  change centralWord ∈ L
  apply (QuotientGroup.eq_one_iff _).mp
  change f ((fa*fb)^5) = 1
  rw [map_pow,map_mul]
  apply transferKills
  · intro N _ fiveQ
    let π := QuotientGroup.mk' N
    have g := Residual.generated_of_surjective gen π (QuotientGroup.mk'_surjective N)
    have onto := MonoidHom.range_eq_top.mp ((range_lift fiveQ _ _).trans g)
    exact Finite.of_surjective _ onto
  · rw [← map_pow]
    exact kills _ (Or.inl (Or.inl (Or.inl rfl)))
  · rw [← map_pow]
    exact kills _ (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  · intro x y
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    apply (commEq _ _).mp
    have e := kills _ (Or.inr (show bracket (x^5) (y^5) ∈ pairLaws from ⟨(x,y),rfl⟩))
    simpa only [bracket,map_mul,map_inv,map_pow] using e
  · intro z
    obtain ⟨z,rfl⟩ := sur z
    apply (commEq _ _).mp
    have e := kills (bracket centralWord z) (Or.inl (Or.inr ⟨z,rfl⟩))
    simpa only [centralWord,bracket,map_mul,map_inv,map_pow] using e
  · simpa only [centralWord,map_mul,map_pow] using
      kills (centralWord^2) (Or.inl (Or.inl (Or.inr (Or.inr rfl))))


theorem pairsIntoSquares :
    normalClosure (baseLaws ∪ pairLaws) ≤ normalClosure (baseLaws ∪ squareLaws) := by
  let L := normalClosure (baseLaws ∪ squareLaws)
  let f := QuotientGroup.mk' L
  have inv (w : Words) (h : w ∈ fifthWords) : (f w)⁻¹ = f w := by
    apply inv_eq_iff_mul_eq_one.mpr
    rw [← sq,← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Or.inr ⟨⟨w,h⟩,rfl⟩))
  apply normalClosure_le_normal
  rintro w (h|⟨⟨u,v⟩,rfl⟩)
  · exact subset_normalClosure (Or.inl h)
  · have hu : u^5 ∈ fifthWords := subset_closure ⟨u,rfl⟩
    have hv : v^5 ∈ fifthWords := subset_closure ⟨v,rfl⟩
    have h := inv _ (fifthWords.mul_mem hu hv)
    rw [map_mul,mul_inv_rev,inv _ hv,inv _ hu] at h
    change bracket (u^5) (v^5) ∈ L
    apply (QuotientGroup.eq_one_iff _).mp
    change f (bracket (u^5) (v^5)) = 1
    simpa only [bracket,map_mul,map_inv] using (commEq _ _).mpr
      (show Commute (f (u^5)) (f (v^5)) from h.symm)

theorem squaresForce (s : centralWord ∈ normalClosure (baseLaws ∪ squareLaws)) : Finite B := by
  by_contra nf
  obtain ⟨E,i,a,b,h⟩ := witnessCriterion.mp nf
  let f : Words →* E := FreeGroup.lift fun j => cond j b a
  have ha : f fa = a := by simp [f,fa]
  have hb : f fb = b := by simp [f,fb]
  have hd : f centralWord = (a*b)^5 := by rw [centralWord,map_pow,map_mul,ha,hb]
  have ab (w : Words) (hw : w ∈ fifthWords) (z : Words) (hz : z ∈ fifthWords) :
      Commute (f w) (f z) := by
    induction hw using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨r,rfl⟩ := hu
      rw [map_pow]
      induction hz using Subgroup.closure_induction with
      | mem v hv =>
        obtain ⟨t,rfl⟩ := hv
        rw [map_pow]
        exact h.commute _ _
      | one => rw [map_one]; exact Commute.one_right _
      | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂
      | inv _ _ k => rw [map_inv]; exact k.inv_right
    | one => rw [map_one]; exact Commute.one_left _
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂
    | inv _ _ k => rw [map_inv]; exact k.inv_left
  have two (w : Words) (hw : w ∈ fifthWords) : (f w)^2 = 1 := by
    induction hw using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨r,rfl⟩ := hu
      rw [map_pow,h.ten]
    | one => rw [map_one,one_pow]
    | mul r t hr ht h₁ h₂ => rw [map_mul,(ab r hr t ht).mul_pow,h₁,h₂,one_mul]
    | inv _ _ k => rw [map_inv,inv_pow,k,inv_one]
  have le : normalClosure (baseLaws ∪ squareLaws) ≤ f.ker := by
    apply normalClosure_le_normal
    intro w hw
    apply MonoidHom.mem_ker.mpr
    rcases hw with (hs|⟨z,rfl⟩)|⟨z,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
      rcases hs with rfl|rfl|rfl
      · rw [map_pow,ha,h.ha]
      · rw [map_pow,hb,h.hb]
      · rw [map_pow,hd,h.ten]
    · simpa only [bracket,map_mul,map_inv,hd] using (commEq _ _).mpr (h.central (f z))
    · rw [map_pow,two _ z.property]
  exact h.nontrivial (hd.symm.trans (MonoidHom.mem_ker.mp (le s)))

theorem pairCriterion :
    Finite B ↔ centralWord ∈ normalClosure (baseLaws ∪ pairLaws) :=
  ⟨finiteKills,fun h => squaresForce (pairsIntoSquares h)⟩

theorem squareCriterion :
    Finite B ↔ centralWord ∈ normalClosure (baseLaws ∪ squareLaws) :=
  ⟨fun h => pairsIntoSquares (finiteKills h),squaresForce⟩

#print axioms finiteKills
#print axioms pairsIntoSquares
#print axioms squaresForce
#print axioms pairCriterion
#print axioms squareCriterion
end Burnside5.Burnside.Cycles
