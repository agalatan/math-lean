-- codex-2f29. A uniform local test for finite orbits in every B-action.
import Finitary
import MidpointTable

namespace Burnside5.Burnside.Cycles
open Subgroup Free Residual Descent
universe v

def defect : B := cm (u x y 2) (u x y 3)

theorem mapU {G H : Type} [Group G] [Group H] (f : G →* H) (a b : G) (n : ℕ) :
    f (u a b n) = u (f a) (f b) n := by
  have h (k : ℕ) : (f (stage a b k).1, f (stage a b k).2) = stage (f a) (f b) k := by
    induction k with
    | zero => simp [stage,cj]
    | succ k ih =>
      rw [stage,stage,← ih]
      simp only [Descent.next,cj,map_mul,map_inv,map_pow]
  rw [u,u,← h]
  simp [diff]

theorem defectIndex : (normalClosure ({defect} : Set B)).FiniteIndex := by
  let L := normalClosure ({defect} : Set B)
  let π := QuotientGroup.mk' L
  have sur := QuotientGroup.mk'_surjective L
  have eq : π defect = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have c : Commute (u (π x) (π y) 2) (u (π x) (π y) 3) := by
    apply Triangle.cm_one_iff.mp
    simpa only [defect,cm,cj,map_inv,map_mul,mapU] using eq
  have k := oneCommutes (five_of_surjective five π sur) (π x) (π y) 2 c
  unfold small at k
  rw [generated_of_surjective generated π sur] at k
  exact finiteIndex_iff_finite_quotient.mpr
    (@Finite.of_equiv _ _ k (Subgroup.topEquiv (G := B ⧸ L)).toEquiv)

theorem defectResidual : normalClosure ({defect} : Set B) = K B := by
  have := defectIndex
  refine le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)) (K_le _)
  apply mem_K_iff_normal.mpr
  intro N _ _
  let π := QuotientGroup.mk' N
  have sur := QuotientGroup.mk'_surjective N
  have c := (returns (five_of_surjective five π sur) (π x) (π y)).1
  apply (QuotientGroup.eq_one_iff _).mp
  change π defect = 1
  simpa only [defect,cm,cj,map_inv,map_mul,mapU] using Triangle.cm_one_iff.mpr c

/-- All the translates in this test can be chosen before the action is known. -/
theorem midpointOrbitTest :
    ∃ T : Set B, T.Finite ∧ ∀ (X : Type v) (_ : MulAction B X) (p : X),
      (MulAction.orbit B p).Finite ↔ ∀ t ∈ T, defect • (t • p) = t • p := by
  have : Group.FG B := Group.fg_iff.mpr ⟨_,generated,by simp⟩
  obtain ⟨T,fin,test⟩ := finiteConjugateTest defect defectIndex
  refine ⟨T,fin,?_⟩
  intro X act p
  let H := MulAction.stabilizer B p
  have iffH : (MulAction.orbit B p).Finite ↔ H.FiniteIndex := by
    rw [finiteIndex_iff, MulAction.index_stabilizer]
    exact ⟨fun f => ((Set.ncard_pos f).mpr ⟨p,MulAction.mem_orbit_self _⟩).ne',
      Set.finite_of_ncard_ne_zero⟩
  rw [iffH]
  constructor
  · intro fi t _
    have ht : t⁻¹*defect*t ∈ K B := by
      rw [← defectResidual]
      apply conjugatesOfSet_subset_normalClosure
      exact Group.mem_conjugatesOfSet_iff.mpr ⟨defect,Set.mem_singleton _,
        isConj_iff.mpr ⟨t⁻¹,by rw [inv_inv]⟩⟩
    have e := MulAction.mem_stabilizer_iff.mp (K_le H ht)
    rw [mul_smul,mul_smul] at e
    simpa only [smul_inv_smul] using congrArg (fun q => t • q) e
  · intro h
    have := defectIndex
    exact finiteIndex_of_le (test H (by
      intro t ht
      apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul,mul_smul,h t ht,inv_smul_smul]))

#print axioms mapU
#print axioms defectIndex
#print axioms defectResidual
#print axioms midpointOrbitTest
end Burnside5.Burnside.Cycles
