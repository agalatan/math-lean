-- codex-2f29. A common residual generator for the two doubling twists.
import TwoShears
import InfinitePermAndTwistRow
import Burnside5.Core.JIWord

namespace Burnside5.Burnside.TwistCase
open Subgroup TwistRow Residual InfinitePermAndTwistRow
variable {G : Type*} [Group G] {a u : G} {k : ℕ}

def defect (a u : G) (i : ℕ) :=
  cm a (cm ((cj a u) ^ i) (cj (cj a u) u)⁻¹)

theorem second (ht : Twist a u k) (i : ℕ) :
    Twist a (a^i * u) k ↔ defect a u i = 1 := by
  let b := cj a u
  let c := cj b u
  let w := b * a ^ k * c⁻¹
  let d := cm (b ^ i) c⁻¹
  have hw : Commute a w := ht
  have v : cj a (a^i * u) = b := by unfold b cj; group
  have h : b * a ^ k * (cj b (a ^ i * u))⁻¹ = w * d⁻¹ := by
    have e : cj b (a^i * u) = cj c (b^i) := by
      have m : b ^ i = u⁻¹ * a ^ i * u := by
        clear v d
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, ih, pow_succ]; unfold b cj; group
      unfold c cj
      rw [m]
      group
    rw [e]
    unfold w d cm cj
    group
  unfold Twist
  rw [v,h,defect,Triangle.cm_one_iff]
  change Commute a (w * d⁻¹) ↔ Commute a d
  constructor
  · intro step
    simpa using (hw.inv_right.mul_right step).inv_right
  · exact fun t => hw.mul_right t.inv_right

theorem finite_test (five : Five G) (hk : k = 2 ∨ k = 3) (ht : Twist a u k)
    (i : ℕ) (nz : i % 5 ≠ 0) :
    Finite (closure ({a,u} : Set G)) ↔ defect a u i = 1 := by
  constructor
  · intro f
    have H := (TwistRow.finite_pair_iff five a u k ht).mp f
    have e : Commute (cj a u) (cj (cj a u) u) := by
      have m := H.map (MulAut.conj u⁻¹).toMonoidHom
      simpa [MulAut.conj_apply, cj] using m
    unfold defect
    rw [Triangle.cm_one_iff.mpr (e.pow_left i).inv_right]
    simp [cm,cj]
  · intro f
    exact TwoShears.finite_of_two five a u k 0 i hk (Ne.symm nz)
      (by simpa using ht) ((second ht i).mpr f)

theorem marked (ht : Twist a u k) : TwistTest a u k := by
  unfold TwistTest
  rw [zpow_natCast, show cj a (u^2) = cj (cj a u) u by unfold cj; rw [pow_two]; group]
  exact ht

theorem map_twist {D : Type*} [Group D] (f : G →* D) (ht : Twist a u k) :
    Twist (f a) (f u) k := by
  simpa only [Twist, Commute, SemiconjBy, cj,map_mul,map_inv,map_pow] using congrArg f ht.eq

theorem map_defect {D : Type*} [Group D] (f : G →* D) (a u : G) (i : ℕ) :
    f (defect a u i) = defect (f a) (f u) i := by
  simp only [defect,cm,cj,map_mul,map_inv,map_pow]

theorem residual (five : Five G) (hk : k = 2 ∨ k = 3) (ht : Twist a u k)
    (i : ℕ) (nz : i % 5 ≠ 0) : defect a u i ∈ K G := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have h := five_of_surjective five f (QuotientGroup.mk'_surjective N)
  apply (QuotientGroup.eq_one_iff _).mp
  change f (defect a u i) = 1
  rw [map_defect]
  exact (finite_test h hk (map_twist f ht) i nz).mp inferInstance

theorem quotient (five : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k) (i : ℕ) (nz : i % 5 ≠ 0) :
    Finite (G ⧸ normalClosure ({defect a u i} : Set G)) := by
  let L := normalClosure ({defect a u i} : Set G)
  let f := QuotientGroup.mk' L
  have sur := QuotientGroup.mk'_surjective L
  have h := five_of_surjective five f sur
  have e := generated_of_surjective gen f sur
  have z : f (defect a u i) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  rw [map_defect] at z
  have fin := (finite_test h hk (map_twist f ht) i nz).mpr z
  rw [e] at fin
  exact Finite.of_surjective _ (Subgroup.topEquiv (G := G ⧸ L)).surjective

theorem internal (five : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k) (i : ℕ) (nz : i % 5 ≠ 0) :
    normalClosure ({⟨defect a u i,residual five hk ht i nz⟩} : Set (K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (twist_normal_generator five gen k (marked ht)).2
  exact (JI.single_relation five _).mp (quotient five gen hk ht i nz)

end Burnside5.Burnside.TwistCase
