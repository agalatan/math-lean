-- Burnside5/Core/Avoidance.lean
import Burnside5.Core.FiberCRT
import Burnside5.Core.SubnormalKernel
import Burnside5.Core.FiberImage

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual JI LF
variable {G : Type} [Group G]

/-- A function of one argument in the residual, compatible with the
just-infinite quotients and with infinite range in each one, avoids any
finite family of translates of subnormal subgroups of infinite index. -/
theorem avoid [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (f : G → G)
    (compatible : ∀ D : Subgroup G, ∀ [D.Normal], Kernel D → ∀ k l : G,
      QuotientGroup.mk' D k = QuotientGroup.mk' D l →
      QuotientGroup.mk' D (f k) = QuotientGroup.mk' D (f l))
    (large : ∀ D : Subgroup G, ∀ [D.Normal], Kernel D →
      ¬ ((QuotientGroup.mk' D) '' (f '' (K G : Set G))).Finite)
    {I : Type} [Fintype I] (H : I → Subgroup G)
    (sub : ∀ i, (H i).IsSubnormal) (hi : ∀ i, ¬ (H i).FiniteIndex)
    (T : Set G) (ht : T.Finite) :
    ∃ k ∈ K G, ∀ i, ∀ t ∈ T, t⁻¹ * f k ∉ H i := by
  classical
  have : Group.IsPerfect (K G) := perfect h
  choose D kd le using fun i => subnormal_kernel h (sub i) (hi i)
  let m := fun i => (D i).subgroupOf (K G)
  let s := Finset.univ.image m
  have mx : ∀ M ∈ s, MaxNormal M := by
    intro M hM
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hM
    exact (restriction h (kd i)).1
  have localChoice (M : Subgroup (K G)) :
      ∃ b : K G, ∀ i, m i = M → ∀ t ∈ T, t⁻¹ * f b.val ∉ D i := by
    by_cases hm : M ∈ s
    · obtain ⟨A,ka,eq,_⟩ := extension h (mx M hm)
      have := ka.1
      let q := QuotientGroup.mk' A
      have fail : ¬ q '' (f '' (K G : Set G)) ⊆ q '' T :=
        fun e => large A ka ((ht.image q).subset e)
      obtain ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,out⟩ := Set.not_subset.mp fail
      refine ⟨⟨z,hz⟩,?_⟩
      intro i em t ht' he
      have ee : D i = A := congrArg Subtype.val
        ((correspondence h).injective (a₁ := ⟨D i,kd i⟩) (a₂ := ⟨A,ka⟩)
          (Subtype.ext (em.trans eq.symm)))
      rw [ee] at he
      exact out ⟨t,ht',QuotientGroup.eq.mpr he⟩
    exact ⟨1,fun i e => (hm (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)).elim⟩
  choose b hb using localChoice
  obtain ⟨k,hk⟩ := crt s mx b
  refine ⟨k.val,k.property,?_⟩
  intro i t tin bad
  have := (kd i).1
  have e : QuotientGroup.mk' (D i) (b (m i)).val = QuotientGroup.mk' (D i) k.val :=
    QuotientGroup.eq.mpr (hk (m i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  apply hb (m i) i rfl t tin
  apply QuotientGroup.eq.mp
  exact (QuotientGroup.eq.mpr (le i bad)).trans ((compatible _ (kd i) _ _ e).symm)

end Burnside.Fibers

end Burnside5
