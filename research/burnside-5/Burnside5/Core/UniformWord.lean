-- burnside-5/Burnside5/Core/UniformWord.lean
import Burnside5.Core.MarkedCentralizer

namespace Burnside5.Burnside.PrimitiveCentralizer
open Subgroup Residual Fibers
variable {G : Type} [Group G] {x y : G}

private theorem of_pair {D : Type} [Group D] (q : G →* D) (sx : Solo (q x))
    (sy : Solo (q y)) (nc : ¬ Commute (q x) (q y)) :
    ∃ p : marks x y, kernel p = q.ker := by
  classical
  let l (u : G) := decide (q u = 1)
  have f {v : G} (s : Solo (q v)) : solos l v := by
    intro t
    by_cases c : Commute (q t) (q v)
    · obtain ⟨i,e⟩ := s (q t) c
      exact .inr ⟨i,by simp [l,e]⟩
    · left
      simpa only [l,decide_eq_false_iff_not,cm,cj,map_inv,map_mul] using
        (mt Triangle.cm_one_iff.mp c)
  have r : l ∈ marks x y := by
    refine ⟨by simp [l],?_,?_,?_,?_,f sx,f sy⟩
    · intro u v
      by_cases a : q u = 1 <;> by_cases b : q v = 1 <;> simp [l,a,b]
    · intro u
      by_cases a : q u = 1 <;> simp [l,a]
    · intro u v
      by_cases a : q u = 1 <;> simp [l,a]
    · simpa only [l,decide_eq_false_iff_not,cm,cj,map_inv,map_mul] using
        (mt Triangle.cm_one_iff.mp nc)
  refine ⟨⟨l,r⟩,?_⟩
  ext u
  change decide (q u = 1) = true ↔ q u = 1
  exact decide_eq_true_iff

/-- Under termination, any specified word agrees with one in the residual
on all noncommuting pairs of self-centralizing elements. -/
theorem interpolate (stop : Terminates) (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (v : G) :
    ∃ k ∈ K G, ∀ (D : Type) [Group D] (q : G →* D),
      Solo (q x) → Solo (q y) → ¬ Commute (q x) (q y) → q k = q v := by
  classical
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  have : Group.IsPerfect (K G) := perfect h
  have := marks_compact x y
  let F (p : marks x y) : Spectrum (K G) :=
    ⟨(kernel p).subgroupOf (K G),(JI.restriction h (ji_mark stop h gen p)).1⟩
  have cont : Continuous F := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro k
    have e : (fun p => Spectrum.mark (F p) k) = (fun p : marks x y => p.val k.val) := by
      funext p
      apply Bool.eq_iff_iff.mpr
      rw [Spectrum.mark,decide_eq_true_iff]
      exact Iff.rfl
    rw [show (fun p => (Spectrum.mark ∘ F) p k) = _ from e]
    exact (continuous_apply k.val).comp continuous_subtype_val
  have inj : Function.Injective F := by
    intro p r e
    have eq : kernel p = kernel r := congrArg Subtype.val
      ((JI.correspondence h).injective
        (show JI.correspondence h ⟨kernel p,ji_mark stop h gen p⟩ =
          JI.correspondence h ⟨kernel r,ji_mark stop h gen r⟩ from e))
    apply Subtype.ext
    funext g
    apply Bool.eq_iff_iff.mpr
    change g ∈ kernel p ↔ g ∈ kernel r
    rw [eq]
  let U (a : K G) := {p : marks x y | p.val (v⁻¹*a.val) = true}
  have cl (a : K G) : IsClopen (U a) :=
    (isClopen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun p : marks x y => p.val (v⁻¹*a.val)) from
        (continuous_apply _).comp continuous_subtype_val)
  have cover (p : marks x y) : ∃ a : K G, p ∈ U a := by
    let q := QuotientGroup.mk' (kernel p)
    have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
    have simple := (simple_mark stop h gen p).1
    have := (inferInstance : (K G).Normal).map q sur
    have full : (K G).map q = ⊤ := by
      refine (((isSimpleGroup_iff _).mp simple).2 ((K G).map q)).resolve_left ?_
      intro bot
      have le := (Subgroup.map_eq_bot_iff _).mp bot
      rw [show q.ker = kernel p from QuotientGroup.ker_mk' _] at le
      exact (ji_mark stop h gen p).2.1 (finiteIndex_of_le le)
    obtain ⟨a,ha,e⟩ := (show q v ∈ (K G).map q by rw [full]; exact mem_top _)
    exact ⟨⟨a,ha⟩,QuotientGroup.eq.mp e.symm⟩
  obtain ⟨k,ak⟩ := Spectrum.compact_family F cont inj U cl cover
  refine ⟨k.val,k.property,?_⟩
  intro D g q sx sy nc
  obtain ⟨p,eq⟩ := of_pair q sx sy nc
  obtain ⟨a,ha,e⟩ := ak p
  have m : v⁻¹*k.val ∈ kernel p := by
    simpa only [mul_assoc,mul_inv_cancel_left] using
      (kernel p).mul_mem (show v⁻¹*a.val ∈ kernel p from ha)
        (show a.val⁻¹*k.val ∈ kernel p from e)
  rw [eq,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at m
  exact m.symm

end Burnside5.Burnside.PrimitiveCentralizer
