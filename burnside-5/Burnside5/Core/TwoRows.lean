-- Burnside5/Core/TwoRows.lean
import Burnside5.Core.Chain
import Burnside5.Core.OldForty

namespace Burnside5

namespace Burnside.TwoRows
open Subgroup Residual LF Descent Words
variable {G : Type} [Group G] {x y : G}

theorem finite_of_rows (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (u : T x y ∈ radical G) (v : T y x ∈ radical G) : Finite G := by
  let f := QuotientGroup.mk' (radical G)
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  have fg : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have gq := generated_of_surjective gen f sur
  have kill {a b : G} (t : T a b ∈ radical G) : Commute (cm (f a) (f b))
      (cj (cm (f a) (f b)) (f a)) := by
    have e : f (T a b) = 1 := (QuotientGroup.eq_one_iff _).mpr t
    apply Square.cm_eq_one.mp
    simpa only [T,D,c,cm,cj,map_inv,map_mul] using e
  have ha := kill u
  have hb := kill v
  rw [show cm (f y) (f x) = (cm (f x) (f y))⁻¹ by unfold cm cj; group] at hb
  have hd := Old.flip_edge hb
  let H := centralizer ({cm (f x) (f y)} : Set (G ⧸ radical G))
  have incl {z} (hz : Commute (cm (f x) (f y)) z) : z ∈ H :=
    mem_centralizer_singleton_iff.mpr hz.symm
  have := (Old.axes (five_of_surjective h f sur) gq H (incl (Commute.refl _)) (incl ha)
    (incl (Old.back_edge ha)) (incl hd) (incl (Old.back_edge hd))).1
  have hc : cm (f x) (f y) = 1 := LF.rigid h H _
    (fun _ hz => Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp hz).symm)
  have tr := FC.trivial_of_commute (LF.rigid h) gq hc
  have : Subsingleton (G ⧸ radical G) := ⟨fun a b => (tr a).trans (tr b).symm⟩
  exact LF.finite_of_quotient inferInstance

def errors (z : G) (H : Subgroup G) : Set G :=
  (fun a => cm z (cj z a)) '' (H : Set G)

theorem errors_force (h : Five G) {H : Subgroup G} {z : G} (sub : H.IsSubnormal)
    (hz : z ∈ H) (kill : errors z H ⊆ radical G) : z ∈ radical G := by
  by_contra e
  obtain ⟨a,ha,ne⟩ := descend h sub hz e
  exact ne (kill ⟨a,ha,rfl⟩)

theorem errors_K (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    {H : Subgroup G} (le : H ≤ normalClosure ({T x y} : Set G)) :
    errors (T x y) H ⊆ K G := by
  rintro _ ⟨a,ha,rfl⟩
  rw [residual_gamma h gen]
  exact Depth.T_comm x y a (le ha)

theorem errors_quotient {H : Subgroup G} {z : G} (sub : H.IsSubnormal)
    (hz : z ∈ H) {P : Subgroup G} [P.Normal] (kill : errors z H ⊆ P) (h : Five G) :
    QuotientGroup.mk' P z ∈ radical (G ⧸ P) := by
  let f := QuotientGroup.mk' P
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  apply errors_force (five_of_surjective h f sur) (sub.map sur) (mem_map.mpr ⟨z,hz,rfl⟩)
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  have e : f (cm z (cj z a)) = 1 := (QuotientGroup.eq_one_iff _).mpr (kill ⟨a,ha,rfl⟩)
  change cm (f z) (cj (f z) (f a)) ∈ radical (G ⧸ P)
  rw [show cm (f z) (cj (f z) (f a)) = 1 by
    simpa only [cm,cj,map_mul,map_inv] using e]
  exact one_mem _

end Burnside.TwoRows

namespace Burnside.TwoRows
open Subgroup Residual LF Descent Words
variable {G : Type} [Group G] {x y : G}

/-- Two orientations of the short word T suffice. Each family of conjugators
can be shrunk independently inside its normal closure. -/
theorem normal_generation (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (H J : Subgroup G) (s : H.IsSubnormal) (r : J.IsSubnormal)
    (hx : T x y ∈ H) (hy : T y x ∈ J)
    (le : H ≤ normalClosure ({T x y} : Set G))
    (le' : J ≤ normalClosure ({T y x} : Set G)) :
    normalClosure (errors (T x y) H ∪ errors (T y x) J) = K G := by
  let P := normalClosure (errors (T x y) H ∪ errors (T y x) J)
  have gen' : closure ({y,x} : Set G) = ⊤ := by rw [Set.pair_comm,gen]
  apply le_antisymm
  · exact normalClosure_le_normal (Set.union_subset (errors_K h gen le) (errors_K h gen' le'))
  let f := QuotientGroup.mk' P
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  have tx : f (T x y) ∈ radical (G ⧸ P) :=
    errors_quotient s hx (fun _ hz => subset_normalClosure (.inl hz)) h
  have ty : f (T y x) ∈ radical (G ⧸ P) :=
    errors_quotient r hy (fun _ hz => subset_normalClosure (.inr hz)) h
  have : Finite (G ⧸ P) := by
    apply finite_of_rows (five_of_surjective h f sur) (generated_of_surjective gen f sur)
    · simpa only [T,D,c,cm,cj,map_inv,map_mul] using tx
    · simpa only [T,D,c,cm,cj,map_inv,map_mul] using ty
  have : P.FiniteIndex := finiteIndex_of_finite_quotient
  exact K_le P

end Burnside.TwoRows

end Burnside5
