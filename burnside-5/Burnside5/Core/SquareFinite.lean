-- Burnside5/Core/SquareFinite.lean
import Burnside5.Core.Residual
import Burnside5.Core.Triangle
import Burnside5.Core.Square

namespace Burnside5

/-!
Square finiteness from three finite-index centralizer conditions. We pass
to a common normal subgroup of finite index and show it is solvable. This
avoids having to enumerate the conjugacy classes of the edge commutators.
-/

namespace Burnside.Square
open Subgroup Triangle
variable {G D : Type*} [Group G] [Group D]

/-- Every term of the derived series has finite index in a finitely
generated torsion group. -/
theorem derived_finiteIndex [Group.FG G] (h : IsMulTorsion G) (n : ℕ) :
    (Subgroup.derivedSeries G n).FiniteIndex := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero]
    infer_instance
  | succ n ih =>
    let S := Subgroup.derivedSeries G n
    have hs := Group.Abelianization.surjective_of S
    have : Group.FG (Group.Abelianization S) := Group.fg_of_surjective hs
    have hf : Finite (Group.Abelianization S) :=
      CommGroup.finite_of_fg_isMulTorsion _
        (IsMulTorsion.of_surjective hs (h.subgroup S))
    have hi : (_root_.commutator S).FiniteIndex :=
      finiteIndex_iff_finite_quotient.mpr hf
    rw [Subgroup.derivedSeries_succ, ← Subgroup.map_subtype_commutator,
      finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero hi.index_ne_zero ih.index_ne_zero

theorem finite_of_solvable [Group.FG G] (h : IsMulTorsion G)
    (hs : Group.IsSolvable G) : Finite G := by
  obtain ⟨n, hn⟩ := hs.solvable
  have hi := derived_finiteIndex h n
  rwa [hn, finiteIndex_bot_iff] at hi

private theorem map_cm (f : G →* D) (a b : G) : f (cm a b) = cm (f a) (f b) := by
  simp only [cm, cj, map_inv, map_mul]

private theorem map_cj (f : G →* D) (a b : G) : f (cj a b) = cj (f a) (f b) := by
  simp only [cj, map_inv, map_mul]

private theorem generated_map (f : G →* D) (hf : Function.Surjective f)
    {s : Set G} (gen : closure s = ⊤) : closure (f '' s) = ⊤ := by
  rw [← MonoidHom.map_closure, gen, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr hf

private theorem mem_center_of_gen {s : Set G} (gen : closure s = ⊤) {z : G}
    (h : ∀ w ∈ s, Commute z w) : z ∈ center G := by
  have he : z ∈ centralizer s := mem_centralizer_iff.mpr fun w hw => (h w hw).symm.eq
  rwa [← centralizer_closure, gen, coe_top, centralizer_univ] at he

private theorem gen3_abelian {u v w : G}
    (gen : closure ({u,v,w} : Set G) = ⊤)
    (uv : Commute u v) (vw : Commute v w) (wu : Commute w u) :
    Group.IsSolvable G := by
  have ht : ⊤ ≤ center G := by
    conv => lhs; rw [← gen]
    apply (closure_le _).mpr
    intro a ha
    apply mem_center_of_gen gen
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact Commute.refl _
    · exact uv
    · exact wu.symm
    · exact uv.symm
    · exact Commute.refl _
    · exact vw
    · exact wu
    · exact vw.symm
    · exact Commute.refl _
  have : IsMulCommutative G := center_eq_top_iff.mp (top_unique ht)
  infer_instance

private theorem commute_quotient (H : Subgroup G) [H.Normal] {u v : G} (h : cm u v ∈ H) :
    Commute (QuotientGroup.mk' H u) (QuotientGroup.mk' H v) := by
  apply cm_one_iff.mp
  rw [← map_cm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact h

private theorem tri_edge_in_center {u v w : G}
    (gen : closure ({u,v,w} : Set G) = ⊤) (tri : Tri u v w) :
    cm (cm u v) w ∈ center G := by
  apply mem_center_of_gen gen
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact tri.first
  · exact tri.second
  · exact tri.third

private theorem tri_second_center {u v w : G}
    (gen : closure ({u,v,w} : Set G) = ⊤) (tri : Tri u v w) :
    QuotientGroup.mk' (center G) (cm u v) ∈ center (G ⧸ center G) := by
  apply mem_center_of_gen (generated_map _ (QuotientGroup.mk'_surjective _) gen)
  rintro z ⟨z, hz, rfl⟩
  apply commute_quotient
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · rw [cm_one_iff.mpr tri.uv.1]
    exact one_mem _
  · rw [cm_one_iff.mpr tri.uv.2]
    exact one_mem _
  · exact tri_edge_in_center gen tri

private theorem rotate_gen {u v w : G}
    (gen : closure ({u,v,w} : Set G) = ⊤) :
    closure ({v,w,u} : Set G) = ⊤ := by
  rwa [show ({v,w,u} : Set G) = {u,v,w} by ext; simp; tauto]

theorem solvable_triangle {u v w : G}
    (gen : closure ({u,v,w} : Set G) = ⊤) (tri : Tri u v w) :
    Group.IsSolvable G := by
  have hs : Group.IsSolvable (G ⧸ center G) := by
    have hs' : Group.IsSolvable ((G ⧸ center G) ⧸ center (G ⧸ center G)) := by
      have h := generated_map _ (QuotientGroup.mk'_surjective (center (G ⧸ center G)))
        (generated_map _ (QuotientGroup.mk'_surjective (center G)) gen)
      simp only [Set.image_insert_eq, Set.image_singleton] at h
      apply gen3_abelian h
      · apply commute_quotient
        rw [← map_cm]
        exact tri_second_center gen tri
      · apply commute_quotient
        rw [← map_cm]
        exact tri_second_center (rotate_gen gen) tri.rotate
      · apply commute_quotient
        rw [← map_cm]
        exact tri_second_center (rotate_gen (rotate_gen gen)) tri.rotate.rotate
    exact Group.isSolvable_of_subgroup_quotient (center _)
  exact Group.isSolvable_of_subgroup_quotient (center _)

private theorem tri_map (f : G →* D) {u v w : G} (h : Tri u v w) :
    Tri (f u) (f v) (f w) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩ <;> simp only [← map_cm]
  · exact h.uv.1.map f
  · exact h.uv.2.map f
  · exact h.vw.1.map f
  · exact h.vw.2.map f
  · exact h.wu.1.map f
  · exact h.wu.2.map f
  · exact h.uv_vw.map f
  · exact h.vw_wu.map f
  · exact h.wu_uv.map f

private theorem solvable_square_mod {a b d e : G}
    (gen : closure ({a,b,d,e} : Set G) = ⊤)
    (htri : Tri (cj b a) d e)
    (hab : Commute a b) (had : Commute a d) (hae : Commute a e) :
    Group.IsSolvable G := by
  have ha : a ∈ center G := by
    apply mem_center_of_gen gen
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact had
    · exact hae
  let f := QuotientGroup.mk' (center G)
  have gen' : closure ({f b, f d, f e} : Set (G ⧸ center G)) = ⊤ := by
    have hg := generated_map f (QuotientGroup.mk'_surjective _) gen
    have hfa : f a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
    simp only [Set.image_insert_eq, Set.image_singleton, hfa] at hg
    apply top_unique
    rw [← hg]
    exact (closure_le _).mpr (Set.insert_subset_iff.mpr ⟨one_mem _, subset_closure⟩)
  rw [Triangle.cj_fix hab.symm] at htri
  have : Group.IsSolvable (G ⧸ center G) := solvable_triangle gen' (tri_map f htri)
  exact Group.isSolvable_of_subgroup_quotient (center G)

/-- FC hypotheses on the three edge commutators force a finite group.
The common normal core N maps to a solvable group with central kernel.
It is finitely generated by Schreier and torsion, so it is finite. -/
theorem finite_of_edges {a b d e : G} (five : Five G)
    (gen : closure ({a,b,d,e} : Set G) = ⊤)
    (htri : Tri (cj b a) d e)
    (hab : (centralizer ({cm a b} : Set G)).FiniteIndex)
    (had : (centralizer ({cm a d} : Set G)).FiniteIndex)
    (hae : (centralizer ({cm a e} : Set G)).FiniteIndex) :
    Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_, gen, by simp⟩
  let M := (centralizer ({cm a b} : Set G) ⊓ centralizer ({cm a d} : Set G)) ⊓
    centralizer ({cm a e} : Set G)
  let N := M.normalCore
  have hn : N.FiniteIndex := by unfold N M; infer_instance
  let H := centralizer (N : Set G)
  let f := QuotientGroup.mk' H
  have hq : Group.IsSolvable (G ⧸ H) := by
    have hg := generated_map f (QuotientGroup.mk'_surjective _) gen
    simp only [Set.image_insert_eq, Set.image_singleton] at hg
    have ht := tri_map f htri
    rw [map_cj] at ht
    apply solvable_square_mod hg ht
    · apply commute_quotient
      apply mem_centralizer_iff.mpr
      intro g hg
      exact (mem_centralizer_iff.mp (M.normalCore_le hg).1.1 _ rfl).symm
    · apply commute_quotient
      apply mem_centralizer_iff.mpr
      intro g hg
      exact (mem_centralizer_iff.mp (M.normalCore_le hg).1.2 _ rfl).symm
    · apply commute_quotient
      apply mem_centralizer_iff.mpr
      intro g hg
      exact (mem_centralizer_iff.mp (M.normalCore_le hg).2 _ rfl).symm
  have hk : (f.comp N.subtype).ker ≤ (center N).subtype.range := by
    rw [range_subtype]
    intro n h
    have hc : n.val ∈ H := (QuotientGroup.eq_one_iff n.val).mp (MonoidHom.mem_ker.mp h)
    apply mem_center_iff.mpr
    intro m
    exact Subtype.ext (mem_centralizer_iff.mp hc m.val m.property)
  have hs : Group.IsSolvable N := Group.isSolvable_of_ker_le_range _ _ hk
  exact (finite_iff_finite_and_finiteIndex N).mpr
    ⟨finite_of_solvable ((Residual.torsion_of_five five).subgroup N) hs, hn⟩

end Burnside.Square

end Burnside5
