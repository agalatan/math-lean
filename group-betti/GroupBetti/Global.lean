-- group-betti/GroupBetti/Global.lean
import GroupBetti.LocalGap
import GroupBetti.Hilbert
import GroupBetti.ChainWordSequence

/-! # The finite-witness theorem for arbitrary groups

No countability assumption is needed for simultaneous avoidance, mixed
identity freeness of the FC quotient, or absence of ordinary laws upstairs.
The key point is exact restriction of the FC-centre to each sufficiently
large finitely generated subgroup.
-/

namespace MW
open Burnside Finset FC
open scoped Classical lp
variable {G H I : Type*} [Group G] [Group H]

private theorem pull_chain (φ : H →* G) (f : G → H) {w : List (Letter G I)}
    (hw : w.IsChain Linked) (ha : ∀ a ∈ w, φ (f a.1) = a.1) :
    (w.map (Prod.map f id)).IsChain Linked := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      obtain ⟨hl,hr⟩ := List.isChain_cons_cons.mp hw
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      refine ⟨?_,ih hr (fun x hx => ha x (List.mem_cons_of_mem _ hx))⟩
      rcases hl with h|h
      · left
        intro he
        apply h
        have hb := ha b (by simp)
        change f b.1 = 1 at he
        rw [he,map_one] at hb
        exact hb.symm
      · exact Or.inr h

private theorem pull_read (φ : H →* G) (f : G → H) (X : I → H) {w : List (Letter G I)}
    (ha : ∀ a ∈ w, φ (f a.1) = a.1) {z : G} (hz : φ (f z) = z) :
    φ (read X (f z) (w.map (Prod.map f id))) = read (φ ∘ X) z w := by
  induction w with
  | nil => simp [read,hz]
  | cons a w ih =>
    have hh := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have ht : φ (part X (Prod.map f id a)) = part (φ ∘ X) a := by
      simp [part,signed,ha a (by simp),apply_ite φ]
    unfold read at *
    rw [List.map_cons,List.map_cons,List.prod_cons,mul_assoc,map_mul,ht,hh,
      List.map_cons,List.prod_cons,mul_assoc]

/-- Transfer a finite avoidance bound through a subgroup embedding whose
range contains the dictionary. -/
theorem avoid_of_embedding (φ : H →* G) (hi : Function.Injective φ)
    (A : Finset G) (hA : ∀ x ∈ A, x ∈ Set.range φ) {M : ℕ}
    (h : ∀ B : Finset H, ∃ X : I → H, Avoid X B M) :
    ∃ Y : I → G, Avoid Y A M := by
  let f := Function.invFun φ
  have hf (x) (hx : x ∈ A) : φ (f x) = x := Function.invFun_eq (hA x hx)
  obtain ⟨X,hX⟩ := h (A.image f)
  refine ⟨φ ∘ X, ?_⟩
  intro w z hw hl hr ha hz he
  have hu : ∀ a ∈ w, φ (f a.1) = a.1 := fun a hx => hf _ (ha a hx)
  apply hX (w.map (Prod.map f id)) (f z) (by simpa) (by simpa) (pull_chain φ f hr hu)
    _ (mem_image_of_mem f hz)
  · apply hi
    rw [pull_read φ f X hu (hf z hz),he,map_one]
  · intro a h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact mem_image_of_mem f (ha t ht)

/-- Restriction of the FC-centre in both directions is exactly what
makes the induced quotient map a well-defined monomorphism. -/
theorem fc_embedding (H : Subgroup G)
    (hc : ∀ x : H, x ∈ centre H ↔ (x:G) ∈ centre G) :
    ∃ φ : Q H →* Q G, Function.Injective φ ∧ ∀ x : H, φ (proj H x) = proj G x := by
  let φ := QuotientGroup.map (centre H) (centre G) H.subtype (fun x hx => (hc x).mp hx)
  have he (x : H) : φ (proj H x) = proj G x := rfl
  have hk (u : Q H) (hu : φ u = 1) : u = 1 := by
    obtain ⟨x,rfl⟩ := onto u
    rw [he] at hu
    exact (QuotientGroup.eq_one_iff x).mpr ((hc x).mpr ((QuotientGroup.eq_one_iff (x:G)).mp hu))
  refine ⟨φ,?_,he⟩
  intro x y heq
  exact inv_mul_eq_one.mp (hk _ (by rw [map_mul,map_inv,heq,inv_mul_cancel]))

theorem HasClass.reduced (h : HasClass G) : Nontrivial (ReducedH1 (regular G)) := by
  obtain ⟨b,hb,hn⟩ := h
  refine ⟨(Submodule.Quotient.mk (⟨b,hb⟩ : cocycles (regular G)) :
    ReducedH1 (regular G)),0,fun h => ?_⟩
  exact hn (almostInner_of_class_zero hb h)

/-- An arbitrary finite dictionary is contained in an embedded FC quotient
of a finitely generated subgroup satisfying the full uniform walk theorem. -/
theorem HasClass.local_model (h : HasClass G) (A : Finset (Q G)) :
    ∃ (T : Finset G) (h1 : 1 ∈ inside T) (φ : Q (generated T) →* Q G),
      Function.Injective φ ∧ (∀ x ∈ A, x ∈ Set.range φ) ∧
      (∀ x : generated T, φ (proj (generated T) x) = proj G x) ∧
      Conclusion (Overlap.uniform (inside T) ⟨1,h1⟩) Subtype.val := by
  obtain ⟨_,S,h1,_,_,hall⟩ := global_gap (E:=ℝ) h.reduced
  obtain ⟨T,ht,_,hsym⟩ := symmetric_superset (S ∪ A.image (rep G))
  have hs : S ⊆ T := subset_union_left.trans ht
  obtain ⟨_,hfc,_,c,hc,hh,hne⟩ := hall T hs hsym
  obtain ⟨φ,hi,he⟩ := fc_embedding (generated T) hfc
  have ht1 : 1 ∈ inside T := mem_inside.mpr (hs h1)
  refine ⟨T,ht1,φ,hi,?_,he,harmonic_uniform ht1 (inside_sym hsym) (inside_gen T) hc hh hne⟩
  intro x hx
  have hg : rep G x ∈ T := ht (mem_union_right _ (mem_image_of_mem _ hx))
  refine ⟨proj (generated T) ⟨rep G x, Subgroup.subset_closure hg⟩,?_⟩
  rw [he]
  exact proj_rep _

/-- All reduced words on any fixed finite alphabet up to any cutoff and
with coefficients in a prescribed finite dictionary. -/
theorem HasClass.finite_avoid (h : HasClass G) (I : Type*) [Fintype I] (A : Finset (Q G))
    (M : ℕ) : ∃ X : I → Q G, Avoid X A M := by
  obtain ⟨_,_,φ,hi,ha,_,_,_,_,_,_,_,_,_,hh⟩ := h.local_model A
  exact avoid_of_embedding φ hi A ha (fun B => hh.finite_avoid I B M)

theorem HasClass.finite_centre (h : HasClass G) : (centre G : Set G).Finite :=
  (global_gap (E:=ℝ) h.reduced).1

theorem HasClass.mif (h : HasClass G) : Mixed.MIF (Q G) :=
  Mixed.mif_of_avoid (fun A _ M => h.finite_avoid Unit A M)

/-- Simultaneous discrimination in the actual free product, for arbitrarily
many variables provided that the alphabet is finite. -/
theorem HasClass.discriminate (h : HasClass G) (I : Type*) [Fintype I]
    (F : Finset (Mixed.FP (Q G) I)) :
    ∃ X : I → Q G, ∀ u ∈ F, u ≠ 1 → Mixed.subst X u ≠ 1 :=
  Mixed.discriminate (fun A _ M => h.finite_avoid I A M) F

theorem HasClass.separates [Countable G] (h : HasClass G) (I : Type*) [Fintype I] :
    ∃ X : ℕ → I → Q G, Mixed.Separates X :=
  Mixed.sequence_of_avoid (fun A _ M => h.finite_avoid I A M)

theorem HasClass.lawless (h : HasClass G) (I : Type*) [Fintype I]
    (w : FreeGroup I) (hw : w ≠ 1) : ∃ X : I → G, FreeGroup.lift X w ≠ 1 := by
  refine lawless_of_avoidance (proj G) (A := ↑({1} : Finset (Q G))) (by simp) ?_ hw
  intro N
  obtain ⟨U,hU⟩ := h.finite_avoid I {1} N
  refine ⟨rep G ∘ U,?_⟩
  rwa [show proj G ∘ (rep G ∘ U) = U by funext i; exact proj_rep _]

/-- Theorem 13 with no cardinality assumption on G, formulated directly
using the reduced cohomology quotient. -/
theorem theorem13 (hne : Nontrivial (ReducedH1 (regular G))) :
    (centre G : Set G).Finite ∧ Mixed.MIF (Q G) ∧
      (∀ (I : Type*) [Fintype I] (A : Finset (Q G)) (M : ℕ),
        ∃ X : I → Q G, Avoid X A M) ∧
      (∀ (I : Type*) [Fintype I] (w : FreeGroup I), w ≠ 1 →
        ∃ X : I → G, FreeGroup.lift X w ≠ 1) := by
  have h := class_of_reduced hne
  exact ⟨h.finite_centre,h.mif,h.finite_avoid,h.lawless⟩

theorem reduced_zero_of_law (I : Type*) [Fintype I] {w : FreeGroup I}
    (hne : w ≠ 1) (hlaw : ∀ X : I → G, FreeGroup.lift X w = 1) :
    Subsingleton (ReducedH1 (regular G)) := by
  by_contra hn
  obtain ⟨X,hX⟩ := (class_of_reduced (not_subsingleton_iff_nontrivial.mp hn)).lawless I w hne
  exact hX (hlaw X)

end MW
