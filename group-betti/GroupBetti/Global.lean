-- group-betti/GroupBetti/Global.lean
import GroupBetti.Hilbert
import GroupBetti.ChainWordSequence

/-! # Restriction to subgroups and embeddings of FC quotients -/

namespace GroupBetti.Burnside
open Filter Finset
open scoped lp Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E}

/-- The quotient definition implies the finite approximation definition. -/
theorem almostInner_of_class_zero (hb : Cocycle π b)
    (hz : (Submodule.Quotient.mk (⟨b,hb⟩ : cocycles π) : ReducedH1 π) = 0) :
    AlmostInner π b := by
  let c : cocycles π := ⟨b,hb⟩
  have hc : c ∈ closure (LinearMap.range (coboundary π) : Set (cocycles π)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hz
  intro T ε hε
  have hf : ∀ᶠ u in 𝓝 c, ∀ t ∈ T, ‖b t - u.val t‖ < ε := by
    refine (Finset.eventually_all T).mpr ?_
    intro t _
    have ht : Continuous (fun u : cocycles π => u.val t) :=
      (continuous_apply t).comp continuous_subtype_val
    apply ((tendsto_const_nhds (x:=b t)).sub (ht.tendsto c)).norm.eventually_lt_const
    change ‖b t - b t‖ < ε
    simpa
  obtain ⟨u,⟨v,rfl⟩,hu⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hf).exists
  exact ⟨v,hu⟩

end GroupBetti.Burnside

namespace GroupBetti.MW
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

end GroupBetti.MW
