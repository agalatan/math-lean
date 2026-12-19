-- group-betti/GroupBetti/OnePush.lean
import GroupBetti.BoundedExponent

/-! # Pushing one almost invariant set into another
Left finite variation controls right translates. The obstruction to inclusion
has no boundary for good translating elements, so it is empty or the whole group.
-/
namespace GroupBetti.MW.Ends
open Filter Finset
open scoped Classical
variable {G : Type*} [Group G] {A B : Set G}

def Cut (A : Set G) := ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite

theorem Cut.compl (ha : Cut A) : Cut Aᶜ := by
  intro g
  simp only [Set.mem_compl_iff,not_iff_not]
  exact ha g

theorem Cut.diff (ha : Cut A) (hb : Cut B) : Cut (A \ B) := by
  intro g
  apply ((ha g).union (hb g)).subset
  simp only [Set.subset_def,Set.mem_ofPred,Set.mem_sdiff,Set.mem_union]
  intro x
  tauto

theorem Cut.right (ha : Cut A) (t : G) : Cut {x | x*t ∈ A} := by
  intro g
  simpa only [Set.preimage,Set.mem_ofPred,mul_assoc] using
    (ha g).preimage (show Set.InjOn (fun x => x*t) _ from
      (show Function.Injective (fun x => x*t) from fun _ _ h => mul_right_cancel h).injOn)


theorem Cut.deep (ha : Cut A) (F : Finset G) :
    ∀ᶠ y in cofinite, y ∈ A → ∀ x ∈ F, x*y ∈ A := by
  have h : ∀ᶠ y in cofinite, ∀ x ∈ F, (x*y ∈ A ↔ y ∈ A) :=
    (Finset.eventually_all _).mpr (fun x _ => ha x)
  exact h.mono (fun _ hy h0 x hx => (hy x hx).mpr h0)

theorem invariant {S : Finset G} (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤)
    (P : G → Prop) (h1 : ¬P 1) (h : ∀ s ∈ S, ∀ x, P x → P (s*x)) :
    ∀ x, ¬P x := by
  have all (g : G) : ∀ x, P x ↔ P (g*x) := by
    have hm : g ∈ Subgroup.closure (S : Set G) := hg.symm ▸ Subgroup.mem_top g
    induction hm using Subgroup.closure_induction with
    | mem g hmem =>
      exact fun x => ⟨h g hmem x,fun hh => by simpa using h g⁻¹ (hs _ hmem) (g*x) hh⟩
    | one => simp
    | mul a b _ _ ha hb =>
      intro x
      rw [mul_assoc]
      exact (hb x).trans (ha _)
    | inv a _ ha =>
      intro x
      simpa using (ha (a⁻¹*x)).symm
  exact fun x hx => h1 (by simpa using (all x⁻¹ x).mp hx)

variable [Group.FG G]


/-- For all but finitely many y, the two sides at y and at its inverse
determine an entire inclusion. -/
theorem Cut.push (ha : Cut A) (hb : Cut B) :
    ∀ᶠ y in cofinite, y ∈ B → y⁻¹ ∉ A → ∀ x ∈ A, x*y ∈ B := by
  obtain ⟨S,_,hs,hg⟩ := Burnside.exists_symmetric_generators G
  have H (s : G) : ∀ᶠ y in cofinite, y ∈ B → y⁻¹ ∉ A →
      ∀ x, x ∈ A ∧ x*y ∉ B → s*x ∈ A ∧ s*x*y ∉ B := by
    have hi : Tendsto (fun y : G => y⁻¹) cofinite cofinite := inv_injective.tendsto_cofinite
    filter_upwards [hb.deep (ha s).toFinset,
      hi.eventually (ha.compl.deep (hb s).toFinset)] with y h1 h2
    rintro hy hy' x ⟨hx,hxy⟩
    constructor
    · by_contra hn
      exact hxy (h1 hy x ((ha s).mem_toFinset.mpr (fun hh => hn (hh.mpr hx))))
    · rw [mul_assoc]
      intro hh
      have hm := h2 hy' (x*y) ((hb s).mem_toFinset.mpr (fun h => hxy (h.mp hh)))
      exact hm (by simpa)
  filter_upwards [(Finset.eventually_all S).mpr (fun s _ => H s)] with y hy
  intro h1 h2 x hx
  by_contra h3
  exact invariant hs hg (fun z => z ∈ A ∧ z*y ∉ B) (by simp [h1])
    (fun s h => hy s h h1 h2) x ⟨hx,h3⟩


omit [Group G] [Group.FG G] in
theorem pick {P : G → Prop} (hb : B.Infinite) (h : ∀ᶠ y in cofinite, P y) :
    ∃ y ∈ B, P y := by
  by_contra! h'
  exact hb ((show {y | ¬P y}.Finite from h).subset (fun y hy => h' y hy))

theorem Cut.into (ha : Cut A) (hb : Cut B) (hbi : B.Infinite) :
    ∃ t : G, (∀ x ∈ A, x*t ∈ B) ∨ (∀ x ∈ Aᶜ, x*t ∈ B) := by
  obtain ⟨y,hy,h1,h2⟩ := pick hbi ((ha.push hb).and (ha.compl.push hb))
  exact ⟨y,by
    by_cases h : y⁻¹ ∈ A
    · exact .inr (h2 hy (not_not.mpr h))
    · exact .inl (h1 hy h)⟩

def Proper (A B : Set G) (t : G) :=
  (∀ x ∈ A, x*t ∈ B) ∧ {x | x ∈ B ∧ x*t⁻¹ ∉ A}.Nonempty

theorem Cut.side (ha : Cut A) (hi : A.Infinite) :
    ∃ t : G, Proper A A t ∨ Proper Aᶜ A t := by
  obtain ⟨a,ha'⟩ := hi.nonempty
  have he : ∀ᶠ y : G in cofinite, a*y⁻¹ ∈ A ↔ y⁻¹ ∈ A :=
    (show Tendsto (fun y : G => y⁻¹) cofinite cofinite from inv_injective.tendsto_cofinite).eventually
      (show ∀ᶠ z : G in cofinite, a*z ∈ A ↔ z ∈ A from ha a)
  obtain ⟨t,ht,he',h1,h2⟩ := pick hi (he.and ((ha.push ha).and (ha.compl.push ha)))

  refine ⟨t, ?_⟩
  by_cases h : t⁻¹ ∈ A
  · exact .inr ⟨h2 ht (not_not.mpr h),a,ha',not_not.mpr (he'.mpr h)⟩
  · exact .inl ⟨h1 ht h,a,ha',fun hh => h (he'.mp hh)⟩

theorem Cut.nest (ha : Cut A) (hi : A.Infinite) (hj : Aᶜ.Infinite) :
    ∃ B : Set G, Cut B ∧ B.Infinite ∧ Bᶜ.Infinite ∧ ∃ t, Proper B B t := by
  obtain ⟨t,ht | ht⟩ := ha.side hi
  · exact ⟨A,ha,hi,hj,t,ht⟩
  obtain ⟨s,hs | hs⟩ := ha.compl.side hj
  · exact ⟨Aᶜ,ha.compl,hj,by simpa using hi,s,hs⟩
  rw [compl_compl] at hs
  obtain ⟨x,hx,hx'⟩ := ht.2
  refine ⟨A,ha,hi,hj,s*t,fun z hz => ?_,x,hx,?_⟩
  · rw [← mul_assoc]
    exact ht.1 _ (hs.1 _ hz)
  · intro hm
    apply hx'
    simpa [mul_assoc] using hs.1 _ hm

end GroupBetti.MW.Ends
