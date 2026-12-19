-- codex-8e3d, #78. Research only. See README.md for the import order.
import Burnside5.Core.FiberCover
import Compare
import ShearTest

namespace Burnside5.Burnside.Grid
open Subgroup Residual LF Joint

variable {G : Type} [Group G] {x y E V z : G} {I : Type} [Fintype I]

/-- Joint is a left translate of the repeated-axis commutator. -/
theorem split (E V Z : G) :
    J E V Z = cm E V * cm (cj E V) (cj (cj E V) Z) := by
  unfold J cm cj
  group

def Mark (x y E V z : G) : Prop :=
  cj E V = cj (cm (cm y x) x) z

theorem joint_mark (x y t : G) :
    let d := cj (cm (cm y x) x) (x^3)
    let c := cj d x⁻¹
    let E := cj d t
    Mark x y E (E⁻¹ * cj c⁻¹ t) (x^3 * (c⁻¹ * t)) := by
  intro d c E
  unfold Mark E c d cj
  group

private theorem collapse (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (e : cm (cm y x) x = 1) : Finite G := by
  have f := Joint.marked h x y 1 1
  dsimp only at f
  rw [e] at f
  have fin : Finite (closure ({x,y} : Set G)) := f (by simp [cm,cj]) (by simp [cm,cj])
  rw [gen] at fin
  exact Finite.of_surjective (⊤ : Subgroup G).subtype (fun g => ⟨⟨g,mem_top _⟩,rfl⟩)

theorem axis [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (mark : Mark x y E V z) :
    differences (cj E V) (K G) = K G := by
  rw [show cj E V = cj (cm (cm y x) x) z from mark]
  apply Fibers.conj_generate
  apply (Axis.finite_iff_differences h _).mp
  let f := QuotientGroup.mk' (Axis.N (cm (cm y x) x))
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  have e : f (cm (cm y x) x) = 1 := (QuotientGroup.eq_one_iff _).mpr (Axis.mem _)
  apply collapse (five_of_surjective h f sur) (generated_of_surjective gen f sur)
  have natural {Q : Type} [Group Q] (m : G →* Q) (a b : G) :
      m (cm a b) = cm (m a) (m b) := by simp only [cm,cj,map_mul,map_inv]
  rw [natural, natural] at e
  exact e

theorem cover [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (mark : Mark x y E V z)
    (T : G) (H : I → Subgroup G) (sub : ∀ i, (H i).IsSubnormal) (t : I → G)
    (cov : ∀ k ∈ K G, ∃ i, (t i)⁻¹ * J E V (k*T) ∈ H i) :
    ∃ i, (H i).FiniteIndex := by
  have p := axis h gen mark
  apply Fibers.cover h p p T H sub (fun i => (cm E V)⁻¹ * t i)
  intro k hk
  obtain ⟨i,hi⟩ := cov k hk
  refine ⟨i,?_⟩
  rw [split] at hi
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using hi

def D (E V T : G) (k : K G) : K G :=
  ⟨(J E V T)⁻¹ * J E V (k.val*T), by
    rw [split,split,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact Fibers.shift_mem (cj E V) (cj E V) T ⟨k.val,k.property,rfl⟩⟩

/-- A single input avoids any prescribed finite family of cosets in K. -/
theorem avoid [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (mark : Mark x y E V z)
    (T : G) (H : I → Subgroup (K G)) (sub : ∀ i, (H i).IsSubnormal)
    (proper : ∀ i, H i ≠ ⊤) (t : I → K G) :
    ∃ k : K G, ∀ i, (t i)⁻¹ * D E V T k ∉ H i := by
  by_contra! fail
  have sn := (inferInstance : (K G).Normal).isSubnormal
  obtain ⟨i,fi⟩ := cover h gen mark T (fun i => (H i).map (K G).subtype)
    (fun i => (sub i).trans' sn) (fun i => J E V T * (t i).val) (by
      intro k hk
      obtain ⟨i,hi⟩ := fail ⟨k,hk⟩
      refine ⟨i, (t i)⁻¹ * D E V T ⟨k,hk⟩, hi, ?_⟩
      change (t i).val⁻¹ * ((J E V T)⁻¹ * J E V (k*T)) = _
      rw [mul_inv_rev,mul_assoc])
  apply proper i
  apply eq_top_iff.mpr
  intro k _
  obtain ⟨u,hu,eq⟩ := K_le ((H i).map (K G).subtype) k.property
  exact (show u = k from Subtype.ext eq) ▸ hu

theorem infinite_image [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (mark : Mark x y E V z)
    (T : G) (H : Subgroup (K G)) (sub : H.IsSubnormal) (proper : H ≠ ⊤) :
    (Set.range (fun k : K G => (D E V T k : K G ⧸ H))).Infinite := by
  classical
  intro fin
  let S := Set.range (fun k : K G => (D E V T k : K G ⧸ H))
  let : Fintype S := fin.fintype
  obtain ⟨k,out⟩ := avoid h gen mark T (fun _ : S => H) (fun _ => sub)
    (fun _ => proper) (fun i => i.val.out)
  exact out ⟨_,Set.mem_range_self k⟩ (QuotientGroup.eq.mp (Quotient.out_eq _))

theorem finite_iff (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (mark : Mark x y E V z) (T : G) :
    Finite G ↔ ((fun k => J E V (k*T)) '' (K G : Set G)).Finite := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  have p := axis h gen mark
  refine ⟨fun _ => Set.toFinite _,fun fin => (Fibers.one_fiber h p p T).mpr ?_⟩
  apply (fin.image (fun r => (cm E V)⁻¹ * r)).subset
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨_,⟨k,hk,rfl⟩,by dsimp only; rw [split,inv_mul_cancel_left]⟩

/-- Finitely many K-conjugates of P already generate a group containing K. -/
theorem probes [Group.FG G] [(K G).FiniteIndex] {P : G}
    (gen : differences P (K G) = K G) :
    ∃ U : Finset G, (↑U : Set G) ⊆ K G ∧ K G ≤ closure (cj P '' (U : Set G)) := by
  classical
  let good (U : Finset G) := closure (cj P '' (U : Set G))
  have mono {U V : Finset G} (le : U ⊆ V) : good U ≤ good V :=
    closure_mono (Set.image_mono le)
  have singleton (a : G) (ha : a ∈ K G) :
      ∃ U : Finset G, (↑U : Set G) ⊆ K G ∧ a ∈ good U := by
    have mem : a ∈ closure (cm P '' (K G : Set G)) := gen.ge ha
    clear ha
    induction mem using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨k,hk,rfl⟩ := ha
      refine ⟨{1,k},by simp [Set.insert_subset_iff,hk],?_⟩
      have hP : P ∈ good {1,k} := subset_closure ⟨1,by simp, by simp [cj]⟩
      exact mul_mem (inv_mem hP) (subset_closure ⟨k,by simp,rfl⟩)
    | one => exact ⟨∅,by simp,one_mem _⟩
    | mul a b _ _ h₁ h₂ =>
      obtain ⟨U,hu,h₁⟩ := h₁
      obtain ⟨V,hv,h₂⟩ := h₂
      exact ⟨U ∪ V,by rw [Finset.coe_union]; exact Set.union_subset hu hv,
        mul_mem (mono Finset.subset_union_left h₁) (mono Finset.subset_union_right h₂)⟩
    | inv a _ ha =>
      obtain ⟨U,hu,h⟩ := ha
      exact ⟨U,hu,inv_mem h⟩
  obtain ⟨s,hs,hfin⟩ := (Subgroup.fg_iff (K G)).mp
    ((Group.fg_iff_subgroup_fg (K G)).mp inferInstance)
  let : Fintype s := hfin.fintype
  have sub : s ⊆ K G := fun _ ha => hs.le (subset_closure ha)
  choose U hu h using fun i : s => singleton i.val (sub i.property)
  let W := Finset.univ.biUnion U
  refine ⟨W,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
    exact hu i hi
  · refine hs.ge.trans ((closure_le _).mpr ?_)
    intro a ha
    let i : s := ⟨a,ha⟩
    exact mono (show U i ⊆ W from fun _ hm => Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,hm⟩) (h i)

/-- The square array with a variable middle word distinguishes that word
modulo the centralizer of the residual. -/
theorem separate [Group.FG G] [(K G).FiniteIndex] (five : Five G)
    {U : Set G} (gen : K G ≤ closure (cj (cj E V) '' U)) (T k l : G)
    (eq : ∀ u ∈ U, ∀ v ∈ U, J E V (u*k*T*v⁻¹) = J E V (u*l*T*v⁻¹)) :
    k * l⁻¹ ∈ C G := by
  let P := cj E V
  have nr := (inferInstance : (C G).Normal)
  have left (u : G) (hu : u ∈ U) :
      cj (cj P u) k * (cj (cj P u) l)⁻¹ ∈ C G := by
    let d := cj (cj P u) k * (cj (cj P u) l)⁻¹
    have mem : cj d T ∈ centralizer (cj P '' U) := by
      apply mem_centralizer_iff.mpr
      rintro _ ⟨v,hv,rfl⟩
      have w := (Joint.compare E V (u*k*(u*l)⁻¹) (u*l*T) v).mp
        (by rw [show u*k*(u*l)⁻¹*(u*l*T) = u*k*T by group]; exact eq u hu v hv)
      have e : cj (cj P (u*k*(u*l)⁻¹) * P⁻¹) (u*l*T) = cj d T := by
        unfold d cj
        group
      rw [show cj E V = P from rfl, e] at w
      exact w.symm.eq
    rw [← centralizer_closure] at mem
    have h : cj d T ∈ C G := mem_centralizer_iff.mpr fun a ha =>
      mem_centralizer_iff.mp mem a (gen ha)
    have h' := nr.conj_mem _ h T
    rwa [show T * cj d T * T⁻¹ = d by unfold cj; group] at h'
  let f := QuotientGroup.mk' (C G)
  have := FiniteIndex.map_of_surjective (K G) (QuotientGroup.mk'_surjective (C G))
  have sub : (K G).map f ≤ centralizer ({f (k*l⁻¹)} : Set _) := by
    refine map_le_iff_le_comap.mpr (gen.trans ((closure_le _).mpr ?_))
    rintro _ ⟨u,hu,rfl⟩
    have e : f (cj (cj P u) k * (cj (cj P u) l)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (left u hu)
    rw [map_mul,map_inv,mul_inv_eq_one] at e
    change f (cj P u) ∈ centralizer ({f (k*l⁻¹)} : Set _)
    apply mem_centralizer_singleton_iff.mpr
    apply Commute.symm
    change f (k*l⁻¹) * f (cj P u) = f (cj P u) * f (k*l⁻¹)
    simp only [cj,map_mul,map_inv] at e ⊢
    calc
      _ = f k * ((f l)⁻¹ * ((f u)⁻¹ * f P * f u) * f l) * (f l)⁻¹ := by group
      _ = _ := by rw [← e]; group
  have hc : f (k*l⁻¹) ∈ centralizer ((K G).map f : Set _) :=
    mem_centralizer_iff.mpr fun a ha => (mem_centralizer_singleton_iff.mp (sub ha)).eq
  rw [centralizer_eq_bot five] at hc
  exact (QuotientGroup.eq_one_iff _).mp (mem_bot.mp hc)

open BurnsideReturns BurnsideReturns.Ordinary Free

/-- One extendible language suffices. No particular accepting continuation
or list of allowed outputs is prescribed. -/
theorem machine {E V z : B} (mark : Mark Free.x Free.y E V z) :
    Finite B ↔ ∃ (S : Type) (_ : Finite S) (A : DFA (Bool × Bool) S),
      (∀ p, ∃ w, p ++ w ∈ A.accepts) ∧
      ((fun w => J E V (val Ordinary.read w)) '' A.accepts).Finite := by
  constructor
  · intro fin
    refine ⟨B ⧸ (⊤ : Subgroup B),inferInstance,
      readCosets Ordinary.read ⊤ 1, fun p => ⟨[],?_⟩, Set.toFinite _⟩
    simp [reads]
  · rintro ⟨S,_,A,ext,hfin⟩
    obtain ⟨H,T,fi,_,_,lift⟩ := coset Ordinary.read onto five A (fun _ => True) (by
      intro p
      obtain ⟨w,hw⟩ := ext p
      exact ⟨w,hw,trivial⟩)
    apply (finite_iff five generated mark T).mpr
    apply hfin.subset
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨w,hw,eq⟩ := lift k (K_le H hk)
    exact ⟨w,hw,by dsimp only; rw [eq]⟩

end Burnside5.Burnside.Grid

#print axioms Burnside5.Burnside.Grid.joint_mark
#print axioms Burnside5.Burnside.Grid.axis
#print axioms Burnside5.Burnside.Grid.cover
#print axioms Burnside5.Burnside.Grid.avoid
#print axioms Burnside5.Burnside.Grid.infinite_image
#print axioms Burnside5.Burnside.Grid.finite_iff
#print axioms Burnside5.Burnside.Grid.machine
#print axioms Burnside5.Burnside.Grid.probes
#print axioms Burnside5.Burnside.Grid.separate
