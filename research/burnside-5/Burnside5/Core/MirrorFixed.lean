-- Burnside5/Core/MirrorFixed.lean
import Burnside5.Core.Mirror
import Mathlib.GroupTheory.CosetCover

namespace Burnside5

/-! No involution of a nontrivial perfect group of exponent five
    without proper finite-index subgroups can have finite fixed group. -/
namespace Burnside.Mirror
open Subgroup Residual
open scoped Pointwise
variable {G : Type*} [Group G]

def Fixed (f : G →* G) := {a : G // f a = a}

/-- Finite disjunction of conjugation equations. -/
theorem one_central (rigid : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤)
    {I : Type*} [Finite I] (R S : I → G)
    (covers : ∀ x : G, ∃ i, x * R i * x⁻¹ = S i) :
    ∃ i, R i ∈ center G ∧ R i = S i := by
  classical
  let J := {i : I // ∃ g : G, g * R i * g⁻¹ = S i}
  let H : J → Subgroup G := fun i => centralizer ({R i.val} : Set G)
  let g : J → G := fun i => Classical.choose i.property
  have eg (i : J) : g i * R i.val * (g i)⁻¹ = S i.val := Classical.choose_spec i.property
  let _ := Fintype.ofFinite J
  have hc : ⋃ i ∈ Finset.univ, g i • (H i : Set G) = Set.univ := by
    apply Set.iUnion₂_eq_univ_iff.mpr
    intro x
    obtain ⟨i,e⟩ := covers x
    let j : J := ⟨i,x,e⟩
    refine ⟨j,Finset.mem_univ _,(mem_leftCoset_iff _).mpr ?_⟩
    apply mem_centralizer_singleton_iff.mpr
    change (g j)⁻¹ * x * R j.val = R j.val * ((g j)⁻¹ * x)
    calc
      _ = (g j)⁻¹ * (x * R j.val * x⁻¹) * x := by group
      _ = (g j)⁻¹ * (g j * R j.val * (g j)⁻¹) * x := by
        rw [eg]
        exact congrArg (fun z => (g j)⁻¹ * z * x) e
      _ = _ := by group
  obtain ⟨i,_,hi⟩ := exists_finiteIndex_of_leftCoset_cover hc
  have h (x : G) : Commute x (R i.val) := by
    apply mem_centralizer_singleton_iff.mp
    change x ∈ H i
    rw [rigid _ hi]; exact mem_top _
  refine ⟨i.val,mem_center_iff.mpr (fun x => (h x).eq),?_⟩
  rw [← eg,(h _).eq,mul_inv_cancel_right]

theorem factor_fixed (h : Five G) (f : G →* G) (hf : Function.Involutive f) (g : G) :
    ∃ a : G, ∃ c : Fixed f, f a = a⁻¹ ∧ g = a * c.val := by
  let a := root (g * (f g)⁻¹)
  have he : a^2 = g * (f g)⁻¹ := square_root h _
  have hi : f a = a⁻¹ := by
    unfold a root
    rw [map_pow,map_mul,map_inv,hf,← inv_pow,mul_inv_rev,inv_inv]
  have hc : f (a⁻¹*g) = a⁻¹*g := by
    rw [map_mul,map_inv,hi,inv_inv]
    calc
      _ = a⁻¹ * a^2 * f g := by rw [pow_two,inv_mul_cancel_left]
      _ = _ := by rw [he]; group
  exact ⟨a,⟨a⁻¹*g,hc⟩,hi,by simp⟩

theorem inverted_central (h : Five G) (f : G →* G) (hf : Function.Involutive f)
    (rigid : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤)
    [Finite (Fixed f)] {b : G} (hb : f b = b⁻¹) : b ∈ center G := by
  let I := Fixed f × Fixed f
  let r : I → G := fun i => i.1.val * b⁻¹
  let R : I → G := fun i => cj (r i) i.2.val
  let S : I → G := fun i => (b⁻¹)^2 * (r i)⁻¹
  have all (x : G) : ∃ i, x * R i * x⁻¹ = S i := by
    obtain ⟨a,c,ha,rfl⟩ := factor_fixed h f hf x
    have hm : f (M a b) = M a b := by
      have e : f (M a b) = M (f a) (f b) := by simp only [M,z,root,map_mul,map_inv,map_pow]
      rw [e,ha,hb,M_symm h]
    let i : I := (⟨M a b,hm⟩,c)
    refine ⟨i,?_⟩
    have er : r i = a * z a b := mul_inv_cancel_right _ _
    change a * c.val * cj (r i) c.val * (a * c.val)⁻¹ = (b⁻¹)^2 * (r i)⁻¹
    rw [er,← cancellation h a b]
    unfold cj
    group
  obtain ⟨i,hc,e⟩ := one_central rigid R S all
  have hr : r i = R i := by
    calc
      _ = i.2.val * R i * i.2.val⁻¹ := by unfold R cj; group
      _ = _ := by rw [mem_center_iff.mp hc,mul_inv_cancel_right]
  have sq : (R i)^2 = (b⁻¹)^2 := by
    have es : R i = (b⁻¹)^2 * (r i)⁻¹ := e
    rw [hr] at es
    rw [pow_two]; exact (mul_inv_eq_iff_eq_mul.mp es.symm).symm
  have er : R i = b⁻¹ := by rw [unique h sq,root_square h]
  rw [er] at hc
  exact (center G).inv_mem_iff.mp hc

theorem infinite_fixed [Group.IsPerfect G] [Nontrivial G] (h : Five G)
    (rigid : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤)
    (f : G →* G) (hf : Function.Involutive f) : Infinite (Fixed f) := by
  classical
  apply not_finite_iff_infinite.mp
  intro small
  let _ := Fintype.ofFinite (Fixed f)
  let get : Fixed f → G := fun c => c.val
  have hc : ⋃ i ∈ Finset.univ, get i • (center G : Set G) = Set.univ := by
    apply Set.iUnion₂_eq_univ_iff.mpr
    intro x
    obtain ⟨a,c,ha,rfl⟩ := factor_fixed h f hf x
    have z := inverted_central h f hf rigid ha
    refine ⟨c,Finset.mem_univ _,(mem_leftCoset_iff _).mpr ?_⟩
    change c.val⁻¹ * (a * c.val) ∈ center G
    rwa [← mem_center_iff.mp z c.val,inv_mul_cancel_left]
  have : IsMulCommutative G :=
    center_eq_top_iff.mp (rigid _ (finiteIndex_of_leftCoset_cover_const hc))
  exact not_subsingleton G Group.IsPerfect.subsingleton_of_isMulCommutative

theorem residual_fixed [Group.FG G] [(K G).FiniteIndex] [Nontrivial (K G)] (h : Five G)
    (f : K G →* K G) (hf : Function.Involutive f) : Infinite (Fixed f) := by
  have : Group.IsPerfect (K G) := perfect h
  exact infinite_fixed (fun g => Subtype.ext (h g.val)) (fun H _ => finiteIndex_eq_top H) f hf

end Burnside.Mirror

end Burnside5
