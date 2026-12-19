-- Burnside5/Core/OldDiagonal.lean
import Burnside5.Core.OldConclusion

namespace Burnside5

namespace Burnside.Old
open Subgroup Residual Triangle GenLaw SingleShear

variable {G : Type*} [Group G] {a b : G}
def OnBasis (P : G → G → Prop) (a b : G) :=
  ∀ {i j : G}, Basis a b i j → P i j

private theorem eqD {x y : SingleShear.D a b} (e : ∀ p : I a b, ev p x = ev p y) :
    x = y := Subtype.ext (funext e)

private theorem combine (t : OnBasis Two a b ∨ OnBasis Three a b) :
    Two (X a b) (Y a b) ∨ Three (X a b) (Y a b) := by
  rcases t with ht|ht
  · left
    constructor
    · apply eqD
      intro p
      simp only [map_L,map_pow]
      exact (ht p.property).1
    · apply eqD
      intro p
      simp only [M,Q,map_L,cm,cj,map_inv,map_mul,map_pow]
      exact (ht p.property).2
  · right
    refine ⟨?_,?_,?_⟩
    all_goals
      apply eqD
      intro z
      simp only [U,Old.D,A,W,p,q,r,t,ell,Words.T,Words.D,Words.c,cj,cm,map_mul,map_inv,map_pow]
    · exact (ht z.property).1
    · exact (ht z.property).2.1
    · exact (ht z.property).2.2

private theorem collapse (h : Five G) (gen : closure ({a,b} : Set G) = ⊤)
    (rig : Recover.Rigid G) (t : OnBasis Two a b ∨ OnBasis Three a b) :
    ∀ z : G, z = 1 := by
  have lift : BasisMaps (X a b) (Y a b) := basisD a b
  have hd := rigidD h gen rig
  have gd := genD a b
  have fd := fiveD (x:=a) (y:=b) h
  have hc : cm (X a b) (Y a b) = 1 := by
    apply finish_of_lifts fd gd lift.square hd
    rcases combine t with e|e
    · exact lossless_of_basis fd gd lift (two_of_basis fd gd lift hd e)
    · exact three_of_basis fd gd lift hd e
  intro z
  let z₀ : I a b := ⟨(a,b),.start⟩
  obtain ⟨w,rfl⟩ := ontoD h gen z₀ z
  rw [FC.trivial_of_commute hd gd hc w,map_one]

theorem finite_of_basis (h : Five G) (gen : closure ({a,b} : Set G) = ⊤)
    (t : OnBasis Two a b ∨ OnBasis Three a b) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let f := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  apply FC.finite_of_trivial
  apply collapse (five_of_surjective h f sur) (generated_of_surjective gen f sur) (FC.rigid h)
  rcases t with ht|ht
  · left
    intro i j p
    obtain ⟨x,y,q,rfl,rfl⟩ := basis_preimage f sur p
    exact two_image f (ht q)
  · right
    intro i j p
    obtain ⟨x,y,q,rfl,rfl⟩ := basis_preimage f sur p
    exact three_image f (ht q)

end Burnside.Old

end Burnside5
