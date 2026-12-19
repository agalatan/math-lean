-- Burnside5/Core/NormalWord.lean
import Burnside5.Core.Main

namespace Burnside5

namespace Burnside.NormalWord
open Free Residual Subgroup

abbrev P : Subgroup B := normalClosure {Words.omega x y}

def o : P := ⟨Words.omega x y,subset_normalClosure (Set.mem_singleton _)⟩

theorem change_marking {S : Type} [Group S] [Nontrivial S]
    (f : P →* S) (hf : Function.Surjective f) :
    ∃ g : P →* S, Function.Surjective g ∧ g o ≠ 1 := by
  by_contra! h
  have hn : P ≤ f.ker.map P.subtype := by
    apply (closure_le _).mpr
    intro a ha
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp ha
    obtain ⟨hv',e⟩ := Set.mem_iUnion.mp hv
    obtain rfl := Set.mem_singleton_iff.mp hv'
    obtain ⟨b,rfl⟩ := isConj_iff.mp e
    let j : MulAut P := MulAut.conjNormal b
    exact ⟨j o,h (f.comp j.toMonoidHom) (hf.comp j.surjective),rfl⟩
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  obtain ⟨a,rfl⟩ := hf s
  obtain ⟨v,hv,he⟩ := hn a.property
  have h' : v = a := Subtype.ext he
  exact hs (h' ▸ MonoidHom.mem_ker.mp hv)


theorem maps_onto_residual {H : Type} [Group H] {u v : H}
    (five : Five H) (gen : closure ({u,v} : Set H) = ⊤)
    (hi : ¬Finite H) (ji : ∀ N : Subgroup H, N.Normal → N ≠ ⊥ → N.FiniteIndex) :
    ∃ f : P →* K H, Function.Surjective f := by
  have hn := mt (generated_pair_test five gen).mpr hi
  push Not at hn
  obtain ⟨a,b,hab,ne⟩ := hn
  let f := Free.lift five a b
  have sur : Function.Surjective f :=
    MonoidHom.range_eq_top.mp ((Free.range_lift five a b).trans hab)
  have ex : f (Words.omega x y) ≠ 1 := by simpa [f,Law.map_omega] using ne
  have nz : P.map f ≠ ⊥ := by
    intro e
    exact ex ((P.map_eq_bot_iff.mp e) o.property)
  have := ji (P.map f) ((inferInstance : P.Normal).map f sur) nz
  have hk : P ≤ (K H).comap f :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr (K_le_comap f PC.omega_mem))
  refine ⟨(f.comp P.subtype).codRestrict (K H) (fun z => hk z.property),?_⟩
  intro z
  obtain ⟨w,hw,he⟩ := K_le (P.map f) z.property
  exact ⟨⟨w,hw⟩,Subtype.ext he⟩

end Burnside.NormalWord

end Burnside5
