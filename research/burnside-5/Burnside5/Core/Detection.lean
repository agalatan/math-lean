-- Burnside5/Core/Detection.lean
import Burnside5.Core.NormalWord
import Burnside5.Core.SimpleSection
import Burnside5.Core.SimpleResidual

namespace Burnside5

namespace Burnside.Detection
open Free Residual Subgroup

abbrev R := K B
def w : R := ⟨Words.omega x y,PC.omega_mem⟩
abbrev U := normalClosure ({w} : Set R)
def wU : U := ⟨w,subset_normalClosure (Set.mem_singleton _)⟩

theorem maps_K {H : Type} [Group H] (f : B →* H) (sur : Function.Surjective f) :
    (K B).map f = K H := by
  have := restricted_bound.1
  have := FiniteIndex.map_of_surjective (K B) sur
  exact le_antisymm (map_le_iff_le_comap.mpr (K_le_comap f)) (K_le _)

def res (a : B →* B) : R →* R :=
  (a.comp R.subtype).codRestrict R (fun z => K_le_comap a z.property)

theorem remark {S : Type} [Group S] (f : R →* S) (sur : Function.Surjective f)
    (hi : ¬Finite S) (n : (f.ker.map R.subtype).Normal) :
    ∃ a : B →* B, Function.Surjective (f.comp (res a)) ∧ f (res a w) ≠ 1 := by
  let L := f.ker.map R.subtype
  let π := QuotientGroup.mk' L
  have surπ : Function.Surjective π := QuotientGroup.mk'_surjective L
  have ker (k : R) : π k.val = 1 ↔ f k = 1 := by
    change QuotientGroup.mk' L k.val = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨z,hz,he⟩
      exact (show z = k from Subtype.ext he) ▸ (MonoidHom.mem_ker.mp hz)
    · exact fun h => ⟨k,h,rfl⟩
  have inf : ¬Finite (B ⧸ L) := by
    intro fin
    have e : ∀ s : S, s = 1 := by
      intro s
      obtain ⟨z,rfl⟩ := sur s
      exact (ker z).mp (finite_image_kills_K π z.property)
    exact hi (Finite.of_injective (fun _ : S => ()) (by intro a b _; exact (e a).trans (e b).symm))
  have nh := mt (generated_pair_test (five_of_surjective five π surπ)
    (generated_of_surjective generated π surπ)).mpr inf
  push Not at nh
  obtain ⟨u,v,gen,ne⟩ := nh
  obtain ⟨i,rfl⟩ := surπ u
  obtain ⟨j,rfl⟩ := surπ v
  let a := Free.subst i j
  have h : Function.Surjective (π.comp a) := by
    apply MonoidHom.range_eq_top.mp
    apply top_of_contains_pair gen
    · exact ⟨x,by simp [a,Free.subst]⟩
    · exact ⟨y,by simp [a,Free.subst]⟩
  refine ⟨a,?_,?_⟩
  · intro s
    obtain ⟨k,rfl⟩ := sur s
    have t : π k.val ∈ R.map (π.comp a) := by
      change π k.val ∈ (K B).map (π.comp a)
      rw [maps_K _ h]
      exact K_le_comap π k.property
    obtain ⟨z,hz,e⟩ := t
    let l : R := ⟨z,hz⟩
    refine ⟨l,?_⟩
    change f (res a l) = f k
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul,← (ker _)]
    change π (a z * k.val⁻¹) = 1
    rw [map_mul,map_inv,show π (a z) = π k.val from e,mul_inv_cancel]
  · intro z
    apply ne
    have q := (ker _).mpr z
    change π (a (Words.omega x y)) = 1 at q
    simpa [a,Free.subst,Law.map_omega] using q



theorem kernel_invariant {S : Type} [Group S] [IsSimpleGroup S] (f : R →* S)
    (sur : Function.Surjective f) : (f.ker.map R.subtype).Normal := by
  have := restricted_bound.1
  have hp : Group.IsPerfect R := perfect five
  apply maximal_normal_lifts five R f.ker inferInstance
  · intro h
    obtain ⟨s,hs⟩ := exists_ne (1 : S)
    obtain ⟨a,rfl⟩ := sur s
    exact hs (MonoidHom.mem_ker.mp (show a ∈ f.ker by rw [h]; exact mem_top _))
  intro N hn hle
  have hn' := hn.map f sur
  have co : (N.map f).comap f = N := by
    rw [comap_map_eq,sup_eq_left.mpr hle]
  rcases ((isSimpleGroup_iff S).mp inferInstance).2 (N.map f) with bot|top
  · right
    rw [← co,bot]
    rfl
  · left
    rw [← co,top, comap_top]

theorem detect {S : Type} [Group S] [IsSimpleGroup S] (f : R →* S)
    (sur : Function.Surjective f) :
    ∃ a : B →* B, Function.Surjective (f.comp (res a)) ∧ f (res a w) ≠ 1 := by
  apply remark f sur _ (kernel_invariant f sur)
  intro h
  have := restricted_bound.1
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  obtain ⟨k,rfl⟩ := sur s
  exact hs (hom_eq_one f k)


theorem restrict {S : Type} [Group S] [IsSimpleGroup S] (f : R →* S)
    (sur : Function.Surjective f) (ne : f w ≠ 1) :
    Function.Surjective (f.comp U.subtype) := by
  have := (inferInstance : U.Normal).map f sur
  have top : U.map f = ⊤ := by
    rcases ((isSimpleGroup_iff S).mp inferInstance).2 (U.map f) with h|h
    · exact (ne (U.map_eq_bot_iff.mp h wU.property)).elim
    exact h
  intro s
  obtain ⟨u,hu,he⟩ := show s ∈ U.map f by rw [top]; exact mem_top _
  exact ⟨⟨u,hu⟩,he⟩

theorem all_simple_images {S : Type} [Group S] [IsSimpleGroup S] (f : R →* S)
    (sur : Function.Surjective f) :
    ∃ q : U →* S, Function.Surjective q ∧ q wU ≠ 1 := by
  obtain ⟨a,p,n⟩ := detect f sur
  exact ⟨_,restrict _ p n,n⟩

theorem obstruction (hi : ¬Finite B) :
    ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧ ¬Finite S ∧ Group.FG S ∧ Five S ∧
      ∃ q : U →* S, Function.Surjective q ∧ q wU ≠ 1 := by
  have := restricted_bound.1
  have nt : Nontrivial R := (nontrivial_iff_ne_bot _).mpr (mt finite_iff_K_eq_bot.mpr hi)
  have fg : Group.FG R := inferInstance
  obtain ⟨m,n,i,s⟩ := simple_quotient (H:=R) (fun N _ => finiteIndex_eq_top N)
  let f := QuotientGroup.mk' m
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  exact ⟨_,inferInstance,s,i,Group.fg_of_surjective sur,
    five_of_surjective (show Five R from fun z => Subtype.ext (five z.val)) f sur,
    all_simple_images f sur⟩


theorem infinite_orbit {S : Type} [Group S] [IsSimpleGroup S] (inf : ¬Finite S)
    (hs : Five S) (v : S) (ne : v ≠ 1) : ¬ (conjugatesOf v).Finite := by
  intro fin
  have := (FC.finiteIndex_iff_finite_conjugates v).mpr fin
  obtain ⟨N,hn,hN,hq⟩ := FC.in_finite_normal hs v
  rcases ((isSimpleGroup_iff S).mp inferInstance).2 N with hb|ht
  · rw [hb] at hq
    exact ne (mem_bot.mp hq)
  · have : N.FiniteIndex := by rw [ht]; infer_instance
    exact inf ((finite_iff_finite_and_finiteIndex N).mpr ⟨hN,this⟩)

/-- Conjugation takes place within the K-normal closure U. -/
theorem finite_iff_inner_orbit : Finite B ↔ (conjugatesOf wU).Finite := by
  constructor
  · intro h
    exact Set.toFinite _
  intro orb
  by_contra h
  obtain ⟨S,_,s,hi,_,hs,q,sur,ne⟩ := obstruction h
  apply infinite_orbit hi hs _ ne
  apply (orb.image q).subset
  intro z hz
  obtain ⟨a,rfl⟩ := isConj_iff.mp hz
  obtain ⟨b,rfl⟩ := sur a
  exact ⟨b*wU*b⁻¹,isConj_iff.mpr ⟨b,rfl⟩,by rw [map_mul,map_mul,map_inv]⟩


theorem finite_iff_commuting_conjugates :
    Finite B ↔ ∀ z : U, Commute wU (cj wU z) := by
  constructor
  · intro h z
    have e : wU = 1 := Subtype.ext (Subtype.ext (finite_iff_omega.mp h))
    rw [e]
    exact Commute.one_left _
  intro p
  by_contra hi
  obtain ⟨S,_,s,inf,_,hs,q,sur,ne⟩ := obstruction hi
  have central : normalClosure {q wU} ≤ centralizer ({q wU} : Set S) := by
    apply (closure_le _).mpr
    intro a ha
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp ha
    obtain ⟨hv',e⟩ := Set.mem_iUnion.mp hv
    obtain rfl := Set.mem_singleton_iff.mp hv'
    obtain ⟨b,rfl⟩ := isConj_iff.mp e
    obtain ⟨z,rfl⟩ := sur b
    apply mem_centralizer_singleton_iff.mpr
    simpa [cj] using ((p z⁻¹).map q).symm
  have n : normalClosure {q wU} = ⊤ := by
    rcases ((isSimpleGroup_iff S).mp s).2 (normalClosure {q wU}) with e|e
    · have h : q wU ∈ normalClosure {q wU} := subset_normalClosure (Set.mem_singleton _)
      rw [e] at h
      exact (ne (mem_bot.mp h)).elim
    exact e
  rw [n] at central
  apply infinite_orbit inf hs _ ne
  apply (FC.finiteIndex_iff_finite_conjugates _).mp
  rw [top_unique central]
  infer_instance
end Burnside.Detection

end Burnside5
