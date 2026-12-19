-- Burnside5/Core/SingleShear.lean
import Burnside5.Core.GenFinish
import Burnside5.Core.FC

namespace Burnside5

/-! A restricted set of substitutions. The extra shear may occur at most once.
The diagonal over a basis orbit has all basis substitutions as endomorphisms. -/
namespace Burnside.SingleShear
open Subgroup Residual Triangle GenLaw
universe u

variable {G : Type u} [Group G] {x y : G}

theorem transport {H : Type*} [Group H] {a b : H} (f : H →* G)
    {i j : H} (h : Basis a b i j) (p : Basis x y (f a) (f b)) :
    Basis x y (f i) (f j) := by
  induction h with
  | start => exact p
  | swap _ ih => exact ih.swap
  | reverse _ ih => rw [map_inv]; exact ih.reverse
  | square _ ih => rw [map_pow]; exact ih.square
  | shear _ ih => rw [map_mul]; exact ih.shear
  | inner _ g ih => simpa [cj] using ih.inner (f g)

def I (x y : G) := {p : G × G // Basis x y p.1 p.2}
def first (p : I x y) : G := p.val.1
def second (p : I x y) : G := p.val.2
def D (x y : G) := closure ({first,second} : Set (I x y → G))
def X (x y : G) : D x y := ⟨first, subset_closure (Set.mem_insert _ _)⟩
def Y (x y : G) : D x y := ⟨second, subset_closure (Set.mem_insert_of_mem _ rfl)⟩
def ev (p : I x y) : D x y →* G := MonoidHom.mk' (fun z => z.val p) (fun _ _ => rfl)

theorem genD (x y : G) : closure ({X x y,Y x y} : Set (D x y)) = ⊤ := by
  apply map_subtype_inj.mp
  rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
  rfl

theorem ontoD (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) (p : I x y) :
    Function.Surjective (ev p) := by
  apply MonoidHom.range_eq_top.mp
  apply top_of_contains_pair (basis_generates five gen p.property)
  · exact ⟨X x y,rfl⟩
  · exact ⟨Y x y,rfl⟩

theorem fiveD (five : Five G) : Five (D x y) := by
  intro z
  apply Subtype.ext
  funext p
  change ev p (z^5) = ev p 1
  rw [map_pow, five, map_one]

theorem rigidD (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) : Recover.Rigid (D x y) := by
  intro H hH z hz
  apply Subtype.ext
  funext p
  have : (H.map (ev p)).FiniteIndex := FiniteIndex.map_of_surjective H (ontoD five gen p)
  change ev p z = 1
  apply rig (H.map (ev p))
  rintro _ ⟨a,ha,rfl⟩
  exact Square.cm_eq_one.mpr ((Square.cm_eq_one.mp (hz a ha)).map (ev p))

theorem basisD (x y : G) : BasisMaps (X x y) (Y x y) := by
  intro a b h
  let idx (p : I x y) : I x y := ⟨(ev p a,ev p b),transport (ev p) h p.property⟩
  let F : D x y →* (I x y → G) :=
    MonoidHom.mk' (fun z p => z.val (idx p)) (fun _ _ => rfl)
  have ex : F (X x y) = a.val := rfl
  have ey : F (Y x y) = b.val := rfl
  have hr : F.range ≤ D x y := by
    rw [← Subgroup.map_top, ← genD x y, MonoidHom.map_closure, Set.image_pair, ex, ey]
    exact (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨a.property,b.property⟩)
  let f := F.codRestrict (D x y) (fun z => hr ⟨z,rfl⟩)
  exact ⟨f, Subtype.ext ex, Subtype.ext ey⟩

theorem rowD (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G)
    (h : ∀ {a b : G}, Basis x y a b → Words.omega a b = 1) :
    Words.Ac (X x y) (Y x y) = 1 ∧ cm (Words.T (X x y) (Y x y)) (X x y) = 1 := by
  apply row_pair (fiveD five) (genD _ _) (basisD _ _) (rigidD five gen rig)
  apply Subtype.ext
  funext p
  change ev p (Words.omega (X x y) (Y x y)) = ev p 1
  rw [Law.map_omega, map_one]
  exact h p.property

theorem row_at_base (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G)
    (h : ∀ {a b : G}, Basis x y a b → Words.omega a b = 1) :
    cm (Words.T x y) x = 1 := by
  let p : I x y := ⟨(x,y),.start⟩
  have e := congrArg (ev p) (rowD five gen rig h).2
  simp only [Words.T, Words.D, Words.c, cm, cj, map_inv, map_mul, map_one] at e
  exact e

section
open Words
theorem orbit_from_shift (lift : BasisMaps x y)
    (ha : Ac x y = 1) (ht : cm (T x y) x = 1)
    (hh : cm (T (x * V x y) y) (x * V x y) = 1) : Triangle.Orbit x y := by
  obtain ⟨hy,hc⟩ := swap_commutations lift.square ha ht
  rw [modified_T hy hc] at hh
  have ht' := (Square.cm_eq_one.mp hh).map (MulAut.conj (V x y))
  have et : MulAut.conj (V x y) (cj (T x y) (V x y)) = T x y := by
    rw [MulAut.conj_apply, cj]; group
  have ex : MulAut.conj (V x y) (x * V x y) = V x y * x := by rw [MulAut.conj_apply]; group
  rw [et,ex] at ht'
  have hz : cm (T x y) (V x y) = 1 := Square.cm_eq_one.mpr (by
    simpa only [mul_inv_cancel_right] using ht'.mul_right (Square.cm_eq_one.mp ht).inv_right)
  constructor
  · intro a b p
    obtain ⟨f,fx,fy⟩ := lift p
    simpa only [Ac, T, Words.D, c, Triangle.b, cm, cj, map_inv, map_mul, fx, fy, map_one]
      using congrArg f ha
  · intro a b p
    obtain ⟨f,fx,fy⟩ := lift p
    simpa only [V, T, Words.D, c, Triangle.b, Triangle.d, cm, cj, map_inv, map_mul, fx, fy, map_one]
      using congrArg f hz

end

theorem rigid_collapse (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G)
    (h : ∀ {a b : G}, Basis x y a b → Words.omega a b = 1)
    (hs : ∀ {a b i j : G}, Basis x y a b → Basis (a * V a b) b i j → Words.omega i j = 1) :
    ∀ z : G, z = 1 := by
  let r := X x y
  let s := Y x y
  have hd := rigidD five gen rig
  have fg := genD x y
  have lifts : BasisMaps r s := basisD x y
  obtain ⟨ha,ht⟩ := rowD five gen rig h
  obtain ⟨hy,hc⟩ := swap_commutations lifts.square ha ht
  have shift : cm (Words.T (r * V r s) s) (r * V r s) = 1 := by
    apply row_at_base (fiveD five) (modified_generates fg hy hc) hd
    intro i j p
    apply Subtype.ext
    funext q
    change ev q (Words.omega i j) = ev q 1
    rw [Law.map_omega,map_one]
    apply hs q.property
    apply transport (ev q) p
    rw [map_mul, show ev q (V r s) = V (ev q r) (ev q s) by
      simp only [V, Words.c, cm, cj, map_inv, map_mul]]
    exact .start
  have orb := orbit_from_shift lifts ha ht shift
  have sq := Square.class_of_tables TC.indices (fiveD five) orb
  have := (Square.six_index (fiveD five) fg).1
  have e := Square.finish lifts.square sq ha (hd (closure (Square.six r s)))
  intro z
  let p : I x y := ⟨(x,y),.start⟩
  obtain ⟨w,rfl⟩ := ontoD five gen p z
  rw [FC.trivial_of_commute hd fg e w,map_one]

/-- The basis operations are swap, inversion, ordinary shear, squaring,
and simultaneous conjugation. In addition, the map (a,b) ↦ (aV(a,b),b)
is allowed once, at any position in the sequence. -/
def Allowed (x y i j : G) : Prop :=
  Basis x y i j ∨ ∃ a b : G, Basis x y a b ∧ Basis (a * V a b) b i j

def tests (x y : G) : Set G :=
  {z | ∃ i j : G, Allowed x y i j ∧ Words.omega i j = z}

theorem allowed_preimage {H : Type*} [Group H] (π : G →* H) (sur : Function.Surjective π)
    {i j : H} (p : Allowed (π x) (π y) i j) :
    ∃ a b : G, Allowed x y a b ∧ π a = i ∧ π b = j := by
  rcases p with p | ⟨a,b,p,q⟩
  · obtain ⟨r,s,h,e,e'⟩ := basis_preimage π sur p
    exact ⟨r,s,Or.inl h,e,e'⟩
  · obtain ⟨r,s,h,rfl,rfl⟩ := basis_preimage π sur p
    rw [← show π (r * V r s) = π r * V (π r) (π s) by
      simp only [V, Words.c, cm, cj, map_inv, map_mul]] at q
    obtain ⟨u,v,k,e,e'⟩ := basis_preimage π sur q
    exact ⟨u,v,Or.inr ⟨r,s,h,k⟩,e,e'⟩

theorem finite_iff_fc (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite G ↔ ∀ z ∈ tests x y, (conjugatesOf z).Finite := by
  constructor
  · intro _ _ _
    exact Set.toFinite _
  intro h
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let π := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  have law {i j} (p : Allowed (π x) (π y) i j) : Words.omega i j = 1 := by
    obtain ⟨a,b,q,rfl,rfl⟩ := allowed_preimage π sur p
    rw [← Law.map_omega]
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [FC.radical_iff_finiteIndex five, FC.finiteIndex_iff_finite_conjugates]
    exact h _ ⟨a,b,q,rfl⟩
  exact FC.finite_of_trivial (rigid_collapse (five_of_surjective five π sur)
    (generated_of_surjective gen π sur) (FC.rigid five)
    (fun p => law (Or.inl p)) (fun p q => law (Or.inr ⟨_,_,p,q⟩)))

theorem conjugate_test {z : G} (hz : z ∈ tests x y) (g : G) :
    g * z * g⁻¹ ∈ tests x y := by
  obtain ⟨i,j,h,rfl⟩ := hz
  have p : Allowed x y (cj i g⁻¹) (cj j g⁻¹) := by
    rcases h with p | ⟨a,b,p,q⟩
    · exact Or.inl (p.inner _)
    · exact Or.inr ⟨a,b,p,q.inner _⟩
  refine ⟨_,_,p,?_⟩
  have eq := Law.map_omega (MulAut.conj g).toMonoidHom i j
  simpa only [cj, inv_inv, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using eq.symm

instance tests_normal : (closure (tests x y)).Normal := by
  constructor
  intro z hz g
  let f := (MulAut.conj g).toMonoidHom
  have le : closure (tests x y) ≤ (closure (tests x y)).comap f := by
    apply (closure_le _).mpr
    exact fun _ h => subset_closure (conjugate_test h g)
  exact le hz

theorem quotient_finite (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite (G ⧸ closure (tests x y)) := by
  let π := QuotientGroup.mk' (closure (tests x y))
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  apply (finite_iff_fc (five_of_surjective five π sur) (generated_of_surjective gen π sur)).mpr
  rintro _ ⟨i,j,p,rfl⟩
  obtain ⟨a,b,q,rfl,rfl⟩ := allowed_preimage π sur p
  have e : π (Words.omega a b) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_closure ⟨a,b,q,rfl⟩)
  rw [← Law.map_omega,e]
  exact (Set.finite_singleton 1).subset (by
    intro w hw
    obtain ⟨t,rfl⟩ := isConj_iff.mp hw
    simp)

theorem tests_generate_residual (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (hw : Words.omega Free.x Free.y ∈ K Free.B) :
    closure (tests x y) = K G := by
  have := quotient_finite five gen
  have : (closure (tests x y)).FiniteIndex := finiteIndex_of_finite_quotient
  apply le_antisymm _ (K_le _)
  apply (closure_le _).mpr
  rintro _ ⟨a,b,_,rfl⟩
  have e : Free.lift five a b (Words.omega Free.x Free.y) ∈ K G :=
    K_le_comap (Free.lift five a b) hw
  rwa [Law.map_omega, Free.lift_x, Free.lift_y] at e

section FreeGroup
open Free

/-- Since the additional map need not be surjective, an arbitrary simultaneous
conjugation is kept on the outside of the expression. -/
theorem basis_factor (f : B →* B) {i j : B}
    (h : Basis (f Free.x) (f Free.y) i j) :
    ∃ α β : B ≃* B, α (f (β Free.x)) = i ∧ α (f (β Free.y)) = j := by
  induction h with
  | start => exact ⟨MulEquiv.refl _, MulEquiv.refl _, rfl, rfl⟩
  | swap _ ih =>
    obtain ⟨α,β,rfl,rfl⟩ := ih
    exact ⟨α,Free.swap.trans β,by simp,by simp⟩
  | reverse _ ih =>
    obtain ⟨α,β,rfl,rfl⟩ := ih
    exact ⟨α,Free.invertX.trans β,by simp,by simp⟩
  | square _ ih =>
    obtain ⟨α,β,rfl,rfl⟩ := ih
    exact ⟨α,Free.rho.trans β,by simp,by simp⟩
  | shear _ ih =>
    obtain ⟨α,β,rfl,rfl⟩ := ih
    exact ⟨α,Free.shear.trans β,by simp,by simp⟩
  | inner _ g ih =>
    obtain ⟨α,β,rfl,rfl⟩ := ih
    exact ⟨α.trans (MulAut.conj g⁻¹),β,by simp [cj],by simp [cj]⟩

theorem basis_aut {i j : B} (h : Basis Free.x Free.y i j) :
    ∃ α : B ≃* B, α Free.x = i ∧ α Free.y = j := by
  obtain ⟨α,β,e,e'⟩ := basis_factor (MonoidHom.id B) h
  exact ⟨β.trans α,e,e'⟩

/-- The extra endomorphism is used at most once. -/
def φ : B →* B := Free.subst (Free.x * V Free.x Free.y) Free.y

def autTests : Set B := {z |
  (∃ α : B ≃* B, α (Words.omega Free.x Free.y) = z) ∨
  (∃ α β : B ≃* B, α (φ (β (Words.omega Free.x Free.y))) = z)}

theorem tests_subset_autTests : tests Free.x Free.y ⊆ autTests := by
  rintro z ⟨i,j,p,rfl⟩
  rcases p with p | ⟨a,b,p,q⟩
  · obtain ⟨α,rfl,rfl⟩ := basis_aut p
    exact Or.inl ⟨α,Law.map_omega α.toMonoidHom _ _⟩
  · obtain ⟨γ,rfl,rfl⟩ := basis_aut p
    let f := γ.toMonoidHom.comp φ
    have e : f Free.x = γ Free.x * V (γ Free.x) (γ Free.y) := by
      simp only [f, MonoidHom.comp_apply, φ, Free.subst, Free.lift_x,
        MulEquiv.coe_toMonoidHom, V, Words.c, cm, cj, map_inv, map_mul]
    have e' : f Free.y = γ Free.y := by simp [f, φ, Free.subst]
    have bq : Basis (f Free.x) (f Free.y) i j := by rw [e,e']; exact q
    obtain ⟨α,β,rfl,rfl⟩ := basis_factor f bq
    exact Or.inr ⟨γ.trans α,β,Law.map_omega
      (α.toMonoidHom.comp (f.comp β.toMonoidHom)) _ _⟩

/-- A single extra endomorphism between two automorphisms suffices.
The subgroup generated is the whole finite residual. -/
theorem autTests_generate_residual (hw : Words.omega Free.x Free.y ∈ K B) :
    closure autTests = K B := by
  apply le_antisymm
  · apply (closure_le _).mpr
    rintro z (⟨α,rfl⟩ | ⟨α,β,rfl⟩)
    · exact K_le_comap α.toMonoidHom hw
    · exact K_le_comap (α.toMonoidHom.comp (φ.comp β.toMonoidHom)) hw
  · rw [← tests_generate_residual Free.five Free.generated hw]
    exact closure_mono tests_subset_autTests

end FreeGroup
end Burnside.SingleShear

end Burnside5
