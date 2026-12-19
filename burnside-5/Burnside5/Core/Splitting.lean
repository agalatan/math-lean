-- Burnside5/Core/Splitting.lean
import Burnside5.Core.JISimple

namespace Burnside5

/-!
A hypothetical infinite group of exponent five on two generators has a
just-infinite quotient acting faithfully on its infinite simple residual.
Every element in this group of automorphisms satisfies a splitting identity.
Conversely that identity alone forces the automorphisms to have exponent
dividing five.
-/
namespace Burnside.Splitting
open Subgroup Residual

variable {S : Type*} [Group S]

def Splits (a : MulAut S) : Prop :=
  ∀ z : S, z * a z * (a^2) z * (a^3) z * (a^4) z = 1

theorem Splits.order {a : MulAut S} (p : Splits a) : a^5 = 1 := by
  ext z
  have t := congrArg a (p z)
  have e (i : ℕ) : a ((a^i) z) = (a^(i+1)) z := by rw [pow_succ',MulAut.mul_apply]
  have h : a (a z) = (a^2) z := by rw [pow_two,MulAut.mul_apply]
  simp only [map_mul,map_one,h,e] at t
  change a z * (a^2) z * (a^3) z * (a^4) z * (a^5) z = 1 at t
  have q : z * (a z * (a^2) z * (a^3) z * (a^4) z) = 1 := by
    simpa only [mul_assoc] using p z
  exact (inv_eq_of_mul_eq_one_right t).symm.trans (inv_eq_of_mul_eq_one_left q)

theorem action_splits {G : Type*} [Group G] (five : Five G)
    (H : Subgroup G) [H.Normal] (g : G) : Splits (MulAut.conjNormal (H := H) g) := by
  intro z
  apply Subtype.ext
  simp only [← map_pow, Subgroup.coe_mul, MulAut.conjNormal_apply,Subgroup.coe_one]
  calc
    _ = (z.val * g)^5 * (g^5)⁻¹ := by simp only [pow_succ,pow_zero]; group
    _ = _ := by rw [five,five,inv_one,one_mul]

/-- Such a subgroup is necessarily infinite because it contains all
inner automorphisms, and the simple perfect group is centerless. -/
theorem infinite_actions [IsSimpleGroup S] [Group.IsPerfect S] (inf : ¬Finite S)
    (a b : MulAut S) (inner : ∀ s : S, MulAut.conj s ∈ closure ({a,b} : Set (MulAut S))) :
    ¬Finite (closure ({a,b} : Set (MulAut S))) := by
  intro hf
  let f := (MulAut.conj (G := S)).codRestrict (closure ({a,b} : Set (MulAut S))) inner
  have tc : center S = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center S) with e|e
    · exact e
    · have h : _root_.commutator S = ⊥ :=
        commutator_top_right_eq_bot_iff_le_center.mpr e.symm.le
      rw [Group.IsPerfect.commutator_eq_top] at h
      exact False.elim (top_ne_bot h)
  apply inf
  apply Finite.of_injective f
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro z hz
  rw [← tc]
  apply mem_center_iff.mpr
  intro t
  have eq : MulAut.conj z = (1 : MulAut S) := congrArg Subtype.val (MonoidHom.mem_ker.mp hz)
  have et := DFunLike.congr_fun eq t
  rw [MulAut.conj_apply,MulAut.one_apply] at et
  exact (mul_inv_eq_iff_eq_mul.mp et).symm

/-- The order of the induced outer action agrees with the index of the
residual, since its full inverse image of the inner group is the residual. -/
theorem outer_index {G : Type*} [Group G]
    (inj : Function.Injective (MulAut.conjNormal (H := K G) : G →* MulAut (K G))) :
    (MulAut.conj (G := K G)).range.relIndex
        (MulAut.conjNormal (H := K G)).range = (K G).index := by
  let f : G →* MulAut (K G) := MulAut.conjNormal
  have e : (MulAut.conj (G := K G)).range.comap f = K G := by
    ext z
    constructor
    · rintro ⟨k,hk⟩
      have ez : k.val = z := inj (MulAut.conjNormal_val.trans hk)
      exact ez ▸ k.property
    · intro hz
      exact ⟨⟨z,hz⟩, (MulAut.conjNormal_val (h := (⟨z,hz⟩ : K G))).symm⟩
  rw [← index_comap]
  exact congrArg Subgroup.index e

/-- The nonidentity inner automorphism can be prescribed by the single
word at the selected generators. No exponent or finiteness hypothesis on the
group of automorphisms appears on the right. -/
theorem obstruction_iff :
    (¬ Finite Free.B) ↔
    ∃ (S : Type) (_ : Group S), (¬ Finite S) ∧ Group.FG S ∧ IsSimpleGroup S ∧
      Group.IsPerfect S ∧ ∃ a b : MulAut S,
        (∀ z : S, MulAut.conj z ∈ closure ({a,b} : Set (MulAut S))) ∧
        (∀ c ∈ closure ({a,b} : Set (MulAut S)), Splits c) ∧
        ((MulAut.conj (G := S)).range.relIndex (closure ({a,b} : Set (MulAut S))) ∈
          Set.Icc 1 (5^34)) ∧
        (∃ z : S, Words.omega a b = MulAut.conj z ∧ Words.omega a b ≠ 1) := by
  constructor
  · intro h
    obtain ⟨M,hn,hi,ji⟩ := exists_just_infinite h
    let G := Free.B ⧸ M
    let π := QuotientGroup.mk' M
    have sur : Function.Surjective π := QuotientGroup.mk'_surjective M
    have five : Five G := five_of_surjective Free.five π sur
    have gen := generated_of_surjective Free.generated π sur
    have : Group.FG G := Group.fg_of_surjective sur
    have : (K G).FiniteIndex := (PC.residual_bound_of_step PC.step five gen).1
    have ne := mt (generated_pair_test five gen).mpr hi
    push Not at ne
    obtain ⟨u,v,pair,e⟩ := ne
    have inf : ¬Finite (K G) := fun f =>
      hi ((finite_iff_finite_and_finiteIndex (K G)).mpr ⟨f,inferInstance⟩)
    let f : G →* MulAut (K G) := MulAut.conjNormal
    have range : closure ({f u,f v} : Set (MulAut (K G))) = f.range := by
      rw [← Set.image_pair,← MonoidHom.map_closure,pair,Subgroup.map_top]
    refine ⟨K G,inferInstance,inf,inferInstance,simple_residual five hi ji,
      perfect five,f u,f v,?_,?_,?_,?_⟩
    · intro z
      rw [range]
      exact ⟨z.val,MulAut.conjNormal_val⟩
    · rw [range]
      rintro _ ⟨g,rfl⟩
      exact action_splits five (K G) g
    · rw [range,outer_index (faithful_residual_action five hi ji)]
      exact ⟨index_pos, (PC.residual_bound_of_step PC.step five gen).2⟩
    · have hω : Words.omega u v ∈ K G := by
        have h' := K_le_comap (Free.lift five u v) PC.omega_mem
        change Free.lift five u v (Words.omega Free.x Free.y) ∈ K G at h'
        simpa only [Law.map_omega, Free.lift_x, Free.lift_y] using h'
      rw [← Law.map_omega]
      let t : K G := ⟨Words.omega u v,hω⟩
      refine ⟨t,MulAut.conjNormal_val (h := t),?_⟩
      intro he
      have inj : Function.Injective f := faithful_residual_action five hi ji
      exact e (inj (a₁ := Words.omega u v) (a₂ := 1) (he.trans (map_one f).symm))
  · rintro ⟨S,inst,inf,_,hs,hp,a,b,inner,all,_,_⟩ h
    let D := closure ({a,b} : Set (MulAut S))
    let u : D := ⟨a,subset_closure (by simp)⟩
    let v : D := ⟨b,subset_closure (by simp)⟩
    have five : Five D := fun c => Subtype.ext (all c.val c.property).order
    have gen : closure ({u,v} : Set D) = ⊤ := by
      apply map_subtype_inj.mp
      rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
      rfl
    have sur : Function.Surjective (Free.lift five u v) :=
      MonoidHom.range_eq_top.mp ((Free.range_lift five u v).trans gen)
    exact infinite_actions inf a b inner (Finite.of_surjective _ sur)

end Burnside.Splitting

end Burnside5
