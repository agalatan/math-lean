-- codex-2f29. Centralizer in the relatively free group rather than just its function model.
import LampCenter
namespace Fifth.Lamp
open Subgroup Burnside5.Burnside Free Power42 Marker
open scoped Classical commutatorElement
noncomputable section

def shadow : F₂ →* Ext B := FreeGroup.lift fun b => if b then Y y else X x

theorem shadow_map (v : F₂) : (shadow v).g = Free.π v := by
  have eq : (π B).comp shadow = Free.π := by
    apply FreeGroup.ext_hom
    intro b
    cases b <;> simp only [MonoidHom.comp_apply,shadow,FreeGroup.lift_apply_of] <;> rfl
  exact DFunLike.congr_fun eq v

theorem shadow_word : shadow target = U := by
  rw [target,FortyTwo.naturality]
  simp [U,shadow]

theorem shadow_relations : R ≤ shadow.ker := by
  apply normalClosure_le_normal
  intro z hz
  rw [SetLike.mem_coe,MonoidHom.mem_ker]
  rcases hz with ((e|e)|⟨u,rfl⟩)|⟨⟨u,v⟩,rfl⟩
  · rw [e,map_pow]
    simpa [shadow] using X_five five x
  · rw [Set.mem_singleton_iff.mp e,map_pow]
    simpa [shadow] using Y_five five y
  · rw [map_pow,twentyFive five]
  · change shadow ⁅u^5,v^5⁆ = 1
    rw [map_commutatorElement,map_pow,map_pow]
    exact commutatorElement_eq_one_iff_commute.mpr (commute_five five _ _)

def toQ : F₂ →* F₂ ⧸ R := QuotientGroup.mk' R

theorem seed (v : F₂) (e : v ∈ seeds) : toQ v = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure e)

theorem abelian_powers (v u : F₂) : Commute ((toQ v)^5) ((toQ u)^5) := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← map_pow,← map_pow,← map_commutatorElement]
  exact seed _ (Or.inr ⟨(v,u),rfl⟩)

theorem products_commute {v : F₂} (hv : Free.π v = 1) (u : F₂) :
    Commute (toQ v) ((toQ u)^5) := by
  have mem : v ∈ Free.relations := (QuotientGroup.eq_one_iff _).mp hv
  rw [← eq_relations] at mem
  obtain ⟨l,rfl⟩ := mem
  clear hv
  induction l with
  | nil => simp [powers]
  | cons a l ih =>
    change Commute (toQ (a^5 * powers l)) _
    rw [map_mul,map_pow]
    exact (abelian_powers a u).mul_left ih

theorem target_image : Free.π target = W := by
  rw [target,FortyTwo.naturality]
  rfl

theorem centralizer_lift (v : F₂) (nz : W ≠ 1) :
    Commute (toQ v) ((toQ target)^5) ↔ ∃ n : ℕ, Free.π v = W^n := by
  constructor
  · intro h
    have q := commutatorElement_eq_one_iff_commute.mpr h
    rw [← map_pow,← map_commutatorElement] at q
    have m : ⁅v,target^5⁆ ∈ R := (QuotientGroup.eq_one_iff _).mp q
    have t := MonoidHom.mem_ker.mp (shadow_relations m)
    rw [map_commutatorElement,map_pow,shadow_word] at t
    have e := (center_iff nz (shadow v)).mp (commutatorElement_eq_one_iff_commute.mp t)
    rwa [shadow_map] at e
  · rintro ⟨n,h⟩
    have q : Free.π (v*(target^n)⁻¹) = 1 := by
      rw [map_mul,map_inv,map_pow,h,target_image,mul_inv_cancel]
    have c := (products_commute q target).mul_left
      ((Commute.refl (toQ target)).pow_pow n 5)
    rwa [map_mul,map_inv,map_pow,inv_mul_cancel_right] at c

theorem x_test : Commute (toQ (FreeGroup.of false)) ((toQ target)^5) ↔ Finite B := by
  constructor
  · intro h
    rw [FortyTwo.free_finite_iff]
    by_contra nz
    obtain ⟨n,e⟩ := (centralizer_lift _ nz).mp h
    change x = W^n at e
    have r := congrArg mark e
    have m : mark W = 1 := end_mark
    rw [map_pow,m,one_pow] at r
    have d : mark x = a := lift_x law a b
    rw [d] at r
    exact (by decide +kernel : a ≠ (1 : H)) r
  · intro fin
    have m := fifth_relations.mpr fin
    have q : toQ (target^5) = 1 := (QuotientGroup.eq_one_iff _).mpr m
    rw [← map_pow,q]
    exact Commute.one_right _

#print axioms shadow_map
#print axioms shadow_word
#print axioms shadow_relations
#print axioms seed
#print axioms abelian_powers
#print axioms products_commute
#print axioms target_image
#print axioms centralizer_lift
#print axioms x_test
end
end Fifth.Lamp
