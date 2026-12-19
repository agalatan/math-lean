-- Burnside5/Core/AxisWeight.lean
import Burnside5.Core.AxisTrace
import Burnside5.Core.Depth
import Mathlib.Tactic.Abel

namespace Burnside5

/-!
The two axis words vanish modulo the fourth lower central subgroup.
Express the words in conjugates of c = [x,y]. In class at most three,
the correction g ↦ [c,g] is a homomorphism into the center.
-/
namespace Burnside.Axis
open Subgroup
variable {G J : Type*} [Group G] [Group J]

private def factors (x y : G) (a : G → J) : Bool → J
  | false =>
    (a (y⁻¹*x⁻¹*y))⁻¹ *
    (a (y⁻¹*x⁻¹*y*y))⁻¹ *
    (a (y⁻¹*x⁻¹*y⁻¹*x⁻¹*y*y))⁻¹ *
    (a (y⁻¹*x⁻¹*x⁻¹*y⁻¹*x⁻¹*y*y))⁻¹ *
    (a (y⁻¹*y⁻¹*x⁻¹*x⁻¹*y⁻¹*x⁻¹*y*y))⁻¹
  | true =>
    a (x⁻¹*y⁻¹*x*y⁻¹) *
    a (x⁻¹*y*x⁻¹*y⁻¹*x*y⁻¹) *
    a (x⁻¹*x⁻¹*y⁻¹*x*y⁻¹) *
    a (x⁻¹*y⁻¹*x⁻¹*y⁻¹*x*y⁻¹) *
    a (x⁻¹*y*y*x⁻¹*y⁻¹*x⁻¹*y⁻¹*x*y⁻¹) *
    a (x⁻¹*y*x⁻¹*y⁻¹*x⁻¹*y⁻¹*x*y⁻¹) *
    (a (y*x⁻¹*y*x⁻¹*y⁻¹*x⁻¹*y⁻¹*x*y⁻¹))⁻¹

set_option maxHeartbeats 1500000 in
private theorem factor (i : Bool) (x y : G) :
    w i x y = factors x y (cj (cm x y)) i := by
  cases i
  · change x*(x*(y*(x*(y⁻¹*(y⁻¹*(x⁻¹*(x⁻¹*(y⁻¹*(x⁻¹*(y*(y*1))))))))))) = _
    rw [factors]
    unfold cm cj
    group
    simp [sq,mul_assoc]
  · change x*(y*(x*(y*(x⁻¹*(y*(x⁻¹*(y⁻¹*(x⁻¹*(y⁻¹*(x*(y⁻¹*1))))))))))) = _
    rw [factors]
    unfold cm cj
    group

private theorem map_w (q : G →* J) (i : Bool) (x y : G) :
    q (w i x y) = w i (q x) (q y) := by
  rw [factor,factor]
  cases i <;> simp only [factors,cj,cm,map_mul,map_inv]

set_option maxHeartbeats 1500000 in
private theorem collected {A : Type*} [CommGroup A] (h : Five A)
    (i : Bool) (x y : G) (c : A) (p : G →* A) :
    factors x y (fun t => c * p t) i = 1 := by
  have mul (a b : A) : Additive.ofMul (a*b) = Additive.ofMul a + Additive.ofMul b := rfl
  have inv (a : A) : Additive.ofMul a⁻¹ = -Additive.ofMul a := rfl
  have five (a : A) : Additive.ofMul (a^5) = 5 • Additive.ofMul a := rfl
  cases i
  · trans (c^5)⁻¹ * (p x ^ 5) * (p x ^ 5)
    · apply Additive.ofMul.injective
      simp only [factors,map_mul,map_inv,mul,inv,five]
      abel
    · simp [show ∀ z : A, z^5 = 1 from h]
  · trans c^5 * (p x ^ 5)⁻¹ * (p y ^ 5)⁻¹ * (p y ^ 5)⁻¹
    · apply Additive.ofMul.injective
      simp only [factors,map_mul,map_inv,mul,inv,five]
      abel
    · simp [show ∀ z : A, z^5 = 1 from h]

private theorem class_three (h : Five G) (i : Bool) (x y : G)
    (central : ∀ u v : G, Commute (cm (cm x y) u) v) : w i x y = 1 := by
  let c := cm x y
  let B := centralizer ({c} : Set G)
  let A := center B
  let : CommGroup A := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr inferInstance)
  let f : A →* G := B.subtype.comp A.subtype
  have hf : Function.Injective f := B.subtype_injective.comp A.subtype_injective
  let a : A := ⟨⟨c,mem_centralizer_singleton_iff.mpr (Commute.refl _)⟩,
    mem_center_iff.mpr (fun b => Subtype.ext (mem_centralizer_singleton_iff.mp b.property).eq)⟩
  let q (u : G) : A := ⟨⟨cm c u,mem_centralizer_singleton_iff.mpr (central u c)⟩,
    mem_center_iff.mpr (fun b => Subtype.ext (central u b.val).symm.eq)⟩
  let p : G →* A := MonoidHom.mk' q (by
    intro u v
    apply hf
    change cm c (u*v) = cm c u * cm c v
    rw [Triangle.cm_mul_right,Triangle.cj_fix (central u v),(central v (cm c u)).eq])
  have ha : Five A := by
    intro u
    apply hf
    rw [map_pow,map_one,h]
  have eq (z : G) : f (a*p z) = cj c z := by
    change c * cm c z = cj c z
    rw [cm,mul_inv_cancel_left]
  have pc := congrArg f (collected ha i x y a p)
  rw [factor]
  change factors x y (cj c) i = 1
  cases i <;> simpa only [factors,map_mul f,map_inv f,map_one f,← eq] using pc

/-- Both length-twelve words lie in γ₄, for any pair in any group of exponent five. -/
theorem weight (h : Five G) (i : Bool) (x y : G) :
    w i x y ∈ (⊤ : Subgroup G).lowerCentralSeries 3 := by
  let N := (⊤ : Subgroup G).lowerCentralSeries 3
  let π := QuotientGroup.mk' N
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective N
  apply (QuotientGroup.eq_one_iff _).mp
  change π (w i x y) = 1
  rw [map_w]
  apply class_three (Residual.five_of_surjective h π sur)
  intro u v
  obtain ⟨u,rfl⟩ := sur u
  obtain ⟨v,rfl⟩ := sur v
  apply Square.cm_eq_one.mp
  have d : Depth.At 3 (cm (cm (cm x y) u) v) :=
    ((((Depth.at_zero x).bracket (Depth.at_zero y)).bracket (Depth.at_zero u)).bracket
      (Depth.at_zero v)).reindex rfl
  have eq : π (cm (cm (cm x y) u) v) = 1 := (QuotientGroup.eq_one_iff _).mpr d
  simpa only [cm,cj,map_mul,map_inv] using eq

end Burnside.Axis

end Burnside5
