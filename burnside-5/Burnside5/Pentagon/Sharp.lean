-- burnside-5/Burnside5/Pentagon/Sharp.lean
import Burnside5.Pentagon.InnerPeriod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype

namespace Burnside5

/-! A sharp example for a fourth return up to simultaneous conjugation.
The coordinates represent x^i times a vector a + b t + c t² + d t³.
Right conjugation by x multiplies vectors by exp(t) modulo t⁴. -/
namespace Pentagon.Period
open Realization Subgroup
namespace Sharp
set_option maxHeartbeats 1500000
abbrev K := ZMod 5
@[ext] structure Model where
  i : K
  a : K
  b : K
  c : K
  d : K
  deriving Fintype, DecidableEq

instance : Mul Model := ⟨fun x y =>
  ⟨x.i+y.i, x.a+y.a, x.b+y.i*x.a+y.b,
   x.c+y.i*x.b+3*y.i^2*x.a+y.c,
   x.d+y.i*x.c+3*y.i^2*x.b+y.i^3*x.a+y.d⟩⟩
instance : One Model := ⟨⟨0,0,0,0,0⟩⟩
instance : Inv Model := ⟨fun x =>
  ⟨-x.i, -x.a, -x.b + x.i*x.a,
   -x.c + x.i*x.b - 3*x.i^2*x.a,
   -x.d + x.i*x.c - 3*x.i^2*x.b + x.i^3*x.a⟩⟩

theorem prod (x y : Model) : x*y =
  ⟨x.i+y.i, x.a+y.a, x.b+y.i*x.a+y.b,
   x.c+y.i*x.b+3*y.i^2*x.a+y.c,
   x.d+y.i*x.c+3*y.i^2*x.b+y.i^3*x.a+y.d⟩ := rfl
theorem idModel : (1:Model) = ⟨0,0,0,0,0⟩ := rfl
theorem invModel (x : Model) : x⁻¹ =
  ⟨-x.i, -x.a, -x.b + x.i*x.a,
   -x.c + x.i*x.b - 3*x.i^2*x.a,
   -x.d + x.i*x.c - 3*x.i^2*x.b + x.i^3*x.a⟩ := rfl

instance : Group Model where
  mul_assoc x y z := by
    ext <;> simp only [prod] <;> ring_nf <;> rw [show (6:K)=1 by rfl,mul_one]
  one_mul x := by ext <;> simp [prod,idModel]
  mul_one x := by ext <;> simp [prod,idModel]
  inv_mul_cancel x := by
    ext <;> simp only [prod,invModel,idModel] <;> ring_nf <;> rw [show (5:K)=0 by rfl,mul_zero,neg_zero]

theorem exp5 : Five Model := by
  intro x
  ext <;> simp only [pow_succ,pow_zero,prod,idModel] <;> ring_nf <;>
    simp only [show (5:K)=0 by rfl,show (10:K)=0 by rfl,show (40:K)=0 by rfl,
      show (75:K)=0 by rfl,mul_zero,add_zero]

def X : Model := ⟨1,0,0,0,0⟩
def Y : Model := ⟨0,0,4,0,0⟩
def D : Model := ⟨0,1,0,0,0⟩
def B₁ : Model := ⟨0,0,1,0,0⟩
def B₂ : Model := ⟨0,0,0,1,0⟩
def B₃ : Model := ⟨0,0,0,0,1⟩

theorem returns : T^[4] (X,Y) = byConj D (X,Y) := by decide +kernel

abbrev H := closure ({X,Y} : Set Model)
theorem hs : X ∈ H ∧ B₁ ∈ H ∧ B₂ ∈ H ∧ B₃ ∈ H := by
  have x : X ∈ H := subset_closure (by simp)
  have y : Y ∈ H := subset_closure (by simp)
  have b : B₁ ∈ H := by rw [show B₁=Y⁻¹ by decide]; exact H.inv_mem y
  let c := B₁⁻¹ * X⁻¹ * B₁ * X
  have z : c ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem b) (H.inv_mem x)) b) x
  have t : B₃ ∈ H := by
    rw [show B₃ = c⁻¹ * X⁻¹ * c * X by unfold c; decide]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem z) (H.inv_mem x)) z) x
  have e : B₂ ∈ H := by
    rw [show B₂ = c * B₃^2 by unfold c; decide]
    exact H.mul_mem z (H.pow_mem t 2)
  exact ⟨x,b,e,t⟩

theorem inside (i b c d : K) : (⟨i,0,b,c,d⟩ : Model) ∈ H := by
  obtain ⟨hx,hb,hc,hd⟩ := hs
  have m := H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem hx i.val)
    (H.pow_mem hb b.val)) (H.pow_mem hc c.val)) (H.pow_mem hd d.val)
  have a : ∀ i : K, X^i.val = ⟨i,0,0,0,0⟩ := by decide +kernel
  have e : ∀ b : K, B₁^b.val = ⟨0,0,b,0,0⟩ := by decide +kernel
  have f : ∀ c : K, B₂^c.val = ⟨0,0,0,c,0⟩ := by decide +kernel
  have g : ∀ d : K, B₃^d.val = ⟨0,0,0,0,d⟩ := by decide +kernel
  rw [a,e,f,g] at m
  simpa [prod] using m

theorem lower : 5^4 ≤ Nat.card H := by
  let f : K × K × K × K → H := fun ⟨i,b,c,d⟩ => ⟨⟨i,0,b,c,d⟩,inside i b c d⟩
  have hf : Function.Injective f := by
    rintro ⟨i,b,c,d⟩ ⟨j,g,k,l⟩ h
    simpa [f] using congrArg Subtype.val h
  have v := Nat.card_le_card_of_injective f hf
  have E : Nat.card (K × K × K × K) = 5^4 := by
    rw [Nat.card_eq_fintype_card]; simp [K]
  rwa [E] at v

end Sharp
theorem sharp_example : ∃ (G : Type) (_ : Group G), Five G ∧
    ∃ x y d : G, T^[4] (x,y) = byConj d (x,y) ∧
    5^4 ≤ Nat.card (closure ({x,y} : Set G)) :=
  ⟨Sharp.Model,inferInstance,Sharp.exp5,Sharp.X,Sharp.Y,Sharp.D,Sharp.returns,Sharp.lower⟩

end Pentagon.Period

end Burnside5
