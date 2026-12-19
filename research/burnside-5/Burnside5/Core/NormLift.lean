-- Burnside5/Core/NormLift.lean
import Burnside5.Core.Base
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Tactic.NoncommRing

namespace Burnside5

namespace Burnside.NormLift

section Operators

variable {R : Type*} [Ring R]

/-- Fifth norm of an operator acting by left conjugation. -/
def norm (a : R) := 1 + a + a^2 + a^3 + a^4
def q (z : R) := 1 + 2*z + 2*z^2 + z^3
def r (z : R) := q (-z)

theorem normSplit (z : R) : norm (1+z) = 5 * q z + z^4 := by
  unfold norm q
  noncomm_ring

theorem inverse (z : R) : q z * r z = 1 - z^6 := by
  unfold r q
  simp only [two_mul]
  noncomm_ring

/-- Exact cancellation on a quotient with vanishing fourth differences. -/
theorem normInverse (z : R) (hz : z^4 = 0) : norm (1+z) * r z = 5 := by
  rw [normSplit, hz, add_zero, mul_assoc, inverse, show 6 = 4 + 2 from rfl, pow_add, hz]
  simp

end Operators

section Cancellation

variable {A : Type*} [AddCommGroup A]

/-- The entries are differences (action minus identity) and perturbations. -/
def sumApply (f : AddMonoid.End A → AddMonoid.End A) :
    List (AddMonoid.End A × A) → A
  | [] => 0
  | (z,h) :: l => f z h + sumApply f l

def effect (z : AddMonoid.End A) := norm (1+z)
def fourth (z : AddMonoid.End A) := z^4

theorem effectSum (l : List (AddMonoid.End A × A)) :
    sumApply effect l = 5 • sumApply q l + sumApply fourth l := by
  induction l with
  | nil => simp [sumApply]
  | cons row l ih =>
    obtain ⟨z,h⟩ := row
    rw [sumApply, sumApply, sumApply, ih, effect, normSplit]
    change 5 • q z h + (z^4) h + _ = _ + ((z^4) h + _)
    rw [nsmul_add]
    abel

/-- An extra root with fourth difference zero cancels the entire
five-divisible part of the change, leaving only fourth differences. -/
theorem cancel (l : List (AddMonoid.End A × A)) (z : AddMonoid.End A)
    (hz : z^4 = 0) (w : A) :
    sumApply effect l + effect z (w - r z (sumApply q l)) =
    sumApply fourth l + effect z w := by
  have inv (b : A) : effect z (r z b) = 5 • b := by
    change (norm (1+z) * r z) b = _
    rw [normInverse z hz]
    rfl
  rw [map_sub, inv, effectSum]
  abel

theorem winding (l : List (AddMonoid.End A × A)) (w : A) :
    sumApply effect l + 5 • (w - sumApply q l) =
    sumApply fourth l + 5 • w := by
  have he : effect (0 : AddMonoid.End A) = 5 := by
    rw [effect, normSplit]
    simp [q]
  have hr : r (0 : AddMonoid.End A) = 1 := by simp [r, q]
  simpa only [he, hr, AddMonoid.End.one_apply, AddMonoid.End.ofNat_apply] using
    cancel l 0 (by simp) w

theorem nilpotent (l : List (AddMonoid.End A × A)) (z : AddMonoid.End A)
    (hz : z^4 = 0) (hl : ∀ p ∈ l, p.1 ^ 4 = 0) :
    sumApply effect l + effect z (-(r z (sumApply q l))) = 0 := by
  have h : sumApply fourth l = 0 := by
    induction l with
    | nil => rfl
    | cons row l ih =>
      obtain ⟨a,h⟩ := row
      have ha : a^4 = 0 := hl (a,h) (by simp)
      rw [sumApply, fourth, ha, AddMonoid.End.zero_apply, zero_add]
      exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
  simpa only [h, zero_sub, map_zero, add_zero] using cancel l z hz 0

end Cancellation

section Products

variable {G : Type*} [Group G]

/-- A central commutator is enough to collect the fifth power. -/
theorem collect (k g c : G) (hc : k * g = g * k * c)
    (ck : c * k = k * c) (cg : c * g = g * c) :
    (k * g)^5 = g^5 * k^5 * c^15 := by
  have swap (a : G) : k * (g * a) = g * (k * (c * a)) := by
    rw [← mul_assoc, hc, mul_assoc, mul_assoc]
  have slide₁ (a : G) : c * (k * a) = k * (c * a) := by
    rw [← mul_assoc, ck, mul_assoc]
  have slide₂ (a : G) : c * (g * a) = g * (c * a) := by
    rw [← mul_assoc, cg, mul_assoc]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, swap, slide₁, slide₂,
    show k * g = g * (k * c) by rw [hc, mul_assoc]]

theorem fifthStable (k g : G) (hk : k^5 = 1) (hc : (cm k g)^5 = 1)
    (hcentral : ∀ a : G, cm k g * a = a * cm k g) : (k * g)^5 = g^5 := by
  have hs : k * g = g * k * cm k g := by unfold cm cj; group
  rw [collect k g _ hs (hcentral k) (hcentral g), hk,
    show 15 = 5 * 3 from rfl, pow_mul, hc, one_pow, mul_one, mul_one]

/-- A row consists of a root and a left perturbation in the frame
of the product of the preceding *original* fifth powers. -/
def oldProd : List (G × G) → G
  | [] => 1
  | (a,_) :: t => a^5 * oldProd t

def newProd (p : G) : List (G × G) → G
  | [] => 1
  | (a,h) :: t => (p⁻¹ * h * p * a)^5 * newProd (p * a^5) t

def defects (p : G) : List (G × G) → G
  | [] => 1
  | (a,h) :: t =>
    let g := p * a * p⁻¹
    ((h * g)^5 * (g^5)⁻¹) * defects (p * a^5) t

theorem telescope (p : G) (l : List (G × G)) :
    p * newProd p l * (p * oldProd l)⁻¹ = defects p l := by
  induction l generalizing p with
  | nil => simp [oldProd, newProd, defects]
  | cons row t ih =>
    obtain ⟨a,h⟩ := row
    rw [newProd, oldProd, defects]
    rw [← ih]
    simp only [pow_succ, pow_zero, one_mul]
    group

theorem telescopeOne (l : List (G × G)) :
    newProd 1 l * (oldProd l)⁻¹ = defects 1 l := by
  simpa only [one_mul] using telescope 1 l

/-- The noncommutative defect is an ordered product of five conjugates. -/
theorem normWord (g h : G) :
    (h*g)^5 * (g^5)⁻¹ =
    let f := fun a => g*a*g⁻¹
    h * f h * f (f h) * f (f (f h)) * f (f (f (f h))) := by
  simp only [pow_succ, pow_zero, one_mul]
  group

/-- Apply the norm identity to an abelian image of a stable subgroup.
Only the values of the function on the subgroup S matter. -/
theorem normImage {A : Type*} [AddCommGroup A] (g h : G)
    (S : G → Prop) (π : G → A) (z : AddMonoid.End A)
    (hh : S h) (closed : ∀ a b, S a → S b → S (a*b))
    (stable : ∀ a, S a → S (g*a*g⁻¹))
    (add : ∀ a b, S a → S b → π (a*b) = π a + π b)
    (act : ∀ a, S a → π (g*a*g⁻¹) = (1+z) (π a)) :
    π ((h*g)^5 * (g^5)⁻¹) = effect z (π h) := by
  let f := fun a => g*a*g⁻¹
  have h₁ : S (f h) := stable _ hh
  have h₂ : S (f (f h)) := stable _ h₁
  have h₃ : S (f (f (f h))) := stable _ h₂
  have h₄ : S (f (f (f (f h)))) := stable _ h₃
  have h₀₁ := closed _ _ hh h₁
  have h₀₂ := closed _ _ h₀₁ h₂
  have h₀₃ := closed _ _ h₀₂ h₃
  rw [normWord, add _ _ h₀₃ h₄, add _ _ h₀₂ h₃, add _ _ h₀₁ h₂, add _ _ hh h₁,
    act _ h₃, act _ h₂, act _ h₁, act _ hh]
  rfl

theorem fifthStableOfCentral (k g : G) (hk : k^5 = 1)
    (hcentral : ∀ a : G, cm k g * a = a * cm k g) : (k * g)^5 = g^5 := by
  apply fifthStable k g hk _ hcentral
  have hc : Commute k (cm k g) := (hcentral k).symm
  have hp : (k * cm k g)^5 = 1 := by
    have hu : k * cm k g = g⁻¹ * k * g := by unfold cm cj; group
    rw [hu, show (g⁻¹ * k * g)^5 = g⁻¹ * k^5 * g by
      simp only [pow_succ, pow_zero, one_mul]
      group, hk]
    group
  rwa [hc.mul_pow, hk, one_mul] at hp

variable {A : Type*} [AddCommGroup A]

def steps (π : G → A) (z : G → AddMonoid.End A) (p : G) :
    List (G × G) → List (AddMonoid.End A × A)
  | [] => []
  | (a,h) :: l => (z (p*a*p⁻¹), π h) :: steps π z (p*a^5) l

/-- The ordered group correction becomes a sum of norms in any
abelian image carrying the conjugation action on the perturbations. -/
theorem totalImage (l : List (G × G)) (S : G → Prop) (π : G → A)
    (z : G → AddMonoid.End A) (unit : S 1) (rows : ∀ u ∈ l, S u.2)
    (closed : ∀ a b, S a → S b → S (a*b))
    (stable : ∀ g a, S a → S (g*a*g⁻¹))
    (add : ∀ a b, S a → S b → π (a*b) = π a + π b)
    (act : ∀ g a, S a → π (g*a*g⁻¹) = (1+z g) (π a)) :
    π (newProd 1 l * (oldProd l)⁻¹) = sumApply effect (steps π z 1 l) := by
  have h : ∀ p : G, S (defects p l) ∧
      π (defects p l) = sumApply effect (steps π z p l) := by
    induction l with
    | nil =>
      have h₀ : π 1 = 0 := by
        have h₀ := add _ _ unit unit
        rw [one_mul] at h₀
        exact add_left_cancel ((add_zero (π 1)).trans h₀).symm
      intro p
      exact ⟨unit, h₀⟩
    | cons u l ih =>
      obtain ⟨a,b⟩ := u
      intro p
      let g := p*a*p⁻¹
      have hb : S b := rows (a,b) (by simp)
      have hd : S ((b*g)^5*(g^5)⁻¹) := by
        rw [normWord]
        exact closed _ _ (closed _ _ (closed _ _ (closed _ _ hb (stable _ _ hb))
          (stable _ _ (stable _ _ hb))) (stable _ _ (stable _ _ (stable _ _ hb))))
          (stable _ _ (stable _ _ (stable _ _ (stable _ _ hb))))
      obtain ⟨ht, ht'⟩ := ih (fun u hu => rows u (List.mem_cons_of_mem _ hu)) (p*a^5)
      refine ⟨closed _ _ hd ht, ?_⟩
      rw [defects, steps, sumApply, add _ _ hd ht, ht',
        normImage g b S π (z g) hb closed (stable g) add (act g)]
  rw [telescopeOne, (h 1).2]

end Products
end Burnside.NormLift

end Burnside5
