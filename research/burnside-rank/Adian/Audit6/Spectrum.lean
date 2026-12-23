import Audit5.Descent

/- Algebraic part of the central extension test. The classification of
   elements of order five in the intermediate group is a hypothesis. -/
namespace Wheel125.Spectrum
open BurnsideFrontier

variable {G Q B : Type*} [Group G] [Group Q] [Group B]

def CentralFive (φ : G →* Q) : Prop :=
  ∀ c, φ c = 1 → c ^ 5 = 1 ∧ ∀ g, Commute c g

def SplitOrMarked (φ : G →* Q) (u : G) : Prop :=
  ∀ x : Q, x ^ 5 = 1 →
    (∃ h : G, φ h = x ∧ h ^ 5 = 1) ∨
    (∃ (g : Q) (i : ℕ), g * x ^ i * g⁻¹ = φ u)

theorem sameFifth {φ : G →* Q} (hφ : CentralFive φ) {v w : G}
    (h : φ v = φ w) : v ^ 5 = w ^ 5 := by
  obtain ⟨a,b⟩ := hφ (v * w⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])
  have e := (b w).mul_pow 5
  rw [inv_mul_cancel_right,a,one_mul] at e
  exact e

theorem marked {φ : G →* Q} (hφ : CentralFive φ) {u : G}
    (hs : SplitOrMarked φ u) (π : Q →* B) (w : G)
    (hin : π (φ w) = 1) (h5 : w ^ 5 ≠ 1) (hQ : φ (w ^ 5) = 1) :
    π (φ u) = 1 := by
  rw [map_pow] at hQ
  rcases hs (φ w) hQ with ⟨h,hh,hh5⟩ | ⟨g,i,hi⟩
  · exact (h5 ((sameFifth hφ hh.symm).trans hh5)).elim
  · rw [← hi,map_mul,map_mul,map_pow,hin,map_inv,one_pow,mul_one,mul_inv_cancel]

def Has25 (φ : G →* Q) (π : Q →* B) : Prop :=
  ∃ w : G, π (φ w) = 1 ∧ orderOf w = 25

theorem fifthRoot {φ : G →* Q} (hφ : CentralFive φ) {u : G}
    (hs : SplitOrMarked φ u) (π : Q →* B)
    (hu : φ (u ^ 5) = 1) (hn : u ^ 5 ≠ 1) :
    (∃ w, π (φ w) = 1 ∧ w ^ 5 = u ^ 5) ↔ π (φ u) = 1 := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact marked hφ hs π w hw (he.symm ▸ hn) (by rw [he,hu])
  · exact fun h => ⟨u,h,rfl⟩

theorem torsion {φ : G →* Q} (hφ : CentralFive φ) {u : G}
    (hs : SplitOrMarked φ u) (π : Q →* B)
    (hQ : ∀ x : Q, x ^ 25 = 1 → x ^ 5 = 1)
    (hu : φ (u ^ 5) = 1) (hn : u ^ 5 ≠ 1) :
    Has25 φ π ↔ π (φ u) = 1 := by
  constructor
  · rintro ⟨w, hw, he⟩
    apply marked hφ hs π w hw
    · intro hd
      have ha := orderOf_dvd_iff_pow_eq_one.mpr hd
      rw [he] at ha
      exact (by decide : ¬ (25 : ℕ) ∣ 5) ha
    · rw [map_pow]
      apply hQ
      rw [← map_pow, ← he, pow_orderOf_eq_one, map_one]
  · intro hm
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨u, hm, orderOf_eq_prime_pow (p:=5) (n:=1) hn ?_⟩
    exact (pow_mul u 5 5).trans (hφ _ hu).1

theorem ordinary {φ : G →* Q} (hφ : CentralFive φ) {u : G}
    (hs : SplitOrMarked φ u) (π : Q →* Burnside25)
    (hQ : ∀ x : Q, x ^ 25 = 1 → x ^ 5 = 1)
    (hu : φ (u ^ 5) = 1) (hn : u ^ 5 ≠ 1)
    (law : Finite Burnside25 → π (φ u) = 1)
    (miss : ¬Has25 φ π) : Burnside25Infinite := by
  exact burnside25Infinite_iff_not_finite.mpr fun h =>
    miss ((torsion hφ hs π hQ hu hn).mpr (law h))

#print axioms sameFifth
#print axioms marked
#print axioms fifthRoot
#print axioms torsion
#print axioms ordinary
end Wheel125.Spectrum
