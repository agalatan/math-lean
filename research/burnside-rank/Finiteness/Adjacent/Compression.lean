import Near
/-!
A short test for the 182-letter relation. All algebra and subgroup generation
below are ordinary exponent-five calculations. The mixed-position and
finite-index implications are explicitly separated from them.
-/
namespace Burnside5.Burnside.Last.Compression
open Subgroup Triangle FortyTwo
variable {G : Type*} [Group G]

def half (p q : G) := p * q⁻¹ * q⁻¹ * p⁻¹ * q * p⁻¹
def mark (p q : G) := p * q⁻¹ * p
def core (p q : G) := half p q * half p⁻¹ q⁻¹

set_option maxHeartbeats 1500000 in
theorem factor (a b : G) :
    near a b = core (cm b a) (cj (cm b a) a) := by
  have e (p q : G) : r p (p⁻¹*q) = core p q := by
    unfold r core half
    group
  exact e (cm b a) (cj (cm b a) a)

theorem flip (p q : G) :
    core p⁻¹ q⁻¹ = cj (core p q) (half p q) := by
  unfold core cj
  rw [inv_inv,inv_inv]
  group

theorem cube (p q : G) :
    let w := mark p q
    let z := cj (half p q) w
    let t := cj (half p⁻¹ q⁻¹) w⁻¹
    (p*z)^3 = t⁻¹ * w * z := by
  dsimp only [mark,half,cj]
  group

/-- Only one fifth power is needed in this generation argument. -/
theorem generate (h : Five G) {p q : G} {H : Subgroup G}
    (hu : core p q ∈ H) (hw : mark p q ∈ H) (hk : half p q ∈ H) :
    p ∈ H ∧ q ∈ H := by
  have hv : half p⁻¹ q⁻¹ ∈ H := by
    simpa only [core,inv_mul_cancel_left] using H.mul_mem (H.inv_mem hk) hu
  let z := cj (half p q) (mark p q)
  have hz : z ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hw) hk) hw
  have ht : cj (half p⁻¹ q⁻¹) (mark p q)⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem (H.inv_mem (H.inv_mem hw)) hv) (H.inv_mem hw)
  have h3 : (p*z)^3 ∈ H := by
    rw [show (p*z)^3 = _ from cube p q]
    exact H.mul_mem (H.mul_mem (H.inv_mem ht) hw) hz
  have h1 := H.pow_mem h3 2
  rw [← pow_mul,show 3*2=5+1 by decide,pow_succ,h,one_mul] at h1
  have hp : p ∈ H := by simpa using H.mul_mem h1 (H.inv_mem hz)
  have eq : q = p * (mark p q)⁻¹ * p := by unfold mark; group
  exact ⟨hp,eq.symm ▸ H.mul_mem (H.mul_mem hp (H.inv_mem hw)) hp⟩

open Free

def reflected : B →* B :=
  lift five (cj (cj x y) (cm y x)) (cj y⁻¹ (cm y x))

set_option maxHeartbeats 1800000 in
theorem inverted :
    reflected (cm y x) = (cm y x)⁻¹ ∧
    reflected (cj (cm y x) x) = (cj (cm y x) x)⁻¹ := by
  simp only [reflected,cm,cj,map_mul,map_inv,lift_x,lift_y]
  constructor <;> group

def short (a b : G) := mark (cm b a) (cj (cm b a) a)

/-- The ordinary 76-letter test implies *two* exact centralizer positions. -/
theorem second (e : cm (near x y) (short x y) = 1) :
    Commute (cj (near x y) (half (cm y x) (cj (cm y x) x))) (short x y) := by
  have hu : reflected (near x y) =
      cj (near x y) (half (cm y x) (cj (cm y x) x)) := by
    rw [factor,← flip]
    simp only [core,half,map_mul,map_inv,inverted.1,inverted.2]
  have hw : reflected (short x y) = (short x y)⁻¹ := by
    simp only [short,mark,map_mul,map_inv,inverted.1,inverted.2]
    group
  have f := (cm_one_iff.mp e).map reflected
  rw [hu,hw] at f
  simpa only [inv_inv] using f.inv_right

#print axioms factor
#print axioms generate
#print axioms second
end Burnside5.Burnside.Last.Compression
