-- codex-2f29
import Substitution
import TwistRow

namespace Burnside5.Burnside.Last.Wheel
open Subgroup Free
variable {G : Type} [Group G]

theorem missing_of_twist (h : Five G) (a u : G) (k : ℕ) (ht : TwistRow.Twist a u k)
    (ne : cm a (cj a u) ≠ 1) : x ∉ D :=
  missing_of_split h _ (u ^ 2 * a * (a ^ k)⁻¹) (a⁻¹ * u⁻¹ * (a ^ k)⁻¹)
    (TwistRow.split h a u k ht) ne

theorem twist_of_mem (mem : x ∈ D) (h : Five G) (a u : G) (k : ℕ)
    (ht : TwistRow.Twist a u k) : Commute a (cj a u) := by
  apply Triangle.cm_one_iff.mp
  by_contra ne
  exact missing_of_twist h a u k ht ne mem

theorem infinite_of_collision (h : Five G) (a b t : G)
    (hit : step b a = step b t) (diff : a ≠ t) : Infinite B := by
  apply infinite_of_missing
  exact fun mem => diff (injective_of_mem h mem b hit)

/-- A finite subgroup containing the two outputs already contains a competing input. -/
theorem finite_preimage (h : Five G) (a b : G) (H : Subgroup G) [Finite H]
    (hb : b ∈ H) (hu : step b a ∈ H) (miss : a ∉ H) :
    ∃ r ∈ H, r ≠ a ∧ step b r = step b a := by
  let c : H := ⟨b,hb⟩
  let u : H := ⟨step b a,hu⟩
  have hp : IsPGroup 5 H := by
    intro w
    refine ⟨1, ?_⟩
    rw [pow_one]
    apply Subtype.ext
    exact h w.val
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Group.IsNilpotent H := hp.isNilpotent
  have inj := (collision_iff c).mpr (fun d r => TwistRow.vanish d r c)
  obtain ⟨v,hv⟩ := (Finite.injective_iff_surjective.mp inj) u
  refine ⟨v.val,v.property,fun eq => miss (eq ▸ v.property),?_⟩
  exact congrArg Subtype.val hv

#print axioms finite_preimage
#print axioms twist_of_mem
#print axioms infinite_of_collision
end Burnside5.Burnside.Last.Wheel
