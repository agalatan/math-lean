-- codex-2f29. Two disjoint pairs from the actual negative list.
import SingleMark
namespace Fifth.Kernel
open Subgroup Burnside5.Burnside
variable {H : Type} [Group H]

private def read (x y : H) (s : String) := (s.toList.map (Short.letter x y)).prod

/-- If these two comparisons pass on an infinite pair, the centralizer
contains a specified infinite two-generator subgroup. -/
theorem inside (h : Five H) (x y w : H) (p q : String)
    (hi : ¬Finite (closure ({x,y} : Set H)))
    (link : read x y q = read x y p * (cj y x)⁻¹)
    (hp : Commute w (checkedWord x y p)) (hq : Commute w (checkedWord x y q)) :
    ¬Finite (centralizer ({w} : Set H)) := by
  intro small
  let L := closure ({checkedWord x y p, checkedWord x y q} : Set H)
  have sub : L ≤ centralizer ({w} : Set H) := by
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    constructor
    · exact mem_centralizer_iff.mpr (by rintro _ rfl; exact hp.eq)
    · exact mem_centralizer_iff.mpr (by rintro _ rfl; exact hq.eq)
  have : Finite L := Finite.of_injective (Subgroup.inclusion sub)
    (Subgroup.inclusion_injective sub)
  let e := cm y (cj y x)
  let f := (MulAut.conj (read x y p)⁻¹).toMonoidHom
  have ep : f (checkedWord x y p) = e := by
    change (read x y p)⁻¹ * (read x y p * e * (read x y p)⁻¹) * ((read x y p)⁻¹)⁻¹ = e
    group
  have eq : f (checkedWord x y q) = cj e (cj y x) := by
    change (read x y p)⁻¹ * (read x y q * e * (read x y q)⁻¹) * ((read x y p)⁻¹)⁻¹ = _
    rw [link]
    unfold cj
    group
  have fin : Finite (L.map f) := by
    change Finite (L.map f : Set H)
    exact (Set.finite_coe_iff.mp (inferInstance : Finite (L : Set H))).image f
  unfold L at fin
  rw [MonoidHom.map_closure,Set.image_pair,ep,eq] at fin
  apply hi
  rw [Set.pair_comm]
  exact (Single.adjacent h y x).mp
    ((Engel.step h y (cj y x)).mp ((Single.adjacent h e (cj y x)).mp fin))

/-- If W has finite centralizer, two different original tests must fail.
This implication does not require the twist. -/
theorem two_failures (h : Five H) (x y : H)
    (hi : ¬Finite (closure ({x,y} : Set H)))
    (fin : Finite (centralizer ({FortyTwo.word x y} : Set H))) :
    let passes := fun s => Commute (FortyTwo.word x y) (checkedWord x y s)
    (¬passes "XYXYXXyyx" ∨ ¬passes "XYXYXXyx") ∧
    (¬passes "yxyyXYxx" ∨ ¬passes "yxyyXYxYx") := by
  have one (p q : String) (link : read x y q = read x y p * (cj y x)⁻¹) :
      ¬Commute (FortyTwo.word x y) (checkedWord x y p) ∨
      ¬Commute (FortyTwo.word x y) (checkedWord x y q) := by
    by_contra! hboth
    exact inside h x y _ p q hi link hboth.1 hboth.2 fin
  constructor <;> apply one
  · change x⁻¹ * (y⁻¹ * (x⁻¹ * (y⁻¹ * (x⁻¹ * (x⁻¹ * (y * (x * 1))))))) =
      x⁻¹ * (y⁻¹ * (x⁻¹ * (y⁻¹ * (x⁻¹ * (x⁻¹ * (y * (y * (x * 1)))))))) * (cj y x)⁻¹
    unfold cj
    group
  · change y * (x * (y * (y * (x⁻¹ * (y⁻¹ * (x * (y⁻¹ * (x * 1)))))))) =
      y * (x * (y * (y * (x⁻¹ * (y⁻¹ * (x * (x * 1))))))) * (cj y x)⁻¹
    unfold cj
    group

#print axioms inside
#print axioms two_failures

end Fifth.Kernel
