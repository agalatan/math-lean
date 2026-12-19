-- Burnside5/Core/EdgeCriterion.lean
import Burnside5.Core.Edge
import Burnside5.Core.EdgeFinite

namespace Burnside.Edge
open Subgroup Residual Engel
variable {G : Type} [Group G] {x y : G}

def H (x y : G) := closure ({x,cj x y} : Set G)
def opposite (x y : G) := closure ({cj (cj x y) y,cj (cj (cj x y) y) y} : Set G)

theorem inside (x y : G) (n : ℕ) : seq y x (n+1) ∈ H x y := by
  let L := H x y
  have hx : x ∈ L := subset_closure (by simp)
  have ht : cj x y ∈ L := subset_closure (by simp)
  induction n with
  | zero =>
    change cm y x ∈ L
    rw [show cm y x = (cj x y)⁻¹*x by unfold cm cj; group]
    exact L.mul_mem (L.inv_mem ht) hx
  | succ n ih =>
    rw [seq]
    exact L.mul_mem (L.inv_mem ih) (L.mul_mem (L.mul_mem (L.inv_mem hx) ih) hx)

theorem other_mem (x y : G) : other x y ∈ H x y := by
  have br {z w : G} (hz : z ∈ H x y) (hw : w ∈ H x y) : cm z w ∈ H x y :=
    (H x y).mul_mem ((H x y).inv_mem hz)
      ((H x y).mul_mem ((H x y).mul_mem ((H x y).inv_mem hw) hz) hw)
  have c := inside x y 0
  have d := inside x y 1
  have e := inside x y 2
  exact (H x y).mul_mem ((H x y).mul_mem (br (br e d) c) (br (br e c) d))
    ((H x y).pow_mem (br (br (br e c) c) c) 2)

theorem move_other (x y : G) : cj (other x y) (y^2) ∈ opposite x y := by
  have p := image_mem (inn (y^2)) (other_mem x y)
  rw [ev,ev,ev,show cj x (y^2) = cj (cj x y) y by rw [act,pow_two],
    show cj (cj x y) (y^2) = cj (cj (cj x y) y) y by rw [act (cj x y),pow_two]] at p
  exact p

theorem finite_from_fc (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    {n : ℕ} (e : seq y x n ∈ FC.radical G) : Finite G := by
  obtain ⟨N,hn,hf,hm⟩ := e
  let q := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have g := generated_of_surjective gen q sur
  have z : seq (q y) (q x) n = 1 := by
    rw [← Engel.naturality]
    exact (QuotientGroup.eq_one_iff _).mpr hm
  have f := Engel.finite_of_zero (five_of_surjective h q sur) z
  rw [Set.pair_comm,g] at f
  have : Finite (G ⧸ N) := Finite.of_surjective (⊤ : Subgroup (G ⧸ N)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)
  have := finiteIndex_iff_finite_quotient.mpr this
  have nz := mul_ne_zero (Nat.card_pos (α:=N)).ne' N.index_ne_zero
  rw [Subgroup.card_mul_index] at nz
  exact Nat.finite_of_card_ne_zero nz

/-- An orbit of five commuting tests suffices without assuming shears descend. -/
theorem finite_from_orbit (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    {r : ℤ} {n : ℕ} (e : seq y x (n+1) ∈ C (cj x y) (cj (cj x y) y) r) :
    Finite G := finite_from_fc h gen (to_radical h gen e (inside x y n))

theorem finite_from_cross (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) {r : ℤ} {n : ℕ}
    (e : Commute (seq y x (n+1)) (cj (cj x y) y * (cj x y)^r)) :
    Finite G := finite_from_orbit h gen (orbit sh (inside x y n) e)

theorem membership (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) : Finite G ↔ seq y x 5 ∈ opposite x y := by
  refine ⟨fun _ => ?_,fun e => finite_from_fc h gen (disjoint h gen sh ⟨inside x y 4,e⟩)⟩
  rw [finite_equality h]
  exact move_other x y

theorem equality (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) : Finite G ↔ seq y x 5 = cj (other x y) (y^2) := by
  refine ⟨fun _ => finite_equality h x y,fun e => (membership h gen sh).mpr ?_⟩
  rw [e]
  exact move_other x y

theorem single (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) : Finite G ↔ Commute (seq y x 5) (cj (cj x y) y * cj x y) := by
  constructor
  · intro f
    simpa only [zpow_one] using overlap sh (inside x y 4) ((membership h gen sh).mp f)
  · intro e
    exact finite_from_cross h gen sh (r := 1) (n := 4) (by rwa [zpow_one])

theorem free_mem : Finite Free.B ↔ seq Free.y Free.x 5 ∈ opposite Free.x Free.y :=
  membership Free.five Free.generated freeShears

theorem free_eq : Finite Free.B ↔
    seq Free.y Free.x 5 = cj (other Free.x Free.y) (Free.y^2) :=
  equality Free.five Free.generated freeShears

theorem free_comm : Finite Free.B ↔
    Commute (seq Free.y Free.x 5) (cj (cj Free.x Free.y) Free.y * cj Free.x Free.y) :=
  single Free.five Free.generated freeShears

end Burnside.Edge
#print axioms Burnside.Edge.finite_from_cross
#print axioms Burnside.Edge.free_mem
#print axioms Burnside.Edge.free_eq
#print axioms Burnside.Edge.free_comm
