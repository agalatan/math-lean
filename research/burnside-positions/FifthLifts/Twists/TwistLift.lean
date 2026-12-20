-- codex-2f29, #164. Both tests in the same lamp extension.
import PathTest
import LampCenter
import TwistTwoResidualAndQuotients

namespace Fifth.Transfer
open Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Subgroup Residual Marker Lamp
open scoped Classical
noncomputable section

def eight := "YXYxyXyx".toList
private def inner := "XYxyXy".toList
private def test (v : H) : Bool :=
  decide (v = 1) || !(decide (v^2 ∈ walk 1 eight) && decide (v^3 ∈ walk 1 eight) &&
      decide (v^4 ∈ walk 1 eight))

private theorem shortLine {v : H} (h : ∀ i : ℕ, v^i ∈ walk 1 eight) : v = 1 := by
  have t : (walk 1 eight).all test = true := by decide +kernel
  have e := (List.all_eq_true.mp t) v (by simpa using h 1)
  simpa [test,h 2,h 3,h 4] using e

theorem row_spelling {G : Type} [Group G] (x y : G) :
    (eight.map (Short.letter x y)).prod = cm y (cj y x) := by
  change y⁻¹*(x⁻¹*(y⁻¹*(x*(y*(x⁻¹*(y*(x*1))))))) = _
  unfold cm cj
  group

variable (j : ℤ)
local notation "T" => TwistGroup j
local notation "A" => twistA j
local notation "S" => twistU j

private theorem marked : TwistTest b a j := by
  have h : Commute b (cj b a) := by change b * _ = _ * b; decide +kernel
  have t : Commute b (cj b (a^2)) := by change b * _ = _ * b; decide +kernel
  exact (h.mul_right ((Commute.refl b).zpow_right j)).mul_right t.inv_right

def marker : T →* H := twistGroupLift j law b a (marked j)
private theorem mx : marker j S = a := (twistGroup_lift_spec j law b a (marked j)).2.1
private theorem my : marker j A = b := (twistGroup_lift_spec j law b a (marked j)).1

def long : Path.Test T where
  x := S
  y := A
  πm := marker j
  hx := mx j
  hy := my j
  five := twistGroup_five j
  letters := FortyTwo.letters.toList
  mid := mid
  spelling := spelling
  avoids := avoids
  endpoint := by
    change marker j (FortyTwo.word S A) = 1
    rw [FortyTwo.naturality,mx,my,FortyTwo.expansion]
    decide +kernel
  noLine := no_line

def short : Path.Test T where
  x := S
  y := A
  πm := marker j
  hx := mx j
  hy := my j
  five := twistGroup_five j
  letters := eight
  mid := inner
  spelling := rfl
  avoids := by decide +kernel
  endpoint := by
    rw [row_spelling]
    simp only [cm,cj,map_inv,map_mul,mx,my]
    decide +kernel
  noLine := shortLine

def row {G : Type} [Group G] (x y : G) := cm y (cj y x)
def E := row S A
private def raiseX {G : Type} [Group G] (x : G) := X x
def V := row (raiseX S) (Y A)
def L := FortyTwo.word (raiseX S) (Y A)

private theorem sb : (short j).W = E j := row_spelling S A
private theorem su : (short j).U = V j := by
  simp only [Path.Test.U,Path.Test.above,short,V,row,row_spelling,raiseX]

private theorem lb : (long j).W = FortyTwo.word S A := by
  simp only [Path.Test.W,Path.Test.atBase,long,FortyTwo.word]

private theorem lu : (long j).U = L j := by
  simp only [Path.Test.U,Path.Test.above,long,L,FortyTwo.word,raiseX]

theorem row_mem : E j ∈ K T := by
  rw [twistGroup_K_eq_toModel_ker,MonoidHom.mem_ker]
  obtain ⟨ha,hu,_⟩ := twistGroup_lift_spec j model3125_five modelA0 modelU0
    (model3125_twistTest j)
  unfold E row twistGroupToModel
  simp only [cm,cj,map_inv,map_mul,hu,ha]
  exact Triangle.cm_one_iff.mpr model3125_commute_adj

theorem row_iff : E j = 1 ↔ Finite T :=
  Triangle.cm_one_iff.trans (twistGroup_finiteness_equiv j).2.1.symm

private theorem gen : closure ({S,A} : Set T) = ⊤ := by
  rw [Set.pair_comm,twistGroup_generated]

theorem long_zero (h : FortyTwo.word S A = 1) : Finite T := by
  have fin := FortyTwo.finite_of_zero (twistGroup_five j) h
  rw [gen] at fin
  exact Finite.of_surjective (⊤ : Subgroup T).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem long_iff : FortyTwo.word S A = 1 ↔ Finite T :=
  ⟨long_zero j,fun _ => FortyTwo.finite_word (twistGroup_five j) S A⟩

private theorem fifth {G : Type} [Group G] (D : Path.Test G) :
    D.U^5 = 1 ↔ D.W = 1 := by
  refine ⟨fun h => ?_, D.silent⟩
  by_contra n
  have e := D.signal n
  rw [h,one_f] at e
  exact (by decide : (0 : ZMod 5) ≠ 1) e

theorem both : (L j ^ 5 = 1 ↔ V j ^ 5 = 1) ∧ (V j ^ 5 = 1 ↔ K T = ⊥) := by
  have r := fifth (short j)
  rw [su,sb,row_iff] at r
  have w := fifth (long j)
  rw [lb,lu] at w
  exact ⟨w.trans ((long_iff j).trans r.symm),r.trans (twistGroup_finiteness_equiv j).1⟩

theorem row_center (hi : ¬Finite T) (v : Ext T) :
    Commute v (V j ^ 5) ↔ ∃ n : ℕ, v.g = E j ^ n := by
  have e : (short j).W ≠ 1 := by rw [sb]; exact mt (row_iff j).mp hi
  have r := (short j).center_iff e v
  rwa [su,sb] at r

theorem centers (hi : ¬Finite T) (v : Ext T) :
    (Commute v (L j ^ 5) ↔ ∃ n : ℕ, v.g = FortyTwo.word S A ^ n) ∧
    (Commute v (V j ^ 5) ↔ ∃ n : ℕ, v.g = E j ^ n) := by
  have nw : (long j).W ≠ 1 := by rw [lb]; exact mt (long_zero j) hi
  have t := (long j).center_iff nw v
  rw [lb,lu] at t
  exact ⟨t,row_center j hi v⟩

#print axioms row_spelling
#print axioms row_mem
#print axioms row_iff
#print axioms long_zero
#print axioms long_iff
#print axioms both
#print axioms row_center
#print axioms centers
end
end Fifth.Transfer
