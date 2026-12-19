-- Linear.lean
import ResidualDefect
import SymmetricLift
open Burnside Subgroup
namespace PalindromeStep
variable {G : Type*} [Group G]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem commuting : PC.pcMul v1 v2 = PC.pcMul v2 v1 := by decide +kernel

theorem pal_two (h : Five G) (z t : G) : pal z t = (cm z t)^2 ↔ Commute z (cm z t) := by
  let e := cm z t
  have E : pal z t = (z^2*e)^2 * z := by unfold pal e cm; simp only [pow_two]; group
  have F : pal z t = e^2 ↔ Pentagon.Middle.adjust (z^2) e = 1 := by
    rw [E,Pentagon.Middle.adjust,Pentagon.Middle.turn, ←pow_mul,Collisions.four h,inv_inv]
    exact ⟨fun a => by rw [mul_assoc (e^2)⁻¹,a,inv_mul_cancel],
           fun a => by rw [mul_assoc,inv_mul_eq_one] at a; exact a.symm⟩
  rw [F,Pentagon.Middle.adjust_iff h]
  exact ⟨fun a => by simpa only [square h] using a.pow_left 3,fun a => a.pow_left 2⟩

private theorem collect_one {g : ℕ → G} (h : Five G) (m : PC.Matches g PC.entry)
    (u v : PC.W) (e : PC.pcMul u [1] = 1 :: PC.pcMul u v) :
    cm (PC.value g u) (g 1) = PC.value g v := by
  have he := congrArg (PC.value g) e
  have one : PC.value g [1] = g 1 := by simp [PC.value]
  rw [PC.vcons,PC.pcMul_ok h m,PC.pcMul_ok h m,one] at he
  unfold cm cj
  rw [mul_assoc (g 1)⁻¹,he]
  group

theorem on_finite_linear {H : Type} [Group H] [Finite H] (h : Five H) (y t : H) :
    Commute (cm (defect y t) t) (cm (cm (defect y t) t) t) := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step H h t y
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := table
  have a : cm (g 2) (g 1) = g 3 := by
    rw [m 2 1 (by decide),e1]; simp [PC.value]
  have b : cj (g 3) (g 1) = g 3 * g 4 := by
    have e : cm (g 3) (g 1) = g 4 := by
      rw [m 3 1 (by decide),e2]; simp [PC.value]
    rw [← e,cm,mul_inv_cancel_left]
  have d : defect (g 2) (g 1) = PC.value g v0 := by
    rw [defect,pal,a,b,← e3,PC.pcMul_ok h m]
    simp only [PC.value,List.map_nil,List.prod_nil,List.map_cons,List.prod_cons,pow_two]
    group
  simp only [d,collect_one h m _ _ e4,collect_one h m _ _ e5]
  have z := congrArg (PC.value g) commuting
  rw [PC.pcMul_ok h m,PC.pcMul_ok h m] at z
  exact z

theorem linear_if {H : Type} [Group H] (h : Five H) (y t : H)
    (f : Finite (closure ({y,t} : Set H))) :
    Commute (cm (defect y t) t) (cm (cm (defect y t) t) t) := by
  let A := closure ({y,t} : Set H)
  let a : A := ⟨y,subset_closure (by simp)⟩
  let b : A := ⟨t,subset_closure (by simp)⟩
  have ha : Five A := fun g => Subtype.ext (h g.val)
  have e := congrArg A.subtype (on_finite_linear ha a b).eq
  simp only [defect,pal,cm,cj,map_mul,map_inv,map_pow] at e
  exact e

theorem finite_if_linear (h : Five G) (y t : G)
    (k : Commute (cm (defect y t) t) (cm (cm (defect y t) t) t)) :
    Finite (closure ({y,t} : Set G)) := by
  apply (descent h y t).mp
  apply (Engel.step h _ _).mp
  apply (Single.adjacent h _ _).mp
  apply Engel.finite_of_zero h (n:=1)
  apply Triangle.cm_one_iff.mpr
  simpa only [Engel.seq, cm, mul_inv_cancel_left] using (Commute.refl (cm (defect y t) t)).mul_right k

theorem linear {H : Type} [Group H] (h : Five H) (y t : H) :
    Finite (closure ({y,t} : Set H)) ↔
      defect (defect y t) t = (cm (cm (defect y t) t) t)^2 := by
  change _ ↔ pal (cm (defect y t) t) t = _
  rw [pal_two h]
  exact ⟨linear_if h y t,finite_if_linear h y t⟩

#print axioms commuting
#print axioms finite_if_linear
#print axioms linear
end PalindromeStep
