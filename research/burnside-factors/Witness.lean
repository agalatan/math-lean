-- codex-8e3d, #341
import OneShift

/-! The finite-image calculation is separate from the FC-quotient proof. -/
namespace Burnside5.Burnside.OneShift
open Subgroup TwoPositions PC

def target := "byBBYbybYBBybY"
def witness := "bbybyBYYBBYYbbYbYByyBByy"

private def indices (c : Char) : W :=
  if c = 'b' then [2] else if c = 'B' then [2,2,2,2] else
  if c = 'y' then [2,3] else [3,3,3,3,2,2,2,2]

private def pc (w : String) := w.toList.flatMap indices

private theorem certificate :
    collect entry 40000000 [] (pc target ++ [2,3,3,4]) =
      collect entry 40000000 [] ([2,3,3,4] ++ pc witness) := by
  native_decide

variable {G : Type} [Group G]

def read (x y : G) (w : String) : G :=
  (w.toList.map (fun c => if c = 'b' then x else if c = 'B' then x⁻¹ else
    if c = 'y' then y else y⁻¹)).prod

theorem read_target (x y : G) : read x y target = test x y := by
  rw [spelling]
  change List.prod [x,y,x⁻¹,x⁻¹,y⁻¹,x,y,x,y⁻¹,x⁻¹,x⁻¹,y,x,y⁻¹] = _
  simp only [List.prod_cons,List.prod_nil,mul_one,mul_assoc]

private theorem read_pc (h : Five G) (g : ℕ → G) (w : String) :
    value g (pc w) = read (g 2) (g 2 * g 3) w := by
  have inv (x : G) : x⁻¹ = x * (x * (x * x)) := by
    calc
      x⁻¹ = x⁻¹ * x^5 := by rw [h, mul_one]
      _ = _ := by simp only [pow_succ,pow_zero,one_mul,inv_mul_cancel_left,mul_assoc]
  unfold pc read
  induction w.toList with
  | nil => rfl
  | cons c w ih =>
    rw [List.flatMap_cons, vcat, ih, List.map_cons, List.prod_cons]
    congr 1
    unfold indices
    split_ifs <;> simp [value,mul_inv_rev,inv (g 2),inv (g 3),mul_assoc]

theorem finite_law [Finite G] (h : Five G) (z a : G) :
    let y := cj z a
    let x := cj y a
    cj (test x y) z = read x y witness := by
  let y := cj z a
  let x := cj y a
  obtain ⟨g, ha, hx, _, _, m⟩ := PC.Good.of_finite PC.step G h a⁻¹ x
  have g₂ : g 2 = x := hx
  have first₂ : cj (g 2) (g 1) = g 2 * g 3 := by
    have e := m 2 1 (by decide)
    rw [show entry 2 1 = [3] by decide +kernel,show value g [3] = g 3 by simp [value]] at e
    unfold cm at e
    rw [← e, mul_inv_cancel_left]
  have first₃ : cj (g 3) (g 1) = g 3 * g 4 := by
    have e := m 3 1 (by decide)
    rw [show entry 3 1 = [4] by decide +kernel,show value g [4] = g 4 by simp [value]] at e
    unfold cm at e
    rw [← e, mul_inv_cancel_left]
  have gy : g 2 * g 3 = y := by
    rw [← first₂,ha,hx]
    unfold x cj
    group
  have gz : value g [2,3,3,4] = z := by
    rw [show value g [2,3,3,4] = (g 2 * g 3) * (g 3 * g 4) by simp [value,mul_assoc],
      ← first₂, ← first₃,
      show cj (g 2) (g 1) * cj (g 3) (g 1) = cj (g 2 * g 3) (g 1) by unfold cj; group,
      gy,ha]
    unfold y cj
    group
  have eq := congrArg (value g) certificate
  rw [collect_ok h m, collect_ok h m, List.reverse_nil, show value g [] = 1 by rfl,
    one_mul,one_mul,vcat,vcat,read_pc h,read_pc h,gy,g₂,gz,read_target] at eq
  change cj (test x y) z = read x y witness
  rw [cj,mul_assoc,eq,inv_mul_cancel_left]

theorem ordinary_iff :
    let y := cj Free.x Free.y
    let x := cj y Free.y
    Finite Free.B ↔ cj (test x y) Free.x = read x y witness := by
  let Y := cj Free.x Free.y
  let X := cj Y Free.y
  constructor
  · intro fin
    exact finite_law Free.five Free.x Free.y
  · intro e
    have hm : read X Y witness ∈ originalEdge := by
      have hy : Y ∈ originalEdge := subset_closure (by simp [Y])
      have hx : X ∈ originalEdge := subset_closure (by simp [X,Y])
      apply originalEdge.list_prod_mem
      intro g hg
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hg
      split_ifs <;> first | exact hx | exact hy | exact originalEdge.inv_mem hx |
        exact originalEdge.inv_mem hy
    change cj (test X Y) Free.x = read X Y witness at e
    rw [← e] at hm
    have mem := mem_map_of_mem project hm
    rw [project_edge] at mem
    apply (finite_iff 1 (by decide)).mpr
    rw [pow_one]
    simpa only [X,Y,u,b,y,first,shift,test,square,cj,map_inv,map_mul] using mem

#print axioms read_target
#print axioms finite_law
#print axioms ordinary_iff

end Burnside5.Burnside.OneShift
