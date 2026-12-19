-- burnside-5/Burnside5/Tools/DiagonalObstruction.lean
import Burnside5.Tools.Basis

namespace Burnside5.Schreier.Diagonal
open Letter

private def cj (a b : Word) : Word := inverse b ++ a ++ b
private def cm (a b : Word) : Word := inverse a ++ cj a b

/-- The defect of the balanced product in the third Fibonacci pair. -/
def defect : Word :=
  let p := cm [y] [x]
  let q := cm p [y]
  let e := cm q p
  cj e q ++ cj e (inverse q) ++ inverse (e ++ e)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem allDisplace {r} (hr : r ∈ models) : ∃ p, run r defect p ≠ p := by
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(0,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(1,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(1,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(5,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(3,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(1,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(1,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(1,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(1,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(7,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(1,0), ?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(3,0), ?_⟩; rw [runTrace]; decide +kernel

/-- No sequence of basis moves makes this defect a consequence of the
eighteen seed families. -/
theorem everyObstruction {g} (h : Basis g) : ¬ Derives (defect.flatMap g) [] := by
  obtain ⟨r,hr,H,_,sur,e⟩ := cover h
  obtain ⟨q,u⟩ := allDisplace hr
  obtain ⟨p,rfl⟩ := sur q
  intro d
  have eq : run r0 (defect.flatMap g) p = p := sound d p
  rw [evalSub] at eq
  exact u ((foldEq e defect p).symm.trans (congrArg H eq))

/-- The same obstruction applies to products of conjugates of the allowed
fifth powers, after any sequence of basis moves on the target. -/
theorem noProduct {g} (h : Basis g) (L : List Word) (v : ∀ w ∈ L, Valid w) :
    ¬ Derives (defect.flatMap g) L.flatten := by
  suffices hh : Derives L.flatten [] from fun d => everyObstruction h (.trans d hh)
  induction L with
  | nil => exact .refl []
  | cons w tail ih =>
    obtain ⟨c,r,s,hr,rfl⟩ := v w (by simp)
    exact .trans (Derives.context [] tail.flatten (killFactor c r s hr))
      (ih (fun u hu => v u (List.mem_cons_of_mem _ hu)))

end Burnside5.Schreier.Diagonal
