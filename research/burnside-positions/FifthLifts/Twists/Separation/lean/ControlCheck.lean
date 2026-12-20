-- codex-2f29. Exact lower bounds for a case with a proved finite cutoff.
import Control
import Fold

namespace Fifth.Separation.Check
open Burnside5.Burnside Subgroup Kernel

def adj : Word :=
  let e := parse "YXYxyXyx"
  let z := parse "Xyx"
  comm e (inv z ++ e ++ z)

theorem adj_edge : FreeGroup.mk adj = edge := by
  dsimp only [adj]
  rw [mk_comm]
  rfl

def requests (pos : Bool) (n : ℕ) : List Word :=
  (allWords n).flatMap fun w =>
    [fifth w,w ++ rel pos ++ inv w,w ++ adj ++ inv w]

def verified (pos : Bool) (n : ℕ) (t : Tab) : Bool :=
  good t true && good t false && ((requests pos n).all (fun w => act t w 1 == 1)) &&
    (words pos).all (fun s => act t (goal s) 1 != 1)

theorem safe (pos : Bool) (n : ℕ) (t : Tab) (h : verified pos n t) :
    ∀ s ∈ words pos, test s ∉ control pos n := by
  simp only [verified,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨ht,hf⟩,fix⟩,moves⟩ := h
  have all : ∀ b, good t b := by rintro (_|_) <;> assumption
  let f := action t all
  let L : Subgroup F :=
    { carrier := {g | f g 1 = 1}
      one_mem' := by change f 1 1 = 1; rw [map_one f]; rfl
      mul_mem' := by
        intro u v (hu : f u 1 = 1) (hv : f v 1 = 1)
        change f (u*v) 1 = 1
        rw [map_mul,Equiv.Perm.mul_apply,hv,hu]
      inv_mem' := by
        intro u (hu : f u 1 = 1)
        change f u⁻¹ 1 = 1
        rw [map_inv,Equiv.Perm.inv_eq_iff_eq,hu] }
  have m (w : Word) (hw : w ∈ requests pos n) : FreeGroup.mk w ∈ L :=
    (act_mk t all w 1).trans (fix _ hw)
  have incl : control pos n ≤ L := by
    refine sup_le ((closure_le _).mpr ?_) ((closure_le _).mpr ?_)
    · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl|⟨r,hr,rfl⟩⟩
      · rw [← mk_fifth]
        exact m _ (List.mem_flatMap.mpr ⟨w,covered _ _ hw,List.mem_cons_self ..⟩)
      · have : r = twist pos := by simpa [laws] using hr
        rw [this,← rel_mk]
        exact m (w ++ rel pos ++ inv w) (List.mem_flatMap.mpr ⟨w,covered _ _ hw,by simp⟩)
    · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      rw [← adj_edge]
      exact m (w ++ adj ++ inv w) (List.mem_flatMap.mpr ⟨w,covered _ _ hw,by simp⟩)
  intro s hs mem
  have hm := incl mem
  rw [← goal_mk] at hm
  exact moves _ hs ((act_mk t all _ _).symm.trans hm)

def run (pos : Bool) (n : ℕ) : Bool :=
  verified pos n (table ((words pos).map goal) (requests pos n))

theorem atFive (pos : Bool) : ∀ s ∈ words pos, test s ∉ control pos 5 := by
  have h : run pos 5 = true := by cases pos <;> native_decide
  exact safe _ _ _ h

theorem delayed (pos : Bool) (s : String) (hs : s ∈ words pos) :
    test s ∉ control pos 5 ∧ ∃ n, test s ∈ control pos n :=
  ⟨atFive pos s hs,control_closes pos s⟩

#print axioms adj_edge
#print axioms safe
#print axioms atFive
#print axioms delayed

end Fifth.Separation.Check
