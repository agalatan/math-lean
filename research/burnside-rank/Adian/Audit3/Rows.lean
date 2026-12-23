import Audit3.Heights

namespace Wheel125.Polynomial.Area
open BurnsideFrontier Network

def extra : W := [true,false,false,false,false,true,true,true,true,false,false]
def power (j : ℕ) : W := quint (if j=1125 then extra else net.root (j/125))
def rows (j : ℕ) : List ℕ :=
  if j < 1126 then
    if walk net.step (j%125) (power j) = j%125 then route net.step (j%125) (power j) else []
  else if j - 1126 < 5 then route net.step 0 (net.mark (j-1126)) else []

def target (j : ℕ) : F :=
  if j < 1126 then 1
  else if j - 1126 < 5 then FreeGroup.of (label (j-1126)) else 1

theorem edges (L : Lifts) (ns : List ℕ) :
    embLevel2B25 (ns.map L.word).prod = (ns.map here).prod := by
  rw [map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun n _ => L.eq n))

theorem loops (L : Lifts) (j : ℕ) :
    embLevel2B25 ((rows j).map L.word).prod = embLevel2B25 (target j) := by
  rw [edges]
  unfold rows target
  by_cases hj : j < 1126
  · rw [ite_eq_left hj,ite_eq_left hj,map_one]
    split
    · rename_i h
      unfold here Network.basis
      rw [route_prod,h,power,eval_quint,burnside25_exponent_five,mul_one,mul_inv_cancel]
    simp
  rw [ite_eq_right hj,ite_eq_right hj]
  split
  · rename_i h
    unfold here Network.basis
    rw [route_prod,based _ h,origin,eval_nil,one_mul,inv_one,mul_one,aligned _ h]
  simp

def subtractor (j : ℕ) : Z :=
  if j < 1126 then 0
  else if j-1126 < 5 then (letter (label (j-1126))).z else 0
def area (j : ℕ) : Z := (readArea (rows j)).z - subtractor j

theorem oneRow (L : Lifts) (j : ℕ) :
    ((rows j).map (toll L)).sum + area j ∈ defects := by
  have e : (tag (target j)).z = subtractor j := by
    unfold target subtractor
    split
    · simp
    split <;> simp [letterTag]
  have h := compare (loops L j)
  rw [(formula L (rows j)).2,e,add_sub_assoc] at h
  exact h

theorem many (L : Lifts) (js : List ℕ) :
    ((js.flatMap rows).map (toll L)).sum + (js.map area).sum ∈ defects := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_add_add_comm]
    exact defects.add_mem (oneRow L j) ih

def valid (js more pad : List ℕ) : Bool :=
  decide (more.all net.tree = true ∧ sizeSum rows js + more.length < 65536 ∧ 5*pad.length < 65536 ∧
  packed rows js + code more = 5 * code pad)

theorem cancel (L : Lifts) (js more pad : List ℕ) (h : valid js more pad) :
    ((js.flatMap rows).map (toll L)).sum = 0 := by
  unfold valid at h
  obtain ⟨hb,hl,hr,he⟩ := of_decide_eq_true h
  have hm : (more.map (toll L)).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    simp [toll,L.zero _ (List.all_eq_true.mp hb k hk)]
  have p := pack rows js
  have a := permOfCode (js.flatMap rows ++ more) (quint pad)
    (by rw [List.length_append,p.2]; exact hl)
    (by simp only [quint,List.length_append]; omega)
    (by rw [code_add,p.1,he]; simp only [quint,code_add]; omega)
  have e := (a.map (toll L)).sum_eq
  rw [List.map_append,List.sum_append,hm,add_zero] at e
  rw [e]
  simp only [quint,List.map_append,List.sum_append]
  funext i
  simp only [Pi.add_apply,Pi.zero_apply]
  exact (by decide +kernel : ∀ a : K, a+a+a+a+a = 0) _

theorem certificate (js more pad : List ℕ) (h : valid js more pad)
    (t : Z) (e : ∀ i, (js.map area).sum i = t i) (hi : Included) : t ∈ defects := by
  obtain ⟨L⟩ := canLift hi
  have hm := many L js
  rw [cancel L js more pad h,zero_add,funext e] at hm
  exact hm

#print axioms certificate
end Wheel125.Polynomial.Area
