import Audit4.Loops
import Mathlib.GroupTheory.Abelianization.Defs

namespace Wheel125.Cubic
open Network
variable {G : Type*} [Group G]

def derivedIn (P : Subgroup G) : Subgroup G := (commutator P).map P.subtype

/-- The order of edge traversals is irrelevant only after descending to
the abelianization of P. All labels must already lie in P. -/
theorem balanced {P : Subgroup G} (five : ∀ g : G, g ^ 5 = 1)
    (F : ℕ → P) (rows : ℕ → Seq) (target : Seq) (t : Cert)
    (ok : accurate rows target t = true)
    (relations : ∀ i, ((rows i).map F).prod = 1) :
    ((target.map F).prod).val ∈ derivedIn P := by
  refine ⟨(target.map F).prod,?_,rfl⟩
  change (target.map F).prod ∈ commutator P
  rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker]
  let q : P →* Group.Abelianization P := Group.Abelianization.of
  have empty (js : Seq) : ((js.flatMap rows).map F).prod = 1 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.flatMap_cons,List.map_append,List.prod_append,relations,ih,mul_one]
  have pad : ((quint t.pad).map F).prod = 1 := by
    rw [prod_quint]
    exact Subtype.ext (five _)
  unfold accurate at ok
  obtain ⟨hl,hr,he⟩ := of_decide_eq_true ok
  have p := pack rows t.useRows
  have e := equalCode (q ∘ F) (t.useRows.flatMap rows) (target ++ quint t.pad)
    (by rwa [p.2])
    (by simp only [List.length_append,quint]; omega)
    (by rw [p.1,he,code_add]; simp only [quint,code_add]; omega)
  rw [← List.map_map,← List.map_map,← map_list_prod,← map_list_prod,empty,
    List.map_append,List.prod_append,pad,mul_one,map_one] at e
  exact e.symm

def liftedRow (j : ℕ) :=
  if j<34375 then start high 3125 j else quint [j-34375]

theorem vanishHigh {P : Subgroup G} {x y : G} {R : ℕ → W} (five : ∀ g : G, g ^ 5 = 1)
    (h0 : R 0 = []) (m : ∀ i, edge x y high R i ∈ P)
    (s : W) (hs : walk high 0 s = 0)
    (t : Cert) (ok : accurate liftedRow (route high 0 s) t = true) :
    eval x y s ∈ derivedIn P := by
  rw [← chainBase m h0 s hs]
  apply balanced five _ liftedRow _ t ok
  intro i
  unfold liftedRow
  split
  · unfold start
    dsimp only
    split
    · rename_i h
      apply Subtype.ext
      rw [chainVal,h,eval_quint,five,mul_one,mul_inv_cancel]
      rfl
    rfl
  rw [prod_quint]
  exact Subtype.ext (five _)

#print axioms vanishHigh
end Wheel125.Cubic
