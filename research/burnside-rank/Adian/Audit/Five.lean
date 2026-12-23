-- codex-2f29. The full relation on abelian characters, and all five omissions.
import Audit.Relation
import Audit.Table

namespace Wheel125
open Network Subgroup
variable {G : Type*} [Group G] (x y : G)

def b (j : ℕ) : net.T x y := ((route net.step 0 (net.mark j)).map (net.lab x y)).prod

theorem lit (j : ℕ) (hj : j < 5) : (b x y j).val = eval x y (net.mark j) := by
  unfold b
  rw [net.loop x y _ _ (based j hj),origin]
  simp

theorem powerRel (five : ∀ g : G, g ^ 5 = 1) (χ : net.T x y →* C)
    (j : ℕ) (hj : j < 1125) :
    ((net.row j).map (χ ∘ net.lab x y)).prod = 1 := by
  rw [←List.map_map,←map_list_prod]
  unfold row
  rw [ite_eq_left hj]
  dsimp only
  split
  · rename_i h
    rw [show ((route net.step (j%125) (quint (net.root (j/125)))).map (net.lab x y)).prod = 1 from
        Subtype.ext ((net.loop x y _ _ h).trans (by rw [eval_quint,five]; simp)),map_one]
  · simp

theorem collect {α β : Type*} (p : α → List β) (f : β → G) (l : List α) :
    ((l.flatMap p).map f).prod = (l.map (fun i => ((p i).map f).prod)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.prod_append,ih,
      List.map_cons,List.prod_cons]

theorem relation (five : ∀ g : G, g ^ 5 = 1) (χ : net.T x y →* C) :
    (orderW.map (χ ∘ b x y)).prod = 1 := by
  let f := χ ∘ net.lab x y
  have rest : (freeEdges.map f).prod = 1 := by
    apply List.prod_eq_one
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    exact (congrArg χ (net.branch x y k (List.all_eq_true.mp pure.2.1 k hk))).trans (map_one χ)
  have first : ((powers.flatMap net.row).map f).prod = 1 := by
    rw [collect]
    apply List.prod_eq_one
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    exact powerRel x y five χ k (of_decide_eq_true (List.all_eq_true.mp pure.1 k hk))
  have p := pack net.row powers
  have e := equalCode f (powers.flatMap net.row ++ freeEdges ++ target) (quint fives)
    (by rw [List.length_append,List.length_append,p.2]; exact pure.2.2.1)
    (by have a := pure.2.2.2.1; simp only [quint,List.length_append]; omega)
    (by rw [code_add,code_add,p.1,pure.2.2.2.2]; simp only [quint,code_add]; omega)
  have cp : (fives.map f).prod ^ 5 = 1 := by
    have q := five ((fives.map (net.lab x y)).prod.val)
    have l := congrArg χ (show (fives.map (net.lab x y)).prod ^ 5 = 1 from Subtype.ext q)
    rw [map_pow,map_one,map_list_prod,List.map_map] at l
    exact l
  rw [List.map_append,List.prod_append,List.map_append,List.prod_append,first,rest,
    prod_quint,cp,one_mul,one_mul] at e
  unfold target at e
  rw [collect] at e
  have align : (fun i => ((route net.step 0 (net.mark i)).map f).prod) = χ ∘ b x y := by
    funext j
    rw [Function.comp_apply,b,map_list_prod,List.map_map]
  rwa [align] at e

def fourOf (k : ℕ) := closure {u : G | ∃ i < 5, i ≠ k ∧ u = eval x y (net.mark i)}

theorem insideAny (five : ∀ g : G, g ^ 5 = 1) (k : ℕ)
    (M : Subgroup G) [M.FiniteIndex] (hM : fourOf x y k ≤ M) :
    net.T x y ≤ M := by
  have le : fourOf x y k ≤ net.T x y := by
    apply (closure_le _).mpr
    rintro _ ⟨i,hi,_,rfl⟩
    exact net.markMem x y origin i (based i hi)
  apply Sweep.le_finiteIndex_of_characters five le _ M hM
  intro χ hχ
  have h (i : ℕ) (hi : i < 5) (ne : i ≠ k) : χ (b x y i) = 1 :=
    hχ ⟨_,subset_closure ⟨i,hi,ne,lit x y i hi⟩⟩
  apply net.vanish x y five origin verified χ
  intro j hj e he
  rw [show e = b x y j from Subtype.ext (he.trans (lit x y j (by omega)).symm)]
  by_cases a : j = k
  · subst k
    have eq := relation x y five χ
    have sq (i : ℕ) (m : χ (b x y i) * χ (b x y i) = 1) : χ (b x y i) = 1 := by
      have t := congrArg χ (show b x y i ^ 5 = 1 from Subtype.ext (five _))
      rw [map_pow,map_one] at t
      change χ (b x y i) ^ (2*2+1 : ℕ) = 1 at t
      rw [pow_succ,pow_mul,show χ (b x y i) ^ 2 = 1 from (pow_two _).trans m,one_pow,one_mul] at t
      exact t
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;>
      simp only [orderW,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        Function.comp_apply,mul_one] at eq <;>
      simp (disch := decide) only [h,one_mul,mul_one] at eq
    · exact sq 0 eq
    · exact sq 1 eq
    · exact sq 2 eq
    · exact eq
  · exact h j (by omega) a

theorem anyGap (five : ∀ g : G, g ^ 5 = 1) (k : ℕ) (hk : k < 5)
    (gap : eval x y (net.mark k) ∉ fourOf x y k) : Infinite G := by
  rw [← not_finite_iff_infinite]
  intro fin
  exact gap (insideAny x y five k _ le_rfl (net.markMem x y origin k (based k hk)))

#print axioms relation
#print axioms insideAny
#print axioms anyGap

end Wheel125
