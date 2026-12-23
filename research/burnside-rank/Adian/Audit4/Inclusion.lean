import Audit4.Loops

namespace Wheel125.Cubic
open Subgroup
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {G : Type*} [Group G] {x y : G}

def baseTriple (x y : G) := closure (Set.range fun j => eval x y (mark j))

theorem baseWithin (x y : G) : baseTriple x y ≤ lines x y := by
  apply (closure_le _).mpr
  rintro _ ⟨j,rfl⟩
  have e := chainBase (line x y) loZero _ (based j)
  change eval x y (mark j) ∈ lines x y
  exact e ▸ ((route low 0 (mark j)).map (label (line x y))).prod.property

theorem included (five : ∀ g : G, g ^ 5 = 1) (valid : tab.valid 0 tab.bound)
    (M : Subgroup G) [M.FiniteIndex] (hM : baseTriple x y ≤ M) :
    lines x y ≤ M := by
  apply Sweep.le_finiteIndex_of_characters five (baseWithin x y) _ M hM
  intro χ hχ
  have zero (z : lines x y) (hz : z.val ∈ baseTriple x y) : χ z = 1 := hχ ⟨z.val,hz⟩
  let f := χ ∘ label (line x y)
  have ok (j : ℕ) : kills f (tab.start j) := by
    change dot (χ ∘ label (line x y)) (lowRow j) = 1
    unfold lowRow
    dsimp only
    rw [pruned]
    split
    · exact powerStart five _ χ _ _
    unfold dot
    rw [← List.map_map,← map_list_prod]
    have h := chainBase (line x y) loZero _ (based (j-6875))
    let z := ((route low 0 (mark (j-6875))).map (label (line x y))).prod
    have hz : z.val ∈ baseTriple x y := subset_closure ⟨j-6875,h.symm⟩
    exact zero z hz
  have inc : lines x y ≤ χ.ker.map (lines x y).subtype := by
    apply (closure_le _).mpr
    rintro g ⟨n,rfl⟩
    refine ⟨label (line x y) n,?_,rfl⟩
    change χ (label (line x y) n) = 1
    rw [period x y n]
    rcases covering ⟨n%1250,by omega⟩ with h | ⟨a,b⟩
    · rw [branch _ _ _ h,map_one]
    have e : f (key (addr (n%1250))) = 1 := Table.vanish valid ok _ a
    change key (addr (n%1250)) = n%1250 at b
    rw [b] at e
    exact e
  ext1 g
  obtain ⟨q,hq,eq⟩ := inc g.property
  have e : q = g := Subtype.ext eq
  exact e ▸ (MonoidHom.mem_ker.mp hq)

theorem walkProjection (p : ℕ) (s : W) :
    walk high p s % 625 = walk low (p%625) s := by
  induction s generalizing p with
  | nil => rfl
  | cons c cs ih => rw [walk_cons,ih,projection,walk_cons]

theorem over (x y : G) (R : ℕ → W) (hR : ∀ p, walk high 0 (R p) = p % 3125)
    (n : ℕ) : edge x y high R n ∈ lines x y := by
  let p := n/2
  let c := decide (n%2=1)
  have h (j : ℕ) : walk low 0 (R j) = j%625 := by
    have e := walkProjection 0 (R j)
    rw [hR] at e
    exact e.symm.trans (by omega)
  have a := fromBase x y (R p ++ [c])
  have b := fromBase x y (R (high p c))
  rw [walk_append,h,walk_cons,walk_nil,eval_append,eval_cons,eval_nil,mul_one] at a
  rw [h,projection] at b
  have hh := (lines x y).mul_mem a ((lines x y).inv_mem b)
  rw [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at hh
  have q : (if n%2=0 then x else y) = (if c then y else x) := by
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;> simp [c,e]
  rw [edge,q]
  exact hh

#print axioms included
#print axioms over
end Wheel125.Cubic
