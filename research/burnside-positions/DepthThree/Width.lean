-- codex-2f29. An exact fifth-power length bound on the two ordinary words.
import Count
namespace Burnside5.Burnside.Cover
open InnerMatches

private theorem disjoint (a b c : Option K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (L : List F) : count (part a) L + count (part b) L + count (part c) L ≤ L.length := by
  induction L with
  | nil => simp [count]
  | cons w t ih =>
    have lim : (if part a w = 0 then 0 else 1) + (if part b w = 0 then 0 else 1) +
        (if part c w = 0 then 0 else 1) ≤ (1 : ℕ) := by
      by_cases e : direction w = a
      · simp [part,e,hab,hac]; split <;> decide
      by_cases f : direction w = b
      · simp [part,f,Ne.symm hab,hbc]; split <;> decide
      simp only [part,ite_eq_right e,ite_eq_right f,ite_true,zero_add]
      split_ifs <;> omega
    simp only [count,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

private theorem outside (j : Fin 2) (L : List F) (eq : third x y j.val = fifths L)
    (k l : K) :
    ∃ w ∈ L, ex w + k*ey w ≠ 0 ∧ ey w ≠ l*(ex w + k*ey w) := by
  by_contra! h
  exact two_lines k l j L (fun w hw => or_iff_not_imp_left.mpr (h w hw)) eq

private theorem dir (w : F) (k : K) (h : ey w ≠ 0) :
    direction w = some k ↔ ex w + k*ey w = 0 := by
  simp only [direction,ite_eq_right h,Option.some.injEq,div_eq_iff h]
  constructor <;> intro t <;> linear_combination -t

private theorem amp (w : F) (h : ey w ≠ 0) : amplitude w ≠ 0 := by
  simpa only [amplitude,ite_eq_right h] using h

/-- This lower bound does not assume either identity is derivable. All
conjugations, inversions and repetitions of fifth powers are allowed. -/
theorem six (j : Fin 2) (L : List F) (eq : third x y j.val = fifths L) : 6 ≤ L.length := by
  obtain ⟨u,hu,_,pu⟩ := outside j L eq 0 0
  rw [zero_mul] at pu
  let k := -ex u / ey u
  have du : direction u = some k := by rw [direction,ite_eq_right pu]
  obtain ⟨v,hv,bv,pv⟩ := outside j L eq k 0
  rw [zero_mul] at pv
  let r := -ex v / ey v
  have dv : direction v = some r := by rw [direction,ite_eq_right pv]
  have uv : direction u ≠ direction v := fun e => bv ((dir v k pv).mp (e.symm.trans du))
  let l := ey v / (ex v + k*ey v)
  obtain ⟨w,hw,bw,pw⟩ := outside j L eq k l
  have nw : amplitude w ≠ 0 := by
    by_cases h : ey w = 0
    · simpa [amplitude,h] using bw
    exact amp _ h
  have uw : direction u ≠ direction w := by
    intro e
    by_cases h : ey w = 0
    · rw [du,direction,ite_eq_left h] at e; contradiction
    exact bw ((dir w k h).mp (e.symm.trans du))
  have vw : direction v ≠ direction w := by
    intro e
    by_cases h : ey w = 0
    · rw [dv,direction,ite_eq_left h] at e; contradiction
    have rr := (dir w r h).mp (e.symm.trans dv)
    have rr' := (dir v r pv).mp dv
    apply pw
    unfold l
    rw [div_mul_eq_mul_div,eq_div_iff bv]
    linear_combination ey w * rr' - ey v * rr
  have total := disjoint _ _ _ uv uw vw L
  have a := two_per_direction j L eq hu (amp _ pu)
  have b := two_per_direction j L eq hv (amp _ pv)
  have c := two_per_direction j L eq hw nw
  omega

#print axioms six
end Burnside5.Burnside.Cover
