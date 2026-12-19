-- Burnside5/Directions/ThreeSupports.lean
import Burnside5.Directions.Positive
import Burnside5.Directions.Tensor

namespace Burnside.Positive
open Magnus
abbrev Xg : G := FreeGroup.of false
abbrev Yg : G := FreeGroup.of true
def shear (j : ℕ) : G →* G :=
  FreeGroup.lift fun b => if b then Xg^j * Yg else Xg

theorem moves (j : ℕ) : shear j FreeBridge.target = FreeBridge.target := by
  unfold FreeBridge.target
  rw [Short.naturality]
  simp only [shear,FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte]
  exact WordFilter.shear Xg Yg j

theorem transport (j : ℕ) (l : List G) (h : rel 12 l) :
    rel 12 (l.map (shear j)) := by
  have p : shear j (FreeBridge.powers l) = FreeBridge.powers (l.map (shear j)) := by
    simp [FreeBridge.powers,List.map_map,Function.comp_def, map_list_prod]
  have sub : ((⊤ : Subgroup G).lowerCentralSeries 12).map (shear j) ≤
      (⊤ : Subgroup G).lowerCentralSeries 12 := by
    rw [Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono 12 le_top
  have t := sub (Subgroup.mem_map_of_mem (shear j) h)
  rw [map_mul,map_inv,moves,p] at t
  exact t

abbrev c (b : Bool) (g : G) := (ρ g).cf [b]
theorem c_add (b : Bool) (u v : G) : c b (u*v) = c b u + c b v := by
  simp only [c,map_mul,Series.mul_cf _ _ (show [b].length ≤ 12 by simp),C,rho_nil,
    one_mul,mul_one]
  exact add_comm _ _

theorem c_inv (b : Bool) (u : G) : c b u⁻¹ = -c b u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← c_add,inv_mul_cancel]
  simp [c,E]

theorem c_pow (b : Bool) (u : G) (j : ℕ) : c b (u^j) = (j:K)*c b u := by
  induction j with
  | zero => simp [c,E]
  | succ j ih => rw [pow_succ,c_add,ih,Nat.cast_succ,add_mul,one_mul]

theorem c_shear (j : ℕ) (g : G) :
    c false (shear j g) = c false g + (j:K) * c true g ∧
    c true (shear j g) = c true g := by
  induction g using FreeGroup.induction_on with
  | one => simp [c,E]
  | of b =>
    cases b <;> simp only [shear,FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte, c_add,c_pow]
      <;> simp [c,ρ,Xg,Yg,X,Series.trunc,E]
  | inv_of x ih => simp only [map_inv,c_inv,ih.1,ih.2,mul_neg,neg_add, and_self]
  | mul u v a b =>
    simp only [map_mul,c_add,a.1,a.2,b.1,b.2,mul_add]
    exact ⟨by abel,True.intro⟩


def normal (i : Fin 6) : K × K :=
  if i.val = 5 then (0,1) else (1,-(i.val:K))
def U (a : Fin 3) : List (K × K) :=
  if a = 0 then [normal 5,normal 1,normal 4,normal 0]
  else if a = 1 then [normal 5,normal 1,normal 4,normal 3]
  else [normal 1,normal 4,normal 3,normal 2]

def avoids (i : Fin 6) (x y : K) : Bool :=
  decide (x=0 ∧ y=0) || decide ((normal i).1*x+(normal i).2*y ≠ 0)

def misses (l : List G) (i : Fin 6) :=
  ∀ g ∈ l, avoids i (c false g) (c true g) = true

def field (t : Fin 5) : K := t

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem orbits : ∀ i j : Fin 6, i ≠ j → ∃ a : Fin 3, ∃ t : Fin 5,
    ∀ x y : Fin 5, avoids i x y → avoids j x y →
      (U a).any (fun p => decide (p.1 * (field x+(t.val:K)*field y)+p.2*field y = 0)) = true := by
  let r := fun (i j : Fin 6) (a : Fin 3) (t x y : Fin 5) =>
    !(avoids i x y && avoids j x y) ||
    (U a).any (fun p => decide (p.1 * (field x+(t.val:K)*field y)+p.2*field y = 0))
  have H : (List.finRange 6).all (fun i => (List.finRange 6).all (fun j =>
      decide (i = j) || (List.finRange 3).any (fun a => (List.finRange 5).any (fun t =>
        (List.finRange 5).all (fun x => (List.finRange 5).all (fun y => r i j a t x y)))))) = true := by
    unfold r
    decide +kernel
  simp only [List.all_eq_true,List.any_eq_true,List.mem_finRange, true_implies, true_and,
    Bool.or_eq_true, decide_eq_true_eq] at H
  intro i j ne
  obtain ⟨a,t,h⟩ := (H i j).resolve_left ne
  refine ⟨a,t,?_⟩
  intro x y u v
  simpa only [r,u,v,Bool.and_self,Bool.not_true,Bool.false_or] using h x y

/-- The remaining hypotheses are just finite word tests. -/
def Certificates (p : Fin 3 → Weights) :=
  ∀ a, passed (U a) (p a) ∧ value (p a) (SignedLog.aug ρ FreeBridge.target) ≠ 0

theorem five_directions (p : Fin 3 → Weights) (ok : Certificates p)
    (l : List G) (h : rel 12 l) (i j : Fin 6)
    (hi : misses l i) (hj : misses l j) : i = j := by
  by_contra ne
  obtain ⟨a,t,e⟩ := orbits i j ne
  have H := transport t.val l h
  refine exclude _ _ (ok a).1 (ok a).2 _ ?_ H
  intro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  obtain ⟨q,hq,eq⟩ := List.any_eq_true.mp (e (c false v) (c true v) (hi v hv) (hj v hv))
  refine ⟨q,hq,?_⟩
  change q.1*c false (shear t.val v) + q.2*c true (shear t.val v) = 0
  rw [(c_shear t.val v).1,(c_shear t.val v).2]
  exact of_decide_eq_true eq

end Burnside.Positive
#print axioms Burnside.Positive.five_directions
