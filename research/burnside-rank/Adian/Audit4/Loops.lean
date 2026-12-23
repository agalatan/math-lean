import Audit4.Forest
namespace Wheel125.Cubic
open Subgroup
variable {G : Type*} [Group G] {x y : G}
variable {step : ℕ → Bool → ℕ} {R : ℕ → W} {P : Subgroup G}

def label (m : ∀ i, edge x y step R i ∈ P) (i : ℕ) : P :=
  ⟨edge x y step R i,m i⟩

theorem chainVal (m : ∀ i, edge x y step R i ∈ P) (p : ℕ) (s : W) :
    ((route step p s).map (label m)).prod.val =
    eval x y (R p) * eval x y s * (eval x y (R (walk step p s)))⁻¹ := by
  have t := map_list_prod P.subtype ((route step p s).map (label m))
  rw [List.map_map] at t
  exact t.trans (route_prod x y step R p s)

theorem chainBase (m : ∀ i, edge x y step R i ∈ P) (h0 : R 0 = [])
    (s : W) (hs : walk step 0 s = 0) :
    ((route step 0 s).map (label m)).prod.val = eval x y s := by
  rw [chainVal,hs,h0,eval_nil,one_mul,inv_one,mul_one]

theorem powerStart (five : ∀ g : G, g ^ 5 = 1) (m : ∀ i, edge x y step R i ∈ P)
    (χ : P →* C) (size j : ℕ) : kills (χ ∘ label m) (start step size j) := by
  unfold kills dot start
  rw [← List.map_map,← map_list_prod]
  dsimp only
  split
  · rename_i h
    have e : ((route step (j%size) (Network.quint (root (j/size)))).map
        (label m)).prod = 1 := by
      apply Subtype.ext
      rw [chainVal,h,Network.eval_quint,five,mul_one,mul_inv_cancel]
      rfl
    rw [e,map_one]
  simp

def loRep (j : ℕ) := rep (j%625)
theorem loZero : loRep 0 = [] := origin

def lines (x y : G) := closure (Set.range (edge x y low loRep))

theorem line (x y : G) (i : ℕ) : edge x y low loRep i ∈ lines x y :=
  subset_closure ⟨i,rfl⟩

theorem fromBase (x y : G) (s : W) :
    eval x y s * (eval x y (loRep (walk low 0 s)))⁻¹ ∈ lines x y := by
  have e := chainVal (line x y) 0 s
  rw [loZero,eval_nil,one_mul] at e
  exact e ▸ ((route low 0 s).map (label (line x y))).prod.property

theorem periodicLow (p : ℕ) (b : Bool) : low (p%625) b = low p b := by
  have e : p%625%125 = p%125 := by omega
  have d : p%625/125%5 = p/125%5 := by omega
  unfold low Network.step
  rw [e,Nat.add_mod (p%625/125),d,← Nat.add_mod]

theorem period (x y : G) (i : ℕ) :
    label (line x y) i = label (line x y) (i%1250) := by
  apply Subtype.ext
  change edge x y low loRep i = edge x y low loRep (i%1250)
  have e : i%1250%2 = i%2 := by omega
  have d : i%1250/2 = i/2%625 := by omega
  simp only [edge,loRep,e,d,Nat.mod_mod,periodicLow]

theorem branch (x y : G) (i : ℕ) (h : twig i = true) :
    label (line x y) i = 1 := by
  have hi : i < 1250 := by
    have a := h
    unfold twig at a
    rw [Bool.and_eq_true] at a
    exact of_decide_eq_true a.1
  have e := treeTest ⟨i,hi⟩ h
  change rep (low (i/2) (decide (i%2=1))) = rep (i/2) ++ [decide (i%2=1)] at e
  apply Subtype.ext
  change edge x y low loRep i = (1:G)
  unfold edge loRep
  rw [Nat.mod_eq_of_lt (lowBound _ _),Nat.mod_eq_of_lt (show i/2 < 625 by omega),
    e,eval_append,eval_cons,eval_nil,mul_one]
  rcases Nat.mod_two_eq_zero_or_one i with a|a <;> simp [a]

theorem pruned (χ : lines x y →* C) (s : Seq) :
    dot (χ ∘ label (line x y)) (s.filter fun i => !(twig i)) =
    dot (χ ∘ label (line x y)) s := by
  unfold dot
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases h : twig i with
    | false => simp only [List.filter_cons,h,Bool.not_false,ite_true,
        List.map_cons,List.prod_cons,ih]
    | true =>
      simp only [List.filter_cons,h,Bool.not_true,Bool.false_eq_true,ite_false,ih,
        List.map_cons,List.prod_cons,Function.comp_apply,branch x y i h,map_one,one_mul]

#print axioms pruned
end Wheel125.Cubic
