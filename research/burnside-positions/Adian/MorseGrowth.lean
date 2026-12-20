-- codex-2f29. An unconditional count of visited prefix states for an infinite pair.
import Morse
namespace Burnside5.Burnside.Morse
open Subgroup Free
variable {G : Type*} [Group G]

/-- Positions immediately before a zero, with the empty prefix allowed. -/
def visits (a b : G) (w : List Bool) : Set G :=
  {z | ∃ u v, w = u ++ (false :: v) ∧ ev a b u = z}

def allPrefixes (a b : G) : Set G :=
  {z | ∃ n u v, word n = u ++ v ∧ ev a b u = z}

theorem finite_visits (a b : G) (w : List Bool) : (visits a b w).Finite := by
  refine ((Set.finite_Iic w.length).image (fun i => ev a b (w.take i))).subset ?_
  rintro z ⟨u,v,rfl,rfl⟩
  refine ⟨u.length,?_,?_⟩
  · simp
  · simp

private theorem grow_cat (u v : List Bool) (n : ℕ) :
    grow (u++v) n = grow u n ++ grow v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [grow,ih,expand,List.flatMap_append]

private theorem grow_add (w : List Bool) (n k : ℕ) : grow w (n+k) = grow (grow w n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,grow,ih]; rfl

private theorem lift_visit (a b : G) {n : ℕ} {z : G}
    (hz : z ∈ visits (stage a b 3).1 (stage a b 3).2 (word n))
    (p q : List Bool) (hp : word 3 = p ++ false :: q) :
    z * ev a b p ∈ visits a b (word (n+3)) := by
  obtain ⟨u,v,e,rfl⟩ := hz
  refine ⟨grow u 3 ++ p,q ++ grow v 3,?_,?_⟩
  · change grow [false] (n+3) = _
    rw [grow_add,show grow [false] n = u ++ ([false] ++ v) from e,grow_cat,grow_cat,
        show grow [false] 3 = p ++ false :: q from hp]
    simp only [List.append_assoc,List.cons_append]
  · rw [cat,read]

private def invariant (h : Five G) (S : Set G) : Subgroup G where
  carrier := {g | ∀ z ∈ S, z*g ∈ S}
  one_mem' := by intro z hz; simpa
  mul_mem' := by
    intro x y hx hy z hz
    rw [← mul_assoc]
    exact hy _ (hx _ hz)
  inv_mem' := by
    intro x hx z hz
    rw [← show x^4 = x⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← pow_succ,h])]
    have m (i : ℕ) : z*x^i ∈ S := by
      induction i with
      | zero => simpa
      | succ i ih => rw [pow_succ,← mul_assoc]; exact hx _ ih
    exact m 4

private theorem begin_zero (n : ℕ) : ∃ v, word n = false :: v := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨v,e⟩ := ih
    change ∃ _, expand (word n) = _
    rw [e]
    exact ⟨true :: expand v,rfl⟩

private theorem start (a b : G) (n : ℕ) : 1 ∈ visits a b (word n) := by
  obtain ⟨v,e⟩ := begin_zero n
  exact ⟨[],v,e,rfl⟩

theorem proper (h : Five G) {a b : G} (inf : ¬ Small a b) (n : ℕ) :
    visits (stage a b 3).1 (stage a b 3).2 (word n) ⊂ visits a b (word (n+3)) := by
  constructor
  · intro z hz
    simpa only [show ev a b [] = 1 from rfl,mul_one] using
      lift_visit a b hz [] [true,true,false,true,false,false,true] rfl
  intro sub
  let S := visits a b (word (n+3))
  let L := invariant h S
  have keep (p q : List Bool) (e : word 3 = p ++ false :: q) : ev a b p ∈ L :=
    fun _ hz => lift_visit a b (sub hz) p q e
  have c : a*(b*b) ∈ L := by
    simpa [ev] using keep [false,true,true] [true,false,false,true] rfl
  have d : a*(b*b)*(a*b) ∈ L := by
    simpa [ev,mul_assoc] using keep [false,true,true,false,true] [false,true] rfl
  have e : a*(b*b)*(a*b)*a ∈ L := by
    simpa [ev,mul_assoc] using keep [false,true,true,false,true,false] [true] rfl
  have ha : a ∈ L := by simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem d) e
  have hab : a*b ∈ L := by simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem c) d
  have hb : b ∈ L := by simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem ha) hab
  have le : closure ({a,b} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha,hb⟩)
  apply inf
  apply Set.finite_coe_iff.mpr
  apply (finite_visits a b (word (n+3))).subset
  intro z hz
  have fixed : ∀ t ∈ S, t*z ∈ S := le hz
  simpa only [one_mul] using fixed 1 (start a b _)

/-- In an infinite pair each further three substitutions force another distinct value. -/
theorem growth (h : Five G) {a b : G} (inf : ¬ Small a b) (m : ℕ) :
    m+1 ≤ (visits a b (word (3*m))).ncard := by
  induction m generalizing a b with
  | zero => exact (Set.ncard_pos (finite_visits _ _ _)).mpr ⟨1,start ..⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    have more := Set.ncard_lt_ncard (proper h inf (3*m)) (finite_visits _ _ _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (fun f => inf (descend h 3 f))) more)

theorem prefix_criterion (h : Five G) (a b : G) : (allPrefixes a b).Finite ↔ Small a b := by
  constructor
  · intro fin
    by_contra inf
    let m := (allPrefixes a b).ncard
    have le : visits a b (word (3*m)) ⊆ allPrefixes a b := by
      rintro z ⟨u,v,e,k⟩
      exact ⟨3*m,u,false :: v,e,k⟩
    exact Nat.not_succ_le_self m ((growth h inf m).trans (Set.ncard_le_ncard le fin))
  · intro fin
    let L := closure ({a,b} : Set G)
    refine (Set.finite_coe_iff.mp (show Finite ↥(L : Set G) from fin)).subset ?_
    rintro z ⟨n,u,v,e,rfl⟩
    change ev a b u ∈ L
    clear e v n
    induction u with
    | nil => exact L.one_mem
    | cons i u ih =>
      change (if i then b else a) * ev a b u ∈ L
      exact L.mul_mem (subset_closure (by cases i <;> simp)) ih

theorem free_prefix : (allPrefixes x y).Finite ↔ Finite B := by
  rw [prefix_criterion five]
  exact ⟨at_free,fun _ => inferInstanceAs (Finite ↥(closure ({x,y} : Set B)))⟩

#print axioms finite_visits
#print axioms proper
#print axioms growth
#print axioms prefix_criterion
#print axioms free_prefix
end Burnside5.Burnside.Morse
