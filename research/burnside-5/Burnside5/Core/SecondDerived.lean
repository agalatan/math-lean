-- burnside-5/Burnside5/Core/SecondDerived.lean
import Burnside5.Core.Weighted

namespace Burnside5.Burnside.SecondDerived
open Subgroup PC
variable {G : Type*} [Group G]

private theorem commutators {A : Subgroup G} {e y : G}
    (st : ∀ {u v}, u ∈ A → v ∈ closure ({e,y} : Set G) → cj u v ∈ A)
    (base : cm e y ∈ A) {u v : G}
    (hu : u ∈ closure ({e,y} : Set G)) (hv : v ∈ closure ({e,y} : Set G)) :
    cm u v ∈ A := by
  induction hu, hv using Subgroup.closure_induction₂ with
  | mem u v hu hv =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · simp [cm,cj]
    · exact base
    · rw [Triangle.cm_swap]
      exact A.inv_mem base
    · simp [cm,cj]
  | one_left => simp [cm,cj]
  | one_right => simp [cm,cj]
  | mul_left u v w _ b _ p q =>
    rw [show cm (u*v) w = cj (cm u w) v * cm v w by unfold cm cj; group]
    exact A.mul_mem (st p b) q
  | mul_right v w u _ b _ p q =>
    rw [show cm u (v*w) = cm u w * cj (cm u v) w by unfold cm cj; group]
    exact A.mul_mem q (st p b)
  | inv_left u v a _ p =>
    rw [show cm u⁻¹ v = cj (cm u v)⁻¹ u⁻¹ by unfold cm cj; group]
    exact st (A.inv_mem p) (inv_mem a)
  | inv_right u v _ b p =>
    rw [show cm u v⁻¹ = cj (cm u v)⁻¹ v⁻¹ by unfold cm cj; group]
    exact st (A.inv_mem p) (inv_mem b)

private theorem stability (h : Five G) {s t : Set G}
    (f : ∀ u ∈ s, ∀ v ∈ t, cj u v ∈ closure s)
    {u v : G} (hu : u ∈ closure s) (hv : v ∈ closure t) : cj u v ∈ closure s := by
  induction hv using Subgroup.closure_induction generalizing u with
  | mem v hv =>
    induction hu using Subgroup.closure_induction with
    | mem u hu => exact f u hu v hv
    | one => simp [cj]
    | mul a b _ _ ha hb =>
      rw [show cj (a*b) v = cj a v * cj b v by unfold cj; group]
      exact mul_mem ha hb
    | inv a _ ha =>
      rw [show cj a⁻¹ v = (cj a v)⁻¹ by unfold cj; group]
      exact inv_mem ha
  | one => simpa [cj] using hu
  | mul a b _ _ ha hb =>
    rw [show cj u (a*b) = cj (cj u a) b by unfold cj; group]
    exact hb (ha hu)
  | inv a _ ha =>
    have e : a^4 = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ];exact h _)
    rw [← e,show cj u (a^4) = cj (cj (cj (cj u a) a) a) a by unfold cj;group;simp [pow_succ,mul_assoc]]
    exact ha (ha (ha (ha hu)))

private def ids : List ℕ := [6,11,16,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem rows :
    entry 2 1 = [3] ∧ entry 3 1 = [4] ∧ entry 4 1 = [6] ∧
    ids.all (fun i => (4 < i) && (entry i 1).all (ids.contains ·) &&
      (entry i 4).all (ids.contains ·) &&
      ids.all (fun j => decide (i ≤ j) || (entry i j).isEmpty)) = true := by
  decide +kernel

private theorem abelian {s : Set G} (comm : ∀ a ∈ s, ∀ b ∈ s, Commute a b)
    {u v : G} (hu : u ∈ closure s) (hv : v ∈ closure s) : Commute u v := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    induction hv using Subgroup.closure_induction with
    | mem v hv => exact comm u hu v hv
    | one => exact Commute.one_right _
    | mul _ _ _ _ p q => exact p.mul_right q
    | inv _ _ p => exact p.inv_right
  | one => exact Commute.one_left _
  | mul _ _ _ _ p q => exact p.mul_left q
  | inv _ _ p => exact p.inv_left

theorem finite_mark (h : Five G) {g : ℕ → G} (m : Matches g entry) :
    ∃ A : Subgroup G, (∀ a ∈ A, ∀ b ∈ A, Commute a b) ∧
      (∀ a ∈ A, ∀ b ∈ closure ({g 4,g 1} : Set G), cj a b ∈ A) ∧ cm (g 4) (g 1) ∈ A := by
  obtain ⟨_,_,r,c⟩ := rows
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    Bool.or_eq_true,List.isEmpty_iff] at c
  let s : Set G := {a | ∃ i ∈ ids, g i = a}
  have idx (i : ℕ) (hi : i ∈ ids) : g i ∈ closure s := subset_closure ⟨i,hi,rfl⟩
  have v (w : W) (hw : ∀ i ∈ w, i ∈ ids) : value g w ∈ closure s := by
    induction w with
    | nil => exact one_mem _
    | cons i tail ih =>
      rw [vcons]
      exact mul_mem (idx i (hw i (by simp))) (ih (fun j hj => hw j (by simp [hj])))
  have co : ∀ a ∈ s, ∀ b ∈ s, Commute a b := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    have le (p q : ℕ) (hp : p ∈ ids) (hq : q ∈ ids) (lt : q < p) :
        Commute (g p) (g q) := by
      apply Triangle.cm_one_iff.mp
      rw [m p q lt,((c p hp).2 q hq).resolve_left (by omega)]
      rfl
    rcases lt_trichotomy j i with e|e|e
    · exact le i j hi hj e
    · rw [e]
    · exact (le j i hj hi e).symm
  have st : ∀ a ∈ s, ∀ b ∈ ({g 4,g 1} : Set G), cj a b ∈ closure s := by
    rintro _ ⟨i,hi,rfl⟩ b hb
    obtain ⟨⟨⟨lt,p⟩,q⟩,_⟩ := c i hi
    rw [show cj (g i) b = g i * cm (g i) b by unfold cm;group]
    apply mul_mem (idx _ hi)
    rcases Set.mem_insert_iff.mp hb with rfl|e
    · rw [m _ _ lt]
      exact v _ q
    · rw [Set.mem_singleton_iff.mp e,m _ _ (by omega)]
      exact v _ p
  refine ⟨closure s,fun _ ha _ hb => abelian co ha hb,
    fun _ ha _ hb => stability h st ha hb,?_⟩
  rw [m 4 1 (by decide),r,vcons,show value g [] = 1 from rfl,mul_one]
  exact idx 6 (by decide)

/-- The subgroup generated by y and the second Engel word has abelian
derived group for every finite pair. The ambient group may be infinite. -/
theorem finite_pair {D : Type} [Group D] (h : Five D) (x y : D)
    (fin : Finite (closure ({x,y} : Set D))) :
    let H := closure ({Engel.seq x y 2,y} : Set D)
    ∃ A : Subgroup D, (∀ a ∈ A, ∀ b ∈ A, Commute a b) ∧
      (∀ a ∈ A, ∀ b ∈ H, cj a b ∈ A) ∧
      (∀ a ∈ H, ∀ b ∈ H, cm a b ∈ A) := by
  let L := closure ({x,y} : Set D)
  let a : L := ⟨x,subset_closure (by simp)⟩
  let b : L := ⟨y,subset_closure (by simp)⟩
  have hL : Five L := fun w => Subtype.ext (h w.val)
  obtain ⟨g,b1,a2,_,_,m⟩ := PC.Good.of_finite PC.step L hL b a
  let t (i : ℕ) : D := L.subtype (g i)
  have f : Matches t entry := by
    intro i j lt
    have e := congrArg L.subtype (m i j lt)
    simpa only [cm,cj,value,map_mul,map_inv,map_list_prod,List.map_map,Function.comp_def,t] using e
  have r : x = t 2 := congrArg L.subtype a2.symm
  have s : y = t 1 := congrArg L.subtype b1.symm
  obtain ⟨r3,r4,_⟩ := rows
  have e3 := f 2 1 (by decide)
  have e4 := f 3 1 (by decide)
  rw [r3,vcons,show value t [] = 1 from rfl,mul_one] at e3
  rw [r4,vcons,show value t [] = 1 from rfl,mul_one] at e4
  simp only [r,s,Engel.seq,e3,e4]
  obtain ⟨A,co,st,base⟩ := finite_mark h f
  exact ⟨A,co,st,fun _ ha _ hb => commutators (fun p q => st _ p _ q) base ha hb⟩

theorem generating_test {D : Type} [Group D] (h : Five D) (x y u v : D)
    (gen : closure ({v,u} : Set D) = closure ({Engel.seq x y 2,y} : Set D)) :
    Finite (closure ({x,y} : Set D)) ↔ Commute (cm v u) (cj (cm v u) u) := by
  constructor
  · intro fin
    obtain ⟨A,co,st,mem⟩ := finite_pair h x y fin
    rw [← gen] at st mem
    have a : u ∈ closure ({v,u} : Set D) := subset_closure (by simp)
    have c := mem v (subset_closure (by simp)) u a
    exact co _ c _ (st _ c _ a)
  · intro co
    have f := (Engel.step h v u).mp (Fibonacci.finite_pair h co)
    rw [gen] at f
    exact (Engel.iterate h x y 2).mp f

end Burnside5.Burnside.SecondDerived
