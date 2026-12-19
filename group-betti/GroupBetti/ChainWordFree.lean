-- group-betti/GroupBetti/ChainWordFree.lean
import GroupBetti.ChainWord
import Mathlib.GroupTheory.Coprod.Basic

/-! # Mixed avoidance in the free product

The syntactic finite-cutoff hypothesis `MW.Avoid` applies to elements of
mathlib's free product `Monoid.Coprod G (FreeGroup I)`. We normalize an
arbitrary expression while controlling the number of occurrences and
the lengths of its coefficients. No free product normal form is assumed.
-/

namespace GroupBetti.MW.Mixed
open Monoid.Coprod

variable {G I : Type*} [Group G]

abbrev FP (G I : Type*) [Group G] := Monoid.Coprod G (FreeGroup I)

/-- Evaluation fixing every coefficient and sending the generators to X. -/
def subst (X : I → G) : FP G I →* G :=
  Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift X)

@[simp] theorem subst_inl (X : I → G) (g : G) : subst X (inl g) = g := by
  simp [subst]

def symb (G : Type*) [Group G] (i : I) (b : Bool) : FP G I :=
  if b then inr (FreeGroup.of i) else (inr (FreeGroup.of i))⁻¹

@[simp] theorem subst_symb (X : I → G) (i : I) (b : Bool) :
    subst X (symb G i b) = if b then X i else (X i)⁻¹ := by
  cases b <;> simp [subst, symb]

@[simp] theorem inv_symb (i : I) (b : Bool) :
    (symb G i b)⁻¹ = symb G i (!b) := by
  cases b <;> simp [symb]

def spell (z : G) : List (Letter G I) → FP G I
  | [] => inl z
  | (a,i,b)::w => inl a * symb G i b * spell z w

theorem subst_spell (X : I → G) (z : G) (w : List (Letter G I)) :
    subst X (spell z w) = read X z w := by
  induction w with
  | nil => simp [spell, read]
  | cons t w ih =>
    obtain ⟨a,i,b⟩ := t
    rw [spell, map_mul, map_mul, ih, subst_inl, subst_symb]
    simp [read, part, signed, mul_assoc]

/-- A factorization of cost n. Coefficients cost their length and each variable
letter costs one. With a word length on G this is the usual free product
generating set convention. -/
inductive Cost (len : G → ℕ) : ℕ → FP G I → Prop
  | empty : Cost len 0 1
  | left {n : ℕ} {u : FP G I} (a : G) (h : Cost len n u) :
    Cost len (len a + n) (inl a * u)
  | letter {n : ℕ} {u : FP G I} (i : I) (b : Bool) (h : Cost len n u) :
    Cost len (n+1) (symb G i b * u)

def Ball (len : G → ℕ) (R : ℕ) : Set (FP G I) :=
  {u | ∃ n ≤ R, Cost len n u}

variable {len : G → ℕ} {u v : FP G I} {m n R : ℕ}

theorem Cost.mul (h : Cost len n u) (k : Cost len m v) :
    Cost len (n+m) (u*v) := by
  induction h with
  | empty => simpa
  | left a _ ih => rw [mul_assoc, Nat.add_assoc]; exact .left a ih
  | letter i b _ ih =>
    rw [mul_assoc, Nat.add_right_comm _ 1]
    exact .letter i b ih

theorem Cost.inv (hi : ∀ a, len a⁻¹ = len a) (h : Cost len n u) :
    Cost len n u⁻¹ := by
  induction h with
  | empty => rw [inv_one]; exact .empty
  | left a _ ih =>
    simpa [hi, Nat.add_comm] using ih.mul (Cost.left a⁻¹ (.empty (I:=I)))
  | letter i b _ ih =>
    simpa using ih.mul (Cost.letter i (!b) (.empty (len:=len)))

theorem exists_cost (len : G → ℕ) (u : FP G I) : ∃ n, Cost len n u := by
  induction u using Monoid.Coprod.induction_on' with
  | one => exact ⟨_, .empty⟩
  | inl_mul a _ ih => obtain ⟨n,h⟩ := ih; exact ⟨_, .left a h⟩
  | inr_mul v _ ih =>
    have hv : ∃ m, Cost len m (inr v : FP G I) := by
      induction v with
      | one => rw [map_one]; exact ⟨_, .empty⟩
      | of i => simpa [symb] using
          (show ∃ m, Cost len m (symb G i true * 1) from ⟨_, .letter i true .empty⟩)
      | inv_of i _ => simpa [symb] using
          (show ∃ m, Cost len m (symb G i false * 1) from ⟨_, .letter i false .empty⟩)
      | mul a b ha hb =>
        obtain ⟨_,ha⟩ := ha
        obtain ⟨_,hb⟩ := hb
        rw [map_mul]
        exact ⟨_,ha.mul hb⟩
    obtain ⟨_,hv⟩ := hv
    obtain ⟨_,hk⟩ := ih
    exact ⟨_,hv.mul hk⟩

private theorem update_coeff {a : G} {j : I} {b : Bool} {w : List (Letter G I)}
    (hr : ((a,j,b)::w).IsChain Linked) (a' : G) :
    ((a',j,b)::w).IsChain Linked := by
  cases w with
  | nil => simp
  | cons t w => exact .cons_cons (List.isChain_cons_cons.mp hr).1 hr.tail

theorem Cost.normal (h1 : len 1 = 0)
    (hm : ∀ a b, len (a * b) ≤ len a + len b) (h : Cost len n u) :
    ∃ (w : List (Letter G I)) (z : G), w.IsChain Linked ∧ spell z w = u ∧
      w.length ≤ n ∧ len z ≤ n ∧ ∀ x ∈ w, len x.1 ≤ n := by
  induction h with
  | empty => exact ⟨[],1,by simp, by simp [spell],by simp,h1.le,by simp⟩
  | @left n v c _ ih =>
    obtain ⟨w,z,hr,rfl,hl,hz,hw⟩ := ih
    cases w with
    | nil =>
      exact ⟨[],c*z,by simp,by simp [spell],by simp,
        (hm c z).trans (Nat.add_le_add_left hz _),by simp⟩
    | cons l w =>
      obtain ⟨a,i,b⟩ := l
      refine ⟨(c*a,i,b)::w,z,update_coeff hr _,by simp [spell, mul_assoc],
        ?_,by omega,?_⟩
      · simpa only [List.length_cons] using hl.trans (Nat.le_add_left _ (len c))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hm c a).trans (Nat.add_le_add_left (hw _ List.mem_cons_self) _)
        · exact (hw x (List.mem_cons_of_mem _ hx)).trans (Nat.le_add_left _ _)
  | @letter n v i b _ ih =>
    obtain ⟨w,z,hr,rfl,hl,hz,hw⟩ := ih
    by_cases h : (((1:G),i,b)::w).IsChain Linked
    · refine ⟨((1:G),i,b)::w,z,h,by simp [spell], Nat.succ_le_succ hl,by omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [h1]
      · exact (hw x hx).trans (Nat.le_succ n)
    · cases w with
      | nil => exact False.elim (h (by simp))
      | cons l w =>
        obtain ⟨a,j,t⟩ := l
        have hbad : ¬Linked ((1:G),i,b) (a,j,t) := fun h' => h (.cons_cons h' hr)
        simp only [Linked, not_or, ne_eq, not_not] at hbad
        obtain ⟨rfl,rfl,hbt⟩ := hbad
        have hbt' : t = !b := by cases b <;> cases t <;> simp_all
        subst t
        refine ⟨w,z,hr.tail,?_,?_,by omega,fun x hx =>
          (hw x (List.mem_cons_of_mem _ hx)).trans (Nat.le_succ n)⟩
        · rw [spell, map_one, one_mul, ← inv_symb, mul_inv_cancel_left]
        · simp only [List.length_cons] at hl
          omega

/-- Uniform avoidance gives nonsolutions in the genuine free product ball.
The allowance of an arbitrary element at the end of the word is used here. -/
theorem avoids_ball (h1 : len 1 = 0)
    (hm : ∀ a b, len (a * b) ≤ len a + len b) {X : I → G} {A : Set G}
    (hA : ∀ a, len a ≤ R → a ∈ A) (ha : Avoid X A R)
    (hu : u ∈ Ball len R) (hne : u ≠ 1) : subst X u ≠ 1 := by
  obtain ⟨n,hn,hc⟩ := hu
  obtain ⟨w,z,hr,rfl,hl,hz,hw⟩ := hc.normal h1 hm
  by_cases he : w = []
  · subst w
    simp only [spell, subst_inl]
    intro h
    apply hne
    simp [spell, h]
  · rw [subst_spell]
    exact ha w z he (hl.trans hn) hr (fun a h => hA _ ((hw a h).trans hn))
      (hA z (hz.trans hn))

/-- The factor 2 accounts for taking differences. -/
theorem injOn_ball (h1 : len 1 = 0) (hi : ∀ g, len g⁻¹ = len g)
    (hm : ∀ a b, len (a * b) ≤ len a + len b) {X : I → G} {A : Set G}
    (hA : ∀ a, len a ≤ 2 * R → a ∈ A) (ha : Avoid X A (2 * R)) :
    Set.InjOn (subst X) (Ball len R) := by
  rintro a ⟨p,hp,hcp⟩ b ⟨q,hq,hcq⟩ he
  by_contra hn
  have hb : (a⁻¹*b) ∈ Ball len (2 * R) := ⟨p+q, by omega, (hcp.inv hi).mul hcq⟩
  apply avoids_ball h1 hm hA ha hb (mt inv_mul_eq_one.mp hn)
  rw [map_mul, map_inv, he, inv_mul_cancel]

theorem Cost.len_subst {X : I → G} {L : ℕ} (h1 : len 1 = 0)
    (hi : ∀ g, len g⁻¹ = len g) (hm : ∀ a b, len (a*b) ≤ len a + len b)
    (hX : ∀ i, len (X i) ≤ L) (hL : 1 ≤ L) (h : Cost len n u) :
    len (subst X u) ≤ n * L := by
  induction h with
  | empty => simp [h1]
  | left a _ ih =>
    rw [map_mul, subst_inl, Nat.add_mul]
    exact (hm _ _).trans (Nat.add_le_add (Nat.le_mul_of_pos_right _ hL) ih)
  | letter i b _ ih =>
    rw [map_mul, subst_symb, Nat.succ_mul, Nat.add_comm _ L]
    refine (hm _ _).trans (Nat.add_le_add ?_ ih)
    split
    · exact hX _
    · rw [hi]; exact hX _

/-- Finite-scale group selflessness. The map is a homomorphism, fixes G,
is injective on the ball, and moves that ball into radius R * L. -/
theorem retraction (h1 : len 1 = 0) (hi : ∀ g, len g⁻¹ = len g)
    (hm : ∀ a b, len (a * b) ≤ len a + len b) {X : I → G} {A : Set G}
    (hA : ∀ a, len a ≤ 2 * R → a ∈ A) (ha : Avoid X A (2 * R))
    {L : ℕ} (hX : ∀ i, len (X i) ≤ L) (hL : 1 ≤ L) :
    (∀ g, subst X (inl g) = g) ∧ Set.InjOn (subst X) (Ball len R) ∧
    ∀ u ∈ Ball len R, len (subst X u) ≤ R * L := by
  refine ⟨subst_inl X, injOn_ball h1 hi hm hA ha, ?_⟩
  rintro u ⟨n,hn,h⟩
  exact (h.len_subst h1 hi hm hX hL).trans (Nat.mul_le_mul_right L hn)

/-- An individual equation of cost n needs at most n+2 coefficient values.
The set includes both the identity and the final constant. -/
theorem Cost.dictionary (h1 : len 1 = 0)
    (hm : ∀ a b, len (a * b) ≤ len a + len b)
    (h : Cost len n u) (hne : u ≠ 1) :
    ∃ A : Finset G, 1 ∈ A ∧ A.card ≤ n+2 ∧ (∀ a ∈ A, len a ≤ n) ∧
      ∀ X : I → G, Avoid X A n → subst X u ≠ 1 := by
  classical
  obtain ⟨w,z,hr,rfl,hl,hz,hw⟩ := h.normal h1 hm
  let T := (w.map Prod.fst).toFinset
  refine ⟨insert 1 (insert z T), by simp,?_,?_,?_⟩
  · have hc : T.card ≤ w.length := by
      simpa only [List.length_map] using (List.toFinset_card_le (w.map Prod.fst))
    exact (Finset.card_insert_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans (by omega))
  · intro a ha
    simp only [Finset.mem_insert, T, List.mem_toFinset, List.mem_map] at ha
    rcases ha with rfl | rfl | ⟨x,hx,rfl⟩
    · simp [h1]
    · exact hz
    · exact hw _ hx
  · intro X hX
    by_cases he : w = []
    · subst w
      rw [spell, subst_inl]
      intro h
      exact hne (by simp [spell,h])
    · rw [subst_spell]
      refine hX w z he hl hr ?_ (by simp)
      intro a ha
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)))

/-- All finite families can be treated simultaneously. No metric, countability,
or bound on the number of variables is needed for this implication. -/
theorem discriminate
    (h : ∀ (A : Finset G), 1 ∈ A → ∀ n : ℕ, ∃ X : I → G, Avoid X A n)
    (F : Finset (FP G I)) :
    ∃ X : I → G, ∀ u ∈ F, u ≠ 1 → subst X u ≠ 1 := by
  classical
  have step (u : FP G I) :
      ∃ (A : Finset G) (n : ℕ), ∀ X : I → G, Avoid X A n → u ≠ 1 → subst X u ≠ 1 := by
    by_cases hu : u = 1
    · exact ⟨∅,0,fun _ _ h' => (h' hu).elim⟩
    obtain ⟨n,hc⟩ := exists_cost (fun _ => 0) u
    obtain ⟨A,_,_,_,ha⟩ := hc.dictionary rfl (fun _ _ => le_rfl) hu
    exact ⟨A,n,fun X hX _ => ha X hX⟩
  choose A N hA using step
  obtain ⟨X,hX⟩ := h (insert 1 (F.biUnion A)) (by simp) (F.sup N)
  refine ⟨X,fun u hu => hA u X ?_⟩
  intro w z hw hl hr ha hz
  have hsub (x) (hx : x ∈ A u) : x ∈ insert (1:G) (F.biUnion A) :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u,hu,hx⟩)
  exact hX w z hw (hl.trans (Finset.le_sup (f:=N) hu)) hr (fun a hh => hsub _ (ha a hh))
    (hsub z hz)

def MIF (G : Type*) [Group G] : Prop :=
  ∀ u : FP G Unit, u ≠ 1 → ∃ X : Unit → G, subst X u ≠ 1

theorem mif_of_avoid
    (h : ∀ (A : Finset G), 1 ∈ A → ∀ n : ℕ, ∃ X : Unit → G, Avoid X A n) :
    MIF G := by
  classical
  intro u hu
  obtain ⟨X,hX⟩ := discriminate h {u}
  exact ⟨X,hX u (Finset.mem_singleton_self _) hu⟩

end GroupBetti.MW.Mixed
