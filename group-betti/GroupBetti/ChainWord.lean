-- group-betti/GroupBetti/ChainWord.lean
import GroupBetti.Chain
import GroupBetti.Girth

/-!
# From a reduced mixed equation to a closed chain

The coefficient of each signed variable is on its left. A separate trailing
coefficient allows a nonempty variable word to end at any prescribed target.
The chain uses one-based positions to leave a sentinel at each end.
-/

namespace MW

variable {G I : Type*} [Group G]

abbrev Letter (G I : Type*) := G × I × Bool

/-- Adjacent variable occurrences can be inverse only across a nonidentity
coefficient. The coefficient on the right occurrence is the one between them. -/
def Linked (u v : Letter G I) : Prop :=
  v.1 ≠ 1 ∨ u.2.1 ≠ v.2.1 ∨ u.2.2 = v.2.2

def signed (X : I → G) (l : Letter G I) : G :=
  if l.2.2 then X l.2.1 else (X l.2.1)⁻¹

def part (X : I → G) (l : Letter G I) : G := l.1 * signed X l

def read (X : I → G) (z : G) (w : List (Letter G I)) : G :=
  (w.map (part X)).prod * z

/-- Uniform avoidance up to a bound on the number of variable occurrences. -/
def Avoid (X : I → G) (A : Set G) (N : ℕ) : Prop :=
  ∀ (w : List (Letter G I)) (z : G), w ≠ [] → w.length ≤ N → w.IsChain Linked →
    (∀ x ∈ w, x.1 ∈ A) → z ∈ A → read X z w ≠ 1

private def pref (X : I → G) (w : List (Letter G I)) (i : ℕ) : G :=
  ((w.take i).map (part X)).prod

private theorem pref_next {w : List (Letter G I)} (X : I → G)
    {i : ℕ} (hi : i < w.length) :
    pref X w (i + 1) = pref X w i * w[i].1 * signed X w[i] := by
  unfold pref
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.prod_append]
  simp [part, mul_assoc]

private theorem no_adjacent_coincidence {A : Finset G} {X : I → G}
    (hne : ∀ i, X i ∉ A ∧ (X i)⁻¹ ∉ A)
    {u v : Letter G I} (h : Linked u v) (hv : v.1 ∈ A)
    (hi : u.2.1 = v.2.1) {g : G}
    (he : (g * (if u.2.2 then X u.2.1 else 1))⁻¹ *
      (g * (if v.2.2 then 1 else X v.2.1)) = v.1) : False := by
  have he' : (if u.2.2 then X v.2.1 else 1)⁻¹ *
      (if v.2.2 then 1 else X v.2.1) = v.1 := by
    simpa only [hi, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using he
  have hred : v.1 ≠ 1 ∨ u.2.2 = v.2.2 := by
    rcases h with h | h | h
    · exact .inl h
    · exact (h hi).elim
    · exact .inr h
  have ⟨hp, hm⟩ := hne v.2.1
  cases hu : u.2.2 <;> cases hw : v.2.2 <;> simp [hu, hw] at he' hred
  · exact hp (he'.symm ▸ hv)
  · exact hred he'.symm
  · exact hred he'.symm
  · exact hm (he'.symm ▸ hv)

/-- A reduced mixed relation gives the chain used in the shortening proof.
Both orientations have the same positive beginning convention. -/
theorem chain_of_relation (P : I → ℕ → G) {n : ℕ} {A : Finset G}
    (hP : ∀ i, P i 0 = 1) (hne : ∀ i, P i n ∉ A ∧ (P i n)⁻¹ ∉ A)
    {w : List (Letter G I)} {z : G} (hw : w ≠ []) (hr : w.IsChain Linked)
    (ha : ∀ x ∈ w, x.1 ∈ A) (hz : z ∈ A)
    (he : read (fun u => P u n) z w = 1) :
    Nonempty (Chain P A n w.length) := by
  let X := fun u => P u n
  let occ := fun i : ℕ => w[i-1]?.getD (w.head hw)
  let who := fun i => (occ i).2.1
  let enter := fun i => if (occ i).2.2 then 0 else n
  let leave := fun i => if (occ i).2.2 then n else 0
  let start := fun i => pref X w (i-1) * (occ i).1
  let anchor := fun i => start i * (P (who i) (enter i))⁻¹
  have occ_succ (i : ℕ) (hi : i < w.length) : occ (i+1) = w[i] := by
    simp [occ, List.getElem?_eq_getElem hi]
  have entry (i : ℕ) : anchor i * P (who i) (enter i) = start i := by
    simp [anchor]
  have exit (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ w.length) :
      anchor i * P (who i) (leave i) = pref X w i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hj : j < w.length := by omega
    rw [pref_next X hj]
    cases ht' : w[j].2.2 <;>
      simp [anchor, start, occ_succ j hj, enter, leave, who, signed, ht', hP, X]
  have gap (i : ℕ) (hi : i ≤ w.length) :
      (if i = 0 then 1 else anchor i * P (who i) (leave i))⁻¹ *
      (if i+1 = w.length+1 then 1 else anchor (i+1) * P (who (i+1)) (enter (i+1))) =
        (if i = w.length then z else (occ (i+1)).1) := by
    have H : (if i = 0 then 1 else anchor i * P (who i) (leave i)) = pref X w i := by
      split
      · subst i; simp [pref]
      · exact exit i (by omega) hi
    rw [H]
    by_cases h : i = w.length
    · subst i
      have hh : pref X w w.length * z = 1 := by simpa [pref, read, X] using he
      simp [eq_inv_of_mul_eq_one_right hh]
    · simp [h, entry, start]
  refine ⟨⟨who, anchor, enter, leave, ?_, ?_, ?_⟩⟩
  · intro i _ _
    cases h : (occ i).2.2 <;> simp [enter, leave, h]
  · intro i hi ht heq hsame
    have hlink : Linked (occ i) (occ (i+1)) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      rw [occ_succ j (by omega), occ_succ _ ht]
      exact hr.getElem j ht
    have hv : (occ (i+1)).1 ∈ A := by
      rw [occ_succ i ht]
      exact ha _ (List.getElem_mem ht)
    have ht' := gap i ht.le
    rw [ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i+1 ≠ w.length+1),
        ite_eq_right ht.ne, hsame] at ht'
    apply no_adjacent_coincidence (X:=X) hne hlink hv heq (g:=anchor (i+1))
    cases h1 : (occ i).2.2 <;> cases h2 : (occ (i+1)).2.2 <;>
      simpa only [who, enter, leave, h1, h2, Bool.false_eq_true, ite_false, ite_true,
        hP, X] using ht'
  · intro i hi
    rw [gap i hi]
    split
    · exact hz
    · rw [occ_succ i (by omega)]
      exact ha _ (List.getElem_mem (by omega))

theorem avoid_of_no_chain (P : I → ℕ → G) {n N : ℕ} {A : Finset G}
    (hP : ∀ i, P i 0 = 1) (hne : ∀ i, P i n ∉ A ∧ (P i n)⁻¹ ∉ A)
    (hno : ∀ d : ℕ, 1 ≤ d → d ≤ N → Chain P A n d → False) :
    Avoid (fun u => P u n) (↑A) N := by
  intro w z hw hlen hr ha hz he
  obtain ⟨C⟩ := chain_of_relation P hP hne hw hr ha hz he
  exact hno w.length (List.length_pos_iff.mpr hw) hlen C

theorem read_unit (Y : G) (z : G) (w : List (Girth.Atom G)) :
    read (fun _ : Unit => Y) z w = Girth.read Y z w := by
  induction w with
  | nil => simp [read, Girth.read]
  | cons l w ih =>
    rcases l with ⟨a,u,b⟩
    rw [Girth.read, ← ih]
    simp [read, part, signed, mul_assoc]

theorem Avoid.girth {A : Set G} {N : ℕ} {Y : G}
    (h : Avoid (fun _ : Unit => Y) A N) : Girth.Avoid Y A N := by
  intro w z hw hlen hr ha hz he
  refine h w z hw hlen (List.IsChain.imp ?_ hr) ha hz ?_
  · intro x y hxy
    exact hxy.imp_right Or.inr
  · exact (read_unit Y z w).trans he

theorem girthAvoid_of_no_chain (P : Unit → ℕ → G) {n N : ℕ} {A : Finset G}
    (hP : ∀ i, P i 0 = 1) (hne : ∀ i, P i n ∉ A ∧ (P i n)⁻¹ ∉ A)
    (hno : ∀ d : ℕ, 1 ≤ d → d ≤ N → Chain P A n d → False) :
    Girth.Avoid (P () n) (↑A) N := by
  apply Avoid.girth
  have h := avoid_of_no_chain P hP hne hno
  exact h

end MW
