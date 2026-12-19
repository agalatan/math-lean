-- group-betti/GroupBetti/Girth.lean
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Group

/-!
# Generating tuples of large girth from mixed-word avoidance

The group-theoretic transfer of Corollary 12 of Mixed-Words.tex.
All avoidance is about an actual element of a group. No assumption on a free
product or its normal forms is made. We prove normal form bounds directly.
-/

namespace GroupBetti.MW.Girth
variable {G H ι : Type*} [Group G] [Group H]

/-- Words on an arbitrary alphabet. True is the positive orientation. -/
def Adj (x y : ι × Bool) : Prop := x.1 ≠ y.1 ∨ x.2 = y.2

def eval (s : ι → G) : List (ι × Bool) → G
  | [] => 1
  | (i, true) :: w => s i * eval s w
  | (i, false) :: w => (s i)⁻¹ * eval s w

/-- No nonempty freely reduced relation of length at most D. -/
def GirthGT (s : ι → G) (D : ℕ) : Prop :=
  ∀ w : List (ι × Bool), w ≠ [] → w.IsChain Adj → w.length ≤ D → eval s w ≠ 1

/-- A signed occurrence of the single mixed variable, with its *preceding*
coefficient. The unit index highlights the one-variable specialization. -/
abbrev Atom (H : Type*) := H × Unit × Bool

def Linked (x y : Atom H) : Prop := y.1 ≠ 1 ∨ x.2.2 = y.2.2

def read (Y : H) (z : H) : List (Atom H) → H
  | [] => z
  | (a, _, b) :: w => a * (if b then Y else Y⁻¹) * read Y z w

/-- Single-variable mixed avoidance with an arbitrary set of coefficients.
Only individual occurrences, never powers, enter the length here. -/
def SingleAvoid (Y : H) (A : Set H) (N : ℕ) : Prop :=
  ∀ (w : List (Atom H)) (z : H), w ≠ [] → w.length ≤ N → w.IsChain Linked →
    (∀ x ∈ w, x.1 ∈ A) → z ∈ A → read Y z w ≠ 1

/-- Letter i is sent to C.s i * Y ^ C.wt i. The exceptional coefficient
1 has weight q. All other coefficients have different weights in [1,q). -/
structure Code (H ι : Type*) [Group H] (q : ℕ) where
  s : ι → H
  wt : ι → ℕ
  inj : Function.Injective s
  distinct : Function.Injective wt
  pos : ∀ i, 0 < wt i
  le : ∀ i, wt i ≤ q
  one : ∀ i, s i = 1 ↔ wt i = q

variable {q : ℕ} (C : Code H ι q)

def Code.alphabet (C : Code H ι q) : Set H := {a | a = 1 ∨ (∃ i, a = C.s i) ∨
    (∃ i, a = (C.s i)⁻¹) ∨ ∃ i j, a = (C.s i)⁻¹ * C.s j}

def Code.tuple (C : Code H ι q) (Y : H) (i : ι) := C.s i * Y ^ C.wt i

private theorem unit_mem : (1 : H) ∈ C.alphabet := Or.inl rfl
private theorem coef_mem (i : ι) : C.s i ∈ C.alphabet := Or.inr (Or.inl ⟨i,rfl⟩)
private theorem inv_mem (i : ι) : (C.s i)⁻¹ ∈ C.alphabet :=
  Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
private theorem pair_mem (i j : ι) : (C.s i)⁻¹ * C.s j ∈ C.alphabet :=
  Or.inr (Or.inr (Or.inr ⟨i,j,rfl⟩))

/-- The suffix after the first power. The first coefficient in a further
nonempty run cannot vanish. -/
private inductive Tail (Y : H) (A : Set H) : ℕ → H → Prop
  | last (a : H) (ha : a ∈ A) : Tail Y A 0 a
  | step {n : ℕ} {u : H} (a : H) (ha : a ∈ A) (ha' : a ≠ 1) (e : ℤ)
      (he : e ≠ 0) (t : Tail Y A n u) : Tail Y A (e.natAbs + n) (a * Y ^ e * u)

/-- Invariant of the first power as the output word is read right to left.
In particular, a leading positive letter of weight q has positive exponent.
A leading negative letter of smaller weight has exactly its own exponent. -/
private def Shape (i : ι) : Bool → H → ℤ → Prop
  | true, a, e => a = C.s i ∧ (C.s i = 1 → 0 < e)
  | false, a, e => a = 1 ∧ e ≤ -(C.wt i : ℤ) ∧ (C.s i ≠ 1 → e = -(C.wt i : ℤ))

private theorem merge_pos {i j : ι} {b : Bool} {e : ℤ}
    (h : Adj (i,true) (j,b)) (s : Shape C j b 1 e) :
    (C.wt i : ℤ) + e ≠ 0 ∧ (C.s i = 1 → 0 < (C.wt i : ℤ) + e) := by
  have hp := C.pos i
  have hi := C.le i
  have hj := C.le j
  cases b with
  | true =>
    have he := s.2 s.1.symm
    omega
  | false =>
    have hne : i ≠ j := by simpa [Adj] using h
    have hh := mt (C.distinct (a₁ := i) (a₂ := j)) hne
    by_cases hj1 : C.s j = 1
    · have hje := (C.one j).mp hj1
      have hh' := s.2.1
      rw [C.one]
      omega
    · have he := s.2.2 hj1
      rw [C.one]
      omega

private theorem merge_neg {i j : ι} {b : Bool} {a : H} {e : ℤ}
    (h : Adj (i,false) (j,b)) (s : Shape C j b a e)
    (hlink : (C.s i)⁻¹ * a = 1) : C.s i = 1 ∧ e < 0 := by
  have hi := inv_mul_eq_one.mp hlink
  cases b with
  | true =>
    have hne : i ≠ j := by simpa [Adj] using h
    exact False.elim (hne (C.inj (hi.trans s.1)))
  | false =>
    have he := s.2.1
    have hp := C.pos j
    exact ⟨hi.trans s.1, by omega⟩

private theorem weight {p k n : ℕ} (hp : p ≤ q) {e : ℤ}
    (hn : e.natAbs + n ≤ q * k) :
    p + (e.natAbs + n) ≤ q * (k + 1) ∧
    ((p : ℤ) + e).natAbs + n ≤ q * (k + 1) ∧
    (-(p : ℤ) + e).natAbs + n ≤ q * (k + 1) := by
  have ha := Int.natAbs_add_le (p : ℤ) e
  have hb := Int.natAbs_add_le (-(p : ℤ)) e
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem normal (Y : H) (w : List (ι × Bool)) (i : ι) (b : Bool)
    (h : ((i,b) :: w).IsChain Adj) :
    ∃ (a : H) (e : ℤ) (n : ℕ) (u : H),
      a ∈ C.alphabet ∧ e ≠ 0 ∧ Shape C i b a e ∧ Tail Y C.alphabet n u ∧
      e.natAbs + n ≤ q * ((i,b) :: w).length ∧
      eval (C.tuple Y) ((i,b) :: w) = a * Y ^ e * u := by
  induction w generalizing i b with
  | nil =>
    have hp := C.pos i
    have hl := C.le i
    cases b with
    | true =>
      refine ⟨C.s i, C.wt i, 0, 1, coef_mem C i, by omega, ⟨rfl, by intros; omega⟩,
        .last 1 (unit_mem C), ?_, ?_⟩
      · simpa only [Int.natAbs_natCast, Nat.add_zero, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.mul_one] using hl
      · simp [eval, Code.tuple]
    | false =>
      refine ⟨1, -(C.wt i : ℤ), 0, (C.s i)⁻¹, unit_mem C, by omega,
        ⟨rfl, le_rfl, fun _ => rfl⟩, .last _ (inv_mem C i), ?_, ?_⟩
      · simpa using hl
      · simp [eval, Code.tuple, mul_inv_rev]
  | cons x w ih =>
    obtain ⟨j,f⟩ := x
    obtain ⟨hij,hrest⟩ := List.isChain_cons_cons.mp h
    obtain ⟨a,e,n,u,ha,he,hs,hu,hlen,hval⟩ := ih j f hrest
    have hw := weight (C.le i) hlen
    have hp := C.pos i
    cases b with
    | true =>
      by_cases h1 : a = 1
      · subst a
        obtain ⟨hne,hpos⟩ := merge_pos C hij hs
        refine ⟨C.s i, (C.wt i : ℤ) + e, n, u, coef_mem C i, hne, ⟨rfl,hpos⟩,
          hu, hw.2.1, ?_⟩
        rw [eval, hval, Code.tuple, zpow_add, zpow_natCast]
        simp only [one_mul, mul_assoc]
      · refine ⟨C.s i, C.wt i, _, _, coef_mem C i, by omega, ⟨rfl, by intros; omega⟩,
          .step a ha h1 e he hu, ?_, ?_⟩
        · rw [Int.natAbs_natCast]
          exact hw.1
        · rw [eval, hval, Code.tuple, zpow_natCast]
    | false =>
      have hmem : (C.s i)⁻¹ * a ∈ C.alphabet := by
        cases f with
        | true =>
          rw [hs.1]
          exact pair_mem C i j
        | false =>
          rw [hs.1, mul_one]
          exact inv_mem C i
      by_cases h1 : (C.s i)⁻¹ * a = 1
      · obtain ⟨hi,hneg⟩ := merge_neg C hij hs h1
        refine ⟨1, -(C.wt i : ℤ) + e, n, u, unit_mem C, by omega,
          ⟨rfl, by omega, fun hbad => False.elim (hbad hi)⟩, hu, hw.2.2, ?_⟩
        rw [eval, hval, Code.tuple, mul_inv_rev, zpow_add, zpow_neg, zpow_natCast]
        simp only [← mul_assoc, one_mul]
        rw [mul_assoc _ (C.s i)⁻¹ a, h1, mul_one]
      · refine ⟨1, -(C.wt i : ℤ), _, _, unit_mem C, by omega,
          ⟨rfl, le_rfl, fun _ => rfl⟩, .step _ hmem h1 e he hu, ?_, ?_⟩
        · rw [Int.natAbs_neg, Int.natAbs_natCast]
          exact hw.1
        · rw [eval, hval, Code.tuple, mul_inv_rev, zpow_neg, zpow_natCast]
          simp only [one_mul, mul_assoc]

/-- A nonzero power is expanded into a homogeneous run of individual
letters. The incoming tail either ends immediately or starts with a
nonidentity coefficient. -/
private theorem prepend_run {A : Set H} (h1 : (1 : H) ∈ A)
    (Y : H) (a : H) (ha : a ∈ A) (z : H) (v : List (Atom H))
    (hv : ∀ x ∈ v, x.1 ∈ A) (hv' : ∀ x, (x :: v).IsChain Linked)
    (e : ℤ) (he : e ≠ 0) :
    ∃ w : List (Atom H), w.length = e.natAbs + v.length ∧
      w.IsChain Linked ∧ (∀ x ∈ w, x.1 ∈ A) ∧
      (a ≠ 1 → ∀ x, (x :: w).IsChain Linked) ∧
      read Y z w = a * Y ^ e * read Y z v := by
  have run (b : Bool) (n : ℕ) :
      ∃ t : List (Atom H), t.length = n + v.length ∧
        (∀ x ∈ t, x.1 ∈ A) ∧ (∀ c, ((c, (), b) :: t).IsChain Linked) ∧
        read Y z t = (if b then Y else Y⁻¹) ^ n * read Y z v := by
    induction n with
    | zero => exact ⟨v, by simp, hv, fun _ => hv' _, by simp⟩
    | succ n ih =>
      obtain ⟨t, hlen, hall, hchain, hread⟩ := ih
      refine ⟨(1, (), b) :: t, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨h1,hall⟩
      · exact fun _ => List.isChain_cons_cons.mpr ⟨Or.inr rfl, hchain _⟩
      · rw [read, hread, pow_succ', one_mul, mul_assoc]
  obtain ⟨b,hb⟩ : ∃ b : Bool, (if b then Y else Y⁻¹) ^ e.natAbs = Y ^ e := by
    cases e with
    | ofNat n => exact ⟨true, by simp⟩
    | negSucc n => exact ⟨false, by simp [zpow_negSucc, inv_pow]⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, e.natAbs = n+1 := by exact ⟨e.natAbs-1, by omega⟩
  obtain ⟨t, hlen, hall, hchain, hread⟩ := run b n
  refine ⟨(a, (), b) :: t, by simp only [List.length_cons]; omega, hchain _,
    List.forall_mem_cons.mpr ⟨ha,hall⟩, ?_, ?_⟩
  · exact fun h _ => List.isChain_cons_cons.mpr ⟨Or.inl h, hchain _⟩
  · rw [read, hread, ← hb, hn, pow_succ']
    simp only [mul_assoc]

private theorem expand_tail {A : Set H} {Y u : H} {n : ℕ} (h1 : (1 : H) ∈ A)
    (t : Tail Y A n u) :
    ∃ (z : H) (w : List (Atom H)), z ∈ A ∧ w.length = n ∧
      (∀ x ∈ w, x.1 ∈ A) ∧ (∀ x, (x :: w).IsChain Linked) ∧ read Y z w = u := by
  induction t with
  | last a ha => exact ⟨a,[],ha,rfl,by simp,by simp,rfl⟩
  | step a ha hne e he _ ih =>
    obtain ⟨z, v, hz, hlen, hall, hchain, hread⟩ := ih
    obtain ⟨w, hw, _, hA, hs, hv⟩ := prepend_run h1 Y a ha z v hall hchain e he
    exact ⟨z, w, hz, hw.trans (by rw [hlen]), hA, hs hne, hv.trans (by rw [hread])⟩

/-- Normal-form expansion with a linear bound on the number of occurrences.
In particular, no output cancellation can erase every occurrence. -/
theorem expand (Y : H) (w : List (ι × Bool)) (hne : w ≠ []) (h : w.IsChain Adj) :
    ∃ (u : List (Atom H)) (z : H), u ≠ [] ∧ u.length ≤ q * w.length ∧ u.IsChain Linked ∧
      (∀ x ∈ u, x.1 ∈ C.alphabet) ∧ z ∈ C.alphabet ∧ read Y z u = eval (C.tuple Y) w := by
  match w with
  | [] => contradiction
  | (i,b) :: w =>
    obtain ⟨a,e,n,t,ha,he,_,ht,hlen,hval⟩ := normal C Y w i b h
    obtain ⟨z, v, hz, hl, hall, hchain, hread⟩ := expand_tail (unit_mem C) ht
    obtain ⟨u, hu, huc, hA, _, hv⟩ := prepend_run (unit_mem C) Y a ha z v hall hchain e he
    refine ⟨u, z, ?_, ?_, huc, hA, hz, ?_⟩
    · intro heq
      rw [heq,List.length_nil] at hu
      omega
    · rw [hu, hl]
      exact hlen
    · rw [hv, hval, hread]

theorem girth_of_avoid (Y : H) (D : ℕ) {A : Set H}
    (hA : C.alphabet ⊆ A) (h : SingleAvoid Y A (q * D)) :
    GirthGT (C.tuple Y) D := by
  intro w hne hred hlen
  obtain ⟨u,z,hu,hbound,huc,hall,hz,hval⟩ := expand C Y w hne hred
  rw [← hval]
  exact h u z hu (hbound.trans (Nat.mul_le_mul_left q hlen)) huc (fun x hx => hA (hall x hx))
    (hA hz)

/-- No relation can vanish upstairs if its image is nontrivial. -/
theorem lift_girth (π : G →* H) {s : ι → G} {D : ℕ} (h : GirthGT (π ∘ s) D) :
    GirthGT s D := by
  intro w hne hred hlen hbad
  apply h w hne hred hlen
  have heq (u : List (ι × Bool)) : eval (π ∘ s) u = π (eval s u) := by
    induction u with
    | nil => simp [eval]
    | cons x _ ih =>
      obtain ⟨i,b⟩ := x
      cases b <;> simp only [eval, Function.comp_apply, map_mul, map_inv, ih]
  rw [heq, hbad, map_one]

variable {l : ℕ}

/-- The l+1 generators of the corollary, indexed by none and some i. -/
def shifted (s : Fin l → G) (Y : G) (q : ℕ) : Option (Fin l) → G
  | none => Y ^ q
  | some i => s i * Y ^ (i.val + 1)

/-- The only order-theoretic input is coprimality for Y itself. -/
theorem shifted_generates {s : Fin l → G} (hgen : Subgroup.closure (Set.range s) = ⊤)
    (Y : G) (hc : Nat.Coprime q (orderOf Y)) :
    Subgroup.closure (Set.range (shifted s Y q)) = ⊤ := by
  let K := Subgroup.closure (Set.range (shifted s Y q))
  have hin (i) : shifted s Y q i ∈ K := Subgroup.subset_closure (Set.mem_range_self i)
  have hy : Y ∈ K := by
    obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime hc
    exact hn ▸ K.pow_mem (show Y ^ q ∈ K from hin none) n
  apply top_unique
  rw [← hgen, Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  have hu := K.mul_mem (hin (some i)) (K.inv_mem (K.pow_mem hy (i.val + 1)))
  change s i ∈ K
  simpa only [shifted, mul_inv_cancel_right] using hu

def residues (s : Fin l → H) (h : l < q) (hne : ∀ i, s i ≠ 1)
    (hinj : Function.Injective s) : Code H (Option (Fin l)) q where
  s := fun | none => 1 | some i => s i
  wt := fun | none => q | some i => i.val+1
  inj := by
    rintro (_|i) (_|j) heq
    · rfl
    · exact (hne _ heq.symm).elim
    · exact (hne _ heq).elim
    · exact congrArg some (hinj heq)
  distinct := by
    rintro (_|i) (_|j) heq
    · rfl
    · change q = j.val + 1 at heq
      omega
    · change i.val + 1 = q at heq
      omega
    · change i.val + 1 = j.val + 1 at heq
      exact congrArg some (Fin.ext (by omega))
  pos := by
    rintro (_|i)
    · exact Nat.zero_lt_of_lt h
    · exact Nat.succ_pos _
  le := by
    rintro (_|i)
    · exact le_rfl
    · exact Nat.le_trans i.isLt h.le
  one := by
    rintro (_|i)
    · exact iff_of_true rfl rfl
    · exact iff_of_false (hne i) (show i.val+1 ≠ q by omega)

/-- The coefficients independent of Y. -/
def dictionary (s : ι → H) : Set H :=
  {a | a = 1 ∨ (∃ i, a = s i) ∨ (∃ i, a = (s i)⁻¹) ∨ ∃ i j, a = (s i)⁻¹ * s j}

theorem alphabet_subset (s : Fin l → H) (h : l < q) (hne : ∀ i, s i ≠ 1)
    (hinj : Function.Injective s) :
    (residues s h hne hinj).alphabet ⊆ dictionary s := by
  rintro x (rfl | ⟨_|i,rfl⟩ | ⟨_|i,rfl⟩ | ⟨_|i,_|j,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inl (inv_one)
  · exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
  · exact Or.inl (by simp [residues])
  · exact Or.inr (Or.inl ⟨j,by simp [residues]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i,by simp [residues]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,j,rfl⟩))

/-- The full deterministic implication, allowing the mixed avoidance condition
in *any* quotient receiving distinct nonidentity images of the generators. -/
theorem coprime_girth (π : G →* H) (s : Fin l → G)
    (hgen : Subgroup.closure (Set.range s) = ⊤)
    (hne : ∀ i, (π ∘ s) i ≠ 1) (hinj : Function.Injective (π ∘ s))
    (h : l < q) (Y : G) (hc : Nat.Coprime q (orderOf Y)) (D : ℕ)
    (havoid : SingleAvoid (π Y) (dictionary (π ∘ s)) (q * D)) :
    Subgroup.closure (Set.range (shifted s Y q)) = ⊤ ∧ GirthGT (shifted s Y q) D := by
  refine ⟨shifted_generates hgen Y hc, lift_girth π ?_⟩
  have eq : π ∘ shifted s Y q = (residues (π ∘ s) h hne hinj).tuple (π Y) := by
    funext i
    cases i <;> simp [shifted, Code.tuple, residues]
  rw [eq]
  exact girth_of_avoid _ _ _ (alphabet_subset _ _ _ _) havoid

private def caux (s : Fin l → H) : Option (Fin l) → H
  | none => 1
  | some i => s i

theorem dictionary_size (s : Fin l → H) :
    ∃ A : Finset H, (A : Set H) = dictionary s ∧ A.card ≤ (l+1)*(l+1) := by
  classical
  let f : Option (Fin l) × Option (Fin l) → H := fun x => (caux s x.1)⁻¹ * caux s x.2
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · ext a
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_|i,_|j⟩,rfl⟩
      · exact Or.inl (by simp [f,caux])
      · exact Or.inr (Or.inl ⟨j,by simp [f,caux]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i,by simp [f,caux]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i,j,rfl⟩))
    · rintro (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩)
      · exact ⟨(none,none),by simp [f,caux]⟩
      · exact ⟨(none,some i),by simp [f,caux]⟩
      · exact ⟨(some i,none),by simp [f,caux]⟩
      · exact ⟨(some i,some j),rfl⟩
  · exact Finset.card_image_le.trans (by simp)

theorem dictionary_radius {s : Fin l → H} {M : ℕ} (L : H → ℕ)
    (h1 : L 1 = 0) (hinv : ∀ a, L a⁻¹ = L a) (hmul : ∀ a b, L (a*b) ≤ L a + L b)
    (hs : ∀ i, L (s i) ≤ M) :
    ∀ a ∈ dictionary s, L a ≤ M + M := by
  rintro a (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩)
  · omega
  · exact (hs i).trans (Nat.le_add_right _ _)
  · rw [hinv]
    exact (hs i).trans (Nat.le_add_right _ _)
  · refine (hmul _ _).trans ?_
    rw [hinv]
    exact Nat.add_le_add (hs i) (hs j)

theorem shifted_radius {s : Fin l → G} {M n : ℕ} {Y : G} (L : G → ℕ)
    (h1 : L 1 = 0) (hmul : ∀ a b, L (a*b) ≤ L a + L b)
    (hs : ∀ i, L (s i) ≤ M) (hY : L Y ≤ n) (h : l < q) :
    ∀ a, L (shifted s Y q a) ≤ M + q*n := by
  have hp (k : ℕ) : L (Y^k) ≤ k*n := by
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (hmul _ _).trans (Nat.add_le_add ih hY)
  rintro (_|i)
  · exact (hp q).trans (Nat.le_add_left _ _)
  · exact (hmul _ _).trans (Nat.add_le_add (hs i)
       ((hp (i.val+1)).trans (Nat.mul_le_mul_right _ (i.isLt.trans_le h.le))))

def pair (a b : G) (i : Fin 2) := if i = 0 then a else b

def triple (a b Y : G) : Option (Fin 2) → G := shifted (pair a b) Y 3

@[simp] theorem triple_none (a b Y : G) : triple a b Y none = Y ^ 3 := rfl
@[simp] theorem triple_zero (a b Y : G) : triple a b Y (some 0) = a * Y := by
  simp [triple, shifted, pair]
@[simp] theorem triple_one (a b Y : G) : triple a b Y (some 1) = b * Y ^ 2 := by
  simp [triple, shifted, pair]

theorem triple_range (a b Y : G) :
    Set.range (triple a b Y) = {Y^3, a*Y, b*Y^2} := by
  ext x
  simp [Set.mem_range, Option.exists, Fin.exists_fin_two, eq_comm]

omit [Group G] in
theorem pair_range (a b : G) : Set.range (pair a b) = {a,b} := by
  ext x
  simp [Set.mem_range, Fin.exists_fin_two, pair, eq_comm]

/-- Concrete torsion-5 application. The finite order of Y is *not* bounded
by 5. The order can be any power of five (or divide any such power). -/
theorem torsion5_triple (π : G →* H) (a b Y : G)
    (hab : Subgroup.closure ({a,b} : Set G) = ⊤)
    (hY : ∃ n : ℕ, Y ^ (5 ^ n : ℕ) = 1)
    (ha : π a ≠ 1) (hb : π b ≠ 1) (hne : π a ≠ π b) (D : ℕ)
    (havoid : SingleAvoid (π Y) (dictionary (π ∘ pair a b)) (3*D)) :
    Subgroup.closure ({Y^3, a*Y, b*Y^2} : Set G) = ⊤ ∧ GirthGT (triple a b Y) D := by
  obtain ⟨n,hn⟩ := hY
  have hc : Nat.Coprime 3 (orderOf Y) :=
    Nat.Coprime.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hn)
      ((show Nat.Coprime 3 5 from by decide).pow_right n)
  have gen : Subgroup.closure (Set.range (pair a b)) = ⊤ := by rwa [pair_range]
  have himg : ∀ i, (π ∘ pair a b) i ≠ 1 := by
    simp [Fin.forall_fin_two, pair, ha, hb]
  have hinj : Function.Injective (π ∘ pair a b) := by
    unfold Function.Injective
    simp [Fin.forall_fin_two, pair, hne, hne.symm]
  rw [← triple_range]
  exact coprime_girth π (pair a b) gen himg hinj (by decide : 2 < 3) Y hc D havoid


end GroupBetti.MW.Girth
