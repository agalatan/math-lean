-- codex-8e3d, #59. Research lemma on finite automata and ordinary exponent-five groups.
import Mathlib.Computability.DFA
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Order.Minimal
import Mathlib.Order.WellFoundedSet

namespace BurnsideReturns

variable {A G S : Type} [Group G]

/-- Evaluation from left to right. -/
def val (letter : A → G) (w : List A) : G := (w.map letter).prod

@[simp] theorem app (letter : A → G) (u v : List A) :
    val letter (u ++ v) = val letter u * val letter v := by
  simp [val]

/-- Every finite transition graph has a reachable state to which one can always return. -/
theorem recurrent (D : DFA A S) [Finite S] :
    ∃ p : List A, ∀ u : List A, ∃ v : List A,
      D.evalFrom (D.eval p) (u ++ v) = D.eval p := by
  let R (p : List A) := Set.range (D.evalFrom (D.eval p))
  obtain ⟨_, ⟨p, rfl⟩, h⟩ :=
    (Set.toFinite (Set.range R)).isPWO.exists_minimal (Set.range_nonempty R)
  refine ⟨p, fun u ↦ ?_⟩
  have sub : R (p ++ u) ⊆ R p := by
    rintro _ ⟨v, rfl⟩
    exact ⟨u ++ v, by simp only [DFA.eval, DFA.evalFrom_of_append]⟩
  have ret : D.eval p ∈ R (p ++ u) := h (Set.mem_range_self (p ++ u)) sub ⟨[], rfl⟩
  obtain ⟨v, hv⟩ := ret
  exact ⟨v, by simpa only [DFA.eval, DFA.evalFrom_of_append] using hv⟩

/-- Labels of loops after a prefix, conjugated back by its value. -/
def loopGroup (letter : A → G) (five : ∀ g : G, g ^ 5 = 1) (D : DFA A S)
    (p : List A) : Subgroup G where
  carrier := {g | ∃ u, D.evalFrom (D.eval p) u = D.eval p ∧
                    val letter p * val letter u * (val letter p)⁻¹ = g}
  one_mem' := ⟨[], rfl, by simp [val]⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, by rw [DFA.evalFrom_of_append, hu, hv], by rw [app]; group⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u ++ u ++ u ++ u, by simp only [DFA.evalFrom_of_append, hu], ?_⟩
    apply eq_inv_of_mul_eq_one_left
    simp only [app]
    calc
      _ = val letter p * (val letter u ^ 5) * (val letter p)⁻¹ := by
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = 1 := by rw [five, mul_one, mul_inv_cancel]

/-- A common return suffix separates distinct cosets. -/
theorem loopIndex (letter : A → G) (onto : Function.Surjective (val letter))
    (five : ∀ g : G, g ^ 5 = 1) (D : DFA A S) [Finite S] (p : List A)
    (ret : ∀ u : List A, ∃ v, D.evalFrom (D.eval p) (u ++ v) = D.eval p) :
    (loopGroup letter five D p).FiniteIndex ∧
      (loopGroup letter five D p).index ≤ Nat.card S := by
  let H := loopGroup letter five D p
  let a := val letter p
  choose spell hs using onto
  let w (x : G ⧸ H) := spell (a⁻¹ * x.out⁻¹)
  let state (x : G ⧸ H) := D.evalFrom (D.eval p) (w x)
  have inj : Function.Injective state := by
    intro x y he
    obtain ⟨v, hv⟩ := ret (w x)
    have hy : D.evalFrom (D.eval p) (w y ++ v) = D.eval p := by
      rw [DFA.evalFrom_of_append, ← show D.evalFrom (D.eval p) (w x) =
        D.evalFrom (D.eval p) (w y) from he, ← DFA.evalFrom_of_append, hv]
    have mem (z : G ⧸ H) (hz : D.evalFrom (D.eval p) (w z ++ v) = D.eval p) :
        z.out⁻¹ * val letter v * a⁻¹ ∈ H := by
      refine ⟨w z ++ v, hz, ?_⟩
      rw [app, show val letter (w z) = a⁻¹ * z.out⁻¹ from hs _]
      dsimp [a]
      group
    have hxy : x.out⁻¹ * y.out ∈ H := by
      convert H.mul_mem (mem x hv) (H.inv_mem (mem y hy)) using 1
      group
    exact (QuotientGroup.out_eq' x).symm.trans
      ((QuotientGroup.eq.mpr hxy).trans (QuotientGroup.out_eq' y))
  have : Finite (G ⧸ H) := Finite.of_injective state inj
  exact ⟨Subgroup.finiteIndex_of_finite_quotient, Nat.card_le_card_of_injective state inj⟩

/-- Accepted values contain an entire coset whenever every prefix has an accepted
extension. If the extension cancels its prefix, they contain a subgroup. -/
theorem coset (letter : A → G) (onto : Function.Surjective (val letter))
    (five : ∀ g : G, g ^ 5 = 1) (D : DFA A S) [Finite S]
    (P : G → Prop) (extend : ∀ p, ∃ t, p ++ t ∈ D.accepts ∧ P (val letter (p ++ t))) :
    ∃ (H : Subgroup G) (g : G), H.FiniteIndex ∧ H.index ≤ Nat.card S ∧ P g ∧
      ∀ h ∈ H, ∃ w ∈ D.accepts, val letter w = h * g := by
  obtain ⟨p, ret⟩ := recurrent D
  obtain ⟨t, ht, ok⟩ := extend p
  obtain ⟨fin, bound⟩ := loopIndex letter onto five D p ret
  refine ⟨loopGroup letter five D p, val letter (p ++ t), fin, bound, ok, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨p ++ u ++ t, ?_, ?_⟩
  · rw [DFA.mem_accepts] at ht ⊢
    unfold DFA.eval at ht hu ⊢
    rwa [DFA.evalFrom_of_append, DFA.evalFrom_of_append, hu, ← DFA.evalFrom_of_append]
  · simp only [app]
    group

/-- Count a literal inverse spelling as a return, without imposing inverse transitions. -/
def returns (D : DFA A S) (bar : A → A) : Prop :=
  ∀ p : List A, p ++ p.reverse.map bar ∈ D.accepts

theorem back (letter : A → G) (bar : A → A)
    (inv : ∀ a, letter (bar a) = (letter a)⁻¹) (p : List A) :
    val letter (p ++ p.reverse.map bar) = 1 := by
  have aux : val letter (p.reverse.map bar) = (val letter p)⁻¹ := by
    induction p with
    | nil => simp [val]
    | cons a p ih =>
      rw [List.reverse_cons, List.map_append, app, ih]
      simp [val, inv]
  rw [app, aux, mul_inv_cancel]

/-- Right reading on left cosets, so we multiply by the inverse on the left. -/
def readCosets (letter : A → G) (H : Subgroup G) (r : G) : DFA A (G ⧸ H) where
  start := QuotientGroup.mk 1
  step q a := (letter a)⁻¹ • q
  accept := {QuotientGroup.mk r⁻¹}

theorem reads (letter : A → G) (H : Subgroup G) (r : G) (w : List A) :
    w ∈ (readCosets letter H r).accepts ↔ val letter w * r⁻¹ ∈ H := by
  have aux (g : G) : (readCosets letter H r).evalFrom (QuotientGroup.mk g) w =
      QuotientGroup.mk ((val letter w)⁻¹ * g) := by
    induction w generalizing g with
    | nil => simp [val]
    | cons a w ih =>
      rw [DFA.evalFrom_cons]
      change (readCosets letter H r).evalFrom (QuotientGroup.mk ((letter a)⁻¹ * g)) w = _
      rw [ih]
      simp [val, mul_assoc]
  rw [DFA.mem_accepts]
  change (readCosets letter H r).evalFrom (QuotientGroup.mk 1) w = QuotientGroup.mk r⁻¹ ↔ _
  rw [aux, QuotientGroup.eq]
  simp

/-- A sharp bound on states for any property of the group value of an accepted word. -/
theorem bounded_iff (letter : A → G) (onto : Function.Surjective (val letter))
    (bar : A → A) (inv : ∀ a, letter (bar a) = (letter a)⁻¹)
    (five : ∀ g : G, g ^ 5 = 1) (P : G → Prop) (n : ℕ) :
    (∃ (T : Type) (_ : Finite T) (D : DFA A T), Nat.card T ≤ n ∧ returns D bar ∧
       ∀ w ∈ D.accepts, P (val letter w)) ↔
    ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ n ∧ ∀ g ∈ H, P g := by
  constructor
  · rintro ⟨T, finT, D, bound, ret, good⟩
    obtain ⟨H, _, fin, size, rfl, lift⟩ :=
      coset letter onto five D (· = 1)
        (fun p ↦ ⟨_, ret p, back letter bar inv p⟩)
    refine ⟨H, fin, size.trans bound, fun g hg ↦ ?_⟩
    obtain ⟨w, hw, eq⟩ := lift g hg
    simpa only [eq, mul_one] using good w hw
  · rintro ⟨H, fin, bound, good⟩
    refine ⟨G ⧸ H, inferInstance, readCosets letter H 1, bound, fun p ↦ ?_, ?_⟩
    · simp only [reads, back letter bar inv, inv_one, mul_one, H.one_mem]
    · intro w hw
      apply good
      simpa only [reads, inv_one, mul_one] using hw

/-- Specialize to a finite-index subgroup contained in every finite-index subgroup.
No normality of the loop subgroup is assumed. -/
theorem residual_iff (letter : A → G) (onto : Function.Surjective (val letter))
    (bar : A → A) (inv : ∀ a, letter (bar a) = (letter a)⁻¹)
    (five : ∀ g : G, g ^ 5 = 1) (M : Subgroup G) [M.FiniteIndex]
    (least : ∀ H : Subgroup G, H.FiniteIndex → M ≤ H) (P : G → Prop) :
    (∃ (T : Type) (_ : Finite T) (D : DFA A T), returns D bar ∧
       ∀ w ∈ D.accepts, P (val letter w)) ↔ ∀ m ∈ M, P m := by
  constructor
  · rintro ⟨T, finT, D, ret, good⟩
    obtain ⟨H, fin, _, h⟩ := (bounded_iff letter onto bar inv five P (Nat.card T)).mp
      ⟨T, finT, D, le_rfl, ret, good⟩
    exact fun m hm ↦ h m (least H fin hm)
  · intro h
    obtain ⟨T, finT, D, _, ret, good⟩ := (bounded_iff letter onto bar inv five P M.index).mpr
      ⟨M, inferInstance, le_rfl, h⟩
    exact ⟨T, finT, D, ret, good⟩

/-- Finite range on the residual is equivalent to finite range on accepted words
for a finite automaton accepting every literal backtrack. -/
theorem finiteRange_iff {Y : Type} (letter : A → G)
    (onto : Function.Surjective (val letter)) (bar : A → A)
    (inv : ∀ a, letter (bar a) = (letter a)⁻¹) (five : ∀ g : G, g ^ 5 = 1)
    (M : Subgroup G) [M.FiniteIndex] (least : ∀ H : Subgroup G, H.FiniteIndex → M ≤ H)
    (Q : G → Y) :
    (∃ (T : Type) (_ : Finite T) (D : DFA A T), returns D bar ∧
       ((Q ∘ val letter) '' {w | w ∈ D.accepts}).Finite) ↔ (Q '' (M : Set G)).Finite := by
  constructor
  · rintro ⟨T, finT, D, ret, good⟩
    have incl := (residual_iff letter onto bar inv five M least
      (fun m ↦ Q m ∈ (Q ∘ val letter) '' {w | w ∈ D.accepts})).mp
      ⟨T, finT, D, ret, fun w hw ↦ ⟨w, hw, rfl⟩⟩
    exact good.subset (Set.image_subset_iff.mpr incl)
  · intro good
    obtain ⟨T, finT, D, ret, h⟩ := (residual_iff letter onto bar inv five M least
      (fun m ↦ m ∈ M)).mpr (fun _ hm ↦ hm)
    refine ⟨T, finT, D, ret, good.subset ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, h w hw, rfl⟩

/-- It is enough to require an accepted extension of each prefix if the target
property may be tested on one arbitrary right coset of the residual. -/
theorem extension_iff (letter : A → G) (onto : Function.Surjective (val letter))
    (five : ∀ g : G, g ^ 5 = 1) (M : Subgroup G) [M.FiniteIndex]
    (least : ∀ H : Subgroup G, H.FiniteIndex → M ≤ H) (P : G → Prop) :
    (∃ (T : Type) (_ : Finite T) (D : DFA A T), (∀ p, ∃ t, p ++ t ∈ D.accepts) ∧
       ∀ w ∈ D.accepts, P (val letter w)) ↔ ∃ r : G, ∀ m ∈ M, P (m * r) := by
  constructor
  · rintro ⟨T, finT, D, ext, good⟩
    obtain ⟨H, g, fin, _, _, lift⟩ := coset letter onto five D (fun _ ↦ True) (by
      intro p
      obtain ⟨t, ht⟩ := ext p
      exact ⟨t, ht, trivial⟩)
    refine ⟨g, fun m hm ↦ ?_⟩
    obtain ⟨w, hw, he⟩ := lift m (least H fin hm)
    exact he ▸ good w hw
  · rintro ⟨r, hr⟩
    refine ⟨G ⧸ M, inferInstance, readCosets letter M r, fun p ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨t, ht⟩ := onto ((val letter p)⁻¹ * r)
      exact ⟨t, (reads letter M r _).mpr (by simp [ht])⟩
    · simpa using hr _ ((reads letter M r w).mp hw)

end BurnsideReturns

#print axioms BurnsideReturns.coset
#print axioms BurnsideReturns.bounded_iff
#print axioms BurnsideReturns.residual_iff
#print axioms BurnsideReturns.finiteRange_iff
#print axioms BurnsideReturns.extension_iff
