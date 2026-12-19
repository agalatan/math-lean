-- codex-2f29, math-lean, research on the ordinary Burnside problem
import Membership
import Fourth
import PositiveLoops

/-!
# A finite permutation criterion for infinitude

The fifth powers of bounded words fix one specified point. Only the two generators
must have fifth power one as permutations. A different finite set may be used for
each bound. We compare these actions to the actual coset action of the ordinary group.
-/

namespace Burnside5.Burnside.LocalActions
open Subgroup TwoPositions

abbrev F := FreeGroup Bool
def a : F := FreeGroup.of false
def t : F := FreeGroup.of true
def b := cj a t
def c := cj b t
def target (m : ℕ) : F := cj (testWord a t m) a

/-- All signed spellings of length at most n, interpreted in the free group. -/
def ball (n : ℕ) : Set F :=
  {w | ∃ l : List (Bool × Bool), l.length ≤ n ∧ w = FreeGroup.mk l}

theorem finite_ball (n : ℕ) : (ball n).Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (1 : F)).subset
    rintro w ⟨l, h, rfl⟩
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
    exact Set.mem_singleton _
  | succ n ih =>
    let f (i : Bool × Bool) (x : F) := FreeGroup.mk [i] * x
    apply ((Set.finite_iUnion (fun i ↦ ih.image (f i))).insert 1).subset
    rintro _ ⟨l, h, rfl⟩
    cases l with
    | nil => exact Set.mem_insert _ _
    | cons i l =>
      apply Set.mem_insert_of_mem
      exact Set.mem_iUnion.mpr ⟨i, FreeGroup.mk l, ⟨l, Nat.le_of_succ_le_succ h, rfl⟩, rfl⟩

/-- The order conditions on general words are imposed at p alone. -/
structure Test {Ω : Type} (n : ℕ) (ρ : F →* Equiv.Perm Ω) (p : Ω) : Prop where
  gen : ∀ i, ρ (FreeGroup.of i) ^ 5 = 1
  left : ρ b p = p
  right : ρ c p = p
  loops : ∀ w ∈ ball n, ρ (w ^ 5) p = p

def Witness (m n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (ρ : F →* Equiv.Perm Ω) (p : Ω), Test n ρ p ∧ ρ (target m) p ≠ p

private def fixed {Ω : Type} (ρ : F →* Equiv.Perm Ω) (p : Ω) : Subgroup F where
  carrier := {g | ρ g p = p}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ρ x p = p at hx
    change ρ y p = p at hy
    change ρ (x * y) p = p
    rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
  inv_mem' {x} hx := by
    change ρ x p = p at hx
    change ρ x⁻¹ p = p
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]

private def forced (n : ℕ) : Subgroup F :=
  ⨅ (Ω : Type) (ρ : F →* Equiv.Perm Ω) (p : Ω) (_ : Test n ρ p), fixed ρ p

private theorem forced_iff {n : ℕ} {u : F} :
    u ∈ forced n ↔ ∀ (Ω : Type) (ρ : F →* Equiv.Perm Ω) (p : Ω), Test n ρ p → ρ u p = p := by
  simp only [forced, mem_iInf]
  rfl

private theorem increasing : Monotone forced := by
  intro i j le x hx
  apply forced_iff.mpr
  intro Ω ρ p h
  have sub : ball i ⊆ ball j := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, hl.trans le, rfl⟩
  exact forced_iff.mp hx Ω ρ p ⟨h.gen, h.left, h.right, fun w hw ↦ h.loops w (sub hw)⟩

private theorem kernel_le : Free.π.ker ≤ ⨆ n, forced n := by
  have eq : Free.π.ker = Free.relations := QuotientGroup.ker_mk' _
  rw [eq, ← PositiveLoops.stages]
  apply iSup_le
  intro n
  apply (closure_le _).mpr
  rintro _ ⟨s, u, _, rfl⟩
  let v := cj (PositiveLoops.positive u) (PositiveLoops.positive s)
  have e : PositiveLoops.loop s u = v ^ 5 := by
    unfold PositiveLoops.loop v cj
    simp only [pow_succ, pow_zero, mul_assoc, mul_inv_cancel_left, one_mul]
  rw [e]
  suffices all : ∀ w : F, w ^ 5 ∈ ⨆ n, forced n from all _
  intro w
  refine Quot.inductionOn w ?_
  intro l
  exact (le_iSup forced l.length) (forced_iff.mpr
    (fun _ _ _ h ↦ h.loops _ ⟨l, le_rfl, rfl⟩))


theorem project_target (m : ℕ) :
    Free.π (target m) = cj (testWord Free.x Free.y m) Free.x := by
  simp only [target, testWord, cj, map_inv, map_mul, Engel.naturality]
  rfl

private theorem edge_le :
    (nextEdge Free.x Free.y).comap Free.π ≤ ⨆ n, forced n := by
  have e : nextEdge Free.x Free.y = (closure ({b, c} : Set F)).map Free.π := by
    rw [MonoidHom.map_closure, Set.image_pair]
    simp only [b, c, cj, map_mul, map_inv]
    rfl
  rw [e, comap_map_eq]
  refine sup_le ((closure_le _).mpr ?_) kernel_le
  apply Set.pair_subset_iff.mpr
  exact ⟨le_iSup forced 0 (forced_iff.mpr fun _ _ _ h ↦ h.left),
    le_iSup forced 0 (forced_iff.mpr fun _ _ _ h ↦ h.right)⟩

/-- If all finite radii admit witnesses then the coset really is different. -/
theorem nonmem (m : ℕ) (h : ∀ n, Witness m n) :
    cj (testWord Free.x Free.y m) Free.x ∉ nextEdge Free.x Free.y := by
  rw [← project_target]
  intro hm
  obtain ⟨n, hn⟩ := (mem_iSup_of_directed increasing.directed_le).mp (edge_le hm)
  obtain ⟨Ω, _, ρ, p, ht, moved⟩ := h n
  exact moved (forced_iff.mp hn Ω ρ p ht)


section Approximation
variable {Y : Type} (σ : F →* Equiv.Perm Y)

/-- Finitely many values of the generators determine evaluation of a given word. -/
private theorem track (w : F) (p : Y) :
    ∃ S : Set Y, S.Finite ∧ ∀ (T : Set Y) (ρ : F →* Equiv.Perm T),
      S ⊆ T → (∀ i (v : T), v.val ∈ S → (ρ (FreeGroup.of i) v).val = σ (FreeGroup.of i) v.val) →
      ∀ v : T, v.val = p → (ρ w v).val = σ w p := by
  induction w using FreeGroup.induction_on generalizing p with
  | one =>
    refine ⟨∅, Set.finite_empty, ?_⟩
    intro T ρ _ _ v hv
    simpa using hv
  | of i =>
    refine ⟨{p}, Set.finite_singleton p, ?_⟩
    intro T ρ sub e v hv
    exact (e i v hv).trans (congrArg _ hv)
  | inv_of i _ =>
    let g := σ (FreeGroup.of i)
    -- For the inverse step the preimage must be included among the sampled points.
    refine ⟨{g⁻¹ p}, Set.finite_singleton _, ?_⟩
    intro T ρ sub e v hv
    rw [map_inv, map_inv]
    have hu : g⁻¹ p ∈ T := sub (Set.mem_singleton _)
    have f := e i ⟨_, hu⟩ (Set.mem_singleton _)
    have h : ρ (FreeGroup.of i) ⟨_, hu⟩ = v := by
      apply Subtype.ext
      rw [f, hv]
      exact Equiv.apply_symm_apply g p
    exact congrArg Subtype.val (Equiv.Perm.inv_eq_iff_eq.mpr h.symm)
  | mul u v iu iv =>
    obtain ⟨S, hs, left⟩ := iu (σ v p)
    obtain ⟨U, hu, right⟩ := iv p
    refine ⟨S ∪ U, hs.union hu, ?_⟩
    intro T ρ sub he x hx
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    apply left T ρ (Set.Subset.trans Set.subset_union_left sub) (fun i y hy ↦ he i y (Or.inl hy))
    exact right T ρ (Set.Subset.trans Set.subset_union_right sub) (fun i y hy ↦ he i y (Or.inr hy)) x hx


private theorem restrictCycle (g : Equiv.Perm Y) (hg : g ^ 5 = 1) (S : Set Y)
    (hs : S.Finite) :
    ∃ U : Set Y, U.Finite ∧ S ⊆ U ∧ ∀ T : Set Y, U ⊆ T →
      ∃ f : Equiv.Perm T, f ^ 5 = 1 ∧ ∀ v : T, v.val ∈ S → (f v).val = g v.val := by
  classical
  let U := ⋃ i : Fin 5, (g ^ i.val) '' S
  have sub : S ⊆ U := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, x, hx, by simp⟩
  have stable (x : Y) (hx : x ∈ U) : g x ∈ U := by
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    by_cases h : i.val + 1 < 5
    · exact Set.mem_iUnion.mpr ⟨⟨_, h⟩, y, hy, by rw [pow_succ']; rfl⟩
    · have h' : i.val + 1 = 5 := by omega
      exact Set.mem_iUnion.mpr ⟨0, y, hy, by
        change (g ^ 0) y = (g * g ^ i.val) y
        rw [← pow_succ', h', hg, pow_zero]⟩
  refine ⟨U, Set.finite_iUnion (fun _ ↦ hs.image _), sub, ?_⟩
  intro T ht
  let f (v : T) : T := if h : v.val ∈ U then ⟨g v.val, ht (stable _ h)⟩ else v
  have act (v : T) (h : v.val ∈ U) : (f v).val = g v.val := by simp [f, h]
  have next (v : T) (h : v.val ∈ U) : (f v).val ∈ U := by rw [act v h]; exact stable _ h
  have five (v : T) : f (f (f (f (f v)))) = v := by
    by_cases h : v.val ∈ U
    · have h₁ := next v h
      have h₂ := next _ h₁
      have h₃ := next _ h₂
      have h₄ := next _ h₃
      apply Subtype.ext
      rw [act _ h₄, act _ h₃, act _ h₂, act _ h₁, act _ h]
      have eq := congrArg (fun q : Equiv.Perm Y ↦ q v.val) hg
      simpa only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using eq
    · have e : f v = v := by simp [f, h]
      simp only [e]
  let e : Equiv.Perm T := ⟨f, fun v ↦ f (f (f (f v))), five, five⟩
  refine ⟨e, ?_, fun v hv ↦ act v (sub hv)⟩
  ext v : 1
  simpa only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    using (show e (e (e (e (e v)))) = v from five v)

end Approximation


/-- Keep any finite list of word evaluations in a finite action. Completing a
partial generator cycle never changes one of the recorded generator steps. -/
theorem finite_trace {Y : Type} (σ : F →* Equiv.Perm Y)
    (ord : ∀ i, σ (FreeGroup.of i) ^ 5 = 1) (p : Y) (W : Set F) (hW : W.Finite) :
    ∃ (T : Set Y) (_ : Finite T) (ρ : F →* Equiv.Perm T) (q : T),
      q.val = p ∧ (∀ i, ρ (FreeGroup.of i) ^ 5 = 1) ∧ ∀ w ∈ W, (ρ w q).val = σ w p := by
  classical
  have := hW.to_subtype
  choose S hs agree using (fun w : W ↦ track σ w.val p)
  let A := insert p (⋃ w, S w)
  have hA : A.Finite := (Set.finite_iUnion hs).insert _
  choose U hu su restr using fun i ↦ restrictCycle (σ (FreeGroup.of i)) (ord i) A hA
  let T := ⋃ i, U i
  have ut (i) : U i ⊆ T := Set.subset_iUnion _ _
  have sub : A ⊆ T := (su false).trans (ut false)
  choose g hg act using (fun i ↦ restr i T (ut i))
  refine ⟨T, (Set.finite_iUnion hu).to_subtype, FreeGroup.lift g,
    ⟨p, sub (Set.mem_insert _ _)⟩, rfl, ?_, ?_⟩
  · intro i
    rw [FreeGroup.lift_apply_of]
    exact hg i
  · intro w hw
    have sa : S ⟨w, hw⟩ ⊆ A := (Set.subset_iUnion S _).trans (Set.subset_insert _ _)
    refine agree ⟨w, hw⟩ T _ (sa.trans sub) ?_ _ rfl
    intro i v hv
    rw [FreeGroup.lift_apply_of]
    exact act i v (sa hv)

/-- Truncate the actual coset action, preserving all the tests at once. -/
theorem witness_of_nonmem {m : ℕ}
    (hne : cj (testWord Free.x Free.y m) Free.x ∉ nextEdge Free.x Free.y)
    (n : ℕ) : Witness m n := by
  let H := nextEdge Free.x Free.y
  let Y := Free.B ⧸ H
  let p : Y := QuotientGroup.mk (1 : Free.B)
  let σ : F →* Equiv.Perm Y := (MulAction.toPermHom Free.B Y).comp Free.π
  have ord (w : F) : σ w ^ 5 = 1 := by
    change (MulAction.toPermHom Free.B Y (Free.π w)) ^ 5 = 1
    rw [← map_pow, Free.five, map_one]
  have stabilizer (w : F) : σ w p = p ↔ Free.π w ∈ H := by
    change (QuotientGroup.mk (Free.π w * 1) : Free.B ⧸ H) = QuotientGroup.mk (1 : Free.B) ↔ _
    rw [QuotientGroup.eq]
    simp
  let W := insert b (insert c (insert (target m) ((fun w : F ↦ w ^ 5) '' ball n)))
  have hW : W.Finite := ((((finite_ball n).image _).insert _).insert _).insert _
  obtain ⟨T, ft, ρ, q, eq, gen, ev⟩ := finite_trace σ (fun i ↦ ord _) p W hW
  have fix (w : F) (hw : w ∈ W) : ρ w q = q ↔ Free.π w ∈ H := by
    rw [← stabilizer, ← ev w hw, ← eq, Subtype.ext_iff]
  have ep : H = closure ({Free.π b, Free.π c} : Set Free.B) := by
    simp only [b, c, cj, map_inv, map_mul]
    rfl
  refine ⟨T, ft, ρ, q, ⟨gen, ?_, ?_, ?_⟩, ?_⟩
  · apply (fix b (by simp [W])).mpr
    rw [ep]
    exact subset_closure (by simp)
  · apply (fix c (by simp [W])).mpr
    rw [ep]
    exact subset_closure (by simp)
  · intro w hw
    have mem : w ^ 5 ∈ W := by
      exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))
    apply (fix _ mem).mpr
    rw [map_pow, Free.five]
    exact H.one_mem
  · intro hx
    have hh := (fix (target m) (by simp [W])).mp hx
    rw [project_target] at hh
    exact hne hh

theorem witness_iff_nonmem (m : ℕ) :
    (∀ n, Witness m n) ↔ cj (testWord Free.x Free.y m) Free.x ∉ nextEdge Free.x Free.y :=
  ⟨nonmem m, witness_of_nonmem⟩

/-- This version uses only standard axioms. -/
theorem infinite_iff : Infinite Free.B ↔ ∀ m : ℕ, 0 < m → ∀ n, Witness m n := by
  rw [← not_finite_iff_infinite, membership_iff]
  simp only [not_exists, not_and, witness_iff_nonmem]

/-- The single-depth equivalence also uses the existing finite-quotient rank computation. -/
theorem fourth_iff : Infinite Free.B ↔ ∀ n, Witness 4 n := by
  rw [← not_finite_iff_infinite, Fourth.finite_iff, witness_iff_nonmem]



section Size
variable {Ω : Type} [Finite Ω] (ρ : F →* Equiv.Perm Ω)

/-- Take a shortest spelling realizing the required values on a tuple.
Two equal tuples at different cuts would let us remove the intervening segment. -/
theorem short_tuple (k : ℕ) (x : Fin k → Ω) (w : F) :
    ∃ v ∈ ball (Nat.card Ω ^ k - 1), ∀ i, ρ v (x i) = ρ w (x i) := by
  classical
  let P (n : ℕ) := ∃ l : List (Bool × Bool), l.length = n ∧
    ∀ i, ρ (FreeGroup.mk l) (x i) = ρ w (x i)
  have ex : ∃ n, P n := by
    obtain ⟨l, rfl⟩ : ∃ l, FreeGroup.mk l = w := by
      exact Quot.inductionOn w (fun l ↦ ⟨l, rfl⟩)
    exact ⟨_, l, rfl, fun _ ↦ rfl⟩
  obtain ⟨l, len, vals⟩ := Nat.find_spec ex
  let path (j : Fin (l.length + 1)) (i : Fin k) := ρ (FreeGroup.mk (l.drop j.val)) (x i)
  have no_repeat (j r : Fin (l.length + 1)) (lt : j < r) (eq : path j = path r) : False := by
    let u := l.take j.val ++ l.drop r.val
    have hu : P u.length := by
      refine ⟨u, rfl, ?_⟩
      intro i
      unfold u
      rw [← FreeGroup.mul_mk, map_mul, Equiv.Perm.mul_apply]
      have h := congrFun eq i
      unfold path at h
      rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, FreeGroup.mul_mk, List.take_append_drop]
      exact vals i
    have bound := Nat.find_min' ex hu
    simp only [u, List.length_append, List.length_take, List.length_drop] at bound
    omega
  have inj : Function.Injective path := by
    intro j r eq
    rcases lt_trichotomy j r with h | h | h
    · exact (no_repeat j r h eq).elim
    · exact h
    · exact (no_repeat r j h eq.symm).elim
  have bound := Nat.card_le_card_of_injective path inj
  rw [Nat.card_fin, Nat.card_fun, Nat.card_fin] at bound
  exact ⟨_, ⟨l, by omega, rfl⟩, vals⟩

/-- A failure of the fifth-power condition at one point of a finite action has
a witness of length strictly less than the fifth power of the degree. -/
theorem short_fifth (p : Ω) (w : F) :
    ∃ v ∈ ball (Nat.card Ω ^ 5 - 1), ρ (v ^ 5) p = ρ (w ^ 5) p := by
  let x (i : Fin 5) := (ρ w ^ i.val) p
  obtain ⟨v, h, e⟩ := short_tuple ρ 5 x w
  refine ⟨v, h, ?_⟩
  rw [map_pow, map_pow]
  suffices ∀ n : ℕ, n ≤ 5 → (ρ v ^ n) p = (ρ w ^ n) p from this 5 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
    exact e ⟨n, hn⟩

/-- A finite pointed action satisfying all loops induces an exponent-five
quotient by the core of its point stabilizer. -/
theorem finite_collapse (p : Ω) (hb : ρ b p = p) (hc : ρ c p = p)
    (loops : ∀ w, ρ (w ^ 5) p = p) : ρ (target 4) p = p := by
  let H := fixed ρ p
  have kle : ρ.ker ≤ H := by
    intro w hw
    change ρ w p = p
    rw [MonoidHom.mem_ker.mp hw, Equiv.Perm.one_apply]
  have : H.FiniteIndex := finiteIndex_of_le kle
  let π := QuotientGroup.mk' H.normalCore
  have five : Five (F ⧸ H.normalCore) := by
    intro y
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective H.normalCore y
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    intro g
    change ρ (g * w ^ 5 * g⁻¹) p = p
    have e : g * w ^ 5 * g⁻¹ = (g * w * g⁻¹) ^ 5 := by
      simp only [pow_succ, pow_zero, mul_assoc, inv_mul_cancel_left, one_mul]
    rw [e, loops]
  have diff : π (target 4) = π (testWord a t 4) := by
    have comm := Fourth.commutes_of_finite five (π a) (π t)
    have nat : π (testWord a t 4) = testWord (π a) (π t) 4 := by
      simp only [testWord, Engel.naturality, cj, map_inv, map_mul]
    rw [target, cj, map_mul, map_mul, map_inv, nat]
    exact Triangle.cj_fix comm
  have sub : closure ({b, c} : Set F) ≤ H :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hb, hc⟩)
  have mem : testWord a t 4 ∈ H := sub (in_edge a t 4)
  have delta : target 4 * (testWord a t 4)⁻¹ ∈ H.normalCore := by
    rw [← QuotientGroup.ker_mk' H.normalCore, MonoidHom.mem_ker, map_mul, map_inv]
    change π (target 4) * (π (testWord a t 4))⁻¹ = 1
    rw [diff, mul_inv_cancel]
  have hm := H.mul_mem (H.normalCore_le delta) mem
  rw [inv_mul_cancel_right] at hm
  exact hm



/-- Every finite fourth-depth witness must fail on a short root outside
the tested ball. The bound depends only on its number of points. -/
theorem escape (p : Ω) (hb : ρ b p = p) (hc : ρ c p = p) (mv : ρ (target 4) p ≠ p) :
    ∃ w ∈ ball (Nat.card Ω ^ 5 - 1), ρ (w ^ 5) p ≠ p := by
  by_contra! h
  apply mv
  apply finite_collapse ρ p hb hc
  intro w
  obtain ⟨v, hv, eq⟩ := short_fifth ρ p w
  exact eq.symm.trans (h v hv)

/-- A later action testing a sufficiently large ball cannot project onto
the earlier pointed witness. Even a function respecting just that orbit
would transfer its first failing fifth power. -/
theorem no_projection (p : Ω) (hb : ρ b p = p) (hc : ρ c p = p) (mv : ρ (target 4) p ≠ p)
    {Y : Type} {σ : F →* Equiv.Perm Y} {q : Y} {n : ℕ} (ht : Test n σ q)
    (le : Nat.card Ω ^ 5 - 1 ≤ n) (f : Y → Ω) (point : f q = p) :
    ¬ ∀ w, f (σ w q) = ρ w p := by
  intro equiv
  obtain ⟨w, ⟨l, hl, hw⟩, fail⟩ := escape ρ p hb hc mv
  apply fail
  rw [← equiv, ht.loops w ⟨l, hl.trans le, hw⟩, point]

/-- Consequently finite fourth-depth witnesses have unbounded degree if
they exist at unbounded radii. -/
theorem radius_bound {p : Ω} {n : ℕ} (ht : Test n ρ p) (mv : ρ (target 4) p ≠ p) :
    n + 1 < Nat.card Ω ^ 5 := by
  have hn : ¬ Nat.card Ω ^ 5 - 1 ≤ n := fun le ↦
    no_projection ρ p ht.left ht.right mv ht le id rfl (fun _ ↦ rfl)
  omega

end Size

end Burnside5.Burnside.LocalActions
