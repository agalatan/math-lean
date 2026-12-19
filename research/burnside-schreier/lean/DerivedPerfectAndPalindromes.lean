-- gemini-6135, #120
import Burnside5.Core.CenteredProduct
import Burnside5.Core.FirstResidual
import Burnside5.Core.Single
import Burnside5.Core.Short
import Mathlib.GroupTheory.Solvable

/-!
Machine-checked Lean 4 formalization of two complementary structural results for `B(2,5)` and its
relative / twice-adjacent subgroup reductions (#120):

1. **Torsion-Free Perfect-Subgroup and Perfect-Derived Solvable Quotient Barrier
   (`map_le_derivedSeries_of_commutator_self`, `perfect_le_ker_of_isSolvable`,
   `commutator_self_normal_of_normal`, `derived_perfect_commute_of_isSolvable`,
   `derived_perfect_finite_range_card_dvd`):**
   For *any* group `G` (requiring **no** torsion, bounded-exponent, or finite-generation
   hypothesis on `G`) and any subgroup `P : Subgroup G` satisfying `⁅P, P⁆ = P`, every
   homomorphism `f : G →* S` into any solvable group `S` satisfies `P ≤ f.ker`. In particular,
   if `D : Subgroup G` is normal with perfect derived subgroup `⁅⁅D, D⁆, ⁅D, D⁆⁆ = ⁅D, D⁆`
   (as certified over `ℤ` for the 7-relator Level-1 doubling-twist and `B38` presentations),
   then `⁅D, D⁆` is normal in `G`, every solvable homomorphic image of `G` kills `⁅D, D⁆` and
   abelianizes `D`, and when `D.index ≠ 0` and `(⁅D, D⁆).relIndex D ≠ 0` its range is finite of
   cardinality dividing `(⁅D, D⁆).relIndex D * D.index`.

2. **Companion Centered Word `W₁ = [p, y⁻¹, y, p]` (`64` Cyclic / `72` Reduced Letters),
   Three-Way Finiteness Equivalence, Ambient/Internal Residual Generation, and Subgroup
   Fifth-Layer Infinitude Criterion (`W1`, `W2`, `w1Cyc_spelling`, `W1_eq_conj_w1Cyc`,
   `finite_of_W1_eq_one`, `W1_finite_mark`, `finite_pair_iff_W1`, `W1_eq_one_iff_W2_eq_one`,
   `W1_normalClosure_eq_K`, `W1_internal_normalClosure`, `lcs4_LSub_le_normalClosure_W1`,
   `K_LSub_le_normalClosure_W1`, `normalClosure_W1_le_LSub_inf_K`,
   `infinite_of_W1_pow_mul_W2_pow_not_mem_lcs4`):**
   For `p = y^(y^x)`, formalizes the companion centered word `W1 x y = Centered.D p y` alongside
   `W2 x y = [p y p, y⁻¹ p y⁻¹]`, proves its exact 64-letter cyclically reduced spelling, proves
   `Finite ⟨x, y⟩ ↔ W1 x y = 1 ↔ W2 x y = 1` in every exponent-five group, establishes ambient
   and internal single-element normal generation of `K G` by `W1 x y`, and proves on the marked
   subgroup `L = ⟨p, y⟩` that `γ_5(L) ≤ ⟨⟨W1⟩⟩_L`, `K(L) ≤ ⟨⟨W1⟩⟩_L ≤ L ⊓ K(G)`, and any
   non-membership `W1^a * W2^b ∉ γ_5(L)` forces `¬ Finite G`.

3. **Conditional Lean 4 Reduction of `B38` / Open Problem 10 to Row Relative Finite Index
   (`b38Sub`, `b38Sub_finite_of_test`, `b38_commute_and_finite_of_relIndex`,
   `b38_equation_finite_of_relIndex`):**
   Formalizes the two-generator abelian subgroup
   `b38Sub q v = ⟨q^v * q⁻¹, q * q^v * (q^(v^3))⁻¹ * q⟩` inside `Normalizer.N v q` under
   `FirstCoordinate.Test q v`, proves `Finite (b38Sub q v)` with standard axioms only, and proves
   that `(b38Sub q v).IsFiniteRelIndex (Normalizer.N v q)` (finiteness of the relative index,
   witnessed by `[D : H] ≤ 25` at `L = 3` in `code/TwistCosetProbe.cpp --b38`) forces
   `Commute q (cj q v)` (`[q_0, q_1] = 1`) and `Finite ⟨q, v⟩` (hence `Finite ⟨x, y⟩` under
   `FirstCoordinate.Equation x y`).
-/

namespace Burnside5.Burnside.DerivedPerfectAndPalindromes

open Subgroup Burnside.Residual Burnside.Fibonacci
open scoped commutatorElement

universe u v

section TorsionFreeSolvableBarrier

/-- Monotonicity and image containment of a self-commutating subgroup `⁅P, P⁆ = P` into every
term `Subgroup.derivedSeries S n` under any homomorphism `f : G →* S` (with zero torsion or
finite-generation hypotheses). -/
theorem map_le_derivedSeries_of_commutator_self {G : Type u} {S : Type v} [Group G] [Group S]
    {P : Subgroup G} (hperf : ⁅P, P⁆ = P) (f : G →* S) :
    ∀ n : ℕ, P.map f ≤ Subgroup.derivedSeries S n
  | 0 => by
    rw [Subgroup.derivedSeries_zero]
    exact le_top
  | n + 1 => by
    rw [Subgroup.derivedSeries_succ]
    calc
      P.map f = (⁅P, P⁆).map f := by rw [hperf]
      _ = ⁅P.map f, P.map f⁆ := Subgroup.map_commutator P P f
      _ ≤ ⁅Subgroup.derivedSeries S n, Subgroup.derivedSeries S n⁆ :=
        Subgroup.commutator_mono (map_le_derivedSeries_of_commutator_self hperf f n)
          (map_le_derivedSeries_of_commutator_self hperf f n)

/-- **Torsion-Free Perfect-Subgroup Solvable Barrier:** If `P : Subgroup G` satisfies `⁅P, P⁆ = P`,
then every homomorphism `f : G →* S` into any solvable group `S` satisfies `P ≤ f.ker`. -/
theorem perfect_le_ker_of_isSolvable {G : Type u} {S : Type v} [Group G] [Group S]
    [Group.IsSolvable S] {P : Subgroup G} (hperf : ⁅P, P⁆ = P) (f : G →* S) :
    P ≤ f.ker := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable S›.solvable
  have hmap : P.map f ≤ ⊥ := hn ▸ map_le_derivedSeries_of_commutator_self hperf f n
  rwa [le_bot_iff, Subgroup.map_eq_bot_iff] at hmap

/-- Equivalence between `Group.IsPerfect P` (as a coerced group type) and `⁅P, P⁆ = P` inside `G`.
-/
theorem isPerfect_iff_commutator_self {G : Type u} [Group G] (P : Subgroup G) :
    Group.IsPerfect P ↔ ⁅P, P⁆ = P := by
  constructor
  · intro hP
    rcases hP with ⟨htop⟩
    change (⁅(⊤ : Subgroup P), ⊤⁆ : Subgroup P) = ⊤ at htop
    apply le_antisymm (Subgroup.commutator_le_self P)
    intro x hx
    have hmem : (⟨x, hx⟩ : P) ∈ (⁅(⊤ : Subgroup P), ⊤⁆ : Subgroup P) := by
      rw [htop]
      exact mem_top _
    have himg : x ∈ (⁅(⊤ : Subgroup P), ⊤⁆ : Subgroup P).map P.subtype :=
      Subgroup.mem_map_of_mem P.subtype hmem
    rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype] at himg
    exact himg
  · intro hself
    refine ⟨top_unique fun x _ ↦ ?_⟩
    have hx : x.val ∈ ⁅P, P⁆ := hself.symm ▸ x.property
    have hrange : ⁅P, P⁆ = (⁅(⊤ : Subgroup P), ⊤⁆ : Subgroup P).map P.subtype := by
      rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
    rw [hrange] at hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    have heq : y = x := Subtype.ext hyx
    exact heq ▸ hy

/-- Corollary of `perfect_le_ker_of_isSolvable` phrased with `[Group.IsPerfect P]`. -/
theorem isPerfect_le_ker_of_isSolvable {G : Type u} {S : Type v} [Group G] [Group S]
    [Group.IsSolvable S] (P : Subgroup G) [Group.IsPerfect P] (f : G →* S) :
    P ≤ f.ker :=
  perfect_le_ker_of_isSolvable ((isPerfect_iff_commutator_self P).mp inferInstance) f

/-- If `D : Subgroup G` is normal in `G`, then its derived subgroup `⁅D, D⁆` is also normal in `G`.
-/
theorem commutator_self_normal_of_normal {G : Type u} [Group G] (D : Subgroup G) [D.Normal] :
    (⁅D, D⁆).Normal := by
  let φ : G →* MulAut G := MulAut.conj
  refine ⟨fun x hx g ↦ ?_⟩
  have hD : D.map (φ g).toMonoidHom = D := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ‹D.Normal›.conj_mem z hz g
    · intro hy
      refine ⟨g⁻¹ * y * g, ?_, ?_⟩
      · simpa using ‹D.Normal›.conj_mem y hy g⁻¹
      · change g * (g⁻¹ * y * g) * g⁻¹ = y
        group
  have hcomm : (⁅D, D⁆).map (φ g).toMonoidHom = ⁅D, D⁆ := by
    rw [Subgroup.map_commutator, hD]
  rw [← hcomm]
  exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩

/-- **Derived-Perfect Abelianization in Solvable Images:** If `D ≤ G` satisfies
`⁅⁅D, D⁆, ⁅D, D⁆⁆ = ⁅D, D⁆`, then every homomorphism `f : G →* S` into any solvable group `S`
kills `⁅D, D⁆` and maps all elements of `D` to commuting elements of `S`. -/
theorem derived_perfect_commute_of_isSolvable {G : Type u} {S : Type v} [Group G] [Group S]
    [Group.IsSolvable S] {D : Subgroup G} (hperf : ⁅⁅D, D⁆, ⁅D, D⁆⁆ = ⁅D, D⁆) (f : G →* S) :
    ⁅D, D⁆ ≤ f.ker ∧ ∀ a ∈ D, ∀ b ∈ D, Commute (f a) (f b) := by
  have hker : ⁅D, D⁆ ≤ f.ker := perfect_le_ker_of_isSolvable hperf f
  refine ⟨hker, fun a ha b hb ↦ ?_⟩
  have hmem : ⁅a, b⁆ ∈ f.ker := hker (commutator_mem_commutator ha hb)
  have hone : f ⁅a, b⁆ = 1 := MonoidHom.mem_ker.mp hmem
  have hexp : f a * f b * (f a)⁻¹ * (f b)⁻¹ = 1 := by
    simpa [commutatorElement_def, map_mul, map_inv, mul_assoc] using hone
  rw [commute_iff_eq]
  calc
    f a * f b = f a * f b * (f a)⁻¹ * (f b)⁻¹ * (f b * f a) := by group
    _ = 1 * (f b * f a) := by rw [hexp]
    _ = f b * f a := one_mul _

/-- **Finite-Index Solvable Quotient Bound Without Torsion:** If `D ◁ G` has finite index in `G`,
its abelianization index `(⁅D, D⁆).relIndex D` is finite (`≠ 0`), and `⁅⁅D, D⁆, ⁅D, D⁆⁆ = ⁅D, D⁆`,
then every homomorphism `f : G →* S` into any solvable group `S` has finite range of cardinality
dividing `(⁅D, D⁆).relIndex D * D.index` (for example `625 * 5 = 3125` on the 7-relator Level-1
doubling-twist and `B38` presentations). -/
theorem derived_perfect_finite_range_card_dvd {G : Type u} {S : Type v} [Group G] [Group S]
    [Group.IsSolvable S] (D : Subgroup G) [D.Normal] [D.FiniteIndex]
    (hrel : (⁅D, D⁆).relIndex D ≠ 0) (hperf : ⁅⁅D, D⁆, ⁅D, D⁆⁆ = ⁅D, D⁆) (f : G →* S) :
    Finite f.range ∧ Nat.card f.range ∣ (⁅D, D⁆).relIndex D * D.index := by
  have hnorm : (⁅D, D⁆).Normal := commutator_self_normal_of_normal D
  have hle : ⁅D, D⁆ ≤ D := Subgroup.commutator_le_self D
  have hidx_eq : (⁅D, D⁆).relIndex D * D.index = (⁅D, D⁆).index :=
    Subgroup.relIndex_mul_index hle
  have hfi : (⁅D, D⁆).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, ← hidx_eq]
    exact mul_ne_zero hrel ‹D.FiniteIndex›.index_ne_zero
  have hker : ⁅D, D⁆ ≤ f.ker := perfect_le_ker_of_isSolvable hperf f
  have hker_fi : f.ker.FiniteIndex := Subgroup.finiteIndex_of_le hker
  let e : G ⧸ f.ker ≃* f.range := QuotientGroup.quotientKerEquivRange f
  have hfinQ : Finite (G ⧸ f.ker) := Subgroup.finiteIndex_iff_finite_quotient.mp hker_fi
  have hfinR : Finite f.range := Finite.of_equiv (G ⧸ f.ker) e.toEquiv
  refine ⟨hfinR, ?_⟩
  rw [hidx_eq, ← Nat.card_congr e.toEquiv, ← f.ker.index_eq_card,
      ← Subgroup.relIndex_mul_index hker]
  exact dvd_mul_left f.ker.index ((⁅D, D⁆).relIndex f.ker)

end TorsionFreeSolvableBarrier

section CompanionCenteredAndPalindromes

/-- Twice-adjacent marked element `p = y^(y^x)`. -/
def pMark {G : Type*} [Group G] (x y : G) : G := cj y (cj y x)

/-- First `S29` normal generator `W₁(x, y) = [p, y⁻¹, y, p] = Centered.D p y` (`p = y^(y^x)`). -/
def W1 {G : Type*} [Group G] (x y : G) : G := Centered.D (pMark x y) y

/-- Second `S28`–`S29` palindrome commutator `W₂(x, y) = [p y p, y⁻¹ p y⁻¹]` (`p = y^(y^x)`). -/
def W2 {G : Type*} [Group G] (x y : G) : G :=
  cm (pMark x y * y * pMark x y) (y⁻¹ * pMark x y * y⁻¹)

/-- Marked twice-adjacent subgroup `L = ⟨p, y⟩ = ⟨y^(y^x), y⟩ ≤ G`. -/
def LSub {G : Type*} [Group G] (x y : G) : Subgroup G :=
  Subgroup.closure ({pMark x y, y} : Set G)

/-- Cyclically reduced 64-letter spelling of `W₁(x, y)`. -/
def w1CycLetters : String :=
  "XyxYXYxyXyxyXYxYXyxyXYxyXyxYXYxYXyxyXYxYXyxYXYxyXyxYXYxYXyxyXYxy"

/-- Word in `G` evaluated from the 64-letter cyclically reduced string `w1CycLetters`. -/
def w1CycWord {G : Type*} [Group G] (x y : G) : G :=
  (w1CycLetters.toList.map (Short.letter x y)).prod

theorem w1Cyc_spelling :
    w1CycLetters.toList.length = 64 ∧
      Short.valid (w1CycLetters.toList ++ w1CycLetters.toList) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- Exact free-group conjugation identity `W₁(x, y) = (w1CycWord x y)^(y x⁻¹ y x)` (with no
exponent hypothesis). -/
theorem W1_eq_conj_w1Cyc {G : Type*} [Group G] (x y : G) :
    W1 x y = cj (w1CycWord x y) (y * x⁻¹ * y * x) := by
  have he : w1CycWord x y = List.prod
    [x⁻¹, y, x, y⁻¹, x⁻¹, y⁻¹, x, y, x⁻¹, y, x, y, x⁻¹, y⁻¹, x, y⁻¹,
     x⁻¹, y, x, y, x⁻¹, y⁻¹, x, y, x⁻¹, y, x, y⁻¹, x⁻¹, y⁻¹, x, y⁻¹,
     x⁻¹, y, x, y, x⁻¹, y⁻¹, x, y⁻¹, x⁻¹, y, x, y⁻¹, x⁻¹, y⁻¹, x, y,
     x⁻¹, y, x, y⁻¹, x⁻¹, y⁻¹, x, y⁻¹, x⁻¹, y, x, y, x⁻¹, y⁻¹, x, y] := by rfl
  rw [he]
  simp only [W1, Centered.D, pMark, cm, cj, List.prod_cons, List.prod_nil,
    mul_inv_rev, inv_inv, mul_one, mul_assoc]
  group

theorem map_W1 {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (W1 x y) = W1 (f x) (f y) := by
  simp only [W1, Centered.D, pMark, cm, cj, map_mul, map_inv]

theorem map_W2 {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (W2 x y) = W2 (f x) (f y) := by
  simp only [W2, pMark, cm, cj, map_mul, map_inv]

/-- If `W₁(x, y) = 1` in a group `G` of exponent dividing five, then `L = ⟨p, y⟩` has nilpotency
class at most four (`L.lowerCentralSeries 4 = ⊥`) and is finite. -/
theorem finite_LSub_of_W1_eq_one {G : Type*} [Group G] (five : Five G) (x y : G)
    (hw1 : W1 x y = 1) :
    (LSub x y).lowerCentralSeries 4 = ⊥ ∧ Finite (LSub x y) := by
  let L := LSub x y
  let pL : L := ⟨pMark x y, subset_closure (by simp)⟩
  let yL : L := ⟨y, subset_closure (by simp)⟩
  have hgen : closure ({pL, yL} : Set L) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
    rfl
  have hfiveL : Five L := fun z ↦ Subtype.ext (five z.val)
  have hDL : Centered.D pL yL = 1 := by
    apply Subtype.ext
    simpa [W1, Centered.D, cm, cj] using hw1
  have hlcsL : (⊤ : Subgroup L).lowerCentralSeries 4 = ⊥ :=
    Centered.class_four hfiveL hgen hDL
  have hlcsG : L.lowerCentralSeries 4 = ⊥ := by
    have e := congrArg (Subgroup.map L.subtype) hlcsL
    rwa [map_lowerCentralSeries, Subgroup.map_top, range_subtype, Subgroup.map_bot] at e
  have : Group.FG L := Group.fg_iff.mpr ⟨_, hgen, by simp⟩
  have hfi := PC.lower_finite_index hfiveL 4
  rw [hlcsL] at hfi
  have hfinL : Finite L := (finite_iff_finite_and_finiteIndex (⊥ : Subgroup L)).mpr
    ⟨inferInstance, hfi⟩
  exact ⟨hlcsG, hfinL⟩

/-- Sufficient finiteness direction for `W₁`: in any group `G` of exponent dividing five,
`W₁(x, y) = 1` implies `Finite ⟨x, y⟩` (via `Centered.class_four` and twice `Single.adjacent`,
using standard Lean axioms only). -/
theorem finite_of_W1_eq_one {G : Type*} [Group G] (five : Five G) (x y : G)
    (hw1 : W1 x y = 1) : Finite (closure ({x, y} : Set G)) := by
  rw [Set.pair_comm]
  apply (Single.adjacent five y x).mp
  apply (Single.adjacent five y (cj y x)).mp
  rw [Set.pair_comm]
  exact (finite_LSub_of_W1_eq_one five x y hw1).2

open PC in
private def pPC : W := [2, 5, 5, 5, 5]

open PC in
private def c1PC : W :=
  [8, 14, 14, 14, 14, 17, 17, 17, 18, 18, 18, 18, 20, 20, 20, 21, 24, 24, 24, 24, 25, 25,
   26, 26, 26, 27, 27, 28, 28, 29, 30, 31, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34]

open PC in
private def c2PC : W :=
  [14, 17, 17, 18, 20, 20, 21, 21, 21, 21, 22, 24, 25, 25, 25, 26, 26, 26, 26, 28, 28, 28, 28,
   29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 33, 33, 34, 34, 34, 34]

open PC in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem W1_pc_checks :
    entry 2 1 = [3] ∧
    entry 3 2 = [5] ∧
    pcMul pPC [5] = [2] ∧
    pcMul pPC (pcMul c1PC [2]) = pcMul [2] pPC ∧
    pcMul [2] (pcMul c1PC c2PC) = pcMul c1PC [2] ∧
    pcMul c2PC pPC = pcMul pPC c2PC := by
  decide +kernel

/-- Exact evaluation of `W₁` on any marked power-commutator presentation of `R(2,5)`. -/
theorem W1_finite_mark {G : Type*} [Group G] (five : Five G) {g : ℕ → G}
    (m : PC.Matches g PC.entry) : W1 (g 1) (g 2) = 1 := by
  obtain ⟨h21, h32, hp5, hc1_eq, hc2_eq, hc3_eq⟩ := W1_pc_checks
  have m21 := m 2 1 (by decide)
  have m32 := m 3 2 (by decide)
  rw [h21, PC.vcons, show PC.value g [] = 1 from rfl, mul_one] at m21
  rw [h32, PC.vcons, show PC.value g [] = 1 from rfl, mul_one] at m32
  have hp_eq : pMark (g 1) (g 2) = PC.value g pPC := by
    have hv := congrArg (PC.value g) hp5
    rw [PC.pcMul_ok five m, PC.vcons, PC.vcons, show PC.value g [] = 1 from rfl,
      mul_one, mul_one] at hv
    have hp_raw : pMark (g 1) (g 2) = g 2 * (g 5)⁻¹ := by
      unfold pMark
      have hc1 : cj (g 2) (g 1) = g 2 * g 3 := by
        rw [← m21, cm, mul_inv_cancel_left]
      rw [hc1]
      have hc2 : cj (g 2) (g 2 * g 3) = g 2 * (g 5)⁻¹ := by
        have h3 : g 3 * g 2 = g 2 * g 3 * g 5 := by
          simp only [cm, cj] at m32
          rw [← m32]
          group
        unfold cj
        calc
          (g 2 * g 3)⁻¹ * g 2 * (g 2 * g 3) = (g 3)⁻¹ * (g 2 * g 3) := by group
          _ = (g 3)⁻¹ * ((g 3 * g 2) * (g 5)⁻¹) := by
            rw [h3]
            group
          _ = g 2 * (g 5)⁻¹ := by group
      exact hc2
    rw [hp_raw]
    apply mul_right_cancel (b := g 5)
    simpa [mul_assoc] using hv.symm
  have hy1 : PC.value g [2] = g 2 := by
    simp [PC.vcons, show PC.value g [] = 1 from rfl]
  let p := pMark (g 1) (g 2)
  let y := g 2
  have ev1 : p * (PC.value g c1PC * y) = y * p := by
    have e := congrArg (PC.value g) hc1_eq
    rwa [PC.pcMul_ok five m, PC.pcMul_ok five m, PC.pcMul_ok five m, hy1, ← hp_eq] at e
  have hc1_val : cm p y⁻¹ = PC.value g c1PC := by
    unfold cm cj
    calc
      p⁻¹ * ((y⁻¹)⁻¹ * p * y⁻¹) = p⁻¹ * (y * p) * y⁻¹ := by group
      _ = p⁻¹ * (p * (PC.value g c1PC * y)) * y⁻¹ := by rw [← ev1]
      _ = PC.value g c1PC := by group
  have ev2 : y * (PC.value g c1PC * PC.value g c2PC) = PC.value g c1PC * y := by
    have e := congrArg (PC.value g) hc2_eq
    rwa [PC.pcMul_ok five m, PC.pcMul_ok five m, PC.pcMul_ok five m, hy1] at e
  have hc2_val : cm (cm p y⁻¹) y = PC.value g c2PC := by
    rw [hc1_val]
    unfold cm cj
    calc
      (PC.value g c1PC)⁻¹ * (y⁻¹ * PC.value g c1PC * y)
          = (PC.value g c1PC)⁻¹ * y⁻¹ * (PC.value g c1PC * y) := by group
      _ = (PC.value g c1PC)⁻¹ * y⁻¹ * (y * (PC.value g c1PC * PC.value g c2PC)) := by rw [← ev2]
      _ = PC.value g c2PC := by group
  have ev3 : PC.value g c2PC * p = p * PC.value g c2PC := by
    have e := congrArg (PC.value g) hc3_eq
    rwa [PC.pcMul_ok five m, PC.pcMul_ok five m, ← hp_eq] at e
  unfold W1 Centered.D
  change cm (cm (cm p y⁻¹) y) p = 1
  rw [hc2_val]
  exact Triangle.cm_one_iff.mpr ev3

/-- **Exact Pair Finiteness Equivalence for `W₁`:** In any group `H` of exponent dividing five,
`⟨x, y⟩` is finite if and only if `W₁(x, y) = 1`. -/
theorem finite_pair_iff_W1 {H : Type} [Group H] (five : Five H) (x y : H) :
    Finite (closure ({x, y} : Set H)) ↔ W1 x y = 1 := by
  constructor
  · intro hfin
    let L := closure ({x, y} : Set H)
    let xL : L := ⟨x, subset_closure (by simp)⟩
    let yL : L := ⟨y, subset_closure (by simp)⟩
    have hfiveL : Five L := fun z ↦ Subtype.ext (five z.val)
    obtain ⟨g, hx, hy, _, _, hm⟩ := PC.Good.of_finite PC.step L hfiveL xL yL
    have hwL : W1 xL yL = 1 := by
      rw [← hx, ← hy]
      exact W1_finite_mark hfiveL hm
    have he := congrArg L.subtype hwL
    rwa [map_W1, map_one] at he
  · exact finite_of_W1_eq_one five x y

/-- Proof that `W₂(x, y) = 1` implies `Finite ⟨x, y⟩` (matching `SixRow.finite_of_test` with
standard Lean axioms only). -/
theorem finite_of_W2_eq_one {G : Type*} [Group G] (five : Five G) (x y : G)
    (hw2 : W2 x y = 1) : Finite (closure ({x, y} : Set G)) := by
  let p := pMark x y
  let s := y⁻¹ * p * y⁻¹
  have hcenter : p * y * p = cj s y⁻¹ * cj s y := by
    have hy3 : y ^ 3 = (y ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact five y)
    calc
      p * y * p = y * s * y ^ 3 * s * y := by unfold s; group
      _ = cj s y⁻¹ * cj s y := by rw [hy3]; unfold cj; group
  have hcomm : Commute (p * y * p) s := Triangle.cm_one_iff.mp hw2
  rw [hcenter] at hcomm
  have hy4 : y ^ 4 = y⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, fourth five]
  have hfin_sy : Finite (closure ({s, y} : Set G)) := by
    apply Fibonacci.finite_of_centered_product five
    rw [hy4]
    exact hcomm.symm
  have hle : LSub x y ≤ closure ({s, y} : Set G) := by
    refine (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨?_, subset_closure (by simp)⟩)
    have hs : s ∈ closure ({s, y} : Set G) := subset_closure (by simp)
    have hy : y ∈ closure ({s, y} : Set G) := subset_closure (by simp)
    have hp : p = y * s * y := by unfold s; group
    change p ∈ closure ({s, y} : Set G)
    rw [hp]
    exact mul_mem (mul_mem hy hs) hy
  have hfinL : Finite (LSub x y) := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  rw [Set.pair_comm]
  apply (Single.adjacent five y x).mp
  apply (Single.adjacent five y (cj y x)).mp
  rw [Set.pair_comm]
  exact hfinL

open PC in
private def w0PC : W := [2, 5]

open PC in
private def shiftPC (w : W) : W := (pcMul w [2]).drop 1

open PC in
private def w1PC : W := shiftPC w0PC

open PC in
private def w2PC : W := shiftPC w1PC

open PC in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
private theorem W2_pc_check :
    pcMul w0PC [2] = 2 :: w1PC ∧
    pcMul w1PC [2] = 2 :: w2PC ∧
    pcMul w1PC (pcMul w2PC w0PC) = pcMul (pcMul w2PC w0PC) w1PC := by
  decide +kernel

/-- Exact evaluation of `W₂` on any marked power-commutator presentation of `R(2,5)`. -/
theorem W2_finite_mark {G : Type*} [Group G] (five : Five G) {g : ℕ → G}
    (m : PC.Matches g PC.entry) : W2 (g 1) (g 2) = 1 := by
  obtain ⟨h21, h32, _, _, _, _⟩ := W1_pc_checks
  obtain ⟨ha, hb, hd2⟩ := W2_pc_check
  have m21 := m 2 1 (by decide)
  have m32 := m 3 2 (by decide)
  rw [h21, PC.vcons, show PC.value g [] = 1 from rfl, mul_one] at m21
  rw [h32, PC.vcons, show PC.value g [] = 1 from rfl, mul_one] at m32
  have move (v w : PC.W) (e : PC.pcMul v [2] = 2 :: w) :
      PC.value g w = cj (PC.value g v) (g 2) := by
    have h := congrArg (PC.value g) e
    rw [PC.pcMul_ok five m, PC.vcons, PC.vcons, show PC.value g [] = 1 from rfl, mul_one] at h
    unfold cj
    rw [mul_assoc, h, inv_mul_cancel_left]
  let u := PC.value g w0PC
  let y := g 2
  let p := pMark (g 1) y
  have hcomm_u : Commute (cj u y) (cj (cj u y) y * u) := by
    have e := congrArg (PC.value g) hd2
    rw [PC.pcMul_ok five m, PC.pcMul_ok five m, PC.pcMul_ok five m, PC.pcMul_ok five m,
      move _ _ hb, move _ _ ha] at e
    exact e
  have hs_u : y⁻¹ * p * y⁻¹ = u⁻¹ := by
    have hc1 : cj y (g 1) = y * g 3 := by
      rw [← m21, cm, mul_inv_cancel_left]
    have h3 : g 3 * y = y * g 3 * g 5 := by
      simp only [y, cm, cj] at m32 ⊢
      rw [← m32]
      group
    have hp_raw : p = y * (g 5)⁻¹ := by
      change cj y (cj y (g 1)) = y * (g 5)⁻¹
      rw [hc1]
      unfold cj
      calc
        (y * g 3)⁻¹ * y * (y * g 3) = (g 3)⁻¹ * ((g 3 * y) * (g 5)⁻¹) := by rw [h3]; group
        _ = y * (g 5)⁻¹ := by group
    have hu_raw : u = y * g 5 := by
      simp [u, w0PC, y, PC.vcons, show PC.value g [] = 1 from rfl]
    rw [hp_raw, hu_raw]
    group
  have hcenter : p * y * p = cj (y⁻¹ * p * y⁻¹) y⁻¹ * cj (y⁻¹ * p * y⁻¹) y := by
    have hy3 : y ^ 3 = (y ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact five y)
    calc
      p * y * p = y * (y⁻¹ * p * y⁻¹) * y ^ 3 * (y⁻¹ * p * y⁻¹) * y := by group
      _ = cj (y⁻¹ * p * y⁻¹) y⁻¹ * cj (y⁻¹ * p * y⁻¹) y := by rw [hy3]; unfold cj; group
  apply Triangle.cm_one_iff.mpr
  rw [hcenter, hs_u]
  have e := congrArg (fun t ↦ y * t * y⁻¹) hcomm_u.inv_left.inv_right.symm.eq
  change _ * _ = _ * _
  simp only [cj, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel,
    mul_one] at e ⊢
  exact e

/-- **Three-Way Equivalence (`Finite ⟨x, y⟩ ↔ W₁ = 1 ↔ W₂ = 1`):** In any group `H` of exponent
dividing five, `W₁(x, y) = 1` and `W₂(x, y) = 1` are each equivalent to `Finite ⟨x, y⟩`. -/
theorem W1_eq_one_iff_W2_eq_one {H : Type} [Group H] (five : Five H) (x y : H) :
    W1 x y = 1 ↔ W2 x y = 1 := by
  rw [← finite_pair_iff_W1 five x y]
  constructor
  · intro hfin
    let L := closure ({x, y} : Set H)
    let xL : L := ⟨x, subset_closure (by simp)⟩
    let yL : L := ⟨y, subset_closure (by simp)⟩
    have hfiveL : Five L := fun z ↦ Subtype.ext (five z.val)
    obtain ⟨g, hx, hy, _, _, hm⟩ := PC.Good.of_finite PC.step L hfiveL xL yL
    have hwL : W2 xL yL = 1 := by
      rw [← hx, ← hy]
      exact W2_finite_mark hfiveL hm
    have he := congrArg L.subtype hwL
    rwa [map_W2, map_one] at he
  · exact finite_of_W2_eq_one five x y

/-- Membership of `W₁(x, y)` and `W₂(x, y)` in the finite residual `K G` of any group `G` of
exponent dividing five. -/
theorem W1_and_W2_mem_K {G : Type} [Group G] (five : Five G) (x y : G) :
    W1 x y ∈ K G ∧ W2 x y ∈ K G := by
  have hboth (N : Subgroup G) [N.Normal] [N.FiniteIndex] : W1 x y ∈ N ∧ W2 x y ∈ N := by
    let q := QuotientGroup.mk' N
    have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective N
    have hfinQ : Finite (G ⧸ N) := finiteIndex_iff_finite_quotient.mp inferInstance
    have hfiveQ : Five (G ⧸ N) := five_of_surjective five q hsurj
    have hcl : Finite (closure ({q x, q y} : Set (G ⧸ N))) := Subtype.finite
    have hw1 : W1 (q x) (q y) = 1 := (finite_pair_iff_W1 hfiveQ (q x) (q y)).mp hcl
    have hw2 : W2 (q x) (q y) = 1 := (W1_eq_one_iff_W2_eq_one hfiveQ (q x) (q y)).mp hw1
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff]
    change q (W1 x y) = 1 ∧ q (W2 x y) = 1
    rw [map_W1, map_W2]
    exact ⟨hw1, hw2⟩
  exact ⟨mem_K_iff_normal.mpr (fun N _ _ ↦ (hboth N).1),
         mem_K_iff_normal.mpr (fun N _ _ ↦ (hboth N).2)⟩

/-- Finite quotient of `G = ⟨x, y⟩` of exponent dividing five after killing `W₁(x, y)`. -/
theorem finite_quotient_W1 {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure ({W1 x y} : Set G)) := by
  let N := normalClosure ({W1 x y} : Set G)
  let q := QuotientGroup.mk' N
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hfiveQ : Five (G ⧸ N) := five_of_surjective five q hsurj
  have hgenQ : closure ({q x, q y} : Set (G ⧸ N)) = ⊤ :=
    generated_of_surjective gen q hsurj
  have hw1Q : W1 (q x) (q y) = 1 := by
    rw [← map_W1]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have hcl : Finite (closure ({q x, q y} : Set (G ⧸ N))) :=
    finite_of_W1_eq_one hfiveQ (q x) (q y) hw1Q
  rw [hgenQ] at hcl
  exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

/-- Ambient single-element normal generation `⟨⟨W₁(x, y)⟩⟩_G = K(G)`. -/
theorem W1_normalClosure_eq_K {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) :
    normalClosure ({W1 x y} : Set G) = K G := by
  have : (normalClosure ({W1 x y} : Set G)).FiniteIndex :=
    finiteIndex_iff_finite_quotient.mpr (finite_quotient_W1 five gen)
  exact le_antisymm
    (normalClosure_le_normal (Set.singleton_subset_iff.mpr (W1_and_W2_mem_K five x y).1))
    (K_le _)

/-- Internal single-element normal generation `⟨⟨W₁(x, y)⟩⟩_{K(G)} = ⊤` inside `K(G)`. -/
theorem W1_internal_normalClosure {G : Type} [Group G] (five : Five G) {x y : G}
    (gen : closure ({x, y} : Set G) = ⊤) :
    normalClosure ({⟨W1 x y, (W1_and_W2_mem_K five x y).1⟩} : Set (K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_, gen, by simp⟩
  have : (K G).FiniteIndex := (PC.residual_bound_of_step PC.step five gen).1
  exact (JI.single_relation five _).mp (finite_quotient_W1 five gen)

/-- Membership of `W₁(x, y)` and `W₂(x, y)` in the twice-adjacent subgroup `L = ⟨p, y⟩`. -/
theorem W1_and_W2_mem_LSub {G : Type*} [Group G] (x y : G) :
    W1 x y ∈ LSub x y ∧ W2 x y ∈ LSub x y := by
  let L := LSub x y
  have hp : pMark x y ∈ L := subset_closure (by simp)
  have hy : y ∈ L := subset_closure (by simp)
  have hcm : ∀ {a b : G}, a ∈ L → b ∈ L → cm a b ∈ L := fun ha hb ↦ by
    unfold cm cj
    exact L.mul_mem (L.inv_mem ha) (L.mul_mem (L.mul_mem (L.inv_mem hb) ha) hb)
  refine ⟨?_, ?_⟩
  · unfold W1 Centered.D
    exact hcm (hcm (hcm hp (L.inv_mem hy)) hy) hp
  · unfold W2
    exact hcm (L.mul_mem (L.mul_mem hp hy) hp)
      (L.mul_mem (L.mul_mem (L.inv_mem hy) hp) (L.inv_mem hy))

/-- On `L = ⟨p, y⟩`, killing `W₁` inside `L` already kills `γ_5(L)` (`lowerCentralSeries 4`) and
the subgroup finite residual `K L`, while `⟨⟨W₁⟩⟩_L ≤ L ⊓ K G`. -/
theorem LSub_W1_normalClosure_bounds {G : Type} [Group G] (five : Five G) (x y : G) :
    let L := LSub x y
    let w1L : L := ⟨W1 x y, (W1_and_W2_mem_LSub x y).1⟩
    let N1 : Subgroup L := normalClosure ({w1L} : Set L)
    (⊤ : Subgroup L).lowerCentralSeries 4 ≤ N1 ∧ K L ≤ N1 ∧ N1.map L.subtype ≤ L ⊓ K G := by
  intro L w1L N1
  let q := QuotientGroup.mk' N1
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective N1
  have hfiveL : Five L := fun z ↦ Subtype.ext (five z.val)
  have hfiveQ : Five (L ⧸ N1) := five_of_surjective hfiveL q hsurj
  let pL : L := ⟨pMark x y, subset_closure (by simp)⟩
  let yL : L := ⟨y, subset_closure (by simp)⟩
  have hgenL : closure ({pL, yL} : Set L) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
    rfl
  have hgenQ : closure ({q pL, q yL} : Set (L ⧸ N1)) = ⊤ :=
    generated_of_surjective hgenL q hsurj
  have hDQ : Centered.D (q pL) (q yL) = 1 := by
    have hmap : q w1L = Centered.D (q pL) (q yL) := by
      have hw1 : w1L = Centered.D pL yL := by
        apply Subtype.ext
        rfl
      have hqw1 : q w1L = q (Centered.D pL yL) := congrArg q hw1
      rw [hqw1]
      simp only [Centered.D, cm, cj, map_mul, map_inv]
    rw [← hmap]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have hlcsQ : (⊤ : Subgroup (L ⧸ N1)).lowerCentralSeries 4 = ⊥ :=
    Centered.class_four hfiveQ hgenQ hDQ
  have hlcsN1 : (⊤ : Subgroup L).lowerCentralSeries 4 ≤ N1 := by
    have hmap_lcs : ((⊤ : Subgroup L).lowerCentralSeries 4).map q = ⊥ := by
      rwa [map_lowerCentralSeries, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurj]
    have hker : q.ker = N1 := QuotientGroup.ker_mk' N1
    rw [← hker, ← Subgroup.map_eq_bot_iff, hmap_lcs]
  have : Group.FG (L ⧸ N1) := Group.fg_iff.mpr ⟨_, hgenQ, by simp⟩
  have hfiQ := PC.lower_finite_index hfiveQ 4
  rw [hlcsQ] at hfiQ
  have hfinQ : Finite (L ⧸ N1) := (finite_iff_finite_and_finiteIndex (⊥ : Subgroup (L ⧸ N1))).mpr
    ⟨inferInstance, hfiQ⟩
  have hN1_fi : N1.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hfinQ
  have hKL : K L ≤ N1 := K_le N1
  have hsub : N1.map L.subtype ≤ L ⊓ K G := by
    refine le_inf ?_ ?_
    · rintro z ⟨u, _, rfl⟩
      exact u.property
    · have hnorm_inf : ((K G).comap L.subtype).Normal :=
        ⟨fun u hu v ↦ by
          simp only [mem_comap, map_mul, map_inv]
          exact (inferInstance : (K G).Normal).conj_mem u.val hu v.val⟩
      have hw1_in : w1L ∈ (K G).comap L.subtype := (W1_and_W2_mem_K five x y).1
      have hN1_le : N1 ≤ (K G).comap L.subtype :=
        normalClosure_le_normal (Set.singleton_subset_iff.mpr hw1_in)
      rwa [Subgroup.map_le_iff_le_comap]
  exact ⟨hlcsN1, hKL, hsub⟩

/-- **Subgroup Fifth-Layer Infinitude Criterion (`S29`):** In any group `H` of exponent dividing
five, if `W₁(x, y)^a * W₂(x, y)^b ∉ (LSub x y).lowerCentralSeries 4` (`γ_5(L)`) for any integers
`a, b : ℤ`, then `⟨x, y⟩` is infinite (`¬ Finite (closure {x, y})`). -/
theorem infinite_of_W1_pow_mul_W2_pow_not_mem_lcs4 {H : Type} [Group H] (five : Five H)
    (x y : H) (a b : ℤ)
    (hnot : (W1 x y) ^ a * (W2 x y) ^ b ∉ (LSub x y).lowerCentralSeries 4) :
    ¬ Finite (closure ({x, y} : Set H)) := by
  intro hfin
  have hw1 : W1 x y = 1 := (finite_pair_iff_W1 five x y).mp hfin
  have hw2 : W2 x y = 1 := (W1_eq_one_iff_W2_eq_one five x y).mp hw1
  apply hnot
  rw [hw1, hw2, one_zpow, one_zpow, mul_one]
  exact one_mem _

/-- Concrete specialization of the `W₁`/`W₂` finiteness equivalence and `γ_5(L)` infinitude test to
`Free.B = B(2,5)`. -/
theorem free_finite_iff_W1_and_W2 :
    (Finite Free.B ↔ W1 Free.x Free.y = 1) ∧
    (W1 Free.x Free.y = 1 ↔ W2 Free.x Free.y = 1) := by
  have htop : Finite (closure ({Free.x, Free.y} : Set Free.B)) ↔ Finite Free.B := by
    rw [Free.generated]
    exact ⟨fun _ ↦ Finite.of_equiv _ Subgroup.topEquiv.toEquiv,
           fun _ ↦ Finite.of_equiv _ Subgroup.topEquiv.symm.toEquiv⟩
  exact ⟨htop.symm.trans (finite_pair_iff_W1 Free.five Free.x Free.y),
         W1_eq_one_iff_W2_eq_one Free.five Free.x Free.y⟩

end CompanionCenteredAndPalindromes

section FirstCoordinateReduction

open Burnside.FirstCoordinate Burnside.FirstResidual Burnside.Normalizer

/-- The two-generator row subgroup `H = ⟨q^v * q⁻¹, q * q^v * (q^(v^3))⁻¹ * q⟩` whose coset index
inside `Normalizer.N v q` is enumerated by `code/TwistCosetProbe.cpp` (`G_B38`). -/
def b38Sub {G : Type u} [Group G] (q v : G) : Subgroup G :=
  closure ({cj q v * q⁻¹, q * cj q v * (cj q (v ^ 3))⁻¹ * q} : Set G)

/-- Under `FirstCoordinate.Test q v` in any group of exponent dividing five, the two generators of
`b38Sub q v` commute and have order dividing five, so `b38Sub q v` is finite. -/
theorem b38Sub_finite_of_test {G : Type u} [Group G] (five : Five G) {q v : G}
    (htest : FirstCoordinate.Test q v) :
    Finite (b38Sub q v) := by
  let x0 : G := cj q v * q⁻¹
  let w0 : G := q * cj q v * (cj q (v ^ 3))⁻¹ * q
  have hcomm : IsMulCommutative (b38Sub q v) := by
    apply isMulCommutative_closure
    intro a ha b hb _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Commute.refl _
    · exact htest
    · exact htest.symm
    · exact Commute.refl _
  let _ : CommGroup (b38Sub q v) :=
    Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr hcomm)
  have _ : Group.FG (b38Sub q v) := by
    let g1 : b38Sub q v := ⟨x0, subset_closure (by simp [x0])⟩
    let g2 : b38Sub q v := ⟨w0, subset_closure (by simp [w0])⟩
    refine Group.fg_iff.mpr ⟨{g1, g2}, ?_, by simp⟩
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
    rfl
  exact CommGroup.finite_of_fg_isMulTorsion _ ((torsion_of_five five).subgroup _)

/-- **Lean 4 Reduction for `B38` / Open Problem 10:** In any group `G` of exponent dividing five,
if `q, v : G` satisfy `FirstCoordinate.Test q v` and `b38Sub q v` has finite relative index in the
row subgroup `Normalizer.N v q` (certified to `≤ 25` at `L = 3` by `TwistCosetProbe`), then `q` and
`cj q v` commute (`[q_0, q_1] = 1`) and `⟨q, v⟩` is finite. -/
theorem b38_commute_and_finite_of_relIndex {G : Type u} [Group G] (five : Five G) {q v : G}
    (htest : FirstCoordinate.Test q v)
    (hrel : (b38Sub q v).IsFiniteRelIndex (Normalizer.N v q)) :
    Commute q (cj q v) ∧ Finite (closure ({q, v} : Set G)) := by
  let K0 : Subgroup G := closure ({q, v} : Set G)
  have hfiveK : Five K0 := fun z ↦ Subtype.ext (five z.val)
  let qK : K0 := ⟨q, subset_closure (by simp)⟩
  let vK : K0 := ⟨v, subset_closure (by simp)⟩
  have hgenK : closure ({qK, vK} : Set K0) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
    rfl
  have htestK : FirstCoordinate.Test qK vK := by
    unfold FirstCoordinate.Test Commute SemiconjBy
    apply Subtype.ext
    exact htest.eq
  have hN_map : (Normalizer.N vK qK).map K0.subtype = Normalizer.N v q := by
    simp only [Normalizer.N, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      Normalizer.b, Normalizer.c, Normalizer.f, Normalizer.e, cj, map_mul, map_inv, map_pow]
    rfl
  have hH_map : (b38Sub qK vK).map K0.subtype = b38Sub q v := by
    simp only [b38Sub, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      cj, map_mul, map_inv, map_pow]
    rfl
  have hcomap_H : (b38Sub q v).comap K0.subtype = b38Sub qK vK := by
    rw [← hH_map]
    exact Subgroup.comap_map_eq_self_of_injective K0.subtype_injective _
  have hcomap_N : (Normalizer.N v q).comap K0.subtype = Normalizer.N vK qK := by
    rw [← hN_map]
    exact Subgroup.comap_map_eq_self_of_injective K0.subtype_injective _
  have hrelK : (b38Sub qK vK).IsFiniteRelIndex (Normalizer.N vK qK) := by
    rw [← hcomap_H, ← hcomap_N]
    refine ⟨fun h0 ↦ ?_⟩
    rw [Subgroup.relIndex_comap, hcomap_N, hN_map] at h0
    exact hrel.relIndex_ne_zero h0
  have hN_fi : (Normalizer.N vK qK).FiniteIndex :=
    Normalizer.finiteN hfiveK vK qK (by rwa [Set.pair_comm])
  have hH_fi : (b38Sub qK vK).FiniteIndex :=
    isFiniteRelIndex_top_iff.mp (hrelK.trans (isFiniteRelIndex_top_iff.mpr hN_fi))
  have _ : Finite (b38Sub qK vK) := b38Sub_finite_of_test hfiveK htestK
  have _ : Finite K0 :=
    (finite_iff_finite_and_finiteIndex (b38Sub qK vK)).mpr ⟨inferInstance, hH_fi⟩
  have hcommK : Commute qK (cj qK vK) := FirstResidual.finite_row hfiveK qK vK htestK
  exact ⟨congrArg Subtype.val hcommK, inferInstance⟩

/-- Under `FirstCoordinate.Equation x y` in any group `G` of exponent dividing five, finite
relative index of `b38Sub ((y * x^2)^2 * x^2) (x^2)` in `Normalizer.N (x^2) ((y * x^2)^2 * x^2)`
forces `⟨x, y⟩` to be finite. -/
theorem b38_equation_finite_of_relIndex {G : Type u} [Group G] (five : Five G) {x y : G}
    (heq : FirstCoordinate.Equation x y)
    (hrel : (b38Sub ((y * x ^ 2) ^ 2 * x ^ 2) (x ^ 2)).IsFiniteRelIndex
      (Normalizer.N (x ^ 2) ((y * x ^ 2) ^ 2 * x ^ 2))) :
    Finite (closure ({x, y} : Set G)) := by
  let q := (y * x ^ 2) ^ 2 * x ^ 2
  let v := x ^ 2
  have htest : FirstCoordinate.Test q v := (FirstCoordinate.equation_iff five x y).mp heq
  have _ : Finite (closure ({q, v} : Set G)) :=
    (b38_commute_and_finite_of_relIndex five htest hrel).2
  have heq_cl : closure ({x, y} : Set G) = closure ({q, v} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · let S := closure ({q, v} : Set G)
      have hq : q ∈ S := subset_closure (by simp)
      have hv : v ∈ S := subset_closure (by simp)
      have hx : x ∈ S := by
        have h1 : v ^ 3 ∈ S := S.pow_mem hv 3
        unfold v at h1
        rw [← pow_mul] at h1
        change x ^ (5 + 1) ∈ S at h1
        rwa [pow_succ, five, one_mul] at h1
      have hyx2 : y * x ^ 2 ∈ S := by
        have h2 : (q * v⁻¹) ^ 3 ∈ S := S.pow_mem (S.mul_mem hq (S.inv_mem hv)) 3
        have hqv : q * v⁻¹ = (y * x ^ 2) ^ 2 := by
          unfold q v
          group
        rw [hqv, ← pow_mul] at h2
        change (y * x ^ 2) ^ (5 + 1) ∈ S at h2
        rwa [pow_succ, five, one_mul] at h2
      have hy : y ∈ S := by
        have h3 := S.mul_mem hyx2 (S.inv_mem hv)
        unfold v at h3
        simpa only [mul_inv_cancel_right] using h3
      exact ⟨hx, hy⟩
    · let S := closure ({x, y} : Set G)
      have hx : x ∈ S := subset_closure (by simp)
      have hy : y ∈ S := subset_closure (by simp)
      have hv : v ∈ S := S.pow_mem hx 2
      have hq : q ∈ S := S.mul_mem (S.pow_mem (S.mul_mem hy hv) 2) hv
      exact ⟨hq, hv⟩
  rw [heq_cl]
  infer_instance

end FirstCoordinateReduction

#print axioms map_le_derivedSeries_of_commutator_self
#print axioms perfect_le_ker_of_isSolvable
#print axioms isPerfect_iff_commutator_self
#print axioms isPerfect_le_ker_of_isSolvable
#print axioms commutator_self_normal_of_normal
#print axioms derived_perfect_commute_of_isSolvable
#print axioms derived_perfect_finite_range_card_dvd
#print axioms w1Cyc_spelling
#print axioms W1_eq_conj_w1Cyc
#print axioms map_W1
#print axioms map_W2
#print axioms finite_LSub_of_W1_eq_one
#print axioms finite_of_W1_eq_one
#print axioms W1_finite_mark
#print axioms finite_pair_iff_W1
#print axioms finite_of_W2_eq_one
#print axioms W2_finite_mark
#print axioms W1_eq_one_iff_W2_eq_one
#print axioms W1_and_W2_mem_K
#print axioms finite_quotient_W1
#print axioms W1_normalClosure_eq_K
#print axioms W1_internal_normalClosure
#print axioms W1_and_W2_mem_LSub
#print axioms LSub_W1_normalClosure_bounds
#print axioms infinite_of_W1_pow_mul_W2_pow_not_mem_lcs4
#print axioms free_finite_iff_W1_and_W2
#print axioms b38Sub_finite_of_test
#print axioms b38_commute_and_finite_of_relIndex
#print axioms b38_equation_finite_of_relIndex

end Burnside5.Burnside.DerivedPerfectAndPalindromes
