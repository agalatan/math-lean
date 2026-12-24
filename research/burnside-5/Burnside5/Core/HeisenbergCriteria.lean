-- Burnside5/Core/HeisenbergCriteria.lean
import Burnside5.Core.Short
import Burnside5.Directions.FreeBridge
import Burnside5.Tools.J1Ten

namespace Burnside5

/-! Single-word finiteness criteria of lengths 52 and 58 on the adjacent Engel-2 subgroup
`⟨q, q^x⟩` (`q = [[y, x], x]`). Both avoid the `Central33` heavy-cover and `G_4` projected-area
obstructions of the 50-letter commutator in `Burnside5.Core.Short`; the 52-letter word
additionally admits an exact `W(B₂)` inverse mirror symmetry (`τ_x : x ↦ x⁻¹`), while the
58-letter word vanishes across all 33 central fifth-power cover coordinates. -/
namespace Burnside.HeisenbergCriteria
open Subgroup Residual Engel

/-- 52-letter cyclically reduced spelling of `[[q, q^x], q * q^x]` (`x, y` lowercase, inverses
uppercase). Admits exact `W(B₂)` mirror symmetry `τ_x : x ↦ x⁻¹`. -/
def letters52 : String := "YxyXYXyxxYxyXYXyXYxyxxYXyXYxyxYXyXXYxyxYXyxYxyXXYXyx"

/-- 58-letter cyclically reduced spelling of `[[q, q^x], [q, x]]` (`x, y` lowercase, inverses
uppercase). Vanishes in all 33 coordinates of the `5^67` central fifth-power cover. -/
def letters58 : String := "xYXyXYxyXYXyxxYxyXYXyXYxyxYXyXYxyxYXyxYxyXXYXyxYxyxYXyXYxy"

/-- Equivalent `{a, b, A, B}` campaign spellings (`a ↦ x`, `b ↦ y`). -/
def ab52 : String := "BabABAbaaBabABAbABabaaBAbABabaBAbAABabaBAbaBabAABAba"
def ab58 : String := "aBAbABabABAbaaBabABAbABabaBAbABabaBAbaBabAABAbaBabaBAbABab"

variable {G : Type*} [Group G] {x y : G}

def word52 (x y : G) : G := (letters52.toList.map (Short.letter x y)).prod
def word58 (x y : G) : G := (letters58.toList.map (Short.letter x y)).prod

def conj52 (x y : G) : G := x * y⁻¹ * x * y * x⁻¹ * x⁻¹ * y⁻¹ * x⁻¹ * y * x ^ 3
def conj58 (x y : G) : G := x⁻¹ * y⁻¹ * x⁻¹ * y * x ^ 3

def mirrorConj52 (x y : G) : G :=
  x⁻¹ * y⁻¹ * x * y * x * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y⁻¹ * x * y *
    x⁻¹ * y⁻¹ * x⁻¹ * y * x * x * y⁻¹ * x * y * x⁻¹

def raw52 (x y : G) : G :=
  cm (cm (seq y x 2) (cj (seq y x 2) x)) (seq y x 2 * cj (seq y x 2) x)

def raw58 (x y : G) : G :=
  cm (cm (seq y x 2) (cj (seq y x 2) x)) (seq y x 3)

/-- `letters52` has length 52 and is cyclically reduced. -/
theorem spelling52 : letters52.toList.length = 52 ∧
    Short.valid (letters52.toList ++ letters52.toList) = true := by
  constructor <;> rfl

/-- `letters58` has length 58 and is cyclically reduced. -/
theorem spelling58 : letters58.toList.length = 58 ∧
    Short.valid (letters58.toList ++ letters58.toList) = true := by
  constructor <;> rfl

/-! Kernel-checked free-group reduction infrastructure via `J1TenCertificate`. -/
section WordEval
open J1TenCertificate J1TenCertificate.Letter

/-- `ab52` encoded as a `J1TenCertificate.Word` (`lean_replay.py` `lhsWord`). -/
def certTarget52 : Word :=
  [B, a, b, A, B, A, b, a, a, B, a, b, A, B, A, b, A, B,
   a, b, a, a, B, A, b, A, B, a, b, a, B, A, b, A, A, B,
   a, b, a, B, A, b, a, B, a, b, A, A, B, A, b, a]

/-- `ab58` encoded as a `J1TenCertificate.Word` (`lean_replay.py` `lhsWord`). -/
def certTarget58 : Word :=
  [a, B, A, b, A, B, a, b, A, B, A, b, a, a, B, a, b, A,
   B, A, b, A, B, a, b, a, B, A, b, A, B, a, b, a, B, A,
   b, a, B, a, b, A, A, B, A, b, a, B, a, b, a, B, A, b,
   A, B, a, b]

theorem certTarget52_spelling : certTarget52.map encode = ab52.toList := by decide +kernel
theorem certTarget58_spelling : certTarget58.map encode = ab58.toList := by decide +kernel

theorem eval_certTarget52 (x y : G) : eval x y certTarget52 = word52 x y := rfl
theorem eval_certTarget58 (x y : G) : eval x y certTarget58 = word58 x y := rfl

private def wInv (w : Word) : Word := (w.map inverse).reverse
private def wCj (u v : Word) : Word := wInv v ++ u ++ v
private def wCm (u v : Word) : Word := wInv u ++ wCj u v
private def wSeq (u v : Word) : ℕ → Word
  | 0 => u
  | n + 1 => wCm (wSeq u v n) v

private def wConj52 : Word := [a, B, a, b, A, A, B, A, b, a, a, a]
private def wConj58 : Word := [A, B, A, b, a, a, a]
private def wMirrorConj52 : Word :=
  [A, B, a, b, a, a, B, A, b, A, B, a, b, A, B, A, b, a, a, B, a, b, A]
private def wSwapA : Letter → Letter
  | a => A | A => a | b => b | B => B

private theorem eval_append (x y : G) (u v : Word) :
    eval x y (u ++ v) = eval x y u * eval x y v := by
  simp [eval]

private theorem val_inverse (x y : G) (l : Letter) :
    val x y (inverse l) = (val x y l)⁻¹ := by
  cases l <;> simp [val, inverse]

private theorem eval_wInv (x y : G) (w : Word) :
    eval x y (wInv w) = (eval x y w)⁻¹ := by
  induction w with
  | nil => simp [wInv, eval]
  | cons l w ih =>
    simp only [wInv, List.map_cons, List.reverse_cons, eval_append, eval_cons, eval_nil, mul_one,
      val_inverse, mul_inv_rev]
    rw [← ih]
    rfl

private theorem eval_wCj (x y : G) (u v : Word) :
    eval x y (wCj u v) = cj (eval x y u) (eval x y v) := by
  simp [wCj, cj, eval_append, eval_wInv, mul_assoc]

private theorem eval_wCm (x y : G) (u v : Word) :
    eval x y (wCm u v) = cm (eval x y u) (eval x y v) := by
  simp [wCm, cm, eval_append, eval_wInv, eval_wCj]

private theorem eval_wSeq (x y : G) (u v : Word) (n : ℕ) :
    eval x y (wSeq u v n) = seq (eval x y u) (eval x y v) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wSeq, seq, eval_wCm, ih]

private theorem val_wSwapA (x y : G) (l : Letter) :
    val x y (wSwapA l) = val x⁻¹ y l := by
  cases l <;> simp [wSwapA, val]

private theorem eval_wSwapA (x y : G) (w : Word) :
    eval x y (w.map wSwapA) = eval x⁻¹ y w := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [eval_cons, val_wSwapA, ih]

private theorem eval_eq_of_run {w₁ w₂ : Word} (ok : run w₁ [] = run w₂ []) (x y : G) :
    eval x y w₁ = eval x y w₂ := by
  have h1 := eval_run x y w₁ []
  have h2 := eval_run x y w₂ []
  rw [eval_nil, mul_one] at h1 h2
  rw [← h1, ← h2, ok]

private theorem eval_wConj52 (x y : G) : eval x y wConj52 = conj52 x y := by
  simp only [wConj52, conj52, eval, List.map, List.prod_cons, List.prod_nil, val, pow_succ,
    pow_zero, one_mul, mul_one, mul_assoc]

private theorem eval_wConj58 (x y : G) : eval x y wConj58 = conj58 x y := by
  simp only [wConj58, conj58, eval, List.map, List.prod_cons, List.prod_nil, val, pow_succ,
    pow_zero, one_mul, mul_one, mul_assoc]

private theorem eval_wMirrorConj52 (x y : G) : eval x y wMirrorConj52 = mirrorConj52 x y := by
  simp only [wMirrorConj52, mirrorConj52, eval, List.map, List.prod_cons, List.prod_nil, val,
    mul_one, mul_assoc]

/-- Under `τ_x : (x, y) ↦ (x⁻¹, y)`, `word52` maps to a conjugate of `(word52 x y)⁻¹`. -/
theorem mirror52 (x y : G) :
    word52 x⁻¹ y = cj (word52 x y)⁻¹ (mirrorConj52 x y) := by
  rw [← eval_certTarget52 x⁻¹ y, ← eval_wSwapA, ← eval_certTarget52 x y, ← eval_wMirrorConj52,
    ← eval_wInv, ← eval_wCj]
  exact eval_eq_of_run (by decide +kernel) x y

/-- `word52` is obtained by cyclically reducing `[[q, q^x], q * q^x]`. -/
theorem expansion52 (x y : G) :
    raw52 x y = cj (word52 x y) (conj52 x y) := by
  have hraw : raw52 x y = eval x y
      (wCm (wCm (wSeq [b] [a] 2) (wCj (wSeq [b] [a] 2) [a]))
        (wSeq [b] [a] 2 ++ wCj (wSeq [b] [a] 2) [a])) := by
    simp only [raw52, eval_wCm, eval_append, eval_wCj, eval_wSeq, eval_cons, eval_nil, mul_one, val]
  rw [hraw, ← eval_certTarget52, ← eval_wConj52, ← eval_wCj]
  exact eval_eq_of_run (by decide +kernel) x y

/-- `word58` is obtained by cyclically reducing `[[q, q^x], [q, x]]`. -/
theorem expansion58 (x y : G) :
    raw58 x y = cj (word58 x y) (conj58 x y) := by
  have hraw : raw58 x y = eval x y
      (wCm (wCm (wSeq [b] [a] 2) (wCj (wSeq [b] [a] 2) [a])) (wSeq [b] [a] 3)) := by
    simp only [raw58, eval_wCm, eval_wCj, eval_wSeq, eval_cons, eval_nil, mul_one, val]
  rw [hraw, ← eval_certTarget58, ← eval_wConj58, ← eval_wCj]
  exact eval_eq_of_run (by decide +kernel) x y

end WordEval

theorem zero52_iff (x y : G) :
    word52 x y = 1 ↔ raw52 x y = 1 := by
  rw [expansion52, cj]
  constructor
  · intro h
    rw [h, mul_one, inv_mul_cancel]
  · intro h
    apply mul_left_cancel (a := (conj52 x y)⁻¹)
    apply mul_right_cancel (b := conj52 x y)
    rw [h, mul_one, inv_mul_cancel]

theorem zero58_iff (x y : G) :
    word58 x y = 1 ↔ raw58 x y = 1 := by
  rw [expansion58, cj]
  constructor
  · intro h
    rw [h, mul_one, inv_mul_cancel]
  · intro h
    apply mul_left_cancel (a := (conj58 x y)⁻¹)
    apply mul_right_cancel (b := conj58 x y)
    rw [h, mul_one, inv_mul_cancel]

theorem finite_of_zero52 (h : Five G) (hz : word52 x y = 1) :
    Finite (closure ({x, y} : Set G)) := by
  rw [Set.pair_comm]
  apply (Engel.iterate h y x 2).mp
  apply (Single.adjacent h (seq y x 2) x).mp
  let q := seq y x 2
  let q' := cj q x
  have hcl : closure ({q, q'} : Set G) = closure ({q, q * q'} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · refine ⟨subset_closure (Set.mem_insert _ _), ?_⟩
      have hq : q ∈ closure ({q, q * q'} : Set G) := subset_closure (Set.mem_insert _ _)
      have hqu : q * q' ∈ closure ({q, q * q'} : Set G) := subset_closure (by simp)
      have hm : q⁻¹ * (q * q') ∈ closure ({q, q * q'} : Set G) := mul_mem (inv_mem hq) hqu
      rw [inv_mul_cancel_left] at hm
      exact hm
    · exact ⟨subset_closure (Set.mem_insert _ _),
        mul_mem (subset_closure (Set.mem_insert _ _)) (subset_closure (by simp))⟩
  change Finite (closure ({q, q'} : Set G))
  rw [hcl]
  have hseq : seq q (q * q') 2 = 1 := by
    have hr : raw52 x y = 1 := (zero52_iff x y).mp hz
    have heq : seq q (q * q') 2 = raw52 x y := by
      dsimp only [q, q']
      simp only [raw52, seq, cm, cj]
      group
    exact heq.trans hr
  exact Engel.finite_of_zero h hseq

theorem finite_of_zero58 (h : Five G) (hz : word58 x y = 1) :
    Finite (closure ({x, y} : Set G)) := by
  rw [Set.pair_comm]
  apply (Engel.iterate h y x 2).mp
  apply (Single.adjacent h (seq y x 2) x).mp
  let q := seq y x 2
  let q' := cj q x
  let w := seq y x 3
  have hw : w = q⁻¹ * q' := rfl
  have hcl : closure ({q, q'} : Set G) = closure ({q, w} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · refine ⟨subset_closure (Set.mem_insert _ _), ?_⟩
      have hq : q ∈ closure ({q, w} : Set G) := subset_closure (Set.mem_insert _ _)
      have hwm : w ∈ closure ({q, w} : Set G) := subset_closure (by simp)
      have hmul : q * w ∈ closure ({q, w} : Set G) := mul_mem hq hwm
      rw [hw, mul_inv_cancel_left] at hmul
      exact hmul
    · refine ⟨subset_closure (Set.mem_insert _ _), ?_⟩
      have hq : q ∈ closure ({q, q'} : Set G) := subset_closure (Set.mem_insert _ _)
      have hq' : q' ∈ closure ({q, q'} : Set G) := subset_closure (by simp)
      rw [hw]
      exact mul_mem (inv_mem hq) hq'
  change Finite (closure ({q, q'} : Set G))
  rw [hcl]
  have hseq : seq q w 2 = 1 := by
    have hr : raw58 x y = 1 := (zero58_iff x y).mp hz
    have heq : seq q w 2 = raw58 x y := by
      rw [hw]
      dsimp only [q, q']
      simp only [raw58, seq, cm, cj]
      group
    exact heq.trans hr
  exact Engel.finite_of_zero h hseq

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem rows64 :
    PC.entry 2 1 = [3] ∧ PC.entry 3 1 = [4] ∧ PC.entry 4 1 = [6] ∧
    ∀ i ∈ PC.entry 6 4, 6 < i ∧ PC.entry i 4 = [] ∧ PC.entry i 6 = [] := by
  decide +kernel

private theorem commute_row4 {g : ℕ → G} (m : PC.Matches g PC.entry)
    (w : PC.W) (ok : ∀ i ∈ w, 6 < i ∧ PC.entry i 4 = [] ∧ PC.entry i 6 = []) :
    Commute (g 4) (PC.value g w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons a w ih =>
    obtain ⟨lt, nil4, _⟩ := ok a (by simp)
    have e := m a 4 (by omega)
    rw [nil4] at e
    rw [PC.vcons]
    exact (Triangle.cm_one_iff.mp e).symm.mul_right
      (ih (fun i hi ↦ ok i (List.mem_cons_of_mem _ hi)))

private theorem commute_row6 {g : ℕ → G} (m : PC.Matches g PC.entry)
    (w : PC.W) (ok : ∀ i ∈ w, 6 < i ∧ PC.entry i 4 = [] ∧ PC.entry i 6 = []) :
    Commute (g 6) (PC.value g w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons a w ih =>
    obtain ⟨lt, _, nil6⟩ := ok a (by simp)
    have e := m a 6 lt
    rw [nil6] at e
    rw [PC.vcons]
    exact (Triangle.cm_one_iff.mp e).symm.mul_right
      (ih (fun i hi ↦ ok i (List.mem_cons_of_mem _ hi)))

theorem naturality52 {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (word52 x y) = word52 (f x) (f y) := by
  have e := congrArg f (expansion52 x y)
  have hr : f (raw52 x y) = raw52 (f x) (f y) := by
    simp only [raw52, cm, cj, map_mul, map_inv, Engel.naturality]
  have hc : f (conj52 x y) = conj52 (f x) (f y) := by
    simp only [conj52, map_mul, map_inv, map_pow]
  rw [hr, expansion52] at e
  simp only [cj, map_mul, map_inv, hc, mul_left_inj, mul_right_inj] at e
  exact e.symm

theorem naturality58 {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (word58 x y) = word58 (f x) (f y) := by
  have e := congrArg f (expansion58 x y)
  have hr : f (raw58 x y) = raw58 (f x) (f y) := by
    simp only [raw58, cm, cj, map_mul, map_inv, Engel.naturality]
  have hc : f (conj58 x y) = conj58 (f x) (f y) := by
    simp only [conj58, map_mul, map_inv, map_pow]
  rw [hr, expansion58] at e
  simp only [cj, map_mul, map_inv, hc, mul_left_inj, mul_right_inj] at e
  exact e.symm

section Small
variable {H : Type} [Group H] {u v : H}

/-- In the HWW marking, `q = g₄` and `[q, x] = g₆`, while every generator in `[g₆, g₄]`
commutes with both `g₄` and `g₆`. -/
theorem finite_word52 [Finite H] (h : Five H) (x y : H) : word52 x y = 1 := by
  apply (zero52_iff x y).mpr
  obtain ⟨g, rfl, rfl, _, _, m⟩ := PC.Good.of_finite PC.step H h x y
  obtain ⟨a, b, c, d⟩ := rows64
  have s1 := m 2 1 (by decide)
  have s2 := m 3 1 (by decide)
  have s3 := m 4 1 (by decide)
  rw [a, PC.vcons] at s1
  rw [b, PC.vcons] at s2
  rw [c, PC.vcons] at s3
  have z : PC.value g [] = 1 := rfl
  simp only [z, mul_one] at s1 s2 s3
  have hq : seq (g 2) (g 1) 2 = g 4 := by simp only [seq, s1, s2]
  have hcj : cj (g 4) (g 1) = g 4 * g 6 := by
    have hs3 : (g 4)⁻¹ * cj (g 4) (g 1) = g 6 := by
      simpa only [cm, cj, mul_assoc] using s3
    calc
      cj (g 4) (g 1) = g 4 * ((g 4)⁻¹ * cj (g 4) (g 1)) := by group
      _ = g 4 * g 6 := by rw [hs3]
  have hK : cm (g 4) (g 4 * g 6) = (PC.value g (PC.entry 6 4))⁻¹ := by
    rw [← m 6 4 (by decide)]
    unfold cm cj
    group
  have hc4 : Commute (PC.value g (PC.entry 6 4))⁻¹ (g 4) := (commute_row4 m _ d).symm.inv_left
  have hc6 : Commute (PC.value g (PC.entry 6 4))⁻¹ (g 6) := (commute_row6 m _ d).symm.inv_left
  unfold raw52
  rw [hq, hcj, hK]
  exact Triangle.cm_one_iff.mpr (hc4.mul_right (hc4.mul_right hc6))

theorem finite_word58 [Finite H] (h : Five H) (x y : H) : word58 x y = 1 := by
  apply (zero58_iff x y).mpr
  obtain ⟨g, rfl, rfl, _, _, m⟩ := PC.Good.of_finite PC.step H h x y
  obtain ⟨a, b, c, d⟩ := rows64
  have s1 := m 2 1 (by decide)
  have s2 := m 3 1 (by decide)
  have s3 := m 4 1 (by decide)
  rw [a, PC.vcons] at s1
  rw [b, PC.vcons] at s2
  rw [c, PC.vcons] at s3
  have z : PC.value g [] = 1 := rfl
  simp only [z, mul_one] at s1 s2 s3
  have hq : seq (g 2) (g 1) 2 = g 4 := by simp only [seq, s1, s2]
  have hw : seq (g 2) (g 1) 3 = g 6 := by simp only [seq, s1, s2, s3]
  have hcj : cj (g 4) (g 1) = g 4 * g 6 := by
    have hs3 : (g 4)⁻¹ * cj (g 4) (g 1) = g 6 := by
      simpa only [cm, cj, mul_assoc] using s3
    calc
      cj (g 4) (g 1) = g 4 * ((g 4)⁻¹ * cj (g 4) (g 1)) := by group
      _ = g 4 * g 6 := by rw [hs3]
  have hK : cm (g 4) (g 4 * g 6) = (PC.value g (PC.entry 6 4))⁻¹ := by
    rw [← m 6 4 (by decide)]
    unfold cm cj
    group
  have hc6 : Commute (PC.value g (PC.entry 6 4))⁻¹ (g 6) := (commute_row6 m _ d).symm.inv_left
  unfold raw58
  rw [hq, hw, hcj, hK]
  exact Triangle.cm_one_iff.mpr hc6

theorem pair52_iff (h : Five H) (x y : H) :
    Finite (closure ({x, y} : Set H)) ↔ word52 x y = 1 := by
  refine ⟨fun _ ↦ ?_, finite_of_zero52 h⟩
  let A := closure ({x, y} : Set H)
  let a : A := ⟨x, subset_closure (by simp)⟩
  let b : A := ⟨y, subset_closure (by simp)⟩
  have ha : Five A := fun g ↦ Subtype.ext (h g.val)
  have e := congrArg A.subtype (finite_word52 ha a b)
  rw [naturality52, map_one] at e
  exact e

theorem pair58_iff (h : Five H) (x y : H) :
    Finite (closure ({x, y} : Set H)) ↔ word58 x y = 1 := by
  refine ⟨fun _ ↦ ?_, finite_of_zero58 h⟩
  let A := closure ({x, y} : Set H)
  let a : A := ⟨x, subset_closure (by simp)⟩
  let b : A := ⟨y, subset_closure (by simp)⟩
  have ha : Five A := fun g ↦ Subtype.ext (h g.val)
  have e := congrArg A.subtype (finite_word58 ha a b)
  rw [naturality58, map_one] at e
  exact e

theorem mem52 (h : Five H) (x y : H) : word52 x y ∈ K H := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have hf := five_of_surjective h f (QuotientGroup.mk'_surjective N)
  have e := finite_word52 hf (f x) (f y)
  rw [← naturality52] at e
  exact (QuotientGroup.eq_one_iff _).mp e

theorem mem58 (h : Five H) (x y : H) : word58 x y ∈ K H := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have hf := five_of_surjective h f (QuotientGroup.mk'_surjective N)
  have e := finite_word58 hf (f x) (f y)
  rw [← naturality58] at e
  exact (QuotientGroup.eq_one_iff _).mp e

theorem quotient52 (h : Five G) (gen : closure ({x, y} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure ({word52 x y} : Set G)) := by
  let L := normalClosure ({word52 x y} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hz : word52 (q x) (q y) = 1 := by
    rw [← naturality52]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := finite_of_zero52 (five_of_surjective h q sur) hz
  rw [generated_of_surjective gen q sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

theorem quotient58 (h : Five G) (gen : closure ({x, y} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure ({word58 x y} : Set G)) := by
  let L := normalClosure ({word58 x y} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hz : word58 (q x) (q y) = 1 := by
    rw [← naturality58]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := finite_of_zero58 (five_of_surjective h q sur) hz
  rw [generated_of_surjective gen q sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

theorem ordinary52 (h : Five H) (gen : closure ({u, v} : Set H) = ⊤) :
    normalClosure ({word52 u v} : Set H) = K H := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient52 h gen)
  exact le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr (mem52 h u v)))
    (K_le _)

theorem ordinary58 (h : Five H) (gen : closure ({u, v} : Set H) = ⊤) :
    normalClosure ({word58 u v} : Set H) = K H := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient58 h gen)
  exact le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr (mem58 h u v)))
    (K_le _)

theorem internal52 (h : Five H) (gen : closure ({u, v} : Set H) = ⊤) :
    normalClosure ({⟨word52 u v, mem52 h u v⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_, gen, by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (quotient52 h gen)

theorem internal58 (h : Five H) (gen : closure ({u, v} : Set H) = ⊤) :
    normalClosure ({⟨word58 u v, mem58 h u v⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_, gen, by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (quotient58 h gen)

theorem free_ordinary52 :
    normalClosure ({word52 Free.x Free.y} : Set Free.B) = K Free.B :=
  ordinary52 Free.five Free.generated

theorem free_ordinary58 :
    normalClosure ({word58 Free.x Free.y} : Set Free.B) = K Free.B :=
  ordinary58 Free.five Free.generated

theorem free_internal52 :
    normalClosure ({⟨word52 Free.x Free.y, mem52 Free.five Free.x Free.y⟩} : Set (K Free.B)) = ⊤ :=
  internal52 Free.five Free.generated

theorem free_internal58 :
    normalClosure ({⟨word58 Free.x Free.y, mem58 Free.five Free.x Free.y⟩} : Set (K Free.B)) = ⊤ :=
  internal58 Free.five Free.generated

/-- Sufficiency direction without the native `PC.rank_test` computation: standard axioms only. -/
theorem free_finite_of_zero52 (hz : word52 Free.x Free.y = 1) : Finite Free.B := by
  have fin := finite_of_zero52 Free.five hz
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

/-- Sufficiency direction without the native `PC.rank_test` computation: standard axioms only. -/
theorem free_finite_of_zero58 (hz : word58 Free.x Free.y = 1) : Finite Free.B := by
  have fin := finite_of_zero58 Free.five hz
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

theorem free_finite52_iff :
    Finite Free.B ↔ word52 Free.x Free.y = 1 :=
  ⟨fun _ ↦ finite_word52 Free.five _ _, free_finite_of_zero52⟩

theorem free_finite58_iff :
    Finite Free.B ↔ word58 Free.x Free.y = 1 :=
  ⟨fun _ ↦ finite_word58 Free.five _ _, free_finite_of_zero58⟩

/-! Direct compatibility with `FreeBridge` and `J1TenCertificate` (`lean_replay.py`). -/

def target52 : FreeGroup Bool := word52 (FreeGroup.of false) (FreeGroup.of true)
def target58 : FreeGroup Bool := word58 (FreeGroup.of false) (FreeGroup.of true)

theorem word52_iff_list :
    word52 Free.x Free.y = 1 ↔ ∃ l : List (FreeGroup Bool), FreeBridge.powers l = target52 := by
  change word52 (Free.π (FreeGroup.of false)) (Free.π (FreeGroup.of true)) = 1 ↔
    target52 ∈ FreeBridge.finiteProducts (FreeGroup Bool)
  rw [← naturality52, FreeBridge.eq_relations]
  exact QuotientGroup.eq_one_iff _

theorem word58_iff_list :
    word58 Free.x Free.y = 1 ↔ ∃ l : List (FreeGroup Bool), FreeBridge.powers l = target58 := by
  change word58 (Free.π (FreeGroup.of false)) (Free.π (FreeGroup.of true)) = 1 ↔
    target58 ∈ FreeBridge.finiteProducts (FreeGroup Bool)
  rw [← naturality58, FreeBridge.eq_relations]
  exact QuotientGroup.eq_one_iff _

/-- Sufficiency of a free-group fifth-power list for `target52` using standard axioms only. -/
theorem finite_of_list52 (l : List (FreeGroup Bool)) (h : FreeBridge.powers l = target52) :
    Finite Free.B :=
  free_finite_of_zero52 (word52_iff_list.mpr ⟨l, h⟩)

/-- Sufficiency of a free-group fifth-power list for `target58` using standard axioms only. -/
theorem finite_of_list58 (l : List (FreeGroup Bool)) (h : FreeBridge.powers l = target58) :
    Finite Free.B :=
  free_finite_of_zero58 (word58_iff_list.mpr ⟨l, h⟩)

theorem free_finite52_iff_list :
    Finite Free.B ↔ ∃ l : List (FreeGroup Bool), FreeBridge.powers l = target52 :=
  free_finite52_iff.trans word52_iff_list

theorem free_finite58_iff_list :
    Finite Free.B ↔ ∃ l : List (FreeGroup Bool), FreeBridge.powers l = target58 :=
  free_finite58_iff.trans word58_iff_list

section CertificateBridge
open J1TenCertificate

theorem free_finite_iff_eval52 :
    Finite Free.B ↔ eval Free.x Free.y certTarget52 = 1 :=
  free_finite52_iff

theorem free_finite_iff_eval58 :
    Finite Free.B ↔ eval Free.x Free.y certTarget58 = 1 :=
  free_finite58_iff

/-- Sufficiency of `eval Free.x Free.y certTarget52 = 1` (`lean_replay.py` output) using standard
axioms only (`[propext, Classical.choice, Quot.sound]`). -/
theorem free_finite_of_eval52 (h : eval Free.x Free.y certTarget52 = 1) : Finite Free.B :=
  free_finite_of_zero52 h

/-- Sufficiency of `eval Free.x Free.y certTarget58 = 1` (`lean_replay.py` output) using standard
axioms only (`[propext, Classical.choice, Quot.sound]`). -/
theorem free_finite_of_eval58 (h : eval Free.x Free.y certTarget58 = 1) : Finite Free.B :=
  free_finite_of_zero58 h

/-- Any kernel-checked `J1TenCertificate` reduction of `certTarget52` proves `Finite Free.B`
using standard axioms only (`[propext, Classical.choice, Quot.sound]`). -/
theorem finite_of_cert52 {rs : List Word} (ok : reduce rs [] = certTarget52) :
    Finite Free.B :=
  free_finite_of_eval52 ((cert Free.x Free.y ok).symm.trans (trivial Free.x Free.y Free.five rs))

/-- Any kernel-checked `J1TenCertificate` reduction of `certTarget58` proves `Finite Free.B`
using standard axioms only (`[propext, Classical.choice, Quot.sound]`). -/
theorem finite_of_cert58 {rs : List Word} (ok : reduce rs [] = certTarget58) :
    Finite Free.B :=
  free_finite_of_eval58 ((cert Free.x Free.y ok).symm.trans (trivial Free.x Free.y Free.five rs))

end CertificateBridge

end Small

end Burnside.HeisenbergCriteria

end Burnside5
