-- Burnside5/Core/ShortCriteria.lean
import Burnside5.Core.FortyTwo
import Burnside5.Core.SecondFortyTwo
import Burnside5.Core.HeisenbergCriteria
import Burnside5.Core.FinitePartners

namespace Burnside5

/-! Finiteness sufficiency bridges compatible with `CampaignReplay` (`lean_replay.py`)
for short finiteness criteria across five target families:

1. **Bridge60_zero (`60` cyclic letters, `30 = 30` `bidir-eq`, vanishing in `Q₁₅(G₅) ≅ G₅^(5)`)
   and Bridge50 (`50` cyclic letters, `22 = 30` and `25 = 25` `bidir-eq`):**
   `[t, t^w] = 1` and `[t, t^h] = 1` for `h = x y x⁻¹ y⁻¹`, `w = h (h^y)⁻¹`, `t = w (w^h)⁻¹`.
   Pure standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `native_decide`,
   zero HWW table dependence).
2. **Test54 (`54` cyclic letters, `26 = 28` `bidir-eq`) Adian row-bridge criterion:**
   `[t, t^(s⁻¹) · t⁻¹ · t^s] = 1` for `t = x · x^y`, `s = x^y · x`.
   Pure standard axioms (`[propext, Classical.choice, Quot.sound]`).
3. **Positive31_mirror (`31 = 31` positive literal-reversal equality `P₃₁ = P₃₁^rev`, `62`-letter
   difference, and `34 = 29` `U₃₄ = V₂₉`):** proved sufficient via `SecondFortyTwo.expansion`,
   `FortyTwo.to_rev`, `Axis.finite` (`Axis.passA`/`Axis.passB`, eliminating `PC.rank_test` HWW
   table dependence), and `decide +kernel` mod-5 string reduction.
4. **Triple125 (`88` cyclic letters, `44 = 44` `bidir-eq`) first- and mixed-family edge
   commutations:** `[y, y^L] = 1` and `[y, y^M] = 1` (`|L| = |M| = 21`).
   Pure standard axioms (`[propext, Classical.choice, Quot.sound]`).
5. **Conditional shear-partner criteria (`HWW98` `[g₁₁, g₉] = 1` / `36 = 68` `bidir-eq` and
   `Q₁₅(G₅)`-trivial `PC608` `[T, a] = 1`)** under `Finite (centralizer {u})` via
   `Engel.finite_block` (`PC.rank_test`) and the generator-fixing shear `(x, y) ↦ (y x, y)`. -/
namespace Burnside.ShortCriteria
open Subgroup J1TenCertificate J1TenCertificate.Letter

section Helpers
variable {G : Type*} [Group G]

theorem subpair {H : Subgroup G} {u v : G} (fin : Finite H)
    (hu : u ∈ H) (hv : v ∈ H) : Finite (closure ({u, v} : Set G)) := by
  have le : closure ({u, v} : Set G) ≤ H :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hu, hv⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

theorem recover (five : Five G) {H : Subgroup G} {u : G} {n : ℕ}
    (hn : n % 5 ≠ 0) (h : u ^ n ∈ H) : u ∈ H := by
  have inv5 : ∀ i : Fin 5, i.val ≠ 0 → ∃ j : Fin 5, i.val * j.val % 5 = 1 := by decide
  obtain ⟨j, hj⟩ := inv5 ⟨n % 5, Nat.mod_lt _ (by decide)⟩ hn
  have eq : n * j.val % 5 = 1 := by
    rw [Nat.mul_mod, Nat.mod_eq_of_lt j.isLt]
    exact hj
  have v := H.pow_mem h j.val
  rw [← pow_mul, ← Nat.mod_add_div (n * j.val) 5, eq, pow_add, pow_one, pow_mul, five,
    one_pow, mul_one] at v
  exact v

theorem free_finite_of_closure (fin : Finite (closure ({Free.x, Free.y} : Set Free.B))) :
    Finite Free.B := by
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

def wInv (w : Word) : Word := (w.map inverse).reverse
def wCj (u v : Word) : Word := wInv v ++ u ++ v
def wCm (u v : Word) : Word := wInv u ++ wCj u v

theorem eval_append (x y : G) (u v : Word) :
    eval x y (u ++ v) = eval x y u * eval x y v := by
  simp [eval]

private theorem val_inverse (x y : G) (l : Letter) :
    val x y (inverse l) = (val x y l)⁻¹ := by
  cases l <;> simp [val, inverse]

theorem eval_wInv (x y : G) (w : Word) :
    eval x y (wInv w) = (eval x y w)⁻¹ := by
  induction w with
  | nil => simp [wInv, eval]
  | cons l w ih =>
    simp only [wInv, List.map_cons, List.reverse_cons, eval_append, eval_cons, eval_nil, mul_one,
      val_inverse, mul_inv_rev]
    rw [← ih]
    rfl

theorem eval_wCj (x y : G) (u v : Word) :
    eval x y (wCj u v) = cj (eval x y u) (eval x y v) := by
  simp [wCj, cj, eval_append, eval_wInv, mul_assoc]

theorem eval_wCm (x y : G) (u v : Word) :
    eval x y (wCm u v) = cm (eval x y u) (eval x y v) := by
  simp [wCm, cm, eval_append, eval_wInv, eval_wCj]

theorem eval_eq_of_run {w₁ w₂ : Word} (ok : run w₁ [] = run w₂ []) (x y : G) :
    eval x y w₁ = eval x y w₂ := by
  have h1 := eval_run x y w₁ []
  have h2 := eval_run x y w₂ []
  rw [eval_nil, mul_one] at h1 h2
  rw [← h1, ← h2, ok]

theorem commute_of_cm_eq_one {u v : G} (h : cm u v = 1) : Commute u v := by
  change u * v = v * u
  have h1 : u = cj u v := inv_mul_eq_one.mp h
  calc
    u * v = v * cj u v := by unfold cj; group
    _ = v * u := by rw [← h1]

theorem commute_of_runs {u v lhs rhs : Word}
    (hl : run (u ++ v) [] = run lhs []) (hr : run (v ++ u) [] = run rhs [])
    {x y : G} (heq : eval x y lhs = eval x y rhs) :
    Commute (eval x y u) (eval x y v) := by
  change eval x y u * eval x y v = eval x y v * eval x y u
  rw [← eval_append, ← eval_append, eval_eq_of_run hl, eval_eq_of_run hr, heq]

theorem commute_of_cyc_one {u v cyc conj : Word}
    (hc : run (wCm u v) [] = run (wCj cyc conj) [])
    {x y : G} (hone : eval x y cyc = 1) :
    Commute (eval x y u) (eval x y v) := by
  apply commute_of_cm_eq_one
  rw [← eval_wCm, eval_eq_of_run hc, eval_wCj, hone, cj, mul_one, inv_mul_cancel]

theorem eval_eq_one_of_mid_eq {cyc lhs rhs : Word}
    (hm : run (lhs ++ wInv rhs) [] = run cyc [])
    {x y : G} (heq : eval x y lhs = eval x y rhs) :
    eval x y cyc = 1 := by
  rw [← eval_eq_of_run hm, eval_append, eval_wInv, heq, mul_inv_cancel]

end Helpers

/-! ## 1. Bridge50 and `Q₁₅(G₅)`-Trivial Bridge60_zero -/
section BridgeCriteria
variable {G : Type*} [Group G]

def bridgeH (x y : G) : G := x * y * x⁻¹ * y⁻¹
def bridgeW (x y : G) : G := bridgeH x y * (cj (bridgeH x y) y)⁻¹
def bridgeR (x y : G) : G := cj (bridgeW x y) (bridgeH x y)
def bridgeT (x y : G) : G := bridgeW x y * (bridgeR x y)⁻¹

theorem finite_of_bridge_wh (five : Five G) (x y : G)
    (fin : Finite (closure ({bridgeW x y, bridgeH x y} : Set G))) :
    Finite (closure ({x, y} : Set G)) := by
  let h := bridgeH x y
  let w := bridgeW x y
  let H₁ := closure ({w, h} : Set G)
  have hw : w ∈ H₁ := subset_closure (by simp)
  have hh : h ∈ H₁ := subset_closure (by simp)
  have hcj_hy : cj h y ∈ H₁ := by
    have eq : cj h y = w⁻¹ * h := by unfold w h bridgeW; group
    rw [eq]
    exact H₁.mul_mem (H₁.inv_mem hw) hh
  have fin_hy : Finite (closure ({h, y} : Set G)) :=
    (Single.adjacent five h y).mp (subpair fin hh hcj_hy)
  let H₂ := closure ({h, y} : Set G)
  have hh₂ : h ∈ H₂ := subset_closure (by simp)
  have hy₂ : y ∈ H₂ := subset_closure (by simp)
  have hcj_yx : cj y x⁻¹ ∈ H₂ := by
    have eq : cj y x⁻¹ = h * y := by unfold h bridgeH cj; group
    rw [eq]
    exact H₂.mul_mem hh₂ hy₂
  have fin_yx : Finite (closure ({y, x⁻¹} : Set G)) :=
    (Single.adjacent five y x⁻¹).mp (subpair fin_hy hy₂ hcj_yx)
  let H₃ := closure ({y, x⁻¹} : Set G)
  have hy₃ : y ∈ H₃ := subset_closure (by simp)
  have hx₃ : x ∈ H₃ := by
    simpa using H₃.inv_mem (show x⁻¹ ∈ H₃ from subset_closure (by simp))
  exact subpair fin_yx hx₃ hy₃

theorem finite_of_bridge60_comm (five : Five G) (x y : G)
    (co : Commute (bridgeT x y) (cj (bridgeT x y) (bridgeW x y))) :
    Finite (closure ({x, y} : Set G)) := by
  have fin_tw : Finite (closure ({bridgeT x y, bridgeW x y} : Set G)) :=
    Fibonacci.finite_pair five co
  let H₀ := closure ({bridgeT x y, bridgeW x y} : Set G)
  have ht : bridgeT x y ∈ H₀ := subset_closure (by simp)
  have hw : bridgeW x y ∈ H₀ := subset_closure (by simp)
  have hr : cj (bridgeW x y) (bridgeH x y) ∈ H₀ := by
    have eq : cj (bridgeW x y) (bridgeH x y) = (bridgeT x y)⁻¹ * bridgeW x y := by
      unfold bridgeT bridgeR; group
    rw [eq]
    exact H₀.mul_mem (H₀.inv_mem ht) hw
  exact finite_of_bridge_wh five x y
    ((Single.adjacent five (bridgeW x y) (bridgeH x y)).mp (subpair fin_tw hw hr))

theorem finite_of_bridge50_comm (five : Five G) (x y : G)
    (co : Commute (bridgeT x y) (cj (bridgeT x y) (bridgeH x y))) :
    Finite (closure ({x, y} : Set G)) := by
  have fin_th : Finite (closure ({bridgeT x y, bridgeH x y} : Set G)) :=
    Fibonacci.finite_pair five co
  let H₀ := closure ({bridgeT x y, bridgeH x y} : Set G)
  have ht : bridgeT x y ∈ H₀ := subset_closure (by simp)
  have hh : bridgeH x y ∈ H₀ := subset_closure (by simp)
  have hcm : Engel.seq (bridgeW x y)⁻¹ (bridgeH x y)⁻¹ 1 ∈ H₀ := by
    have eq : Engel.seq (bridgeW x y)⁻¹ (bridgeH x y)⁻¹ 1 =
        bridgeH x y * (bridgeT x y)⁻¹ * (bridgeH x y)⁻¹ := by
      simp only [Engel.seq, bridgeT, bridgeR, cm, cj]
      group
    rw [eq]
    exact H₀.mul_mem (H₀.mul_mem hh (H₀.inv_mem ht)) (H₀.inv_mem hh)
  have fin_inv : Finite (closure ({(bridgeW x y)⁻¹, (bridgeH x y)⁻¹} : Set G)) :=
    (Engel.iterate five (bridgeW x y)⁻¹ (bridgeH x y)⁻¹ 1).mp
      (subpair fin_th hcm (H₀.inv_mem hh))
  let H₁ := closure ({(bridgeW x y)⁻¹, (bridgeH x y)⁻¹} : Set G)
  have hw : bridgeW x y ∈ H₁ := by
    simpa using H₁.inv_mem (show (bridgeW x y)⁻¹ ∈ H₁ from subset_closure (by simp))
  have hh₁ : bridgeH x y ∈ H₁ := by
    simpa using H₁.inv_mem (show (bridgeH x y)⁻¹ ∈ H₁ from subset_closure (by simp))
  exact finite_of_bridge_wh five x y (subpair fin_inv hw hh₁)

def abBridge60 : String := "aBAbabABBabAbaBABabAbaBBAbabABabABaBAbbaBABabAbaBABabbABaBAb"
def certBridge60 : Word := [
  a, B, A, b, a, b, A, B, B, a, b, A, b, a, B, A, B, a,
  b, A, b, a, B, B, A, b, a, b, A, B, a, b, A, B, a, B,
  A, b, b, a, B, A, B, a, b, A, b, a, B, A, B, a, b, b,
  A, B, a, B, A, b]
theorem certBridge60_spelling : certBridge60.map encode = abBridge60.toList := by decide +kernel

def abBridge60Lhs : String := "abABaBAbbaBABabAbaBABabbABaBAb"
def certBridge60Lhs : Word := [
  a, b, A, B, a, B, A, b, b, a, B, A, B, a, b, A, b, a,
  B, A, B, a, b, b, A, B, a, B, A, b]
theorem certBridge60Lhs_spelling : certBridge60Lhs.map encode = abBridge60Lhs.toList := by
  decide +kernel

def abBridge60Rhs : String := "baBABabbABaBAbabABaBAbbaBABabA"
def certBridge60Rhs : Word := [
  b, a, B, A, B, a, b, b, A, B, a, B, A, b, a, b, A, B,
  a, B, A, b, b, a, B, A, B, a, b, A]
theorem certBridge60Rhs_spelling : certBridge60Rhs.map encode = abBridge60Rhs.toList := by
  decide +kernel

def abBridge50 : String := "aBAbabABBabAbaBAbaBBAbabABBabbABaBAbbaBAbaBABabbAB"
def certBridge50 : Word := [
  a, B, A, b, a, b, A, B, B, a, b, A, b, a, B, A, b, a,
  B, B, A, b, a, b, A, B, B, a, b, b, A, B, a, B, A, b,
  b, a, B, A, b, a, B, A, B, a, b, b, A, B]
theorem certBridge50_spelling : certBridge50.map encode = abBridge50.toList := by decide +kernel

def abBridge50Lhs22 : String := "abABaBAbbaBAbaBABabbAB"
def certBridge50Lhs22 : Word := [
  a, b, A, B, a, B, A, b, b, a, B, A, b, a, B, A, B, a,
  b, b, A, B]
theorem certBridge50Lhs22_spelling : certBridge50Lhs22.map encode = abBridge50Lhs22.toList := by
  decide +kernel

def abBridge50Rhs30 : String := "aBAbbaBABabbABabABaBAbbaBABabA"
def certBridge50Rhs30 : Word := [
  a, B, A, b, b, a, B, A, B, a, b, b, A, B, a, b, A, B,
  a, B, A, b, b, a, B, A, B, a, b, A]
theorem certBridge50Rhs30_spelling : certBridge50Rhs30.map encode = abBridge50Rhs30.toList := by
  decide +kernel

def abBridge50MidLhs25 : String := "aBAbabABBabAbaBAbaBBAbabA"
def certBridge50MidLhs25 : Word := [
  a, B, A, b, a, b, A, B, B, a, b, A, b, a, B, A, b, a,
  B, B, A, b, a, b, A]
theorem certBridge50MidLhs25_spelling :
    certBridge50MidLhs25.map encode = abBridge50MidLhs25.toList := by decide +kernel

def abBridge50MidRhs25 : String := "baBBAbabABabABBabAbaBBAbb"
def certBridge50MidRhs25 : Word := [
  b, a, B, B, A, b, a, b, A, B, a, b, A, B, B, a, b, A,
  b, a, B, B, A, b, b]
theorem certBridge50MidRhs25_spelling :
    certBridge50MidRhs25.map encode = abBridge50MidRhs25.toList := by decide +kernel

private def wBridgeH : Word := [a, b, A, B]
private def wBridgeW : Word := wBridgeH ++ wInv (wCj wBridgeH [b])
private def wBridgeR : Word := wCj wBridgeW wBridgeH
private def wBridgeT : Word := wBridgeW ++ wInv wBridgeR

private theorem eval_wBridge (x y : G) :
    eval x y wBridgeH = bridgeH x y ∧
    eval x y wBridgeW = bridgeW x y ∧
    eval x y wBridgeT = bridgeT x y := by
  have hh : eval x y wBridgeH = bridgeH x y := by
    simp [wBridgeH, bridgeH, eval, val, mul_assoc]
  have hb : eval x y [b] = y := by simp [eval, val]
  have hw : eval x y wBridgeW = bridgeW x y := by
    simp only [wBridgeW, bridgeW, eval_append, eval_wInv, eval_wCj, hh, hb]
  have hr : eval x y wBridgeR = bridgeR x y := by
    simp [wBridgeR, bridgeR, eval_wCj, hh, hw]
  exact ⟨hh, hw, by simp [wBridgeT, bridgeT, eval_append, eval_wInv, hw, hr]⟩

theorem free_finite_of_bridge60 (h : eval Free.x Free.y certBridge60 = 1) : Finite Free.B := by
  obtain ⟨_, hw, ht⟩ := eval_wBridge Free.x Free.y
  have co := commute_of_cyc_one (u := wBridgeT) (v := wCj wBridgeT wBridgeW)
    (cyc := certBridge60) (conj := []) (by decide +kernel) h
  rw [eval_wCj, ht, hw] at co
  exact free_finite_of_closure (finite_of_bridge60_comm Free.five Free.x Free.y co)

theorem free_finite_of_bridge60_eq
    (h : eval Free.x Free.y certBridge60Lhs = eval Free.x Free.y certBridge60Rhs) :
    Finite Free.B := by
  obtain ⟨_, hw, ht⟩ := eval_wBridge Free.x Free.y
  have co := commute_of_runs (u := wBridgeT) (v := wCj wBridgeT wBridgeW)
    (lhs := certBridge60Lhs) (rhs := certBridge60Rhs) (by decide +kernel) (by decide +kernel) h
  rw [eval_wCj, ht, hw] at co
  exact free_finite_of_closure (finite_of_bridge60_comm Free.five Free.x Free.y co)

theorem free_finite_of_bridge50 (h : eval Free.x Free.y certBridge50 = 1) : Finite Free.B := by
  obtain ⟨hh, _, ht⟩ := eval_wBridge Free.x Free.y
  have co := commute_of_cyc_one (u := wBridgeT) (v := wCj wBridgeT wBridgeH)
    (cyc := certBridge50) (conj := []) (by decide +kernel) h
  rw [eval_wCj, ht, hh] at co
  exact free_finite_of_closure (finite_of_bridge50_comm Free.five Free.x Free.y co)

theorem free_finite_of_bridge50_eq22_30
    (h : eval Free.x Free.y certBridge50Lhs22 = eval Free.x Free.y certBridge50Rhs30) :
    Finite Free.B := by
  obtain ⟨hh, _, ht⟩ := eval_wBridge Free.x Free.y
  have co := commute_of_runs (u := wBridgeT) (v := wCj wBridgeT wBridgeH)
    (lhs := certBridge50Lhs22) (rhs := certBridge50Rhs30) (by decide +kernel) (by decide +kernel) h
  rw [eval_wCj, ht, hh] at co
  exact free_finite_of_closure (finite_of_bridge50_comm Free.five Free.x Free.y co)

theorem free_finite_of_bridge50_eq25_25
    (h : eval Free.x Free.y certBridge50MidLhs25 = eval Free.x Free.y certBridge50MidRhs25) :
    Finite Free.B :=
  free_finite_of_bridge50 (eval_eq_one_of_mid_eq (by decide +kernel) h)

end BridgeCriteria

/-! ## 2. Test54 (`54` Letters / `26 = 28` `bidir-eq`) Adian Row-Bridge Criterion -/
section Test54Criteria
variable {G : Type*} [Group G]

private theorem turnMul (x y g : G) : cj (x * y) g = cj x g * cj y g := by unfold cj; group
private theorem turnInv (x g : G) : cj x⁻¹ g = (cj x g)⁻¹ := by unfold cj; group
private theorem turnSq (x g : G) : cj (x ^ 2) g = (cj x g) ^ 2 := by rw [pow_two, turnMul, pow_two]
private theorem turnBack (x g : G) : cj (cj x g) g⁻¹ = x := by unfold cj; group
private theorem turnCj (x z g : G) : cj (cj x z) g = cj (cj x g) (cj z g) := by unfold cj; group

private theorem twoNorms (five : Five G) {a₀ b₀ c₀ d₀ e₀ t : G}
    (hb : cj a₀ t = b₀) (hc : cj b₀ t = c₀)
    (he : cj a₀ t⁻¹ = e₀) (hd : cj e₀ t⁻¹ = d₀) :
    a₀ * e₀ * d₀ * c₀ * b₀ = 1 ∧ a₀ * d₀ * b₀ * e₀ * c₀ = 1 := by
  have third : t ^ 3 = (t ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact five t)
  have fourth : t ^ 4 = t⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, five])
  rw [← hc, ← hd, ← he, ← hb]
  constructor
  · calc
      _ = a₀ * t * a₀ * t * a₀ * (t ^ 4)⁻¹ * a₀ * t * a₀ * t := by unfold cj; group
      _ = (a₀ * t) ^ 5 := by
        rw [fourth]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_inv]
      _ = 1 := five _
  · calc
      _ = a₀ * t ^ 2 * a₀ * (t ^ 3)⁻¹ * a₀ * t ^ 2 * a₀ * (t ^ 3)⁻¹ * a₀ * t ^ 2 := by
        unfold cj
        simp only [pow_two]
        group
      _ = (a₀ * t ^ 2) ^ 5 := by
        rw [third]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_inv]
      _ = 1 := five _

private theorem compareRows (five : Five G) {a₀ b₀ c₀ d₀ e₀ t h : G}
    (hb : cj a₀ t = b₀) (hc : cj b₀ t = c₀)
    (he : cj a₀ t⁻¹ = e₀) (hd : cj e₀ t⁻¹ = d₀)
    (hh : h = cm a₀ b₀⁻¹) (fix : cj h t = h) :
    b₀ * e₀ = h * e₀ * b₀ * h ∧
    h * (cj h a₀) ^ 2 * c₀ * h ^ 2 = c₀ ∧
    h ^ 2 * b₀ * e₀ * (cj h a₀) ^ 2 * c₀ * h = b₀ * e₀ * c₀ := by
  have back : cj h t⁻¹ = h := by rw [← fix, turnBack, fix]
  have ea : cj e₀ t = a₀ := by rw [← he]; unfold cj; group
  have ba : b₀ * a₀ = a₀ * h * b₀ := by rw [hh]; unfold cm cj; group
  have cb : c₀ * b₀ = b₀ * h * c₀ := by
    simpa only [turnMul, hb, hc, fix] using congrArg (fun x ↦ cj x t) ba
  have ae : a₀ * e₀ = e₀ * h * a₀ := by
    have bt : cj b₀ t⁻¹ = a₀ := by rw [← hb, turnBack]
    simpa only [turnMul, he, bt, back] using congrArg (fun x ↦ cj x t⁻¹) ba
  have ed : e₀ * d₀ = d₀ * h * e₀ := by
    simpa only [turnMul, he, hd, back] using congrArg (fun x ↦ cj x t⁻¹) ae
  obtain ⟨n₁, n₂⟩ := twoNorms five hb hc he hd
  have be : b₀ * e₀ = h * e₀ * b₀ * h := by
    have eq : a₀ * d₀ * (b₀ * e₀) * c₀ = a₀ * d₀ * (h * e₀ * b₀ * h) * c₀ := by
      calc
        _ = 1 := by simpa only [mul_assoc] using n₂
        _ = a₀ * (e₀ * d₀) * (c₀ * b₀) := by simpa only [mul_assoc] using n₁.symm
        _ = _ := by rw [ed, cb]; simp only [mul_assoc]
    exact mul_left_cancel (mul_right_cancel eq)
  have ca : c₀ * a₀ = h * a₀ * c₀ * h := by
    simpa only [turnMul, hc, ea, fix] using congrArg (fun x ↦ cj x t) be
  have bb : cj b₀ a₀ = h * b₀ := by unfold cj; rw [mul_assoc, ba]; group
  have cc : cj c₀ a₀ = cj h a₀ * c₀ * h := by unfold cj; rw [mul_assoc, ca]; group
  have ee : cj e₀ a₀⁻¹ = e₀ * h := by unfold cj; rw [inv_inv, ae]; group
  have first : cj a₀ (t * a₀) = h * b₀ := by rw [← bb, ← hb]; unfold cj; group
  have second : cj (h * b₀) (t * a₀) = (cj h a₀) ^ 2 * c₀ * h := by
    rw [show cj (h * b₀) (t * a₀) = cj (cj (h * b₀) t) a₀ by unfold cj; group,
      turnMul, fix, hc, turnMul, cc, pow_two]
    simp only [mul_assoc]
  have last : cj a₀ (t * a₀)⁻¹ = e₀ := by rw [← he]; unfold cj; group
  have fourth : cj e₀ (t * a₀)⁻¹ = d₀ * h := by
    rw [show cj e₀ (t * a₀)⁻¹ = cj (cj e₀ a₀⁻¹) t⁻¹ by unfold cj; group, ee, turnMul, hd, back]
  obtain ⟨m₁, m₂⟩ := twoNorms five first second last fourth
  refine ⟨be, ?_, ?_⟩
  · have eq : a₀ * e₀ * d₀ * (h * (cj h a₀) ^ 2 * c₀ * h ^ 2) * b₀ = a₀ * e₀ * d₀ * c₀ * b₀ := by
      rw [n₁, pow_two h]
      simpa only [mul_assoc] using m₁
    exact mul_left_cancel (mul_right_cancel eq)
  · have eq : a₀ * d₀ * (h ^ 2 * b₀ * e₀ * (cj h a₀) ^ 2 * c₀ * h) = a₀ * d₀ * (b₀ * e₀ * c₀) := by
      calc
        _ = (1 : G) := by rw [pow_two h]; simpa only [mul_assoc] using m₂
        _ = _ := by simpa only [mul_assoc] using n₂.symm
    exact mul_left_cancel eq

private theorem twoSquares {b₀ c₀ e₀ h y : G}
    (be : b₀ * e₀ = h * e₀ * b₀ * h) (eq₁ : h * y ^ 2 * c₀ * h ^ 2 = c₀)
    (eq₂ : h ^ 2 * b₀ * e₀ * y ^ 2 * c₀ * h = b₀ * e₀ * c₀) :
    y ^ 2 * (cj h c₀⁻¹) ^ 2 = h⁻¹ ∧ (cj h (e₀ * b₀)) ^ 2 = h * cj h c₀⁻¹ := by
  have sq : y ^ 2 * (cj h c₀⁻¹) ^ 2 = h⁻¹ := by
    calc
      _ = h⁻¹ * (h * y ^ 2 * c₀ * h ^ 2) * c₀⁻¹ := by unfold cj; simp only [pow_two]; group
      _ = _ := by rw [eq₁]; group
  have mix : (cj h (b₀ * e₀)) ^ 2 * y ^ 2 = (cj h c₀⁻¹)⁻¹ := by
    calc
      _ = (b₀ * e₀)⁻¹ * (h ^ 2 * b₀ * e₀ * y ^ 2 * c₀ * h) * h⁻¹ * c₀⁻¹ := by
        unfold cj; simp only [pow_two]; group
      _ = _ := by rw [eq₂]; unfold cj; group
  have rev : (cj h (b₀ * e₀)) ^ 2 = cj h c₀⁻¹ * h := by
    calc
      _ = ((cj h (b₀ * e₀)) ^ 2 * y ^ 2) * (cj h c₀⁻¹) ^ 2 * h := by
        rw [mul_assoc ((cj h (b₀ * e₀)) ^ 2), sq]; group
      _ = _ := by rw [mix]; simp only [pow_two]; group
  refine ⟨sq, ?_⟩
  calc
    _ = h * (cj h (b₀ * e₀)) ^ 2 * h⁻¹ := by rw [be]; unfold cj; simp only [pow_two]; group
    _ = _ := by rw [rev]; group

private theorem nextEntry (five : Five G) {a₀ b₀ c₀ d₀ e₀ t h : G}
    (hb : cj a₀ t = b₀) (hc : cj b₀ t = c₀)
    (he : cj a₀ t⁻¹ = e₀) (hd : cj e₀ t⁻¹ = d₀)
    (hh : h = cm a₀ b₀⁻¹) (fix : cj h t = h) :
    cj h c₀⁻¹ = h⁻¹ * (cj h b₀)⁻¹ * (h ^ 2)⁻¹ := by
  obtain ⟨be, eq₁, eq₂⟩ := compareRows five hb hc he hd hh fix
  obtain ⟨sq, rev⟩ := twoSquares be eq₁ eq₂
  have back : cj h t⁻¹ = h := by rw [← fix, turnBack, fix]
  have ct : cj c₀ t⁻¹ = b₀ := by rw [← hc, turnBack]
  have prev : (cj h e₀) ^ 2 * (cj h b₀⁻¹) ^ 2 = h⁻¹ := by
    have q := congrArg (fun x ↦ cj x t⁻¹) sq
    simp only [turnMul, turnSq, turnCj, turnInv, he, ct, back] at q
    exact q
  have pair : (cj h (e₀ * b₀)) ^ 2 * h ^ 2 = (cj h b₀)⁻¹ := by
    have q := congrArg (fun x ↦ cj x b₀) prev
    simp only [turnMul, turnSq, turnInv,
      show cj (cj h e₀) b₀ = cj h (e₀ * b₀) by unfold cj; group,
      show cj (cj h b₀⁻¹) b₀ = h by unfold cj; group] at q
    exact q
  rw [rev] at pair
  rw [← pair]
  group

private theorem boxed (five : Five G) (a₀ t h : G)
    (he : h = cm a₀ (cj a₀ t)⁻¹) (fix : cj h t = h) :
    cj h (cj a₀ t)⁻¹ = h⁻¹ * (cj h a₀)⁻¹ * (h ^ 2)⁻¹ := by
  have r := nextEntry five (a₀ := a₀) (t := t) rfl rfl rfl rfl he fix
  have q := congrArg (fun x ↦ cj x t⁻¹) r
  have back : cj h t⁻¹ = h := by rw [← fix, turnBack, fix]
  simp only [turnMul, turnSq, turnCj h _ t⁻¹, turnInv, turnBack, back] at q
  exact q

private theorem central_step (five : Five G) (a₀ t h : G) (fix : cj h t = h)
    (box : cj h (cj a₀ t)⁻¹ = h⁻¹ * (cj h a₀)⁻¹ * (h ^ 2)⁻¹) :
    let y := cj h a₀
    let z := a₀⁻¹ * t * (h ^ 2)⁻¹
    let w := y⁻¹ * h
    cj h z = h * w ∧ cj y z = h ∧ cj w z = w := by
  let y := cj h a₀
  let z := a₀⁻¹ * t * (h ^ 2)⁻¹
  let w := y⁻¹ * h
  have hh : cj h z = h * w := by
    calc
      _ = h ^ 2 * cj (cj h t) (cj a₀ t)⁻¹ * (h ^ 2)⁻¹ := by unfold z cj; group
      _ = h * y⁻¹ * (h ^ 4)⁻¹ := by rw [fix, box]; unfold y; group
      _ = _ := by
        rw [show (h ^ 4)⁻¹ = h by
          symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_succ']; exact five h]
        unfold w; group
  have hy : cj y z = h := by
    calc
      _ = h ^ 2 * cj h t * (h ^ 2)⁻¹ := by unfold y z cj; group
      _ = _ := by rw [fix]; group
  refine ⟨hh, hy, ?_⟩
  change cj w z = w
  rw [show cj w z = (cj y z)⁻¹ * cj h z by unfold w cj; group, hy, hh, inv_mul_cancel_left]

private theorem shrink (five : Five G) (h y z : G)
    (f : cj h z = h * (y⁻¹ * h)) (g : cj (y⁻¹ * h) z = y⁻¹ * h) :
    Finite (closure ({h, y} : Set G)) := by
  let w := y⁻¹ * h
  have co : Commute z w := by
    change z * w = w * z
    calc
      _ = z * cj w z := by rw [show cj w z = w from g]
      _ = _ := by unfold cj; group
  have e : cj z h = z * w⁻¹ := by
    calc
      _ = z * (h⁻¹ * cj h z)⁻¹ := by unfold cj; group
      _ = _ := by rw [f, inv_mul_cancel_left]
  have ok : Commute z (cj z h) := by
    rw [e]
    exact (Commute.refl z).mul_right co.inv_right
  have p := Fibonacci.finite_pair five ok
  have hh : h ∈ closure ({z, h} : Set G) := subset_closure (by simp)
  have hz : z ∈ closure ({z, h} : Set G) := subset_closure (by simp)
  have hw : w ∈ closure ({z, h} : Set G) := by
    rw [show w = h⁻¹ * cj h z by rw [f, inv_mul_cancel_left]]
    exact mul_mem (inv_mem hh) (mul_mem (mul_mem (inv_mem hz) hh) hz)
  exact subpair p hh (by simpa [w, mul_assoc] using mul_mem hh (inv_mem hw))

def rowBridge (t s : G) : G := cj t s⁻¹ * t⁻¹ * cj t s

theorem pure_row (five : Five G) (t a₀ : G) (co : Commute t (rowBridge t a₀)) :
    Finite (closure ({t, a₀} : Set G)) := by
  let h := cm a₀ (cj a₀ t)⁻¹
  have fw : rowBridge t a₀ = t * h⁻¹ := by unfold rowBridge h cm cj; group
  have f : Commute t (t * h⁻¹) := by rwa [← fw]
  have e : Commute t h := by
    have d := (Commute.refl t).inv_right.mul_right f
    simpa using d.inv_right
  have fix : cj h t = h := by unfold cj; rw [mul_assoc, ← e.eq, inv_mul_cancel_left]
  obtain ⟨f₁, _, g₁⟩ := central_step five a₀ t h fix (boxed five a₀ t h rfl fix)
  have sm : Finite (closure ({h, a₀} : Set G)) :=
    (Single.adjacent five h a₀).mp (shrink five h (cj h a₀) _ f₁ g₁)
  have ha : a₀ ∈ closure ({h, a₀} : Set G) := subset_closure (by simp)
  have hh : h ∈ closure ({h, a₀} : Set G) := subset_closure (by simp)
  have p : Finite (closure ({a₀, (cj a₀ t)⁻¹} : Set G)) := by
    apply (Single.adjacent five a₀ (cj a₀ t)⁻¹).mp
    apply subpair sm ha
    simpa [h, cm] using mul_mem ha hh
  have b : (cj a₀ t)⁻¹ ∈ closure ({a₀, (cj a₀ t)⁻¹} : Set G) := subset_closure (by simp)
  have r : Finite (closure ({a₀, t} : Set G)) :=
    (Single.adjacent five a₀ t).mp
      (subpair p (subset_closure (by simp)) (by simpa using inv_mem b))
  exact subpair r (subset_closure (by simp)) (subset_closure (by simp))

theorem finite_of_test54_comm (five : Five G) (x y : G)
    (co : Commute (x * cj x y) (rowBridge (x * cj x y) (cj x y * x))) :
    Finite (closure ({x, y} : Set G)) := by
  have fin_ts := pure_row five (x * cj x y) (cj x y * x) co
  rw [show cj x y * x = cj (x * cj x y) x by unfold cj; group] at fin_ts
  have fin_tx := (Single.adjacent five (x * cj x y) x).mp fin_ts
  have hx : x ∈ closure ({x * cj x y, x} : Set G) := subset_closure (by simp)
  have hc : x * cj x y ∈ closure ({x * cj x y, x} : Set G) := subset_closure (by simp)
  have fin_xcj : Finite (closure ({x, cj x y} : Set G)) :=
    subpair fin_tx hx (by simpa using mul_mem (inv_mem hx) hc)
  exact (Single.adjacent five x y).mp fin_xcj

def abTest54 : String := "BAbAABAAbABabaaBaabaBAbAABAbaBaabaaBabABAAbAABAbaBaaba"
def certTest54 : Word := [
  B, A, b, A, A, B, A, A, b, A, B, a, b, a, a, B, a, a,
  b, a, B, A, b, A, A, B, A, b, a, B, a, a, b, a, a, B,
  a, b, A, B, A, A, b, A, A, B, A, b, a, B, a, a, b, a]
theorem certTest54_spelling : certTest54.map encode = abTest54.toList := by decide +kernel

def abTest54Lhs26 : String := "aBaabaaBabABAAbAABAbaBaaba"
def certTest54Lhs26 : Word := [
  a, B, a, a, b, a, a, B, a, b, A, B, A, A, b, A, A, B,
  A, b, a, B, a, a, b, a]
theorem certTest54Lhs26_spelling : certTest54Lhs26.map encode = abTest54Lhs26.toList := by
  decide +kernel

def abTest54Rhs28 : String := "BabaaBabABAAbAABAbaBaabaaBab"
def certTest54Rhs28 : Word := [
  B, a, b, a, a, B, a, b, A, B, A, A, b, A, A, B, A, b,
  a, B, a, a, b, a, a, B, a, b]
theorem certTest54Rhs28_spelling : certTest54Rhs28.map encode = abTest54Rhs28.toList := by
  decide +kernel

private def wT54 : Word := [a, B, a, b]
private def wS54 : Word := [B, a, b, a]
private def wBr54 : Word := wCj wT54 (wInv wS54) ++ wInv wT54 ++ wCj wT54 wS54

private theorem eval_w54 (x y : G) :
    eval x y wT54 = x * cj x y ∧
    eval x y wBr54 = rowBridge (x * cj x y) (cj x y * x) := by
  have ht : eval x y wT54 = x * cj x y := by simp [wT54, cj, eval, val, mul_assoc]
  have hs : eval x y wS54 = cj x y * x := by simp [wS54, cj, eval, val, mul_assoc]
  refine ⟨ht, ?_⟩
  simp [wBr54, rowBridge, eval_append, eval_wCj, eval_wInv, ht, hs, mul_assoc]

theorem free_finite_of_test54 (h : eval Free.x Free.y certTest54 = 1) : Finite Free.B := by
  obtain ⟨ht, hbr⟩ := eval_w54 Free.x Free.y
  have co := commute_of_cyc_one (u := wT54) (v := wBr54)
    (cyc := certTest54) (conj := []) (by decide +kernel) h
  rw [ht, hbr] at co
  exact free_finite_of_closure (finite_of_test54_comm Free.five Free.x Free.y co)

theorem free_finite_of_test54_eq
    (h : eval Free.x Free.y certTest54Lhs26 = eval Free.x Free.y certTest54Rhs28) :
    Finite Free.B := by
  obtain ⟨ht, hbr⟩ := eval_w54 Free.x Free.y
  have co := commute_of_runs (u := wT54) (v := wBr54)
    (lhs := certTest54Lhs26) (rhs := certTest54Rhs28) (by decide +kernel) (by decide +kernel) h
  rw [ht, hbr] at co
  exact free_finite_of_closure (finite_of_test54_comm Free.five Free.x Free.y co)

end Test54Criteria

/-! ## 3. Positive31_mirror (`31 = 31` Literal String Reversal) and Positive34 (`34 = 29`) -/
section PositiveCriteria
open Reversal
variable {G : Type*} [Group G]

/-- Pure standard-axiom sufficiency of `SecondFortyTwo.word x y = 1` (bypassing `PC.Good.of_finite`
and `native_decide` in `SecondFortyTwo.pair_iff`). -/
theorem secondFortyTwo_finite_of_zero (h : Five G) (x y : G)
    (zero : SecondFortyTwo.word x y = 1) :
    Finite (closure ({x, y} : Set G)) := by
  have hrev : Rev (x * cj x y) (cm (x * cj x y) x) := by
    rw [SecondFortyTwo.expansion] at zero
    have htr := FortyTwo.to_rev (x * cj x y) (cm (x * cj x y) x)
    simp only [cm, mul_inv_cancel_left] at htr
    exact htr.mp zero
  let s := x * cj x y
  let L := closure ({s, cj s x} : Set G)
  let aL : L := ⟨s, subset_closure (by simp)⟩
  let bL : L := ⟨cj s x, subset_closure (by simp)⟩
  have genL : closure ({aL, bL} : Set L) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton, Subgroup.map_top,
      range_subtype]
    rfl
  have finL : Finite L := by
    apply Axis.finite (fun z : L ↦ Subtype.ext (h z.val)) genL (i := true)
    have he : Rev aL (aL⁻¹ * bL) := Subtype.ext hrev
    simpa only [mul_inv_cancel_left] using (axis aL (aL⁻¹ * bL)).mpr he
  have fin_sx : Finite (closure ({s, x} : Set G)) := (Single.adjacent h s x).mp finL
  have hx : x ∈ closure ({s, x} : Set G) := subset_closure (by simp)
  have hs : s ∈ closure ({s, x} : Set G) := subset_closure (by simp)
  have fin_xcj : Finite (closure ({x, cj x y} : Set G)) :=
    subpair fin_sx hx (by simpa [s] using mul_mem (inv_mem hx) hs)
  exact (Single.adjacent h x y).mp fin_xcj

private def posExpand (c : Char) : List Char :=
  (if c = 'x' then "bbba" else if c = 'y' then "bb" else if c = 'X' then "aaaabb"
    else "bbb").toList

private def posValue (x y : G) (l : List Char) : G :=
  (l.map (fun c ↦ if c = 'a' then x else y)).prod

private theorem posProd (x y : G) (u v : List Char) :
    posValue x y (u ++ v) = posValue x y u * posValue x y v := by simp [posValue]

private def posPush (c : Char) (t : List Char) : List Char :=
  if t.take 4 = List.replicate 4 c then t.drop 4 else c :: t

private def posRed (w : List Char) : List Char := w.foldr posPush []

private theorem posKeep (h : Five G) (x y : G) (w : List Char) :
    posValue x y (posRed w) = posValue x y w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change posValue x y (posPush c (posRed w)) = _
    unfold posPush
    split
    · rename_i e
      have eq := List.take_append_drop 4 (posRed w)
      rw [e] at eq
      change _ = (if c = 'a' then x else y) * posValue x y w
      rw [← ih]
      conv_rhs => rw [← eq, posProd]
      simp only [posValue, List.map_replicate, List.prod_replicate]
      rw [← mul_assoc, ← pow_succ', h, one_mul]
    · change (if c = 'a' then x else y) * posValue x y (posRed w) =
        (if c = 'a' then x else y) * posValue x y w
      rw [ih]

private theorem posSub (h : Five G) (x y : G) (c : Char) :
    posValue x y (posExpand c) = Short.letter (y ^ 3 * x) (y ^ 2) c := by
  have inv4 (g : G) : g ^ 4 = g⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← pow_succ, h]
  have inv2 : (y ^ 2)⁻¹ = y ^ 3 := by rw [inv_eq_iff_mul_eq_one, ← pow_add]; exact h _
  have inv3 : (y ^ 3)⁻¹ = y ^ 2 := by rw [inv_eq_iff_mul_eq_one, ← pow_add]; exact h _
  unfold posExpand Short.letter
  split
  · change y * (y * (y * (x * 1))) = y ^ 3 * x
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
  split
  · change y * (y * 1) = y ^ 2
    simp only [pow_succ, pow_zero, one_mul, mul_one]
  split
  · rw [mul_inv_rev, inv3, ← inv4]
    change x * (x * (x * (x * (y * (y * 1))))) = x ^ 4 * y ^ 2
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
  · rw [inv2]
    change y * (y * (y * 1)) = y ^ 3
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]

private theorem posSubst (h : Five G) (x y : G) (w : List Char) :
    posValue x y (w.flatMap posExpand) = (w.map (Short.letter (y ^ 3 * x) (y ^ 2))).prod := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [List.flatMap_cons, posProd, posSub h, ih, List.map_cons, List.prod_cons]

def abPos34Lhs : String := "bbbaabbbababbbaabbbababbaaabbababb"
def abPos29Rhs : String := "ababbaaabbababbbaabbbababbbaa"
def abPos31Lhs : String := "aabbbababbbaabbbababbaaabbababb"
def abPos31Rhs : String := "bbababbaaabbababbbaabbbababbbaa"
def abPos31Diff62 : String := "aabbbababbbaabbbababbaaabbababbAABBBABABBBAABBBABABBAAABBABABB"

private def posConj : String :=
  "bbbababbaaabbaaaabbbbaaaabbaaabbaaaabbbbaaaabbbaabbbaaaabbbbaaaa"

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem posCert :
    posRed (SecondFortyTwo.letters.toList.flatMap posExpand ++
      (posConj.toList ++ abPos29Rhs.toList)) =
    posRed (posConj.toList ++ abPos34Lhs.toList) := by decide +kernel

theorem pos31_reversal : abPos31Rhs.toList = abPos31Lhs.toList.reverse := by decide +kernel

def certPos34Lhs : Word := [
  b, b, b, a, a, b, b, b, a, b, a, b, b, b, a, a, b, b,
  b, a, b, a, b, b, a, a, a, b, b, a, b, a, b, b]
theorem certPos34Lhs_spelling : certPos34Lhs.map encode = abPos34Lhs.toList := by decide +kernel

def certPos29Rhs : Word := [
  a, b, a, b, b, a, a, a, b, b, a, b, a, b, b, b, a, a,
  b, b, b, a, b, a, b, b, b, a, a]
theorem certPos29Rhs_spelling : certPos29Rhs.map encode = abPos29Rhs.toList := by decide +kernel

def certPos31Lhs : Word := [
  a, a, b, b, b, a, b, a, b, b, b, a, a, b, b, b, a, b,
  a, b, b, a, a, a, b, b, a, b, a, b, b]
theorem certPos31Lhs_spelling : certPos31Lhs.map encode = abPos31Lhs.toList := by decide +kernel

def certPos31Rhs : Word := [
  b, b, a, b, a, b, b, a, a, a, b, b, a, b, a, b, b, b,
  a, a, b, b, b, a, b, a, b, b, b, a, a]
theorem certPos31Rhs_spelling : certPos31Rhs.map encode = abPos31Rhs.toList := by decide +kernel

def certPos31Diff62 : Word := [
  a, a, b, b, b, a, b, a, b, b, b, a, a, b, b, b, a, b,
  a, b, b, a, a, a, b, b, a, b, a, b, b, A, A, B, B, B,
  A, B, A, B, B, B, A, A, B, B, B, A, B, A, B, B, A, A,
  A, B, B, A, B, A, B, B]
theorem certPos31Diff62_spelling : certPos31Diff62.map encode = abPos31Diff62.toList := by
  decide +kernel

private theorem posValue_eq_eval (x y : G) (w : Word)
    (hp : w.all (fun l ↦ l == a || l == b) = true) :
    posValue x y (w.map encode) = eval x y w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rcases l with _ | _ | _ | _
    · change x * posValue x y (w.map encode) = x * eval x y w
      rw [ih hp.2]
    · change y * posValue x y (w.map encode) = y * eval x y w
      rw [ih hp.2]
    · cases hp.1
    · cases hp.1

theorem finite_of_pos34_value (h : Five G) (x y : G)
    (eq : posValue x y abPos34Lhs.toList = posValue x y abPos29Rhs.toList) :
    Finite (closure ({x, y} : Set G)) := by
  have e := congrArg (posValue x y) posCert
  rw [posKeep h, posKeep h, posProd, posProd, posProd, posSubst h, eq] at e
  have hz : SecondFortyTwo.word (y ^ 3 * x) (y ^ 2) = 1 :=
    mul_right_cancel (e.trans (one_mul _).symm)
  have finL := secondFortyTwo_finite_of_zero h (y ^ 3 * x) (y ^ 2) hz
  let L := closure ({y ^ 3 * x, y ^ 2} : Set G)
  have hu : y ^ 3 * x ∈ L := subset_closure (by simp)
  have hv : y ^ 2 ∈ L := subset_closure (by simp)
  have hy : y ∈ L := recover h (n := 2) (by decide) hv
  have hx : x ∈ L := by
    have t := L.mul_mem (L.inv_mem (L.pow_mem hy 3)) hu
    rwa [inv_mul_cancel_left] at t
  exact subpair finL hx hy

theorem finite_of_pos31_value (h : Five G) (x y : G)
    (eq : posValue x y abPos31Lhs.toList = posValue x y abPos31Rhs.toList) :
    Finite (closure ({x, y} : Set G)) := by
  apply finite_of_pos34_value h x y
  rw [show abPos34Lhs.toList = "bbb".toList ++ abPos31Lhs.toList by decide +kernel,
      posProd, eq,
      show abPos31Rhs.toList = "bb".toList ++ abPos29Rhs.toList by decide +kernel,
      posProd]
  have e3 : posValue x y "bbb".toList = y ^ 3 := by
    change y * (y * (y * 1)) = y ^ 3
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
  have e2 : posValue x y "bb".toList = y ^ 2 := by
    change y * (y * 1) = y ^ 2
    simp only [pow_succ, pow_zero, one_mul, mul_one]
  rw [e3, e2, ← mul_assoc, ← pow_add, show 3 + 2 = 5 from rfl, h, one_mul]

theorem free_finite_of_pos34_eq
    (h : eval Free.x Free.y certPos34Lhs = eval Free.x Free.y certPos29Rhs) :
    Finite Free.B := by
  have hl := posValue_eq_eval Free.x Free.y certPos34Lhs (by decide +kernel)
  have hr := posValue_eq_eval Free.x Free.y certPos29Rhs (by decide +kernel)
  rw [certPos34Lhs_spelling] at hl
  rw [certPos29Rhs_spelling] at hr
  exact free_finite_of_closure (finite_of_pos34_value Free.five Free.x Free.y (hl.trans (h.trans hr.symm)))

theorem free_finite_of_pos31_eq
    (h : eval Free.x Free.y certPos31Lhs = eval Free.x Free.y certPos31Rhs) :
    Finite Free.B := by
  have hl := posValue_eq_eval Free.x Free.y certPos31Lhs (by decide +kernel)
  have hr := posValue_eq_eval Free.x Free.y certPos31Rhs (by decide +kernel)
  rw [certPos31Lhs_spelling] at hl
  rw [certPos31Rhs_spelling] at hr
  exact free_finite_of_closure (finite_of_pos31_value Free.five Free.x Free.y (hl.trans (h.trans hr.symm)))

theorem free_finite_of_pos31_diff62
    (h : eval Free.x Free.y certPos31Diff62 = 1) : Finite Free.B := by
  have hd : eval Free.x Free.y (certPos31Lhs ++ wInv certPos31Rhs) = 1 := by
    rw [eval_eq_of_run (w₂ := certPos31Diff62) (by decide +kernel)]
    exact h
  rw [eval_append, eval_wInv, mul_inv_eq_one] at hd
  exact free_finite_of_pos31_eq hd

end PositiveCriteria

/-! ## 4. Triple125 (`88` Letters / `44 = 44` `bidir-eq`) First and Mixed Families -/
section Triple125Criteria
variable {G : Type*} [Group G]

def firstStep (a₀ b₀ : G) (l : ℕ) : G :=
  (cj a₀ b₀) ^ l * (cj a₀ (b₀ ^ 3)) ^ l * (cj a₀ (b₀ ^ 2)) ^ l * (cj a₀ (b₀ ^ 4)) ^ l

def mixedStep (a₀ b₀ : G) (l : ℕ) : G :=
  (cj a₀ (b₀ ^ 2)) ^ l * ((cj a₀ (b₀ ^ 3)) ^ l)⁻¹ * ((cj a₀ (b₀ ^ 2)) ^ l)⁻¹ * (cj a₀ (b₀ ^ 3)) ^ l

private theorem strideTwoNorm (five : Five G) (p b₀ : G) :
    p * (cj p (b₀ ^ 2) * cj p (b₀ ^ 4)) * (cj p b₀ * cj p (b₀ ^ 3)) = 1 := by
  have h : p * (cj p (b₀ ^ 2) * cj p (b₀ ^ 4)) * (cj p (b₀ ^ 6) * cj p (b₀ ^ 8)) = 1 := by
    calc
      _ = (p * (b₀ ^ 2)⁻¹) ^ 5 * (b₀ ^ 2) ^ 5 := by
        unfold cj
        have expand (u : G) : u ^ 5 = u * u * u * u * u := by simp only [pow_succ, pow_zero, one_mul]
        rw [expand (p * (b₀ ^ 2)⁻¹)]
        group
      _ = 1 := by rw [five, five, one_mul]
  rwa [show b₀ ^ 6 = b₀ by rw [pow_succ, five, one_mul],
       show b₀ ^ 8 = b₀ ^ 3 by rw [show 8 = 5 + 3 from rfl, pow_add, five, one_mul]] at h

private theorem strideOneNorm (five : Five G) (p b₀ : G) :
    p * cj p b₀ * cj p (b₀ ^ 2) * cj p (b₀ ^ 3) * cj p (b₀ ^ 4) = 1 := by
  calc
    _ = (p * b₀⁻¹) ^ 5 * b₀ ^ 5 := by
      unfold cj
      have expand (u : G) : u ^ 5 = u * u * u * u * u := by simp only [pow_succ, pow_zero, one_mul]
      rw [expand (p * b₀⁻¹)]
      group
    _ = 1 := by rw [five, five, one_mul]

private theorem strideShift (five : Five G) (p b₀ : G) :
    cj (cj p (b₀ ^ 2) * cj p (b₀ ^ 4)) (b₀ ^ 4) = cj p b₀ * cj p (b₀ ^ 3) := by
  calc
    _ = cj p (b₀ ^ 6) * cj p (b₀ ^ 8) := by unfold cj; group
    _ = _ := by
      rw [show b₀ ^ 6 = b₀ by rw [pow_succ, five, one_mul],
          show b₀ ^ 8 = b₀ ^ 3 by rw [show 8 = 5 + 3 from rfl, pow_add, five, one_mul]]

private theorem cj_pow (a₀ t : G) (l : ℕ) : (cj a₀ t) ^ l = cj (a₀ ^ l) t := by
  simpa only [cj, MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj t⁻¹) a₀ l).symm

theorem first_finite_row (five : Five G) (a₀ b₀ : G) (l : ℕ) (hl : l % 5 ≠ 0)
    (fin : Finite (closure ({a₀, firstStep a₀ b₀ l} : Set G))) :
    Finite (closure ({a₀, b₀} : Set G)) := by
  let p := a₀ ^ l
  let U := cj p (b₀ ^ 2) * cj p (b₀ ^ 4)
  let V := cj p b₀ * cj p (b₀ ^ 3)
  have w : firstStep a₀ b₀ l = V * U := by simp only [firstStep, p, U, V, cj_pow, mul_assoc]
  have z : p * U * V = 1 := strideTwoNorm five p b₀
  have eq : U * V = p⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc])
  have conj : cj p U = (firstStep a₀ b₀ l)⁻¹ := by
    rw [w, ← inv_inj, inv_inv, show (cj p U)⁻¹ = cj p⁻¹ U by unfold cj; group, ← eq]
    unfold cj; group
  let H := closure ({a₀, firstStep a₀ b₀ l} : Set G)
  have hp : p ∈ H := H.pow_mem (subset_closure (by simp)) l
  have hc : cj p U ∈ H := by rw [conj]; exact H.inv_mem (subset_closure (by simp))
  let I := closure ({p, U} : Set G)
  have fi : Finite I := (Single.adjacent five p U).mp (subpair fin hp hc)
  have hu : U ∈ I := subset_closure (by simp)
  have hv : cj U (b₀ ^ 4) ∈ I := by
    rw [show cj U (b₀ ^ 4) = V from strideShift five p b₀, eq_inv_of_mul_eq_one_right z]
    exact I.inv_mem (I.mul_mem (subset_closure (by simp)) hu)
  let J := closure ({U, b₀ ^ 4} : Set G)
  have fj : Finite J := (Single.adjacent five U (b₀ ^ 4)).mp (subpair fi hu hv)
  have hb : b₀ ∈ J := recover five (n := 4) (by decide) (subset_closure (by simp))
  have hv' : V ∈ J := by
    rw [show V = cj U (b₀ ^ 4) from (strideShift five p b₀).symm, cj]
    have m := J.pow_mem hb 4
    exact J.mul_mem (J.mul_mem (J.inv_mem m) (subset_closure (by simp))) m
  have hp' : p ∈ J := by
    rw [← inv_mem_iff, ← eq]
    exact J.mul_mem (subset_closure (by simp)) hv'
  exact subpair fj (recover five hl hp') hb

theorem mixed_finite_row (five : Five G) (a₀ b₀ : G) (l : ℕ) (hl : l % 5 ≠ 0)
    (fin : Finite (closure ({a₀, mixedStep a₀ b₀ l} : Set G))) :
    Finite (closure ({a₀, b₀} : Set G)) := by
  let p := a₀ ^ l
  let A₁ := cj p b₀
  let B₂ := cj p (b₀ ^ 2)
  let C₃ := cj p (b₀ ^ 3)
  let D₄ := cj p (b₀ ^ 4)
  let U := B₂ * D₄
  let V := A₁ * C₃
  have n₁ : p * A₁ * B₂ * C₃ * D₄ = 1 := strideOneNorm five p b₀
  have n₂ : p * U * V = 1 := strideTwoNorm five p b₀
  have d : D₄ * (p * A₁) = C₃⁻¹ * B₂⁻¹ := by rw [eq_inv_of_mul_eq_one_right n₁]; group
  have r : mixedStep a₀ b₀ l = U * p * V := by
    rw [mixedStep, cj_pow, cj_pow]
    change B₂ * C₃⁻¹ * B₂⁻¹ * C₃ = B₂ * D₄ * p * (A₁ * C₃)
    rw [show B₂ * D₄ * p * (A₁ * C₃) = B₂ * (D₄ * (p * A₁)) * C₃ by group, d]
    group
  have hconj : a₀ ^ l * mixedStep a₀ b₀ l = cj p V := by
    rw [r]
    change p * (U * p * V) = cj p V
    rw [← mul_assoc p _ V, ← mul_assoc p U p, eq_inv_of_mul_eq_one_left n₂, cj]
  let H := closure ({a₀, mixedStep a₀ b₀ l} : Set G)
  have hp : p ∈ H := H.pow_mem (subset_closure (by simp)) l
  have hc : cj p V ∈ H := by rw [← hconj]; exact H.mul_mem hp (subset_closure (by simp))
  let I := closure ({p, V} : Set G)
  have fi : Finite I := (Single.adjacent five p V).mp (subpair fin hp hc)
  have hp' : p ∈ I := subset_closure (by simp)
  have hv : V ∈ I := subset_closure (by simp)
  have eq : U * V = p⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact n₂)
  have hu : U ∈ I := by
    rw [← mul_inv_cancel_right U V, eq]
    exact I.mul_mem (I.inv_mem hp') (I.inv_mem hv)
  have hw : firstStep a₀ b₀ l ∈ I := by
    rw [show firstStep a₀ b₀ l = V * U by simp only [firstStep, p, U, V, A₁, B₂, C₃, D₄, cj_pow, mul_assoc]]
    exact I.mul_mem hv hu
  exact first_finite_row five a₀ b₀ l hl (subpair fi (recover five hl hp') hw)

def wL21 : Word := [
  A, B, a, b, A, B, B, a, b, A, b, a, b, A, B, B, a, b,
  A, B, a]
def wM21 : Word := [
  A, B, B, a, b, A, B, a, B, A, b, a, B, A, B, a, b, A,
  B, B, a]

private theorem eval_wL21 (five : Five G) (x y : G) :
    eval x y wL21 = firstStep y (cj y x) 1 := by
  have hy3 : y * y * y = y⁻¹ * y⁻¹ := by
    apply mul_right_cancel (b := y * y)
    calc
      (y * y * y) * (y * y) = y ^ 5 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := five y
      _ = (y⁻¹ * y⁻¹) * (y * y) := by group
  have hy4 : y * y * y * y = y⁻¹ := by
    apply mul_right_cancel (b := y)
    calc
      (y * y * y * y) * y = y ^ 5 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := five y
      _ = y⁻¹ * y := by group
  have hd2 : (cj y x) ^ 2 = x⁻¹ * (y * y) * x := by unfold cj; simp only [pow_two]; group
  have hd3 : (cj y x) ^ 3 = x⁻¹ * (y⁻¹ * y⁻¹) * x := by
    calc
      (cj y x) ^ 3 = x⁻¹ * (y * y * y) * x := by
        unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
      _ = x⁻¹ * (y⁻¹ * y⁻¹) * x := by rw [hy3]
  have hd4 : (cj y x) ^ 4 = x⁻¹ * y⁻¹ * x := by
    calc
      (cj y x) ^ 4 = x⁻¹ * (y * y * y * y) * x := by
        unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
      _ = x⁻¹ * y⁻¹ * x := by rw [hy4]
  rw [firstStep, pow_one, pow_one, pow_one, pow_one, hd2, hd3, hd4]
  simp only [wL21, cj, eval, List.map, List.prod_cons, List.prod_nil, val]
  group
  have hz5 : y ^ (5 : ℤ) = 1 := by exact_mod_cast five y
  have hz3 : y ^ (3 : ℤ) = y ^ (-2 : ℤ) := by
    calc
      y ^ (3 : ℤ) = y ^ (3 : ℤ) * (y ^ (5 : ℤ))⁻¹ := by rw [hz5, inv_one, mul_one]
      _ = y ^ (-2 : ℤ) := by group
  have hz4 : y ^ (-4 : ℤ) = y := by
    calc
      y ^ (-4 : ℤ) = y ^ (-4 : ℤ) * y ^ (5 : ℤ) := by rw [hz5, mul_one]
      _ = y := by group
  have h3mul (g : G) : g * y * y * y = g * y ^ (-2 : ℤ) := by
    calc
      g * y * y * y = g * (y * y * y) := by simp only [mul_assoc]
      _ = g * (y⁻¹ * y⁻¹) := by rw [hy3]
      _ = g * y ^ (-2 : ℤ) := by group
  rw [hz3, hz4, h3mul]

private theorem eval_wM21 (five : Five G) (x y : G) :
    eval x y wM21 = mixedStep y (cj y x) 1 := by
  have hy3 : y * y * y = y⁻¹ * y⁻¹ := by
    apply mul_right_cancel (b := y * y)
    calc
      (y * y * y) * (y * y) = y ^ 5 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := five y
      _ = (y⁻¹ * y⁻¹) * (y * y) := by group
  have hd2 : (cj y x) ^ 2 = x⁻¹ * (y * y) * x := by unfold cj; simp only [pow_two]; group
  have hd3 : (cj y x) ^ 3 = x⁻¹ * (y⁻¹ * y⁻¹) * x := by
    calc
      (cj y x) ^ 3 = x⁻¹ * (y * y * y) * x := by
        unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
      _ = x⁻¹ * (y⁻¹ * y⁻¹) * x := by rw [hy3]
  rw [mixedStep, pow_one, pow_one, hd2, hd3]
  simp only [wM21, cj, eval, List.map, List.prod_cons, List.prod_nil, val]
  group
  have hz5 : y ^ (5 : ℤ) = 1 := by exact_mod_cast five y
  have hzp4 : y ^ (4 : ℤ) = y ^ (-1 : ℤ) := by
    calc
      y ^ (4 : ℤ) = y ^ (4 : ℤ) * (y ^ (5 : ℤ))⁻¹ := by rw [hz5, inv_one, mul_one]
      _ = y ^ (-1 : ℤ) := by group
  have hz4 : y ^ (-4 : ℤ) = y := by
    calc
      y ^ (-4 : ℤ) = y ^ (-4 : ℤ) * y ^ (5 : ℤ) := by rw [hz5, mul_one]
      _ = y := by group
  rw [hzp4, hz4]

def abTriple125L : String := "BAbaBAbbaBABaBAbbaBAbaBABabABBabAbabABBabABabAbaBAbbaBABaBAbbaBAbabABabABBabAbabABBabABa"
def certTriple125L : Word := [
  B, A, b, a, B, A, b, b, a, B, A, B, a, B, A, b, b, a,
  B, A, b, a, B, A, B, a, b, A, B, B, a, b, A, b, a, b,
  A, B, B, a, b, A, B, a, b, A, b, a, B, A, b, b, a, B,
  A, B, a, B, A, b, b, a, B, A, b, a, b, A, B, a, b, A,
  B, B, a, b, A, b, a, b, A, B, B, a, b, A, B, a]
theorem certTriple125L_spelling : certTriple125L.map encode = abTriple125L.toList := by
  decide +kernel

def abTriple125LLhs44 : String := "bAbaBAbbaBABaBAbbaBAbabABabABBabAbabABBabABa"
def certTriple125LLhs44 : Word := [
  b, A, b, a, B, A, b, b, a, B, A, B, a, B, A, b, b, a,
  B, A, b, a, b, A, B, a, b, A, B, B, a, b, A, b, a, b,
  A, B, B, a, b, A, B, a]
theorem certTriple125LLhs44_spelling :
    certTriple125LLhs44.map encode = abTriple125LLhs44.toList := by decide +kernel

def abTriple125LRhs44 : String := "AbaBAbbaBABaBAbbaBAbabABabABBabAbabABBabABab"
def certTriple125LRhs44 : Word := [
  A, b, a, B, A, b, b, a, B, A, B, a, B, A, b, b, a, B,
  A, b, a, b, A, B, a, b, A, B, B, a, b, A, b, a, b, A,
  B, B, a, b, A, B, a, b]
theorem certTriple125LRhs44_spelling :
    certTriple125LRhs44.map encode = abTriple125LRhs44.toList := by decide +kernel

def abTriple125M : String := "BAbbaBAbabABabAbaBAbbaBABBabABaBAbaBABabABBabAbbaBAbabABabAbaBAbbabABBabABaBAbaBABabABBa"
def certTriple125M : Word := [
  B, A, b, b, a, B, A, b, a, b, A, B, a, b, A, b, a, B,
  A, b, b, a, B, A, B, B, a, b, A, B, a, B, A, b, a, B,
  A, B, a, b, A, B, B, a, b, A, b, b, a, B, A, b, a, b,
  A, B, a, b, A, b, a, B, A, b, b, a, b, A, B, B, a, b,
  A, B, a, B, A, b, a, B, A, B, a, b, A, B, B, a]
theorem certTriple125M_spelling : certTriple125M.map encode = abTriple125M.toList := by
  decide +kernel

def abTriple125MLhs44 : String := "bAbbaBAbabABabAbaBAbbabABBabABaBAbaBABabABBa"
def certTriple125MLhs44 : Word := [
  b, A, b, b, a, B, A, b, a, b, A, B, a, b, A, b, a, B,
  A, b, b, a, b, A, B, B, a, b, A, B, a, B, A, b, a, B,
  A, B, a, b, A, B, B, a]
theorem certTriple125MLhs44_spelling :
    certTriple125MLhs44.map encode = abTriple125MLhs44.toList := by decide +kernel

def abTriple125MRhs44 : String := "AbbaBAbabABabAbaBAbbabABBabABaBAbaBABabABBab"
def certTriple125MRhs44 : Word := [
  A, b, b, a, B, A, b, a, b, A, B, a, b, A, b, a, B, A,
  b, b, a, b, A, B, B, a, b, A, B, a, B, A, b, a, B, A,
  B, a, b, A, B, B, a, b]
theorem certTriple125MRhs44_spelling :
    certTriple125MRhs44.map encode = abTriple125MRhs44.toList := by decide +kernel

theorem finite_of_triple125L_comm (five : Five G) (x y : G)
    (co : Commute y (cj y (eval x y wL21))) :
    Finite (closure ({x, y} : Set G)) := by
  rw [eval_wL21 five x y] at co
  have h := (Single.adjacent five y x).mp
    (first_finite_row five y (cj y x) 1 (by decide) (Fibonacci.finite_pair five co))
  rw [Set.pair_comm]
  exact h

theorem finite_of_triple125M_comm (five : Five G) (x y : G)
    (co : Commute y (cj y (eval x y wM21))) :
    Finite (closure ({x, y} : Set G)) := by
  rw [eval_wM21 five x y] at co
  have h := (Single.adjacent five y x).mp
    (mixed_finite_row five y (cj y x) 1 (by decide) (Fibonacci.finite_pair five co))
  rw [Set.pair_comm]
  exact h

theorem free_finite_of_triple125L (h : eval Free.x Free.y certTriple125L = 1) : Finite Free.B := by
  have co := commute_of_cyc_one (u := [b]) (v := wCj [b] wL21)
    (cyc := certTriple125L) (conj := []) (by decide +kernel) h
  rw [eval_wCj] at co
  have hb : eval Free.x Free.y [b] = Free.y := by simp [eval, val]
  rw [hb] at co
  exact free_finite_of_closure (finite_of_triple125L_comm Free.five Free.x Free.y co)

theorem free_finite_of_triple125L_eq
    (h : eval Free.x Free.y certTriple125LLhs44 = eval Free.x Free.y certTriple125LRhs44) :
    Finite Free.B := by
  have co := commute_of_runs (u := [b]) (v := wCj [b] wL21)
    (lhs := certTriple125LLhs44) (rhs := certTriple125LRhs44)
    (by decide +kernel) (by decide +kernel) h
  rw [eval_wCj] at co
  have hb : eval Free.x Free.y [b] = Free.y := by simp [eval, val]
  rw [hb] at co
  exact free_finite_of_closure (finite_of_triple125L_comm Free.five Free.x Free.y co)

theorem free_finite_of_triple125M (h : eval Free.x Free.y certTriple125M = 1) : Finite Free.B := by
  have co := commute_of_cyc_one (u := [b]) (v := wCj [b] wM21)
    (cyc := certTriple125M) (conj := []) (by decide +kernel) h
  rw [eval_wCj] at co
  have hb : eval Free.x Free.y [b] = Free.y := by simp [eval, val]
  rw [hb] at co
  exact free_finite_of_closure (finite_of_triple125M_comm Free.five Free.x Free.y co)

theorem free_finite_of_triple125M_eq
    (h : eval Free.x Free.y certTriple125MLhs44 = eval Free.x Free.y certTriple125MRhs44) :
    Finite Free.B := by
  have co := commute_of_runs (u := [b]) (v := wCj [b] wM21)
    (lhs := certTriple125MLhs44) (rhs := certTriple125MRhs44)
    (by decide +kernel) (by decide +kernel) h
  rw [eval_wCj] at co
  have hb : eval Free.x Free.y [b] = Free.y := by simp [eval, val]
  rw [hb] at co
  exact free_finite_of_closure (finite_of_triple125M_comm Free.five Free.x Free.y co)

end Triple125Criteria

/-! ## 5. Conditional Shear-Partner Criteria (`HWW98` `[g₁₁, g₉] = 1` and `PC608` `[T, a] = 1`) -/
section ShearPartnerCriteria
open Engel

def hwwU5 {G : Type*} [Group G] (x y : G) : G := cm (cm y x) y
def pcU6 {G : Type*} [Group G] (x y : G) : G := cm (hwwU5 x y) y
def hwwG9 {G : Type*} [Group G] (x y : G) : G := seq (hwwU5 x y) x 2
def hwwG11 {G : Type*} [Group G] (x y : G) : G := seq (hwwU5 x y) x 3
def pcT {G : Type*} [Group G] (x y : G) : G := seq (pcU6 x y) x 4

private theorem pair_map_hom {G : Type*} [Group G] {u v : G}
    (fin : Finite (closure ({u, v} : Set G))) (f : G →* G) :
    Finite (closure ({f u, f v} : Set G)) := by
  have hf : ((closure ({u, v} : Set G) : Set G)).Finite := fin
  have im := hf.image f
  rw [← Subgroup.coe_map, MonoidHom.map_closure, Set.image_pair] at im
  exact im

private theorem free_finite_of_shear_fixed (u : Free.B)
    (hcent : Finite (centralizer ({u} : Set Free.B)))
    (hfix : Free.subst (Free.y * Free.x) Free.y u = u)
    (hfin : Finite (closure ({u, Free.x} : Set Free.B))) :
    Finite Free.B := by
  have _ := hcent
  obtain ⟨M, fm, _, mem, _, _⟩ := Engel.finite_block Free.five u
  have hx : Free.x ∈ M := (mem Free.x).mpr (by rwa [Set.pair_comm])
  have hyx_fin : Finite (closure ({u, Free.y * Free.x} : Set Free.B)) := by
    have im := pair_map_hom hfin (Free.subst (Free.y * Free.x) Free.y)
    have hfx : Free.subst (Free.y * Free.x) Free.y Free.x = Free.y * Free.x := by simp [Free.subst]
    rwa [hfix, hfx] at im
  have hyx : Free.y * Free.x ∈ M := (mem (Free.y * Free.x)).mpr (by rwa [Set.pair_comm])
  have hy : Free.y ∈ M := by
    simpa only [mul_inv_cancel_right] using M.mul_mem hyx (M.inv_mem hx)
  exact free_finite_of_closure (subpair fm hx hy)

def abHWW98 : String := "ABABabAbaBaBAbabaaBABabAbABaBAbabABABabAbaBaBAbabABABabAbABaBAbabaaBABabAbaBaBAbabABABabAbABaBAbab"
def certHWW98 : Word := [
  A, B, A, B, a, b, A, b, a, B, a, B, A, b, a, b, a, a,
  B, A, B, a, b, A, b, A, B, a, B, A, b, a, b, A, B, A,
  B, a, b, A, b, a, B, a, B, A, b, a, b, A, B, A, B, a,
  b, A, b, A, B, a, B, A, b, a, b, a, a, B, A, B, a, b,
  A, b, a, B, a, B, A, b, a, b, A, B, A, B, a, b, A, b,
  A, B, a, B, A, b, a, b]
theorem certHWW98_spelling : certHWW98.map encode = abHWW98.toList := by decide +kernel

def abHWW98Lhs36 : String := "ABABabAbaBaBAbabAABABabAbABaBAbabaaa"
def certHWW98Lhs36 : Word := [
  A, B, A, B, a, b, A, b, a, B, a, B, A, b, a, b, A, A,
  B, A, B, a, b, A, b, A, B, a, B, A, b, a, b, a, a, a]
theorem certHWW98Lhs36_spelling : certHWW98Lhs36.map encode = abHWW98Lhs36.toList := by
  decide +kernel

def abHWW98Rhs68 : String := "AABABabAbaBaBAbabABABabAbABaBAbabaaBABabAbaBaBAbabABABabAbABaBAbabaa"
def certHWW98Rhs68 : Word := [
  A, A, B, A, B, a, b, A, b, a, B, a, B, A, b, a, b, A,
  B, A, B, a, b, A, b, A, B, a, B, A, b, a, b, a, a, B,
  A, B, a, b, A, b, a, B, a, B, A, b, a, b, A, B, A, B,
  a, b, A, b, A, B, a, B, A, b, a, b, a, a]
theorem certHWW98Rhs68_spelling : certHWW98Rhs68.map encode = abHWW98Rhs68.toList := by
  decide +kernel

private def wU5 : Word := wCm (wCm [b] [a]) [b]
private def wU6 : Word := wCm wU5 [b]
private def wG9 : Word := wCm (wCm wU5 [a]) [a]
private def wG11 : Word := wCm wG9 [a]
private def wPcT : Word := wCm (wCm (wCm (wCm wU6 [a]) [a]) [a]) [a]

def certPC608 : Word := run (wCj (wCm wPcT [a]) [A, A, A, A]) []
theorem certPC608_length : certPC608.length = 608 := by decide +kernel

private theorem eval_wG9_wPcT :
    eval Free.x Free.y wG9 = hwwG9 Free.x Free.y ∧
    eval Free.x Free.y wG11 = cm (hwwG9 Free.x Free.y) Free.x ∧
    eval Free.x Free.y wPcT = pcT Free.x Free.y := by
  have ha : eval Free.x Free.y [a] = Free.x := by simp [eval, val]
  have hb : eval Free.x Free.y [b] = Free.y := by simp [eval, val]
  have hu5 : eval Free.x Free.y wU5 = hwwU5 Free.x Free.y := by
    simp only [wU5, hwwU5, eval_wCm, ha, hb]
  have hu6 : eval Free.x Free.y wU6 = pcU6 Free.x Free.y := by
    simp only [wU6, pcU6, eval_wCm, hu5, hb]
  have hg9 : eval Free.x Free.y wG9 = hwwG9 Free.x Free.y := by
    simp only [wG9, hwwG9, seq, eval_wCm, hu5, ha]
  have hg11 : eval Free.x Free.y wG11 = cm (hwwG9 Free.x Free.y) Free.x := by
    simp only [wG11, eval_wCm, hg9, ha]
  have hT : eval Free.x Free.y wPcT = pcT Free.x Free.y := by
    simp only [wPcT, pcT, seq, eval_wCm, hu6, ha]
  exact ⟨hg9, hg11, hT⟩

theorem free_finite_of_hww98_g9_comm
    (hcent : Finite (centralizer ({hwwU5 Free.x Free.y} : Set Free.B)))
    (co : Commute (hwwG9 Free.x Free.y) (cj (hwwG9 Free.x Free.y) Free.x)) :
    Finite Free.B := by
  have fin9 : Finite (closure ({hwwG9 Free.x Free.y, Free.x} : Set Free.B)) :=
    Fibonacci.finite_pair Free.five co
  have fin5 : Finite (closure ({hwwU5 Free.x Free.y, Free.x} : Set Free.B)) :=
    (Engel.iterate Free.five (hwwU5 Free.x Free.y) Free.x 2).mp fin9
  have hfx : Free.subst (Free.y * Free.x) Free.y Free.x = Free.y * Free.x := by simp [Free.subst]
  have hfy : Free.subst (Free.y * Free.x) Free.y Free.y = Free.y := by simp [Free.subst]
  have hfix : Free.subst (Free.y * Free.x) Free.y (hwwU5 Free.x Free.y) = hwwU5 Free.x Free.y := by
    simp only [hwwU5, cm, cj, map_mul, map_inv, hfx, hfy]
    group
  exact free_finite_of_shear_fixed (hwwU5 Free.x Free.y) hcent hfix fin5

theorem free_finite_of_hww98
    (hcent : Finite (centralizer ({hwwU5 Free.x Free.y} : Set Free.B)))
    (h : eval Free.x Free.y certHWW98 = 1) : Finite Free.B := by
  have co11 := commute_of_cyc_one (u := wG11) (v := wG9)
    (cyc := certHWW98) (conj := [a, a]) (by decide +kernel) h
  obtain ⟨hg9, hg11, _⟩ := eval_wG9_wPcT
  rw [hg11, hg9] at co11
  have co9 : Commute (hwwG9 Free.x Free.y) (cj (hwwG9 Free.x Free.y) Free.x) := by
    have d := (Commute.refl (hwwG9 Free.x Free.y)).mul_left co11
    simpa [cm, mul_inv_cancel_left] using d.symm
  exact free_finite_of_hww98_g9_comm hcent co9

theorem free_finite_of_hww98_eq
    (hcent : Finite (centralizer ({hwwU5 Free.x Free.y} : Set Free.B)))
    (h : eval Free.x Free.y certHWW98Lhs36 = eval Free.x Free.y certHWW98Rhs68) :
    Finite Free.B := by
  have co := commute_of_runs (u := wG9) (v := wCj wG9 [a])
    (lhs := certHWW98Lhs36) (rhs := certHWW98Rhs68) (by decide +kernel) (by decide +kernel) h
  obtain ⟨hg9, _, _⟩ := eval_wG9_wPcT
  have ha : eval Free.x Free.y [a] = Free.x := by simp [eval, val]
  rw [eval_wCj, hg9, ha] at co
  exact free_finite_of_hww98_g9_comm hcent co

theorem free_finite_of_pc608
    (hcent : Finite (centralizer ({pcU6 Free.x Free.y} : Set Free.B)))
    (h : eval Free.x Free.y certPC608 = 1) : Finite Free.B := by
  have coT := commute_of_cyc_one (u := wPcT) (v := [a])
    (cyc := certPC608) (conj := [a, a, a, a]) (by decide +kernel) h
  obtain ⟨_, _, hT⟩ := eval_wG9_wPcT
  have ha : eval Free.x Free.y [a] = Free.x := by simp [eval, val]
  rw [hT, ha] at coT
  have hseq2 : seq (seq (pcU6 Free.x Free.y) Free.x 3) Free.x 2 = 1 := by
    change cm (pcT Free.x Free.y) Free.x = 1
    calc
      cm (pcT Free.x Free.y) Free.x =
          (pcT Free.x Free.y)⁻¹ * Free.x⁻¹ * (pcT Free.x Free.y * Free.x) := by
        unfold cm cj; group
      _ = (pcT Free.x Free.y)⁻¹ * Free.x⁻¹ * (Free.x * pcT Free.x Free.y) := by rw [coT.eq]
      _ = 1 := by group
  have finT : Finite (closure ({pcU6 Free.x Free.y, Free.x} : Set Free.B)) :=
    (Engel.iterate Free.five (pcU6 Free.x Free.y) Free.x 3).mp
      (Engel.finite_of_zero Free.five hseq2)
  have hfx : Free.subst (Free.y * Free.x) Free.y Free.x = Free.y * Free.x := by simp [Free.subst]
  have hfy : Free.subst (Free.y * Free.x) Free.y Free.y = Free.y := by simp [Free.subst]
  have hfix : Free.subst (Free.y * Free.x) Free.y (pcU6 Free.x Free.y) = pcU6 Free.x Free.y := by
    simp only [pcU6, hwwU5, cm, cj, map_mul, map_inv, hfx, hfy]
    group
  exact free_finite_of_shear_fixed (pcU6 Free.x Free.y) hcent hfix finT

end ShearPartnerCriteria

end Burnside.ShortCriteria

end Burnside5
