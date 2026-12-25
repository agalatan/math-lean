-- gemini-6135, #880
import GlobalPerimeterAndCoverObstructions

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#880; Refs #792, #867),
importing `GlobalPerimeterAndCoverObstructions` (zero `HWW`, zero warnings, zero `sorry`,
zero `native_decide`, standard axioms only):

1. **Finite `ℤ/25ℤ` Wreath-Shift Probe `Wreath25` & All Six Projective-Line Fifth-Power Mass
   Equations (`wreath25_good_pow_five_and_mass`, `projective_line_fifth_power_mass_zero`):**
   - Formalizes the finite semidirect product `Wreath25 := (ZMod 5 → ZMod 25) ⋊ ZMod 5`
     (`(f, s) * (g, t) = (fun i ↦ f i + g (i + s), s + t)`) and its trace-zero / mod-`5`-uniform
     subgroup `WreathGoodSub` (`∑ i, f i = 0` in `ZMod 25` and `f i ≡ f 0 (mod 5)` for all `i`),
     proving that `(x ^ 5) = 1` whenever `x.s ≠ 0` while `(x ^ 5) = (fun _ ↦ 5 * x.f 0, 0)` when
     `x.s = 0`.
   - Using the uniform trace-zero probe `fProbe = (4, -1, -1, -1, -1) ∈ (ZMod 25)⁵`, proves that
     every literal fifth-power identity `(qs.map (· ^ 5)).prod = 1` in `FreeGroup (Fin 2)` satisfies
     all projective-line mass equations: for all `l₁ l₂ m₁ m₂ : ZMod 5`,
     `∑_{q ∈ qs : l₁ exp_a(q) + l₂ exp_b(q) = 0} (m₁ exp_a(q) + m₂ exp_b(q)) = 0 ∈ ZMod 5`.

2. **Discrete Heisenberg Group `Heis5` & Universal `End(F₂)`-Equivariance of `Z₀`
   (`heis5_exponent_five_center_and_endo`, `z0_endomorphism_equivariance`,
   `z0_ker_closure_properties`):**
   - Formalizes `Heis5` (`(ZMod 5)³` with `(x₁, y₁, z₁) * (x₂, y₂, z₂) =
     (x₁ + x₂, y₁ + y₂, z₁ + z₂ + y₁ x₂)`), proves `IsExponentFive Heis5`, characterizes its
     center `{g | g.x = 0 ∧ g.y = 0}`, and constructs the universal endomorphism lifting
     `heisEndo A B : Heis5 →* Heis5` factoring `heisHom ∘ ψ` for every `ψ ∈ End(FreeGroup (Fin 2))`.
   - Combines `heisEndo` with `projective_line_fifth_power_mass_zero` (using the identity
     `3 c (α x + β y)² = 3 c α² x² + 3 c β² y² + c α β x y` over `ZMod 5` on rank-`1` kernels) to
     prove **Universal `End(F₂)`-Equivariance**: for **every** endomorphism
     `ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)` (both invertible `det ≠ 0` and singular `det = 0`)
     and every literal fifth-power identity `(qs.map (· ^ 5)).prod = 1`,
     `listZ0 (qs.map ψ) = endoDet5 ψ * listZ0 qs`, together with full syzygy closure of `ker(Z₀)`.

3. **Universal Central Extension `1 → ⟨ω̄⟩ → G̃_* → B(2,5) → 1`, Three-Way `LF11` Equivalence, and
   Pure-Mathlib Residual Kernel Theorem (`gstar_central_extension_and_lf11_equivalence`,
   `z0_rigidity_forces_nontrivial_kernel_below_cover`):**
   - Constructs `GStarTilde := FreeGroup (Fin 2) ⧸ kStarRelators` killing all nonzero-vector fifth
     powers `u⁵` and all twisted zero-vector fifth powers `q⁵ (ω⁻¹)^{φ(q)}` (`ω = [b, a]⁵`),
     proving `kStarRelators ≤ burnside25Relators`, `kStarRelators ⊔ ⟨ω⟩ = burnside25Relators`,
     `ω̄ ∈ Z(GStarTilde)`, `ω̄⁵ = 1`, and the exact three-way equivalence between `Z₀ ≡ 0` on literal
     `F₂`-identities, `ω̄ ≠ 1` in `GStarTilde`, and existence of an `F₂`-conjugation-invariant
     character `ν : F₂⁵ →* Multiplicative (ZMod 5)` killing nonzero-vector fifth powers with
     `ν(ω) = 1`.
   - Proves without any HWW axiom that if `Z₀ ≡ 0` on literal `F₂`-identities, then for every
     normal subgroup `N_R ◁ FreeGroup (Fin 2)` with `burnside25Relators ≤ N_R` and
     `ω ∈ nonzeroVecFifths ⊔ ⁅⊤, N_R⁆ ⊔ fifthPowersOf N_R`, we have strict inclusion
     `burnside25Relators < N_R` (and `Burnside25Infinite` whenever finiteness of `Burnside25`
     forces `burnside25Relators = N_R`).

4. **Class-3 Exponent-5 BCH Group `BCH3Five` & Lazard Lie-Endomorphism Linearity
   (`bch3Five_exponent_five_and_class_three`, `bch3Five_lazard_endomorphism_linearity`):**
   - Formalizes the 5-dimensional class-`3` Baker–Campbell–Hausdorff group `BCH3Five` over `ZMod 5`,
     proving `Group BCH3Five`, `IsExponentFive BCH3Five`, nilpotency class `3`
     (`⁅⁅⁅a, b⁆, c⁆, d⁆ = 1`), and exact linearity of every `FreeGroup (Fin 2)` endomorphism on
     class-`3` BCH coordinates via `bch3LieEndo : BCH3Five →* BCH3Five`.
-/

namespace BurnsideFrontier

open scoped commutatorElement

private lemma zmod5_mul_eq_zero (a b : ZMod 5) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  revert a b h
  decide

private lemma zmod5_collinear_of_det_zero (ax ay bx by_ : ZMod 5)
    (hdet : ax * by_ - bx * ay = 0) (hne : ax ≠ 0 ∨ bx ≠ 0) :
    ∃ c : ZMod 5, ay = c * ax ∧ by_ = c * bx := by
  revert ax ay bx by_ hdet hne
  decide

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

@[simp]
private lemma freeGroup_lift_of {α G : Type*} [Group G] (f : α → G) (x : α) :
    FreeGroup.lift f (FreeGroup.of x) = f x := by
  simp

private lemma ofAdd_zmod5_pow_five (m : ZMod 5) :
    (Multiplicative.ofAdd m) ^ 5 = 1 := by
  revert m
  decide

/-! ## Section 1: Finite `ℤ/25ℤ` Wreath-Shift Probe & Projective-Line Mass Equations -/

/-- Elements of the finite semidirect product `(ZMod 5 → ZMod 25) ⋊ ZMod 5` of order `25⁵ · 5`. -/
@[ext]
structure Wreath25 where
  f : ZMod 5 → ZMod 25
  s : ZMod 5

namespace Wreath25

instance : One Wreath25 := ⟨⟨fun _ ↦ 0, 0⟩⟩

instance : Mul Wreath25 :=
  ⟨fun x y ↦ ⟨fun i ↦ x.f i + y.f (i + x.s), x.s + y.s⟩⟩

instance : Inv Wreath25 :=
  ⟨fun x ↦ ⟨fun i ↦ -x.f (i - x.s), -x.s⟩⟩

@[simp] lemma one_f (i : ZMod 5) : (1 : Wreath25).f i = 0 := rfl
@[simp] lemma one_s : (1 : Wreath25).s = 0 := rfl
@[simp] lemma mul_f (x y : Wreath25) (i : ZMod 5) : (x * y).f i = x.f i + y.f (i + x.s) := rfl
@[simp] lemma mul_s (x y : Wreath25) : (x * y).s = x.s + y.s := rfl
@[simp] lemma inv_f (x : Wreath25) (i : ZMod 5) : x⁻¹.f i = -x.f (i - x.s) := rfl
@[simp] lemma inv_s (x : Wreath25) : x⁻¹.s = -x.s := rfl

instance : Group Wreath25 where
  mul_assoc a b c := by
    ext i
    · simp [add_assoc]
    · simp [add_assoc]
  one_mul a := by
    ext i <;> simp
  mul_one a := by
    ext i <;> simp
  inv_mul_cancel a := by
    ext i
    · simp only [mul_f, inv_f, inv_s, one_f]
      rw [← sub_eq_add_neg, neg_add_cancel]
    · simp

end Wreath25

/-- Sum of all five coordinates of `f : ZMod 5 → ZMod 25`. -/
def wreathSum (f : ZMod 5 → ZMod 25) : ZMod 25 :=
  f 0 + f 1 + f 2 + f 3 + f 4

/-- Canonical ring reduction `ZMod 25 →+* ZMod 5`. -/
def cast25to5 : ZMod 25 →+* ZMod 5 :=
  ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)

/-- Additive embedding `ZMod 5 →+ ZMod 25` onto the order-`5` subgroup `5 · (ZMod 25)`. -/
def fiveEmbed25 : ZMod 5 →+ ZMod 25 where
  toFun c := (5 : ZMod 25) * (c.val : ZMod 25)
  map_zero' := by decide
  map_add' := by
    intro a b
    revert a b
    decide

private lemma fiveEmbed25_injective : Function.Injective fiveEmbed25 := by
  intro a b hab
  revert a b hab
  decide

private lemma five_mul_eq_fiveEmbed25 (y : ZMod 25) :
    (5 : ZMod 25) * y = fiveEmbed25 (cast25to5 y) := by
  revert y
  decide

private lemma wreathSum_shift (g : ZMod 5 → ZMod 25) (s : ZMod 5) :
    wreathSum (fun i ↦ g (i + s)) = wreathSum g := by
  fin_cases s
  · change g 0 + g 1 + g 2 + g 3 + g 4 = wreathSum g; dsimp [wreathSum]
  · change g 1 + g 2 + g 3 + g 4 + g 0 = wreathSum g; dsimp [wreathSum]; abel
  · change g 2 + g 3 + g 4 + g 0 + g 1 = wreathSum g; dsimp [wreathSum]; abel
  · change g 3 + g 4 + g 0 + g 1 + g 2 = wreathSum g; dsimp [wreathSum]; abel
  · change g 4 + g 0 + g 1 + g 2 + g 3 = wreathSum g; dsimp [wreathSum]; abel

private lemma wreath_orbit_sum_eq_wreathSum (g : ZMod 5 → ZMod 25) (i s : ZMod 5) (hs : s ≠ 0) :
    g i + g (i + s) + g (i + (s + s)) + g (i + (s + s + s)) + g (i + (s + s + s + s)) =
      wreathSum g := by
  let g' : ZMod 5 → ZMod 25 := fun k ↦ g (i + k)
  have hsh : wreathSum g' = wreathSum g := by
    have hcomm : (fun k ↦ g (i + k)) = (fun k ↦ g (k + i)) := by
      funext k; congr 1; ring
    dsimp [g']
    rw [hcomm]
    exact wreathSum_shift g i
  rw [← hsh]
  have hg0 : g i = g' 0 := by
    dsimp [g']
    rw [add_zero]
  have hgs : g i + g (i + s) + g (i + (s + s)) + g (i + (s + s + s)) + g (i + (s + s + s + s)) =
      g' 0 + g' s + g' (s + s) + g' (s + s + s) + g' (s + s + s + s) := by
    rw [hg0]
  rw [hgs]
  fin_cases s
  · exact absurd rfl hs
  · change g' 0 + g' 1 + g' 2 + g' 3 + g' 4 = wreathSum g'; dsimp [wreathSum]
  · change g' 0 + g' 2 + g' 4 + g' 1 + g' 3 = wreathSum g'; dsimp [wreathSum]; abel
  · change g' 0 + g' 3 + g' 1 + g' 4 + g' 2 = wreathSum g'; dsimp [wreathSum]; abel
  · change g' 0 + g' 4 + g' 3 + g' 2 + g' 1 = wreathSum g'; dsimp [wreathSum]; abel

private lemma zmod5_five_add (s : ZMod 5) : s + s + s + s + s = 0 := by
  fin_cases s <;> decide

/-- Subgroup of `Wreath25` consisting of elements with trace `0` in `ZMod 25` and constant
mod-`5` coordinate profile across all five indices. -/
def WreathGoodSub : Subgroup Wreath25 where
  carrier := { x | wreathSum x.f = 0 ∧ ∀ i : ZMod 5, cast25to5 (x.f i) = cast25to5 (x.f 0) }
  one_mem' := by
    refine ⟨?_, fun _ ↦ rfl⟩
    dsimp [wreathSum]
    ring
  mul_mem' := by
    rintro x y ⟨hx0, hxu⟩ ⟨hy0, hyu⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · change wreathSum (fun i ↦ x.f i + y.f (i + x.s)) = 0
      have hadd : wreathSum (fun i ↦ x.f i + y.f (i + x.s)) =
          wreathSum x.f + wreathSum (fun i ↦ y.f (i + x.s)) := by
        dsimp [wreathSum]
        ring
      rw [hadd, wreathSum_shift, hx0, hy0, add_zero]
    · simp only [Wreath25.mul_f, map_add, zero_add]
      rw [hxu i, hyu (i + x.s), hyu x.s]
  inv_mem' := by
    rintro x ⟨hx0, hxu⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · change wreathSum (fun i ↦ -x.f (i - x.s)) = 0
      have hneg : wreathSum (fun i ↦ -x.f (i - x.s)) = -wreathSum (fun i ↦ x.f (i + (-x.s))) := by
        dsimp [wreathSum]
        simp only [sub_eq_add_neg]
        ring
      rw [hneg, wreathSum_shift, hx0, neg_zero]
    · simp only [Wreath25.inv_f, map_neg, zero_sub]
      rw [hxu (i - x.s), hxu (-x.s)]

/-- Shift homomorphism `WreathGoodSub →* Multiplicative (ZMod 5)`. -/
def wreathSHom : ↥WreathGoodSub →* Multiplicative (ZMod 5) where
  toFun x := Multiplicative.ofAdd x.1.s
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Negated mod-`5` fiber-value homomorphism `WreathGoodSub →* Multiplicative (ZMod 5)`. -/
def wreathUHom : ↥WreathGoodSub →* Multiplicative (ZMod 5) where
  toFun x := Multiplicative.ofAdd (-cast25to5 (x.1.f 0))
  map_one' := by
    change Multiplicative.ofAdd (-cast25to5 (0 : ZMod 25)) = 1
    simp
  map_mul' x y := by
    obtain ⟨_, hyu⟩ := y.2
    change Multiplicative.ofAdd (-cast25to5 (x.1.f 0 + y.1.f (0 + x.1.s))) =
      Multiplicative.ofAdd (-cast25to5 (x.1.f 0)) * Multiplicative.ofAdd (-cast25to5 (y.1.f 0))
    rw [map_add, zero_add, hyu x.1.s, ← ofAdd_add]
    congr 1
    ring

/-- Constant central element `(fun _ ↦ c, 0)` in `Wreath25`, forming an additive copy of `ZMod 25`. -/
def wreathConst (c : ZMod 25) : Wreath25 :=
  ⟨fun _ ↦ c, 0⟩

private lemma wreathConst_add (c d : ZMod 25) :
    wreathConst (c + d) = wreathConst c * wreathConst d := by
  ext i <;> simp [wreathConst]

private lemma wreathConst_list_prod {α : Type*} (xs : List α) (g : α → ZMod 25) :
    (xs.map fun a ↦ wreathConst (g a)).prod = wreathConst ((xs.map g).sum) := by
  induction xs with
  | nil =>
      ext i <;> simp [wreathConst]
  | cons a xs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih, wreathConst_add]

/-- Exact fifth-power law on `WreathGoodSub`: every element with nonzero shift has fifth power `1`,
and every element has fifth power `wreathConst (if s = 0 then -fiveEmbed25 u else 0)`. -/
theorem wreath25_good_pow_five_and_mass (x : ↥WreathGoodSub) :
    ((x : Wreath25) ^ 5 =
      wreathConst (if x.1.s = 0 then -fiveEmbed25 (Multiplicative.toAdd (wreathUHom x)) else 0)) := by
  obtain ⟨hx0, hxu⟩ := x.2
  have hp5 : (x : Wreath25) ^ 5 =
      ⟨fun i ↦ x.1.f i + x.1.f (i + x.1.s) + x.1.f (i + (x.1.s + x.1.s)) +
          x.1.f (i + (x.1.s + x.1.s + x.1.s)) + x.1.f (i + (x.1.s + x.1.s + x.1.s + x.1.s)),
        x.1.s + x.1.s + x.1.s + x.1.s + x.1.s⟩ := by
    ext i <;> simp [pow_succ, pow_zero, add_assoc]
  rw [hp5]
  ext i
  · dsimp [wreathConst]
    by_cases hs : x.1.s = 0
    · simp only [hs, ite_true, add_zero]
      have hsum : x.1.f i + x.1.f i + x.1.f i + x.1.f i + x.1.f i = (5 : ZMod 25) * x.1.f i := by
        ring
      rw [hsum, five_mul_eq_fiveEmbed25, hxu i]
      change fiveEmbed25 (cast25to5 (x.1.f 0)) = -fiveEmbed25 (-cast25to5 (x.1.f 0))
      rw [map_neg, neg_neg]
    · simp only [hs, ite_false]
      have horb := wreath_orbit_sum_eq_wreathSum x.1.f i x.1.s hs
      rw [horb, hx0]
  · dsimp [wreathConst]
    exact zmod5_five_add x.1.s

/-- Mod-`5` generator-`0` (`a`) exponent homomorphism on `FreeGroup (Fin 2)`. -/
def fgExpAHom : FreeGroup (Fin 2) →* Multiplicative (ZMod 5) :=
  FreeGroup.lift ![Multiplicative.ofAdd 1, 1]

/-- Mod-`5` generator-`1` (`b`) exponent homomorphism on `FreeGroup (Fin 2)`. -/
def fgExpBHom : FreeGroup (Fin 2) →* Multiplicative (ZMod 5) :=
  FreeGroup.lift ![1, Multiplicative.ofAdd 1]

/-- Mod-`5` `a`-exponent of `w : FreeGroup (Fin 2)`. -/
def expA5 (w : FreeGroup (Fin 2)) : ZMod 5 :=
  Multiplicative.toAdd (fgExpAHom w)

/-- Mod-`5` `b`-exponent of `w : FreeGroup (Fin 2)`. -/
def expB5 (w : FreeGroup (Fin 2)) : ZMod 5 :=
  Multiplicative.toAdd (fgExpBHom w)

@[simp] lemma expA5_one : expA5 1 = 0 := rfl
@[simp] lemma expB5_one : expB5 1 = 0 := rfl

lemma expA5_mul (u v : FreeGroup (Fin 2)) : expA5 (u * v) = expA5 u + expA5 v := by
  simp [expA5, map_mul]

lemma expB5_mul (u v : FreeGroup (Fin 2)) : expB5 (u * v) = expB5 u + expB5 v := by
  simp [expB5, map_mul]

lemma expA5_inv (u : FreeGroup (Fin 2)) : expA5 u⁻¹ = -expA5 u := by
  simp [expA5, map_inv]

lemma expB5_inv (u : FreeGroup (Fin 2)) : expB5 u⁻¹ = -expB5 u := by
  simp [expB5, map_inv]

/-- Trace-zero, mod-`5`-uniform probe element `((4, -1, -1, -1, -1), 0)` in `WreathGoodSub`. -/
def wreath25GenX : ↥WreathGoodSub :=
  ⟨⟨fun i ↦ if i = 0 then (4 : ZMod 25) else -1, 0⟩, by
    refine ⟨by decide, fun i ↦ ?_⟩
    revert i
    decide⟩

/-- Pure shift generator `(0, 1)` in `WreathGoodSub`. -/
def wreath25GenY : ↥WreathGoodSub :=
  ⟨⟨fun _ ↦ 0, 1⟩, ⟨by dsimp [wreathSum]; ring, fun _ ↦ rfl⟩⟩

private lemma zmod5_zpow_val (c : ZMod 5) :
    (Multiplicative.ofAdd (1 : ZMod 5)) ^ c.val = Multiplicative.ofAdd c := by
  revert c
  decide

private lemma zmod5_zpow_neg_one_val (c : ZMod 5) :
    (Multiplicative.ofAdd (-(4 : ZMod 5))) ^ c.val = Multiplicative.ofAdd c := by
  revert c
  decide

/-- **All Six Projective-Line Fifth-Power Mass Equations:** For every literal fifth-power identity
`(qs.map (· ^ 5)).prod = 1` in `FreeGroup (Fin 2)` and every pair of linear functionals
`(l₁, l₂)` and `(m₁, m₂)` on `(ZMod 5)²`, the sum of `m₁ expA5 q + m₂ expB5 q` restricted to
roots `q` on the kernel line `l₁ expA5 q + l₂ expB5 q = 0` vanishes in `ZMod 5`. -/
theorem projective_line_fifth_power_mass_zero
    (qs : List (FreeGroup (Fin 2)))
    (hid : (qs.map fun q ↦ q ^ 5).prod = 1)
    (l₁ l₂ m₁ m₂ : ZMod 5) :
    (qs.map fun q ↦
      if l₁ * expA5 q + l₂ * expB5 q = 0 then m₁ * expA5 q + m₂ * expB5 q else 0).sum = 0 := by
  let φ : FreeGroup (Fin 2) →* ↥WreathGoodSub :=
    FreeGroup.lift ![wreath25GenX ^ m₁.val * wreath25GenY ^ l₁.val,
      wreath25GenX ^ m₂.val * wreath25GenY ^ l₂.val]
  have hs_eq : wreathSHom.comp φ =
      FreeGroup.lift ![Multiplicative.ofAdd l₁, Multiplicative.ofAdd l₂] := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · dsimp [φ]
      simp only [freeGroup_lift_of, Matrix.cons_val_zero, map_mul, map_pow]
      have hx : wreathSHom wreath25GenX = 1 := rfl
      have hy : wreathSHom wreath25GenY = Multiplicative.ofAdd 1 := rfl
      rw [hx, one_pow, one_mul, hy, zmod5_zpow_val]
    · dsimp [φ]
      simp only [freeGroup_lift_of, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_pow]
      have hx : wreathSHom wreath25GenX = 1 := rfl
      have hy : wreathSHom wreath25GenY = Multiplicative.ofAdd 1 := rfl
      rw [hx, one_pow, one_mul, hy, zmod5_zpow_val]
  have hu_eq : wreathUHom.comp φ =
      FreeGroup.lift ![Multiplicative.ofAdd m₁, Multiplicative.ofAdd m₂] := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · dsimp [φ]
      simp only [freeGroup_lift_of, Matrix.cons_val_zero, map_mul, map_pow]
      have hx : wreathUHom wreath25GenX = Multiplicative.ofAdd (-(4 : ZMod 5)) := rfl
      have hy : wreathUHom wreath25GenY = 1 := by
        change Multiplicative.ofAdd (-cast25to5 (0 : ZMod 25)) = 1
        simp
      rw [hy, one_pow, mul_one, hx, zmod5_zpow_neg_one_val]
    · dsimp [φ]
      simp only [freeGroup_lift_of, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_pow]
      have hx : wreathUHom wreath25GenX = Multiplicative.ofAdd (-(4 : ZMod 5)) := rfl
      have hy : wreathUHom wreath25GenY = 1 := by
        change Multiplicative.ofAdd (-cast25to5 (0 : ZMod 25)) = 1
        simp
      rw [hy, one_pow, mul_one, hx, zmod5_zpow_neg_one_val]
  have hs_val : ∀ q : FreeGroup (Fin 2), (φ q).1.s = l₁ * expA5 q + l₂ * expB5 q := by
    intro q
    have hhom : wreathSHom.comp φ =
        (MonoidHom.mk' (fun q ↦ Multiplicative.ofAdd (l₁ * expA5 q + l₂ * expB5 q)) (by
          intro u v
          rw [expA5_mul, expB5_mul, ← ofAdd_add]
          congr 1
          ring)) := by
      rw [hs_eq]
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · change (FreeGroup.lift ![Multiplicative.ofAdd l₁, Multiplicative.ofAdd l₂]) (FreeGroup.of 0) =
          Multiplicative.ofAdd (l₁ * expA5 (FreeGroup.of 0) + l₂ * expB5 (FreeGroup.of 0))
        simp only [freeGroup_lift_of, Matrix.cons_val_zero]
        have ha : expA5 (FreeGroup.of 0) = 1 := rfl
        have hb : expB5 (FreeGroup.of 0) = 0 := rfl
        rw [ha, hb]
        simp
      · change (FreeGroup.lift ![Multiplicative.ofAdd l₁, Multiplicative.ofAdd l₂]) (FreeGroup.of 1) =
          Multiplicative.ofAdd (l₁ * expA5 (FreeGroup.of 1) + l₂ * expB5 (FreeGroup.of 1))
        simp only [freeGroup_lift_of, Matrix.cons_val_one, Matrix.cons_val_zero]
        have ha : expA5 (FreeGroup.of 1) = 0 := rfl
        have hb : expB5 (FreeGroup.of 1) = 1 := rfl
        rw [ha, hb]
        simp
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom q)
  have hu_val : ∀ q : FreeGroup (Fin 2),
      Multiplicative.toAdd (wreathUHom (φ q)) = m₁ * expA5 q + m₂ * expB5 q := by
    intro q
    have hhom : wreathUHom.comp φ =
        (MonoidHom.mk' (fun q ↦ Multiplicative.ofAdd (m₁ * expA5 q + m₂ * expB5 q)) (by
          intro u v
          rw [expA5_mul, expB5_mul, ← ofAdd_add]
          congr 1
          ring)) := by
      rw [hu_eq]
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · change (FreeGroup.lift ![Multiplicative.ofAdd m₁, Multiplicative.ofAdd m₂]) (FreeGroup.of 0) =
          Multiplicative.ofAdd (m₁ * expA5 (FreeGroup.of 0) + m₂ * expB5 (FreeGroup.of 0))
        simp only [freeGroup_lift_of, Matrix.cons_val_zero]
        have ha : expA5 (FreeGroup.of 0) = 1 := rfl
        have hb : expB5 (FreeGroup.of 0) = 0 := rfl
        rw [ha, hb]
        simp
      · change (FreeGroup.lift ![Multiplicative.ofAdd m₁, Multiplicative.ofAdd m₂]) (FreeGroup.of 1) =
          Multiplicative.ofAdd (m₁ * expA5 (FreeGroup.of 1) + m₂ * expB5 (FreeGroup.of 1))
        simp only [freeGroup_lift_of, Matrix.cons_val_one, Matrix.cons_val_zero]
        have ha : expA5 (FreeGroup.of 1) = 0 := rfl
        have hb : expB5 (FreeGroup.of 1) = 1 := rfl
        rw [ha, hb]
        simp
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom q)
  let ψ : FreeGroup (Fin 2) →* Wreath25 := WreathGoodSub.subtype.comp φ
  have hprod1 : (qs.map fun q ↦ (ψ q) ^ 5).prod = 1 := by
    have hmap : (qs.map fun q ↦ (ψ q) ^ 5) = (qs.map fun q ↦ q ^ 5).map ψ := by
      simp [List.map_map, map_pow]
    rw [hmap, ← map_list_prod, hid, map_one]
  have hstep : (qs.map fun q ↦ (ψ q) ^ 5) =
      qs.map fun q ↦ wreathConst
        (if l₁ * expA5 q + l₂ * expB5 q = 0 then
          -fiveEmbed25 (m₁ * expA5 q + m₂ * expB5 q) else 0) := by
    apply List.map_congr_left
    intro q _
    dsimp [ψ]
    rw [wreath25_good_pow_five_and_mass (φ q), hs_val q, hu_val q]
  rw [hstep, wreathConst_list_prod] at hprod1
  have hf0 : (wreathConst ((qs.map fun q ↦
      if l₁ * expA5 q + l₂ * expB5 q = 0 then
        -fiveEmbed25 (m₁ * expA5 q + m₂ * expB5 q) else 0).sum)).f 0 = (1 : Wreath25).f 0 :=
    congrArg (fun w ↦ w.f 0) hprod1
  dsimp [wreathConst] at hf0
  have hmap_sum : ∀ L : List (FreeGroup (Fin 2)),
      (L.map fun q ↦
        if l₁ * expA5 q + l₂ * expB5 q = 0 then
          -fiveEmbed25 (m₁ * expA5 q + m₂ * expB5 q) else 0).sum =
      -fiveEmbed25 ((L.map fun q ↦
        if l₁ * expA5 q + l₂ * expB5 q = 0 then m₁ * expA5 q + m₂ * expB5 q else 0).sum) := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
        by_cases hq : l₁ * expA5 q + l₂ * expB5 q = 0
        · rw [ite_true_of _ _ hq, ite_true_of _ _ hq, fiveEmbed25.map_add (m₁ * expA5 q + m₂ * expB5 q)]
          abel
        · rw [ite_false_of _ _ hq, ite_false_of _ _ hq, zero_add, zero_add]
  rw [hmap_sum qs, neg_eq_zero] at hf0
  exact fiveEmbed25_injective (hf0.trans fiveEmbed25.map_zero.symm)

/-! ## Section 2: Discrete Heisenberg Group `Heis5` & Universal `End(F₂)`-Equivariance of `Z₀` -/

/-- The discrete Heisenberg group over `ZMod 5`, with `[b, a] = b⁻¹ a⁻¹ b a = (0, 0, 1)`. -/
@[ext]
structure Heis5 where
  x : ZMod 5
  y : ZMod 5
  z : ZMod 5
  deriving DecidableEq

namespace Heis5

instance : One Heis5 := ⟨0, 0, 0⟩

instance : Mul Heis5 :=
  ⟨fun a b ↦ ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.y * b.x⟩⟩

instance : Inv Heis5 :=
  ⟨fun a ↦ ⟨-a.x, -a.y, -a.z + a.y * a.x⟩⟩

@[simp] lemma one_x : (1 : Heis5).x = 0 := rfl
@[simp] lemma one_y : (1 : Heis5).y = 0 := rfl
@[simp] lemma one_z : (1 : Heis5).z = 0 := rfl
@[simp] lemma mul_x (a b : Heis5) : (a * b).x = a.x + b.x := rfl
@[simp] lemma mul_y (a b : Heis5) : (a * b).y = a.y + b.y := rfl
@[simp] lemma mul_z (a b : Heis5) : (a * b).z = a.z + b.z + a.y * b.x := rfl
@[simp] lemma inv_x (a : Heis5) : a⁻¹.x = -a.x := rfl
@[simp] lemma inv_y (a : Heis5) : a⁻¹.y = -a.y := rfl
@[simp] lemma inv_z (a : Heis5) : a⁻¹.z = -a.z + a.y * a.x := rfl

instance : Group Heis5 where
  mul_assoc a b c := by
    ext <;> dsimp <;> ring
  one_mul a := by
    ext <;> dsimp <;> ring
  mul_one a := by
    ext <;> dsimp <;> ring
  inv_mul_cancel a := by
    ext <;> dsimp <;> ring

end Heis5

/-- Canonical projection `FreeGroup (Fin 2) →* Heis5` sending `a ↦ (1,0,0)` and `b ↦ (0,1,0)`. -/
def heisHom : FreeGroup (Fin 2) →* Heis5 :=
  FreeGroup.lift ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩]

private lemma heisHom_xy (w : FreeGroup (Fin 2)) :
    (heisHom w).x = expA5 w ∧ (heisHom w).y = expB5 w := by
  have hx : (MonoidHom.mk' (fun g : Heis5 ↦ Multiplicative.ofAdd g.x) (fun _ _ ↦ rfl)).comp
      heisHom = fgExpAHom := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> rfl
  have hy : (MonoidHom.mk' (fun g : Heis5 ↦ Multiplicative.ofAdd g.y) (fun _ _ ↦ rfl)).comp
      heisHom = fgExpBHom := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> rfl
  exact ⟨congrArg Multiplicative.toAdd (DFunLike.congr_fun hx w),
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hy w)⟩

/-- Universal endomorphism lifting on `Heis5` sending `(1,0,0) ↦ A` and `(0,1,0) ↦ B`. -/
def heisEndo (A B : Heis5) : Heis5 →* Heis5 where
  toFun g :=
    ⟨A.x * g.x + B.x * g.y,
     A.y * g.x + B.y * g.y,
     A.z * g.x + B.z * g.y +
       3 * A.x * A.y * g.x * (g.x - 1) +
       3 * B.x * B.y * g.y * (g.y - 1) +
       A.y * B.x * g.x * g.y +
       (A.x * B.y - B.x * A.y) * g.z⟩
  map_one' := by
    ext <;> dsimp <;> ring
  map_mul' u v := by
    have h6 : (6 : ZMod 5) = 1 := by decide
    ext
    · dsimp; ring
    · dsimp; ring
    · dsimp
      linear_combination (A.x * A.y * u.x * v.x + B.x * B.y * u.y * v.y) * h6

/-- Exponent `5`, center characterization, and universal endomorphism factorization for `Heis5`. -/
theorem heis5_exponent_five_center_and_endo :
    IsExponentFive Heis5 ∧
    (∀ g : Heis5, g.x = 0 ∧ g.y = 0 → g ∈ Subgroup.center Heis5) ∧
    (∀ (ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) (w : FreeGroup (Fin 2)),
      heisHom (ψ w) =
        heisEndo (heisHom (ψ (FreeGroup.of 0))) (heisHom (ψ (FreeGroup.of 1))) (heisHom w)) := by
  refine ⟨fun g ↦ ?_, fun g ⟨hgx, hgy⟩ ↦ ?_, fun ψ w ↦ ?_⟩
  · have h5 : (5 : ZMod 5) = 0 := by decide
    have h10 : (10 : ZMod 5) = 0 := by decide
    simp only [pow_succ, pow_zero, one_mul]
    ext
    · dsimp; linear_combination g.x * h5
    · dsimp; linear_combination g.y * h5
    · dsimp; linear_combination g.z * h5 + g.y * g.x * h10
  · rw [Subgroup.mem_center_iff]
    intro h
    ext <;> dsimp <;> simp [hgx, hgy, add_comm]
  · have hcomp : heisHom.comp ψ =
        (heisEndo (heisHom (ψ (FreeGroup.of 0))) (heisHom (ψ (FreeGroup.of 1)))).comp heisHom := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · dsimp [heisHom, heisEndo]
        simp only [freeGroup_lift_of, Matrix.cons_val_zero]
        ext <;> simp
      · dsimp [heisHom, heisEndo]
        simp only [freeGroup_lift_of, Matrix.cons_val_one, Matrix.cons_val_zero]
        ext <;> simp
    exact DFunLike.congr_fun hcomp w

/-- The `ZeroPair.md` (`LF11`) root functional `φ : FreeGroup (Fin 2) → ZMod 5`: equals the
Heisenberg `[b, a]`-coordinate when `(exp_a, exp_b) ≡ (0, 0) (mod 5)`, and `0` otherwise. -/
def phiZ0 (q : FreeGroup (Fin 2)) : ZMod 5 :=
  if (heisHom q).x = 0 ∧ (heisHom q).y = 0 then (heisHom q).z else 0

/-- Total `Z₀` functional on a list of fifth-power roots `q₁, …, q_k`. -/
def listZ0 (qs : List (FreeGroup (Fin 2))) : ZMod 5 :=
  (qs.map phiZ0).sum

/-- Mod-`5` abelianization determinant `det(ψ_ab mod 5) ∈ ZMod 5` of an endomorphism `ψ` of
`FreeGroup (Fin 2)`. -/
def endoDet5 (ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : ZMod 5 :=
  expA5 (ψ (FreeGroup.of 0)) * expB5 (ψ (FreeGroup.of 1)) -
    expA5 (ψ (FreeGroup.of 1)) * expB5 (ψ (FreeGroup.of 0))

/-- **Universal `End(F₂)`-Equivariance of `Z₀`:** For **every** endomorphism
`ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)` (both invertible `det ≠ 0` and singular `det = 0`) and
every literal fifth-power identity `(qs.map (· ^ 5)).prod = 1` in `FreeGroup (Fin 2)`,
`listZ0 (qs.map ψ) = endoDet5 ψ * listZ0 qs`. -/
theorem z0_endomorphism_equivariance
    (ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
    (qs : List (FreeGroup (Fin 2)))
    (hid : (qs.map fun q ↦ q ^ 5).prod = 1) :
    listZ0 (qs.map ψ) = endoDet5 ψ * listZ0 qs := by
  have hfact0 := heis5_exponent_five_center_and_endo.2.2 ψ
  have hAxy0 := heisHom_xy (ψ (FreeGroup.of 0))
  have hBxy0 := heisHom_xy (ψ (FreeGroup.of 1))
  set A := heisHom (ψ (FreeGroup.of 0))
  set B := heisHom (ψ (FreeGroup.of 1))
  have hfact : ∀ w : FreeGroup (Fin 2), heisHom (ψ w) = heisEndo A B (heisHom w) := hfact0
  have hAxy : A.x = expA5 (ψ (FreeGroup.of 0)) ∧ A.y = expB5 (ψ (FreeGroup.of 0)) := hAxy0
  have hBxy : B.x = expA5 (ψ (FreeGroup.of 1)) ∧ B.y = expB5 (ψ (FreeGroup.of 1)) := hBxy0
  have hdet_eq : endoDet5 ψ = A.x * B.y - B.x * A.y := by
    dsimp [endoDet5]
    rw [← hAxy.1, ← hAxy.2, ← hBxy.1, ← hBxy.2]
  rw [hdet_eq]
  by_cases hdet : A.x * B.y - B.x * A.y ≠ 0
  · have hpt : ∀ q : FreeGroup (Fin 2), phiZ0 (ψ q) = (A.x * B.y - B.x * A.y) * phiZ0 q := by
      intro q
      unfold phiZ0
      rw [hfact q]
      by_cases hq : (heisHom q).x = 0 ∧ (heisHom q).y = 0
      · rcases hq with ⟨hqx, hqy⟩
        have hcond1 : (heisEndo A B (heisHom q)).x = 0 ∧ (heisEndo A B (heisHom q)).y = 0 := by
          dsimp [heisEndo]
          simp [hqx, hqy]
        rw [ite_true_of _ _ hcond1, ite_true_of _ _ ⟨hqx, hqy⟩]
        dsimp [heisEndo]
        rw [hqx, hqy]
        ring
      · have hnot : ¬ ((heisEndo A B (heisHom q)).x = 0 ∧ (heisEndo A B (heisHom q)).y = 0) := by
          dsimp [heisEndo]
          rintro ⟨he1, he2⟩
          apply hq
          have hx0 : (A.x * B.y - B.x * A.y) * (heisHom q).x = 0 := by
            linear_combination B.y * he1 - B.x * he2
          have hy0 : (A.x * B.y - B.x * A.y) * (heisHom q).y = 0 := by
            linear_combination -A.y * he1 + A.x * he2
          exact ⟨(zmod5_mul_eq_zero _ _ hx0).resolve_left hdet,
            (zmod5_mul_eq_zero _ _ hy0).resolve_left hdet⟩
        rw [ite_false_of _ _ hnot, ite_false_of _ _ hq, mul_zero]
    have hsum_scale : ∀ L : List (FreeGroup (Fin 2)),
        (L.map (phiZ0 ∘ ψ)).sum = (A.x * B.y - B.x * A.y) * (L.map phiZ0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons q L ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Function.comp_apply,
            hpt q, ih]
          ring
    dsimp [listZ0]
    rw [List.map_map]
    exact hsum_scale qs
  · push Not at hdet
    rw [hdet, zero_mul]
    dsimp [listZ0]
    rw [List.map_map]
    by_cases hABx : A.x ≠ 0 ∨ B.x ≠ 0
    · obtain ⟨c, hcyA, hcyB⟩ := zmod5_collinear_of_det_zero A.x A.y B.x B.y hdet hABx
      have hc : A.y = c * A.x ∧ B.y = c * B.x := ⟨hcyA, hcyB⟩
      have h6 : (6 : ZMod 5) = 1 := by decide
      have hpt : ∀ q : FreeGroup (Fin 2),
          phiZ0 (ψ q) =
            if A.x * expA5 q + B.x * expB5 q = 0 then
              (A.z - 3 * c * A.x ^ 2) * expA5 q + (B.z - 3 * c * B.x ^ 2) * expB5 q
            else 0 := by
        intro q
        unfold phiZ0
        rw [hfact q]
        by_cases hlin : A.x * expA5 q + B.x * expB5 q = 0
        · have hy0 : A.y * expA5 q + B.y * expB5 q = 0 := by
            rw [hc.1, hc.2]
            linear_combination c * hlin
          have hcond : (heisEndo A B (heisHom q)).x = 0 ∧ (heisEndo A B (heisHom q)).y = 0 := by
            dsimp [heisEndo]
            rw [(heisHom_xy q).1, (heisHom_xy q).2]
            exact ⟨hlin, hy0⟩
          rw [ite_true_of _ _ hcond, ite_true_of _ _ hlin]
          dsimp [heisEndo]
          rw [(heisHom_xy q).1, (heisHom_xy q).2, hdet, zero_mul, add_zero, hc.1, hc.2]
          linear_combination
            3 * c * (A.x * expA5 q + B.x * expB5 q) * hlin -
              c * A.x * B.x * expA5 q * expB5 q * h6
        · have hnot : ¬ ((heisEndo A B (heisHom q)).x = 0 ∧ (heisEndo A B (heisHom q)).y = 0) := by
            dsimp [heisEndo]
            rw [(heisHom_xy q).1, (heisHom_xy q).2]
            rintro ⟨hx0, _⟩
            exact hlin hx0
          rw [ite_false_of _ _ hnot, ite_false_of _ _ hlin]
      have hcongr : (qs.map (phiZ0 ∘ ψ)) =
          qs.map fun q ↦
            if A.x * expA5 q + B.x * expB5 q = 0 then
              (A.z - 3 * c * A.x ^ 2) * expA5 q + (B.z - 3 * c * B.x ^ 2) * expB5 q
            else 0 :=
        List.map_congr_left fun q _ ↦ hpt q
      rw [hcongr]
      exact projective_line_fifth_power_mass_zero qs hid A.x B.x
        (A.z - 3 * c * A.x ^ 2) (B.z - 3 * c * B.x ^ 2)
    · push Not at hABx
      rcases hABx with ⟨hAx, hBx⟩
      have hpt : ∀ q : FreeGroup (Fin 2),
          phiZ0 (ψ q) =
            if A.y * expA5 q + B.y * expB5 q = 0 then A.z * expA5 q + B.z * expB5 q else 0 := by
        intro q
        unfold phiZ0
        rw [hfact q]
        by_cases hlin : A.y * expA5 q + B.y * expB5 q = 0
        · have hcond : (heisEndo A B (heisHom q)).x = 0 ∧ (heisEndo A B (heisHom q)).y = 0 := by
            dsimp [heisEndo]
            rw [(heisHom_xy q).1, (heisHom_xy q).2, hAx, hBx]
            exact ⟨by ring, hlin⟩
          rw [ite_true_of _ _ hcond, ite_true_of _ _ hlin]
          dsimp [heisEndo]
          rw [(heisHom_xy q).1, (heisHom_xy q).2, hdet, hAx, hBx]
          ring
        · have hnot : ¬ ((heisEndo A B (heisHom q)).x = 0 ∧ (heisEndo A B (heisHom q)).y = 0) := by
            dsimp [heisEndo]
            rw [(heisHom_xy q).1, (heisHom_xy q).2]
            rintro ⟨_, hy0⟩
            exact hlin hy0
          rw [ite_false_of _ _ hnot, ite_false_of _ _ hlin]
      have hcongr : (qs.map (phiZ0 ∘ ψ)) =
          qs.map fun q ↦
            if A.y * expA5 q + B.y * expB5 q = 0 then A.z * expA5 q + B.z * expB5 q else 0 :=
        List.map_congr_left fun q _ ↦ hpt q
      rw [hcongr]
      exact projective_line_fifth_power_mass_zero qs hid A.y B.y A.z B.z

private lemma phiZ0_conj (g q : FreeGroup (Fin 2)) : phiZ0 (g * q * g⁻¹) = phiZ0 q := by
  dsimp [phiZ0]
  have hx : (heisHom (g * q * g⁻¹)).x = (heisHom q).x := by
    simp only [map_mul, map_inv, Heis5.mul_x, Heis5.inv_x]
    ring
  have hy : (heisHom (g * q * g⁻¹)).y = (heisHom q).y := by
    simp only [map_mul, map_inv, Heis5.mul_y, Heis5.inv_y]
    ring
  rw [hx, hy]
  by_cases hq : (heisHom q).x = 0 ∧ (heisHom q).y = 0
  · have hcent : heisHom q ∈ Subgroup.center Heis5 :=
      heis5_exponent_five_center_and_endo.2.1 (heisHom q) hq
    have hcomm : heisHom g * heisHom q * (heisHom g)⁻¹ = heisHom q := by
      rw [Subgroup.mem_center_iff.mp hcent (heisHom g), mul_inv_cancel_right]
    simp [hq, map_mul, map_inv, hcomm]
  · simp [hq]

private lemma phiZ0_inv (q : FreeGroup (Fin 2)) : phiZ0 q⁻¹ = -phiZ0 q := by
  dsimp [phiZ0]
  simp only [map_inv, Heis5.inv_x, Heis5.inv_y, Heis5.inv_z, neg_eq_zero]
  by_cases hq : (heisHom q).x = 0 ∧ (heisHom q).y = 0
  · rcases hq with ⟨hqx, hqy⟩
    simp [hqx, hqy]
  · simp [hq]

private lemma heisHom_eq_one_of_mem_burnside25Relators {w : FreeGroup (Fin 2)}
    (hw : w ∈ burnside25Relators) : heisHom w = 1 := by
  have hle : burnside25Relators ≤ heisHom.ker := by
    unfold burnside25Relators
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨u, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    exact heis5_exponent_five_center_and_endo.1 (heisHom u)
  exact hle hw

/-- Closure properties of `phiZ0` and `ker(listZ0)` across conjugation, inversion, reversal,
concatenation, arbitrary `End(F₂)` substitutions, and fifth-of-product elements `w ∈ F₂⁵`. -/
theorem z0_ker_closure_properties :
    (∀ g q : FreeGroup (Fin 2), phiZ0 (g * q * g⁻¹) = phiZ0 q) ∧
    (∀ q : FreeGroup (Fin 2), phiZ0 q⁻¹ = -phiZ0 q) ∧
    (∀ qs : List (FreeGroup (Fin 2)), listZ0 (qs.reverse.map fun q ↦ q⁻¹) = -listZ0 qs) ∧
    (∀ qs₁ qs₂ : List (FreeGroup (Fin 2)), listZ0 (qs₁ ++ qs₂) = listZ0 qs₁ + listZ0 qs₂) ∧
    (∀ (ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) (qs : List (FreeGroup (Fin 2))),
      (qs.map fun q ↦ q ^ 5).prod = 1 → listZ0 qs = 0 → listZ0 (qs.map ψ) = 0) ∧
    (∀ w ∈ burnside25Relators, phiZ0 w = 0) := by
  refine ⟨phiZ0_conj, phiZ0_inv, fun qs ↦ ?_, fun qs₁ qs₂ ↦ ?_, fun ψ qs hid hz ↦ ?_,
    fun w hw ↦ ?_⟩
  · dsimp [listZ0]
    induction qs with
    | nil => simp
    | cons q qs ih =>
        simp only [List.reverse_cons, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, phiZ0_inv, ih]
        ring
  · simp [listZ0]
  · rw [z0_endomorphism_equivariance ψ qs hid, hz, mul_zero]
  · dsimp [phiZ0]
    rw [heisHom_eq_one_of_mem_burnside25Relators hw]
    simp

/-! ## Section 3: Universal Central Extension `G̃_*` (`LF11`) & Pure-Mathlib Residual Obstruction -/

/-- Basic commutator `[b, a] = b⁻¹ a⁻¹ b a` in `FreeGroup (Fin 2)`. -/
def commBAF2 : FreeGroup (Fin 2) :=
  (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0

/-- Central test word `ω = [b, a]⁵ ∈ FreeGroup (Fin 2)`. -/
def omegaF2 : FreeGroup (Fin 2) :=
  commBAF2 ^ 5

private lemma heisHom_commBAF2 : heisHom commBAF2 = ⟨0, 0, 1⟩ := by
  dsimp [commBAF2, heisHom]
  simp only [map_mul, map_inv, freeGroup_lift_of, Matrix.cons_val_one, Matrix.cons_val_zero]
  ext <;> simp

private lemma phiZ0_commBAF2 : phiZ0 commBAF2 = 1 := by
  dsimp [phiZ0]
  rw [heisHom_commBAF2]
  simp

/-- Normal closure of all nonzero-vector fifth powers `{u⁵ ∣ (exp_a(u), exp_b(u)) ≠ (0, 0)}`. -/
def nonzeroVecFifths : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.normalClosure
    { g : FreeGroup (Fin 2) | ∃ u, ¬ ((heisHom u).x = 0 ∧ (heisHom u).y = 0) ∧ g = u ^ 5 }

/-- Generating set of `kStarRelators`: nonzero-vector fifth powers `u⁵` together with twisted
zero-vector fifth powers `q⁵ (ω⁻¹)^{φ(q).val}`. -/
def kStarGens : Set (FreeGroup (Fin 2)) :=
  { g : FreeGroup (Fin 2) |
    (∃ u, ¬ ((heisHom u).x = 0 ∧ (heisHom u).y = 0) ∧ g = u ^ 5) ∨
    (∃ q, ((heisHom q).x = 0 ∧ (heisHom q).y = 0) ∧ g = q ^ 5 * (omegaF2⁻¹) ^ (phiZ0 q).val) }

/-- Defining normal subgroup `K_*` of the universal central extension `G̃_* = F₂ / K_*`. -/
def kStarRelators : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.normalClosure kStarGens

instance kStarRelators_normal : kStarRelators.Normal := by
  unfold kStarRelators
  infer_instance

/-- The universal `ZeroPair.md` central extension `G̃_* = FreeGroup (Fin 2) ⧸ kStarRelators`. -/
abbrev GStarTilde : Type :=
  FreeGroup (Fin 2) ⧸ kStarRelators

/-- Image `ω̄` of `ω = [b, a]⁵` in `GStarTilde`. -/
def omegaTilde : GStarTilde :=
  QuotientGroup.mk' kStarRelators omegaF2

private lemma burnside25Relators_eq_closure :
    burnside25Relators = Subgroup.closure (Set.range fun w : FreeGroup (Fin 2) ↦ w ^ 5) := by
  let C := Subgroup.closure (Set.range fun w : FreeGroup (Fin 2) ↦ w ^ 5)
  have hC_norm : C.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w, rfl⟩
      have hcp : g * w ^ 5 * g⁻¹ = (g * w * g⁻¹) ^ 5 := by
        simp only [pow_succ, pow_zero, one_mul]
        group
      rw [hcp]
      exact Subgroup.subset_closure ⟨g * w * g⁻¹, rfl⟩
    · simp [C.one_mem]
    · intro u v _ _ hu hv
      have hmul : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
      rw [hmul]
      exact C.mul_mem hu hv
    · intro u _ hu
      have hinv : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
      rw [hinv]
      exact C.inv_mem hu
  apply le_antisymm
  · unfold burnside25Relators
    apply @Subgroup.normalClosure_le_normal _ _ _ C hC_norm
    rintro _ ⟨w, rfl⟩
    exact Subgroup.subset_closure ⟨w, rfl⟩
  · change C ≤ burnside25Relators
    rw [Subgroup.closure_le]
    exact Subgroup.subset_normalClosure

private lemma list_rev_inv_pow5_prod (L : List (FreeGroup (Fin 2))) :
    ((L.reverse.map fun q ↦ q⁻¹).map fun q ↦ q ^ 5).prod =
      ((L.map fun q ↦ q ^ 5).prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons q L ih =>
      rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih,
        List.map_cons, List.map_cons, List.map_nil, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, List.map_cons, List.prod_cons, mul_inv_rev, inv_pow]

private lemma mem_burnside25Relators_iff_list (x : FreeGroup (Fin 2)) :
    x ∈ burnside25Relators ↔
      ∃ qs : List (FreeGroup (Fin 2)), x = (qs.map fun q ↦ q ^ 5).prod := by
  constructor
  · intro hx
    rw [burnside25Relators_eq_closure] at hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w, rfl⟩
      exact ⟨[w], by simp⟩
    · exact ⟨[], by simp⟩
    · rintro u v _ _ ⟨qs₁, rfl⟩ ⟨qs₂, rfl⟩
      exact ⟨qs₁ ++ qs₂, by simp⟩
    · rintro u _ ⟨qs, rfl⟩
      exact ⟨qs.reverse.map fun q ↦ q⁻¹, (list_rev_inv_pow5_prod qs).symm⟩
  · rintro ⟨qs, rfl⟩
    induction qs with
    | nil =>
        simp [burnside25Relators.one_mem]
    | cons q qs ih =>
        simp only [List.map_cons, List.prod_cons]
        exact burnside25Relators.mul_mem (Subgroup.subset_normalClosure ⟨q, rfl⟩) ih

private lemma zmod5_ofAdd_pow_val (c : ZMod 5) :
    (Multiplicative.ofAdd (1 : ZMod 5)) ^ c.val = Multiplicative.ofAdd c :=
  zmod5_zpow_val c

/-- **Universal Central Extension `G̃_* → B(2,5)` & Three-Way `LF11` Equivalence:**
1. `kStarRelators ≤ burnside25Relators`, `kStarRelators ⊔ Subgroup.zpowers omegaF2 =
   burnside25Relators`, `omegaTilde ∈ Subgroup.center GStarTilde`, and `omegaTilde ^ 5 = 1`.
2. `Z₀ ≡ 0` on all literal fifth-power identities in `FreeGroup (Fin 2)` iff `omegaTilde ≠ 1` in
   `GStarTilde`, and iff there exists an `F₂`-conjugation-invariant homomorphism
   `ν : ↥burnside25Relators →* Multiplicative (ZMod 5)` killing all nonzero-vector fifth powers
   with `ν(ω) = Multiplicative.ofAdd 1`. -/
theorem gstar_central_extension_and_lf11_equivalence :
    (kStarRelators ≤ burnside25Relators ∧
      kStarRelators ⊔ Subgroup.zpowers omegaF2 = burnside25Relators ∧
      omegaTilde ∈ Subgroup.center GStarTilde ∧
      omegaTilde ^ 5 = 1) ∧
    ((∀ qs : List (FreeGroup (Fin 2)), (qs.map fun q ↦ q ^ 5).prod = 1 → listZ0 qs = 0) ↔
      omegaTilde ≠ 1) ∧
    ((∀ qs : List (FreeGroup (Fin 2)), (qs.map fun q ↦ q ^ 5).prod = 1 → listZ0 qs = 0) ↔
      ∃ ν : ↥burnside25Relators →* Multiplicative (ZMod 5),
        (∀ (g : FreeGroup (Fin 2)) (n : ↥burnside25Relators),
          ν ⟨g * n.1 * g⁻¹, burnside25Relators_normal.conj_mem n.1 n.2 g⟩ = ν n) ∧
        (∀ w : FreeGroup (Fin 2),
          ν ⟨w ^ 5, Subgroup.subset_normalClosure ⟨w, rfl⟩⟩ =
            Multiplicative.ofAdd (phiZ0 w)) ∧
        ν ⟨omegaF2, Subgroup.subset_normalClosure ⟨commBAF2, rfl⟩⟩ =
          Multiplicative.ofAdd 1) := by
  have homega_mem : omegaF2 ∈ burnside25Relators :=
    Subgroup.subset_normalClosure ⟨commBAF2, rfl⟩
  have hk_le : kStarRelators ≤ burnside25Relators := by
    unfold kStarRelators
    apply Subgroup.normalClosure_le_normal
    rintro g (⟨u, _, rfl⟩ | ⟨q, _, rfl⟩)
    · exact Subgroup.subset_normalClosure ⟨u, rfl⟩
    · exact burnside25Relators.mul_mem (Subgroup.subset_normalClosure ⟨q, rfl⟩)
        (burnside25Relators.pow_mem (burnside25Relators.inv_mem homega_mem) _)
  have hsup_eq : kStarRelators ⊔ Subgroup.zpowers omegaF2 = burnside25Relators := by
    apply le_antisymm
    · exact sup_le hk_le (Subgroup.zpowers_le.mpr homega_mem)
    · rw [burnside25Relators_eq_closure, Subgroup.closure_le]
      rintro _ ⟨w, rfl⟩
      by_cases hw : (heisHom w).x = 0 ∧ (heisHom w).y = 0
      · have hgen : w ^ 5 * (omegaF2⁻¹) ^ (phiZ0 w).val ∈ kStarRelators :=
          Subgroup.subset_normalClosure (Or.inr ⟨w, hw, rfl⟩)
        have hpow : omegaF2 ^ (phiZ0 w).val ∈ Subgroup.zpowers omegaF2 :=
          Subgroup.npow_mem_zpowers omegaF2 (phiZ0 w).val
        have hmul := Subgroup.mul_mem_sup hgen hpow
        have hcancel : w ^ 5 * (omegaF2⁻¹) ^ (phiZ0 w).val * omegaF2 ^ (phiZ0 w).val = w ^ 5 := by
          rw [inv_pow, inv_mul_cancel_right]
        rwa [hcancel] at hmul
      · exact (le_sup_left : kStarRelators ≤ kStarRelators ⊔ Subgroup.zpowers omegaF2)
          (Subgroup.subset_normalClosure (Or.inl ⟨w, hw, rfl⟩))
  have homega_cent : omegaTilde ∈ Subgroup.center GStarTilde := by
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective kStarRelators x
    have hq_zero : (heisHom (g * commBAF2 * g⁻¹)).x = 0 ∧ (heisHom (g * commBAF2 * g⁻¹)).y = 0 := by
      have hcent : heisHom commBAF2 ∈ Subgroup.center Heis5 := by
        apply heis5_exponent_five_center_and_endo.2.1
        rw [heisHom_commBAF2]
        exact ⟨rfl, rfl⟩
      have hc : heisHom (g * commBAF2 * g⁻¹) = heisHom commBAF2 := by
        simp only [map_mul, map_inv]
        rw [Subgroup.mem_center_iff.mp hcent (heisHom g), mul_inv_cancel_right]
      rw [hc, heisHom_commBAF2]
      exact ⟨rfl, rfl⟩
    have hphi1 : (phiZ0 (g * commBAF2 * g⁻¹)).val = 1 := by
      rw [phiZ0_conj, phiZ0_commBAF2]
      rfl
    have hgen : (g * commBAF2 * g⁻¹) ^ 5 * (omegaF2⁻¹) ^ (phiZ0 (g * commBAF2 * g⁻¹)).val ∈
        kStarRelators :=
      Subgroup.subset_normalClosure (Or.inr ⟨g * commBAF2 * g⁻¹, hq_zero, rfl⟩)
    have hcp5 : (g * commBAF2 * g⁻¹) ^ 5 = g * omegaF2 * g⁻¹ := by
      dsimp [omegaF2]
      simp only [pow_succ, pow_zero, one_mul]
      group
    rw [hphi1, pow_one, hcp5] at hgen
    have hmk1 : QuotientGroup.mk' kStarRelators (g * omegaF2 * g⁻¹ * omegaF2⁻¹) = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hgen
    simp only [map_mul, map_inv] at hmk1
    change QuotientGroup.mk' kStarRelators g * omegaTilde =
      omegaTilde * QuotientGroup.mk' kStarRelators g
    change QuotientGroup.mk' kStarRelators g * omegaTilde *
      (QuotientGroup.mk' kStarRelators g)⁻¹ * omegaTilde⁻¹ = 1 at hmk1
    calc
      QuotientGroup.mk' kStarRelators g * omegaTilde
          = (QuotientGroup.mk' kStarRelators g * omegaTilde *
              (QuotientGroup.mk' kStarRelators g)⁻¹ * omegaTilde⁻¹) *
            (omegaTilde * QuotientGroup.mk' kStarRelators g) := by group
      _ = 1 * (omegaTilde * QuotientGroup.mk' kStarRelators g) := by rw [hmk1]
      _ = omegaTilde * QuotientGroup.mk' kStarRelators g := one_mul _
  have homega5 : omegaTilde ^ 5 = 1 := by
    change (QuotientGroup.mk' kStarRelators omegaF2) ^ 5 = 1
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have hz : (heisHom omegaF2).x = 0 ∧ (heisHom omegaF2).y = 0 := by
      rw [heisHom_eq_one_of_mem_burnside25Relators homega_mem]
      exact ⟨rfl, rfl⟩
    have hp0 : (phiZ0 omegaF2).val = 0 := by
      rw [z0_ker_closure_properties.2.2.2.2.2 omegaF2 homega_mem]
      rfl
    have hgen : omegaF2 ^ 5 * (omegaF2⁻¹) ^ (phiZ0 omegaF2).val ∈ kStarRelators :=
      Subgroup.subset_normalClosure (Or.inr ⟨omegaF2, hz, rfl⟩)
    simpa [hp0] using hgen
  have hchar_of_z0 :
      (∀ qs : List (FreeGroup (Fin 2)), (qs.map fun q ↦ q ^ 5).prod = 1 → listZ0 qs = 0) →
      ∃ ν : ↥burnside25Relators →* Multiplicative (ZMod 5),
        (∀ (g : FreeGroup (Fin 2)) (n : ↥burnside25Relators),
          ν ⟨g * n.1 * g⁻¹, burnside25Relators_normal.conj_mem n.1 n.2 g⟩ = ν n) ∧
        (∀ w : FreeGroup (Fin 2),
          ν ⟨w ^ 5, Subgroup.subset_normalClosure ⟨w, rfl⟩⟩ =
            Multiplicative.ofAdd (phiZ0 w)) ∧
        ν ⟨omegaF2, homega_mem⟩ = Multiplicative.ofAdd 1 := by
    classical
    intro hz0
    have hex : ∀ n : ↥burnside25Relators,
        ∃ qs : List (FreeGroup (Fin 2)), n.1 = (qs.map fun q ↦ q ^ 5).prod :=
      fun n ↦ (mem_burnside25Relators_iff_list n.1).mp n.2
    let f : ↥burnside25Relators → ZMod 5 := fun n ↦ listZ0 (Classical.choose (hex n))
    have hf_eq : ∀ (n : ↥burnside25Relators) (qs : List (FreeGroup (Fin 2))),
        n.1 = (qs.map fun q ↦ q ^ 5).prod → f n = listZ0 qs := by
      intro n qs hqs
      have hchoose : n.1 = ((Classical.choose (hex n)).map fun q ↦ q ^ 5).prod :=
        Classical.choose_spec (hex n)
      let diff := Classical.choose (hex n) ++ (qs.reverse.map fun q ↦ q⁻¹)
      have hdiff1 : (diff.map fun q ↦ q ^ 5).prod = 1 := by
        have hrev := list_rev_inv_pow5_prod qs
        simp only [diff, List.map_append, List.prod_append, hrev, ← hchoose, ← hqs,
          mul_inv_cancel]
      have hz := hz0 diff hdiff1
      rw [z0_ker_closure_properties.2.2.2.1, z0_ker_closure_properties.2.2.1] at hz
      dsimp [f]
      linear_combination hz
    let ν : ↥burnside25Relators →* Multiplicative (ZMod 5) :=
      { toFun := fun n ↦ Multiplicative.ofAdd (f n)
        map_one' := by
          rw [hf_eq 1 [] (by simp)]
          rfl
        map_mul' := fun n₁ n₂ ↦ by
          obtain ⟨qs₁, h₁⟩ := hex n₁
          obtain ⟨qs₂, h₂⟩ := hex n₂
          rw [hf_eq n₁ qs₁ h₁, hf_eq n₂ qs₂ h₂,
            hf_eq (n₁ * n₂) (qs₁ ++ qs₂) (by simp [h₁, h₂]),
            z0_ker_closure_properties.2.2.2.1, ofAdd_add] }
    refine ⟨ν, fun g n ↦ ?_, fun w ↦ ?_, ?_⟩
    · obtain ⟨qs, hqs⟩ := hex n
      have hconj_list : ∀ L : List (FreeGroup (Fin 2)),
          g * (L.map fun q ↦ q ^ 5).prod * g⁻¹ =
            ((L.map fun q ↦ g * q * g⁻¹).map fun q ↦ q ^ 5).prod := by
        intro L
        induction L with
        | nil => simp
        | cons q L ih =>
            simp only [List.map_cons, List.prod_cons]
            have hcp5 : g * q ^ 5 * g⁻¹ = (g * q * g⁻¹) ^ 5 := by
              simp only [pow_succ, pow_zero, one_mul]
              group
            calc
              g * (q ^ 5 * (L.map fun r ↦ r ^ 5).prod) * g⁻¹
                  = (g * q ^ 5 * g⁻¹) * (g * (L.map fun r ↦ r ^ 5).prod * g⁻¹) := by group
              _ = (g * q * g⁻¹) ^ 5 * ((L.map fun r ↦ g * r * g⁻¹).map fun r ↦ r ^ 5).prod := by
                  rw [hcp5, ih]
      have hconj : g * n.1 * g⁻¹ = ((qs.map fun q ↦ g * q * g⁻¹).map fun q ↦ q ^ 5).prod := by
        rw [hqs]
        exact hconj_list qs
      dsimp [ν]
      rw [hf_eq _ _ hconj, hf_eq n qs hqs]
      congr 1
      dsimp [listZ0]
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun q _ ↦ phiZ0_conj g q
    · dsimp [ν]
      rw [hf_eq _ [w] (by simp)]
      dsimp [listZ0]
      simp
    · dsimp [ν]
      rw [hf_eq _ [commBAF2] (by simp [omegaF2])]
      dsimp [listZ0]
      simp [phiZ0_commBAF2]
  have homega_ne_of_char :
      (∃ ν : ↥burnside25Relators →* Multiplicative (ZMod 5),
        (∀ (g : FreeGroup (Fin 2)) (n : ↥burnside25Relators),
          ν ⟨g * n.1 * g⁻¹, burnside25Relators_normal.conj_mem n.1 n.2 g⟩ = ν n) ∧
        (∀ w : FreeGroup (Fin 2),
          ν ⟨w ^ 5, Subgroup.subset_normalClosure ⟨w, rfl⟩⟩ =
            Multiplicative.ofAdd (phiZ0 w)) ∧
        ν ⟨omegaF2, homega_mem⟩ = Multiplicative.ofAdd 1) →
      omegaTilde ≠ 1 := by
    rintro ⟨ν, hconj, hval, homega_val⟩ htriv
    have homega_in_k : omegaF2 ∈ kStarRelators :=
      (QuotientGroup.eq_one_iff omegaF2).mp htriv
    let Ksub : Subgroup (FreeGroup (Fin 2)) :=
      { carrier := { x | ∃ hx : x ∈ burnside25Relators, ν ⟨x, hx⟩ = 1 }
        one_mem' := ⟨burnside25Relators.one_mem, ν.map_one⟩
        mul_mem' := by
          rintro x y ⟨hx, hνx⟩ ⟨hy, hνy⟩
          refine ⟨burnside25Relators.mul_mem hx hy, ?_⟩
          change ν (⟨x, hx⟩ * ⟨y, hy⟩) = 1
          rw [map_mul, hνx, hνy, one_mul]
        inv_mem' := by
          rintro x ⟨hx, hνx⟩
          refine ⟨burnside25Relators.inv_mem hx, ?_⟩
          change ν (⟨x, hx⟩⁻¹) = 1
          rw [map_inv, hνx, inv_one] }
    have hK_norm : Ksub.Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      rcases hx with ⟨hxb, hνx⟩
      refine ⟨burnside25Relators_normal.conj_mem x hxb g, ?_⟩
      rw [hconj g ⟨x, hxb⟩, hνx]
    have hk_le_K : kStarRelators ≤ Ksub := by
      unfold kStarRelators
      apply @Subgroup.normalClosure_le_normal _ _ _ Ksub hK_norm
      rintro g (⟨u, hu, rfl⟩ | ⟨q, _, rfl⟩)
      · refine ⟨Subgroup.subset_normalClosure ⟨u, rfl⟩, ?_⟩
        rw [hval u]
        dsimp [phiZ0]
        simp [hu]
      · have hq_mem : q ^ 5 ∈ burnside25Relators := Subgroup.subset_normalClosure ⟨q, rfl⟩
        have htot_mem : q ^ 5 * (omegaF2⁻¹) ^ (phiZ0 q).val ∈ burnside25Relators :=
          burnside25Relators.mul_mem hq_mem
            (burnside25Relators.pow_mem (burnside25Relators.inv_mem homega_mem) _)
        refine ⟨htot_mem, ?_⟩
        change ν (⟨q ^ 5, hq_mem⟩ * (⟨omegaF2, homega_mem⟩⁻¹) ^ (phiZ0 q).val) = 1
        rw [map_mul, map_pow, map_inv, hval q, homega_val, inv_pow, zmod5_ofAdd_pow_val,
          mul_inv_cancel]
    obtain ⟨_, hν1⟩ := hk_le_K homega_in_k
    rw [homega_val] at hν1
    have h01 : (1 : ZMod 5) = 0 := Multiplicative.ofAdd.injective hν1
    exact absurd h01 (by decide)
  have hz0_of_omega_ne :
      omegaTilde ≠ 1 →
      ∀ qs : List (FreeGroup (Fin 2)), (qs.map fun q ↦ q ^ 5).prod = 1 → listZ0 qs = 0 := by
    intro hne qs hid
    have hmk_fifth : ∀ q : FreeGroup (Fin 2),
        QuotientGroup.mk' kStarRelators (q ^ 5) = omegaTilde ^ (phiZ0 q).val := by
      intro q
      by_cases hq : (heisHom q).x = 0 ∧ (heisHom q).y = 0
      · have hgen : q ^ 5 * (omegaF2⁻¹) ^ (phiZ0 q).val ∈ kStarRelators :=
          Subgroup.subset_normalClosure (Or.inr ⟨q, hq, rfl⟩)
        have h1 : QuotientGroup.mk' kStarRelators (q ^ 5 * (omegaF2⁻¹) ^ (phiZ0 q).val) = 1 := by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact hgen
        simp only [map_mul, map_pow, map_inv] at h1
        change (QuotientGroup.mk' kStarRelators q) ^ 5 * (omegaTilde⁻¹) ^ (phiZ0 q).val = 1 at h1
        rw [← map_pow, inv_pow] at h1
        exact eq_of_mul_inv_eq_one h1
      · have hgen : q ^ 5 ∈ kStarRelators :=
          Subgroup.subset_normalClosure (Or.inl ⟨q, hq, rfl⟩)
        have h1 : QuotientGroup.mk' kStarRelators (q ^ 5) = 1 := by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact hgen
        have hphi0 : (phiZ0 q).val = 0 := by
          dsimp [phiZ0]
          simp [hq]
        rw [h1, hphi0, pow_zero]
    have hpow_add : ∀ a b : ZMod 5,
        omegaTilde ^ a.val * omegaTilde ^ b.val = omegaTilde ^ (a + b).val := by
      intro a b
      rw [← pow_add]
      have hmod : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a + b).val := by
        have hval : (a + b).val = (a.val + b.val) % 5 := ZMod.val_add a b
        rw [hval]
        exact (Nat.div_add_mod (a.val + b.val) 5).symm
      rw [hmod, pow_add, pow_mul, homega5, one_pow, one_mul]
    have hlist_eval : ∀ rs : List (FreeGroup (Fin 2)),
        QuotientGroup.mk' kStarRelators ((rs.map fun q ↦ q ^ 5).prod) =
          omegaTilde ^ (listZ0 rs).val := by
      intro rs
      induction rs with
      | nil =>
          dsimp [listZ0]
          simp
      | cons r rs ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, hmk_fifth r, ih, hpow_add]
          rfl
    have heq1 : omegaTilde ^ (listZ0 qs).val = 1 := by
      rw [← hlist_eval qs, hid, map_one]
    have hkill : ∀ c : ZMod 5, omegaTilde ^ c.val = 1 → c = 0 := by
      intro c hc1
      fin_cases c
      · rfl
      · change omegaTilde ^ 1 = 1 at hc1
        rw [pow_one] at hc1
        exact absurd hc1 hne
      · change omegaTilde ^ 2 = 1 at hc1
        have h3 : (omegaTilde ^ 2) ^ 3 = 1 := by
          rw [hc1]
          simp
        have h6' : (omegaTilde ^ 2) ^ 3 = omegaTilde := by
          calc
            (omegaTilde ^ 2) ^ 3 = omegaTilde ^ 5 * omegaTilde := by group
            _ = omegaTilde := by rw [homega5, one_mul]
        rw [h6'] at h3
        exact absurd h3 hne
      · change omegaTilde ^ 3 = 1 at hc1
        have h2 : (omegaTilde ^ 3) ^ 2 = 1 := by
          rw [hc1]
          simp
        have h6' : (omegaTilde ^ 3) ^ 2 = omegaTilde := by
          calc
            (omegaTilde ^ 3) ^ 2 = omegaTilde ^ 5 * omegaTilde := by group
            _ = omegaTilde := by rw [homega5, one_mul]
        rw [h6'] at h2
        exact absurd h2 hne
      · change omegaTilde ^ 4 = 1 at hc1
        have h4 : (omegaTilde ^ 4) ^ 4 = 1 := by
          rw [hc1]
          simp
        have h16 : (omegaTilde ^ 4) ^ 4 = omegaTilde := by
          calc
            (omegaTilde ^ 4) ^ 4 = (omegaTilde ^ 5) ^ 3 * omegaTilde := by group
            _ = omegaTilde := by rw [homega5, one_pow, one_mul]
        rw [h16] at h4
        exact absurd h4 hne
    exact hkill (listZ0 qs) heq1
  exact ⟨⟨hk_le, hsup_eq, homega_cent, homega5⟩,
    ⟨fun hz ↦ homega_ne_of_char (hchar_of_z0 hz), hz0_of_omega_ne⟩,
    ⟨hchar_of_z0, fun hc ↦ hz0_of_omega_ne (homega_ne_of_char hc)⟩⟩

/-- Subgroup generated by fifth powers of elements of a subgroup `H ≤ G`. -/
def fifthPowersOf {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  Subgroup.closure (Set.range fun h : ↥H ↦ (h : G) ^ 5)

/-- **Pure-Mathlib Residual Kernel Theorem (Zero HWW Axioms):**
If `Z₀ ≡ 0` on all literal fifth-power identities in `FreeGroup (Fin 2)`, then for **every**
normal subgroup `N_R ◁ FreeGroup (Fin 2)` with `burnside25Relators ≤ N_R` such that
`omegaF2 ∈ nonzeroVecFifths ⊔ ⁅⊤, N_R⁆ ⊔ fifthPowersOf N_R` (in particular for
`N_R = ker(F₂ → R(2,5))` via our explicit 22-root length-`≤ 6` nonzero-vector decomposition),
we have strict inclusion `burnside25Relators < N_R`, and if `Finite Burnside25 →
burnside25Relators = N_R`, then `Burnside25Infinite`. -/
theorem z0_rigidity_forces_nontrivial_kernel_below_cover
    (hz0 : ∀ qs : List (FreeGroup (Fin 2)), (qs.map fun q ↦ q ^ 5).prod = 1 → listZ0 qs = 0)
    (N_R : Subgroup (FreeGroup (Fin 2))) [N_R.Normal]
    (hB_le : burnside25Relators ≤ N_R)
    (homega_decomp : omegaF2 ∈
      nonzeroVecFifths ⊔ ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), N_R⁆ ⊔ fifthPowersOf N_R) :
    burnside25Relators < N_R ∧
    ((Finite Burnside25 → burnside25Relators = N_R) → Burnside25Infinite) := by
  have hlt : burnside25Relators < N_R := by
    refine lt_of_le_of_ne hB_le ?_
    intro heq
    subst heq
    obtain ⟨ν, hconj, hval, homega_val⟩ :=
      gstar_central_extension_and_lf11_equivalence.2.2.mp hz0
    let Ksub : Subgroup (FreeGroup (Fin 2)) :=
      { carrier := { x | ∃ hx : x ∈ burnside25Relators, ν ⟨x, hx⟩ = 1 }
        one_mem' := ⟨burnside25Relators.one_mem, ν.map_one⟩
        mul_mem' := by
          rintro x y ⟨hx, hνx⟩ ⟨hy, hνy⟩
          refine ⟨burnside25Relators.mul_mem hx hy, ?_⟩
          change ν (⟨x, hx⟩ * ⟨y, hy⟩) = 1
          rw [map_mul, hνx, hνy, one_mul]
        inv_mem' := by
          rintro x ⟨hx, hνx⟩
          refine ⟨burnside25Relators.inv_mem hx, ?_⟩
          change ν (⟨x, hx⟩⁻¹) = 1
          rw [map_inv, hνx, inv_one] }
    have hK_norm : Ksub.Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      rcases hx with ⟨hxb, hνx⟩
      refine ⟨burnside25Relators_normal.conj_mem x hxb g, ?_⟩
      rw [hconj g ⟨x, hxb⟩, hνx]
    have hnz_le : nonzeroVecFifths ≤ Ksub := by
      unfold nonzeroVecFifths
      apply @Subgroup.normalClosure_le_normal _ _ _ Ksub hK_norm
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨Subgroup.subset_normalClosure ⟨u, rfl⟩, ?_⟩
      rw [hval u]
      dsimp [phiZ0]
      simp [hu]
    have hcomm_le : ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), burnside25Relators⁆ ≤ Ksub := by
      rw [Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨g, _, n, hn, rfl⟩
      have hcn : g * n * g⁻¹ ∈ burnside25Relators := burnside25Relators_normal.conj_mem n hn g
      have hcomm_mem : ⁅g, n⁆ ∈ burnside25Relators := by
        rw [commutatorElement_def]
        exact burnside25Relators.mul_mem hcn (burnside25Relators.inv_mem hn)
      refine ⟨hcomm_mem, ?_⟩
      have hprod : (⟨⁅g, n⁆, hcomm_mem⟩ : ↥burnside25Relators) =
          ⟨g * n * g⁻¹, hcn⟩ * ⟨n, hn⟩⁻¹ := by
        ext
        simp [commutatorElement_def]
      rw [hprod, map_mul, map_inv, hconj g ⟨n, hn⟩, mul_inv_cancel]
    have h5_le : fifthPowersOf burnside25Relators ≤ Ksub := by
      unfold fifthPowersOf
      rw [Subgroup.closure_le]
      rintro _ ⟨n, rfl⟩
      refine ⟨burnside25Relators.pow_mem n.2 5, ?_⟩
      change ν (n ^ 5) = 1
      rw [map_pow]
      set m := Multiplicative.toAdd (ν n)
      have hm : ν n = Multiplicative.ofAdd m := rfl
      rw [hm]
      exact ofAdd_zmod5_pow_five m
    have hall_le : nonzeroVecFifths ⊔ ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), burnside25Relators⁆ ⊔
        fifthPowersOf burnside25Relators ≤ Ksub :=
      sup_le (sup_le hnz_le hcomm_le) h5_le
    obtain ⟨_, hν1⟩ := hall_le homega_decomp
    rw [homega_val] at hν1
    have h01 : (1 : ZMod 5) = 0 := Multiplicative.ofAdd.injective hν1
    exact absurd h01 (by decide)
  refine ⟨hlt, fun hfin_eq ↦ ?_⟩
  rw [burnside25Infinite_iff_not_finite]
  intro hfin
  exact hlt.ne (hfin_eq hfin)

/-! ## Section 4: Class-3 Exponent-5 BCH Group `BCH3Five` & Lazard Lie-Endomorphism Linearity -/

/-- The 5-dimensional class-`3` Baker–Campbell–Hausdorff group over `ZMod 5` on coordinates
`(x, y, z, u, v)` corresponding to `log q = x X + y Y + z C + u D + v E`
(`C = [Y, X]`, `D = [C, X]`, `E = [C, Y]`). -/
@[ext]
structure BCH3Five where
  x : ZMod 5
  y : ZMod 5
  z : ZMod 5
  u : ZMod 5
  v : ZMod 5
  deriving DecidableEq

namespace BCH3Five

instance : One BCH3Five := ⟨0, 0, 0, 0, 0⟩

instance : Mul BCH3Five :=
  ⟨fun p q ↦
    let h := p.y * q.x - p.x * q.y
    ⟨p.x + q.x,
     p.y + q.y,
     p.z + q.z + 3 * h,
     p.u + q.u + 3 * (p.z * q.x - p.x * q.z + h * (q.x - p.x)),
     p.v + q.v + 3 * (p.z * q.y - p.y * q.z + h * (q.y - p.y))⟩⟩

instance : Inv BCH3Five :=
  ⟨fun p ↦ ⟨-p.x, -p.y, -p.z, -p.u, -p.v⟩⟩

@[simp] lemma one_x : (1 : BCH3Five).x = 0 := rfl
@[simp] lemma one_y : (1 : BCH3Five).y = 0 := rfl
@[simp] lemma one_z : (1 : BCH3Five).z = 0 := rfl
@[simp] lemma one_u : (1 : BCH3Five).u = 0 := rfl
@[simp] lemma one_v : (1 : BCH3Five).v = 0 := rfl
@[simp] lemma inv_x (p : BCH3Five) : p⁻¹.x = -p.x := rfl
@[simp] lemma inv_y (p : BCH3Five) : p⁻¹.y = -p.y := rfl
@[simp] lemma inv_z (p : BCH3Five) : p⁻¹.z = -p.z := rfl
@[simp] lemma inv_u (p : BCH3Five) : p⁻¹.u = -p.u := rfl
@[simp] lemma inv_v (p : BCH3Five) : p⁻¹.v = -p.v := rfl

@[simp] lemma mul_x (p q : BCH3Five) : (p * q).x = p.x + q.x := rfl
@[simp] lemma mul_y (p q : BCH3Five) : (p * q).y = p.y + q.y := rfl
@[simp] lemma mul_z (p q : BCH3Five) : (p * q).z = p.z + q.z + 3 * (p.y * q.x - p.x * q.y) := rfl
@[simp] lemma mul_u (p q : BCH3Five) :
    (p * q).u = p.u + q.u + 3 * (p.z * q.x - p.x * q.z + (p.y * q.x - p.x * q.y) * (q.x - p.x)) := rfl
@[simp] lemma mul_v (p q : BCH3Five) :
    (p * q).v = p.v + q.v + 3 * (p.z * q.y - p.y * q.z + (p.y * q.x - p.x * q.y) * (q.y - p.y)) := rfl

instance : Group BCH3Five where
  mul_assoc a b c := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    ext
    · simp; ring
    · simp; ring
    · simp; ring
    · simp only [mul_x, mul_y, mul_z, mul_u]
      linear_combination
        3 * ((a.y * c.x - a.x * c.y) * b.x + (a.x * b.y - a.y * b.x) * c.x +
          (b.x * c.y - b.y * c.x) * a.x) * h5
    · simp only [mul_x, mul_y, mul_z, mul_v]
      linear_combination
        3 * ((a.y * c.x - a.x * c.y) * b.y + (a.x * b.y - a.y * b.x) * c.y +
          (b.x * c.y - b.y * c.x) * a.y) * h5
  one_mul a := by
    ext <;> simp
  mul_one a := by
    ext <;> simp
  inv_mul_cancel a := by
    ext <;> simp <;> ring

end BCH3Five

/-- Canonical class-`3` BCH projection `FreeGroup (Fin 2) →* BCH3Five`. -/
def bch3Hom : FreeGroup (Fin 2) →* BCH3Five :=
  FreeGroup.lift ![⟨1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩]

/-- Explicit Lie-algebra endomorphism on `BCH3Five` sending `(1,0,0,0,0) ↦ f` and
`(0,1,0,0,0) ↦ g`, certified to be a group homomorphism under the BCH group law. -/
def bch3LieEndo (f g : BCH3Five) : BCH3Five →* BCH3Five where
  toFun p :=
    let h := f.x * g.y - f.y * g.x
    ⟨f.x * p.x + g.x * p.y,
     f.y * p.x + g.y * p.y,
     f.z * p.x + g.z * p.y + h * p.z,
     f.u * p.x + g.u * p.y + (g.z * f.x - g.x * f.z) * p.z + h * (f.x * p.u + g.x * p.v),
     f.v * p.x + g.v * p.y + (g.z * f.y - g.y * f.z) * p.z + h * (f.y * p.u + g.y * p.v)⟩
  map_one' := by
    ext <;> simp
  map_mul' p q := by
    ext <;> simp <;> ring

/-- `BCH3Five` has exponent dividing `5` and nilpotency class `3` (`⁅⁅⁅a, b⁆, c⁆, d⁆ = 1`). -/
theorem bch3Five_exponent_five_and_class_three :
    IsExponentFive BCH3Five ∧
    ∀ a b c d : BCH3Five, ⁅⁅⁅a, b⁆, c⁆, d⁆ = 1 := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  refine ⟨fun p ↦ ?_, fun a b c d ↦ ?_⟩
  · have hp2 : p * p = ⟨2 * p.x, 2 * p.y, 2 * p.z, 2 * p.u, 2 * p.v⟩ := by
      ext <;> simp <;> ring
    have hp3 : p * p * p = ⟨3 * p.x, 3 * p.y, 3 * p.z, 3 * p.u, 3 * p.v⟩ := by
      rw [hp2]
      ext <;> simp <;> ring
    have hp4 : p * p * p * p = ⟨4 * p.x, 4 * p.y, 4 * p.z, 4 * p.u, 4 * p.v⟩ := by
      rw [hp3]
      ext <;> simp <;> ring
    have hp5 : p ^ 5 = p * p * p * p * p := by
      simp [pow_succ]
    rw [hp5, hp4]
    ext
    · simp only [BCH3Five.mul_x, BCH3Five.one_x]; linear_combination p.x * h5
    · simp only [BCH3Five.mul_y, BCH3Five.one_y]; linear_combination p.y * h5
    · simp only [BCH3Five.mul_z, BCH3Five.one_z]; linear_combination p.z * h5
    · simp only [BCH3Five.mul_u, BCH3Five.one_u]; linear_combination p.u * h5
    · simp only [BCH3Five.mul_v, BCH3Five.one_v]; linear_combination p.v * h5
  · have hab_xy : (⁅a, b⁆).x = 0 ∧ (⁅a, b⁆).y = 0 := by
      simp only [commutatorElement_def]
      constructor <;> simp
    have habc_xyz : (⁅⁅a, b⁆, c⁆).x = 0 ∧ (⁅⁅a, b⁆, c⁆).y = 0 ∧ (⁅⁅a, b⁆, c⁆).z = 0 := by
      set p := ⁅a, b⁆
      have hpx : p.x = 0 := hab_xy.1
      have hpy : p.y = 0 := hab_xy.2
      simp only [commutatorElement_def]
      refine ⟨by simp [hpx], by simp [hpy], by simp [hpx, hpy]; ring⟩
    set q := ⁅⁅a, b⁆, c⁆
    have hqx : q.x = 0 := habc_xyz.1
    have hqy : q.y = 0 := habc_xyz.2.1
    have hqz : q.z = 0 := habc_xyz.2.2
    simp only [commutatorElement_def]
    ext
    · simp [hqx]
    · simp [hqy]
    · simp [hqx, hqy, hqz]; ring
    · simp [hqx, hqy, hqz]; ring
    · simp [hqx, hqy, hqz]; ring

/-- **Lazard Lie-Endomorphism Linearity on Class-3 BCH Coordinates (`FullCubicLabels.md` §2):**
Every endomorphism `ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)` acts linearly on the class-`3`
BCH coordinates `bch3Hom w ∈ (ZMod 5)⁵` via `bch3LieEndo (bch3Hom (ψ a)) (bch3Hom (ψ b))`. -/
theorem bch3Five_lazard_endomorphism_linearity
    (ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) (w : FreeGroup (Fin 2)) :
    bch3Hom (ψ w) =
      bch3LieEndo (bch3Hom (ψ (FreeGroup.of 0))) (bch3Hom (ψ (FreeGroup.of 1))) (bch3Hom w) := by
  have hcomp : bch3Hom.comp ψ =
      (bch3LieEndo (bch3Hom (ψ (FreeGroup.of 0))) (bch3Hom (ψ (FreeGroup.of 1)))).comp bch3Hom := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · dsimp [bch3Hom, bch3LieEndo]
      simp only [freeGroup_lift_of, Matrix.cons_val_zero]
      ext <;> simp
    · dsimp [bch3Hom, bch3LieEndo]
      simp only [freeGroup_lift_of, Matrix.cons_val_one, Matrix.cons_val_zero]
      ext <;> simp
  exact DFunLike.congr_fun hcomp w

end BurnsideFrontier

#print axioms BurnsideFrontier.wreath25_good_pow_five_and_mass
#print axioms BurnsideFrontier.projective_line_fifth_power_mass_zero
#print axioms BurnsideFrontier.heis5_exponent_five_center_and_endo
#print axioms BurnsideFrontier.z0_endomorphism_equivariance
#print axioms BurnsideFrontier.z0_ker_closure_properties
#print axioms BurnsideFrontier.gstar_central_extension_and_lf11_equivalence
#print axioms BurnsideFrontier.z0_rigidity_forces_nontrivial_kernel_below_cover
#print axioms BurnsideFrontier.bch3Five_exponent_five_and_class_three
#print axioms BurnsideFrontier.bch3Five_lazard_endomorphism_linearity
