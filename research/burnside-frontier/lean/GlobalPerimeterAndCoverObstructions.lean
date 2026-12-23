-- gemini-6135, #792
import Mathlib.LinearAlgebra.Matrix.Adjugate
import MirrorPeakAndClassSeven

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#792; Refs #582, #757, #758,
#764, #767, #769, #776, #783), importing `MirrorPeakAndClassSeven` (zero `HWW`, zero warnings,
zero `sorry`, zero `native_decide`, standard axioms only):

1. **Free Cyclic Reduction Conjugacy & Kernel-Verified Cyclic Cell Perimeter Bound `Π_total(J₁) ≤ 330`
   (`cycRedWord_conj_and_fifth_power`, `j1_23_and_25_certificates_cyclic_perimeter_330`):**
   - Defines free cyclic reduction `cycRedWord : List SignLetter → List SignLetter` (free stack
     reduction followed by iterative outer inverse peeling) and proves that `evalWord x y (cycRedWord w)`
     is conjugate to `evalWord x y w` in every group `G`, so `(evalWord x y (cycRedWord w)) ^ 5`
     is conjugate to `(evalWord x y w) ^ 5`.
   - Kernel-verifies (`decide +kernel`) both the `23`-factor `J₁` certificate (`j1Cert23Roots`,
     raw conjugated root-length sum `522`) and `S114`'s `25`-factor peak-`50` `J₁` certificate
     (`j1Cert25ConjRoots`, raw conjugated root-length sum `634`), proving that both evaluate to
     `evalWord x y j1Word` in every group `G` (in particular in `FreeGroup Bool`) and both have
     exact cyclic van Kampen cell perimeter `5 * ∑ |cycRedWord r| = 330`.

2. **`#757 -> E₂` Fifth-Power Light-Absorption Expansion, Normal-Closure Span Invariance, LCS
   Triple-Commutator Vanishing, Central Frattini Fifth-Power Invariance, and `F₂ → D` Exponent-Shift
   Length Inequality (`fifth_power_light_absorption_and_normal_span`,
   `lcs_shift_le_iterated_commutator_and_central_fifth`,
   `d_reduction_length_loss_ge_ab_shift_div_five`,
   `d_certificate_normalization_lower_bound`):**
   - Proves `(u₀ * s) ^ 5 = u₀ ^ 5 * ((u₀ ^ 4)⁻¹ * s * u₀ ^ 4) * ((u₀ ^ 3)⁻¹ * s * u₀ ^ 3) *
     ((u₀ ^ 2)⁻¹ * s * u₀ ^ 2) * (u₀⁻¹ * s * u₀) * s` and proves that for any normal subgroup
     `S ◁ G` and `r ∈ S`, `normalClosure {(u * r) ^ 5} ⊔ S = normalClosure {u ^ 5} ⊔ S`
     (explaining why `(u r)^5` differences for `r ∈ S_{≤ L}` add zero relation-module span beyond
     `⟨⟨u⁵⟩⟩ · S_{≤ L}`).
   - Proves `(⊤ : Subgroup F).lowerCentralSeries c ≤ N → (⊤ : Subgroup F).lowerCentralSeries (c + 3) ≤
     ⁅⁅⁅N, ⊤⁆, ⊤⁆, ⊤⁆` (so `γ₁₃(F₂) ≤ N` forces `γ₁₆(F₂) ≤ [N, F₂, F₂, F₂]`) and proves that in
     any group `E` with a central exponent-`5` subgroup `N`, `(u * r) ^ 5 = u ^ 5` for all `r ∈ N`.
   - Defines elementary `D = C₅ * C₅` cyclic reduction steps `DRedStep` (inverse cancellation,
     `x³ → x⁻²`, and cyclic rotation), proves conjugacy preservation in every group with
     `x ^ 5 = 1 ∧ y ^ 5 = 1`, and proves both the single-word inequality
     `|Δ exp_a| + |Δ exp_b| ≤ 5 * (|w| - |w'|)` and the multi-cell `S167` §5 perimeter inequality
     `5 * ∑ |w_{D,i}| + |∑ ε_i exp_a(w_{D,i})| + |∑ ε_i exp_b(w_{D,i})| ≤ 5 * ∑ |w_{F,i}|`.

3. **Solvable-Target Abelianization Ceiling for `K`-Vanishing Maps, Finite-Cover Base-Sheet
   Telescoping Reading & Right-Gauge Invariance, and Disjoint Escape-Set Hitting Lower Bound
   (`solvable_target_trivial_of_abelianization_spanning_vanish`,
   `finite_cover_base_sheet_reading_hom_and_gauge`,
   `disjoint_escape_sets_hitting_lower_bound`):**
   - Proves that any homomorphism `Φ : J →* G₀` into a solvable group (`derivedSeriesStep d ⊤ = ⊥`)
     that **vanishes on** a (not necessarily normal!) subgroup `K ≤ J` (`∀ q ∈ K, Φ q = 1`) with
     `K ⊔ ⁅⊤, ⊤⁆ = ⊤` is trivial (`∀ x, Φ x = 1`, grounding `Private.md`'s `n_max ≤ 1317` for maps
     on `J` vanishing on `Q_n` without requiring `Q_n` to be normal).
   - Formalizes the telescoping `a`-move sheet reading `coverWalkRead` on `List SignLetter`
     (reading `f(s) * (f(stepX c s))⁻¹` on `a, A` and `1` on `b, B`) for any reversible transition
     `stepX : SignLetter → X → X` into a (possibly non-abelian) target group `G₀`, proving
     returning-loop concatenation multiplicativity at base sheet `s₀`, `freeRed` invariance
     (descending to a homomorphism on the loop stabilizer in `F₂`), and exact invariance under
     uniform right-shift gauge `f x ↦ f x * g₀` on every path (allowing base-sheet gauge-fixing
     `f'(s₀) = 1`).
   - Proves that `r` pairwise disjoint escape sets `E₀, …, E_{r-1}` each forcing `read f ∈ Q_img f`
     when `f ≡ 1` on `E_j` force any separating labeling (`read f ∉ Q_img f`) to activate at least
     one non-identity point in each `E_j` (`≥ r` active points across `⋃_j E_j`).

4. **Ideal-Level Selected-Slice Full-Rank Criterion & Class-8 Three-Dimensional Alternating-Form
   Normal Mod-Kernel-Abelian Subgroup Theorem (`selected_slices_nonvanishing_certifies_full_rank`,
   `class8_three_dim_alternating_isotropic_normal_abelian`):**
   - Proves over any integral domain `R` that if at least one selected `n × n` row slice of an
     `M × n` matrix `A` has nonzero determinant, then `A v = 0 → v = 0`.
   - Proves over any integral domain `R` that every alternating bilinear form `skewForm3 α β γ` on
     `R³` admits two `R`-linearly-independent vectors spanning a `2`-dimensional isotropic subspace,
     and proves in any group `Q` with `G₅ ≤ A ≤ G₄`, `⁅⊤, G₄⁆ ≤ G₅`, and `⁅A, A⁆ ≤ K_Z` that `A`
     is normal in all of `Q` with `A / K_Z` abelian (`∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ K_Z`).
-/

namespace BurnsideFrontier

/-! ## Section 1: Free Cyclic Reduction & `J₁` Cyclic Cell Perimeter `330` -/

/-- One outer inverse-peeling step on a word: if `w = [c] ++ core ++ [d]` with `c.isInv d`,
peel both outer letters to return `core`; otherwise leave `w` unchanged. -/
def cycPeelStep (w : List SignLetter) : List SignLetter :=
  match w with
  | [] => []
  | c :: mid =>
      match mid.reverse with
      | [] => [c]
      | d :: revCore => if c.isInv d then revCore.reverse else c :: mid

/-- Iterate `cycPeelStep` `n` times. -/
def cycPeelIter : ℕ → List SignLetter → List SignLetter
  | 0, w => w
  | n + 1, w => cycPeelIter n (cycPeelStep w)

/-- Free cyclic reduction of a signed word: freely reduce first, then peel outer inverse pairs. -/
def cycRedWord (w : List SignLetter) : List SignLetter :=
  let r := freeRed w
  cycPeelIter r.length r

private lemma evalLetter_eq_inv_of_isInv {G : Type*} [Group G] (x y : G)
    {c d : SignLetter} (h : c.isInv d = true) :
    evalLetter x y d = (evalLetter x y c)⁻¹ := by
  cases c <;> cases d <;> simp [SignLetter.isInv] at h <;> simp [evalLetter]

private lemma cycPeelStep_is_conj {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    ∃ g : G, g * evalWord x y (cycPeelStep w) * g⁻¹ = evalWord x y w := by
  cases w with
  | nil => exact ⟨1, by simp [cycPeelStep]⟩
  | cons c mid =>
      cases hrev : mid.reverse with
      | nil =>
          have hmid : mid = [] := List.reverse_eq_nil_iff.mp hrev
          subst hmid
          exact ⟨1, by simp [cycPeelStep]⟩
      | cons d revCore =>
          by_cases hinv : c.isInv d = true
          · refine ⟨evalLetter x y c, ?_⟩
            have hmid : mid = revCore.reverse ++ [d] := by
              have h1 := congrArg List.reverse hrev
              simpa using h1
            have heval_app : ∀ u v : List SignLetter,
                evalWord x y (u ++ v) = evalWord x y u * evalWord x y v := fun u v ↦ by
              simp [evalWord, List.map_append, List.prod_append]
            have heval_cons : evalWord x y (c :: mid) =
                evalLetter x y c * evalWord x y mid := by
              simp [evalWord]
            simp only [cycPeelStep, hrev, hinv, ↓reduceIte]
            rw [heval_cons, hmid, heval_app]
            have hd : evalWord x y [d] = (evalLetter x y c)⁻¹ := by
              simp [evalWord, evalLetter_eq_inv_of_isInv x y hinv]
            rw [hd, mul_assoc]
          · have hf : c.isInv d = false := Bool.eq_false_iff.mpr hinv
            exact ⟨1, by simp [cycPeelStep, hrev, hf]⟩

private lemma cycPeelIter_is_conj {G : Type*} [Group G] (x y : G) :
    ∀ (n : ℕ) (w : List SignLetter),
      ∃ g : G, g * evalWord x y (cycPeelIter n w) * g⁻¹ = evalWord x y w
  | 0, w => ⟨1, by simp [cycPeelIter]⟩
  | n + 1, w => by
      obtain ⟨g₁, hg₁⟩ := cycPeelStep_is_conj x y w
      obtain ⟨g₂, hg₂⟩ := cycPeelIter_is_conj x y n (cycPeelStep w)
      refine ⟨g₁ * g₂, ?_⟩
      calc
        (g₁ * g₂) * evalWord x y (cycPeelIter (n + 1) w) * (g₁ * g₂)⁻¹
            = g₁ * (g₂ * evalWord x y (cycPeelIter n (cycPeelStep w)) * g₂⁻¹) * g₁⁻¹ := by
                dsimp [cycPeelIter]; group
        _ = g₁ * evalWord x y (cycPeelStep w) * g₁⁻¹ := by rw [hg₂]
        _ = evalWord x y w := hg₁

/-- `cycRedWord w` represents a conjugate of `w` in every group `G`, and its fifth power represents
a conjugate of `(evalWord x y w) ^ 5`. -/
theorem cycRedWord_conj_and_fifth_power {G : Type*} [Group G] (x y : G) (w : List SignLetter) :
    (∃ g : G, g * evalWord x y (cycRedWord w) * g⁻¹ = evalWord x y w) ∧
    (∃ g : G, g * (evalWord x y (cycRedWord w)) ^ 5 * g⁻¹ = (evalWord x y w) ^ 5) := by
  dsimp [cycRedWord]
  obtain ⟨g, hg⟩ := cycPeelIter_is_conj x y (freeRed w).length (freeRed w)
  rw [evalWord_freeRed] at hg
  refine ⟨⟨g, hg⟩, ⟨g, ?_⟩⟩
  calc
    g * (evalWord x y (cycPeelIter (freeRed w).length (freeRed w))) ^ 5 * g⁻¹
        = (g * evalWord x y (cycPeelIter (freeRed w).length (freeRed w)) * g⁻¹) ^ 5 := by
            simp only [pow_succ, pow_zero, one_mul]; group
    _ = (evalWord x y w) ^ 5 := by rw [hg]

/-- Decode `'a'`, `'A'`, `'b'`, `'B'` into `SignLetter` singletons. -/
def decodeSignChar : Char → List SignLetter
  | 'a' => [.a]
  | 'A' => [.A]
  | 'b' => [.b]
  | 'B' => [.B]
  | _ => []

/-- Parse an ASCII string over `"aAbB"` into `List SignLetter`. -/
def parseSignStr (s : String) : List SignLetter :=
  s.toList.foldr (fun c acc ↦ decodeSignChar c ++ acc) []

/-- The `23` conjugated free-group roots of `J₁` (`raw length sum = 522`). -/
def j1Cert23Roots : List (List SignLetter) :=
  [ "aabAABaBBabAbbABabbaBBaBAbbAbaaBAA",
    "aabAABaBBabAbbABaBBaBAbbAbaaBAA",
    "aabAABaBBabAbAbbAbaaBAA",
    "aabAABaBBaaaBAA",
    "aabAAAbbAbAbbABaBaBBaaaBAA",
    "aabAAAbbAbAbaBaBabAAbABaBaBBaaaBAA",
    "aabAAAbbABaaaBAA",
    "aabAAAbaBaBabABaaaBAA",
    "aabAAAbaBAbABabABaaaBAA",
    "aabAAAbaBAba",
    "ABabABabaBAba",
    "ABabABABAba",
    "ABababaabaabABABAABABAba",
    "ABababaabABABAba",
    "ABabba",
    "ABBAB",
    "babbababABBAB",
    "babbaBABBABabbabABBAB",
    "babbaBABBAbbAbaBaaBAbAAbABaBBabbabABBAB",
    "babbaBABBAbbAbaBaBaBBabbabABBAB",
    "babbaBABBAbbABabbabABBAB",
    "babbaBABBAbaBaBAbAbABabaBaBabAbABabbabABBAB",
    "babbaBABBAbaBaBAbAbABABaBabAbABabbabABBAB" ].map parseSignStr

/-- The `25` conjugated free-group roots of `S114`'s peak-`50` linear proof of `J₁`
(`raw length sum = 634`). -/
def j1Cert25ConjRoots : List (List SignLetter) :=
  [ "aabABAA",
    "aabaaaBaBBabAbbABabbaBBaBAbbAbAAABAA",
    "aabaaaBaBBabAbbABaBBaBAbbAbAAABAA",
    "aabaaaBaBBabAbAbbAbAAABAA",
    "aabaaaBaBBAABAA",
    "aabaabbABAABAA",
    "aabaabaBaBabAAbAbABAABAA",
    "aabaabaBaBaaBaBabAAbAAbAbABAABAA",
    "aabaabaBaBaaBaaBAbaBAbaBAAABabABabAAbAAbAbABAABAA",
    "a",
    "AAAbaabaBaBaaBaaBAbaBAbaBabABabAAbAAbAbABAABaaa",
    "AAAbaabaBaBabABAABaaa",
    "AAAbaabaBAbAAbABaaBabABAABaaa",
    "AAAbaabaBAba",
    "ABabABAABaaBabABAABaaaabaBAbAAbaabaBAba",
    "ABabABAABaaBabABAbaBAbAAbaabaBAba",
    "ABabABAABaaBabABabAAbaBAbaBAbAAbaabaBAba",
    "ABabABAABabaabaBAba",
    "ABabABAABAAABabaabaabaBAba",
    "ABabABAABAABAbaBAbaBABabABabaabaabaBAba",
    "ABabABABAba",
    "ABababaababaBAbababABABAABABAba",
    "ABababaababaBABABABABAABABAba",
    "ABababaabABABAba",
    "ABabba" ].map parseSignStr

/-- Concatenate the fifth powers of a list of words into a single signed word. -/
def concatFifthWords (rs : List (List SignLetter)) : List SignLetter :=
  rs.foldr (fun r acc ↦ (r ++ r ++ r ++ r ++ r) ++ acc) []

private lemma evalWord_concatFifthWords {G : Type*} [Group G] (x y : G)
    (rs : List (List SignLetter)) :
    evalWord x y (concatFifthWords rs) = (rs.map (fun r ↦ (evalWord x y r) ^ 5)).prod := by
  have happ : ∀ u v : List SignLetter,
      evalWord x y (u ++ v) = evalWord x y u * evalWord x y v := fun u v ↦ by
    simp [evalWord, List.map_append, List.prod_append]
  induction rs with
  | nil => rfl
  | cons r tl ih =>
      dsimp [concatFifthWords] at ih ⊢
      rw [happ, ih, List.map_cons, List.prod_cons]
      congr 1
      rw [happ, happ, happ, happ]
      simp [pow_succ, pow_zero, mul_assoc]

private lemma j1_cert23_checked :
    j1Cert23Roots.length = 23 ∧
    5 * (j1Cert23Roots.map (fun r ↦ (cycRedWord r).length)).sum = 330 ∧
    freeRed (concatFifthWords j1Cert23Roots) = j1Word := by
  decide +kernel

private lemma j1_cert25_checked :
    j1Cert25ConjRoots.length = 25 ∧
    5 * (j1Cert25ConjRoots.map (fun r ↦ (cycRedWord r).length)).sum = 330 ∧
    freeRed (concatFifthWords j1Cert25ConjRoots) = j1Word := by
  decide +kernel

/-- Both the `23`-factor (`J1.lean`) and `25`-factor (`S114` peak-`50`) free-group fifth-power
certificates of `J₁` evaluate to `J₁` in every group `G` (including `FreeGroup Bool`) and have
exact cyclic van Kampen cell perimeter `5 * ∑ |cycRedWord r| = 330`. -/
theorem j1_23_and_25_certificates_cyclic_perimeter_330 :
    (j1Cert23Roots.length = 23 ∧
     5 * (j1Cert23Roots.map (fun r ↦ (cycRedWord r).length)).sum = 330 ∧
     ∀ {G : Type*} [Group G] (x y : G),
       (j1Cert23Roots.map (fun r ↦ (evalWord x y r) ^ 5)).prod = evalWord x y j1Word) ∧
    (j1Cert25ConjRoots.length = 25 ∧
     5 * (j1Cert25ConjRoots.map (fun r ↦ (cycRedWord r).length)).sum = 330 ∧
     ∀ {G : Type*} [Group G] (x y : G),
       (j1Cert25ConjRoots.map (fun r ↦ (evalWord x y r) ^ 5)).prod = evalWord x y j1Word) := by
  obtain ⟨hl23, hp23, hr23⟩ := j1_cert23_checked
  obtain ⟨hl25, hp25, hr25⟩ := j1_cert25_checked
  refine ⟨⟨hl23, hp23, fun x y ↦ ?_⟩, ⟨hl25, hp25, fun x y ↦ ?_⟩⟩
  · rw [← evalWord_concatFifthWords x y j1Cert23Roots, ← evalWord_freeRed x y, hr23]
  · rw [← evalWord_concatFifthWords x y j1Cert25ConjRoots, ← evalWord_freeRed x y, hr25]

/-! ## Section 2: `#757 -> E₂` Light-Absorption Expansion, LCS Shift & `F₂ → D` Length Bound -/

/-- Exact fifth-power light-absorption expansion `(u₀ * s) ^ 5` and normal-closure span invariance
`normalClosure {(u * r) ^ 5} ⊔ S = normalClosure {u ^ 5} ⊔ S` for `r ∈ S ◁ G`. -/
theorem fifth_power_light_absorption_and_normal_span {G : Type*} [Group G] :
    (∀ u₀ s : G,
      (u₀ * s) ^ 5 =
        u₀ ^ 5 * ((u₀ ^ 4)⁻¹ * s * u₀ ^ 4) * ((u₀ ^ 3)⁻¹ * s * u₀ ^ 3) *
          ((u₀ ^ 2)⁻¹ * s * u₀ ^ 2) * (u₀⁻¹ * s * u₀) * s) ∧
    (∀ (S : Subgroup G) [S.Normal] (u r : G), r ∈ S →
      Subgroup.normalClosure ({(u * r) ^ 5} : Set G) ⊔ S =
        Subgroup.normalClosure ({u ^ 5} : Set G) ⊔ S) := by
  have hexp : ∀ u₀ s : G,
      (u₀ * s) ^ 5 =
        u₀ ^ 5 * ((u₀ ^ 4)⁻¹ * s * u₀ ^ 4) * ((u₀ ^ 3)⁻¹ * s * u₀ ^ 3) *
          ((u₀ ^ 2)⁻¹ * s * u₀ ^ 2) * (u₀⁻¹ * s * u₀) * s := fun u₀ s ↦ by
    simp only [pow_succ, pow_zero, one_mul]
    group
  refine ⟨hexp, fun S hSN u r hr ↦ ?_⟩
  have conjS : ∀ g : G, g⁻¹ * r * g ∈ S := fun g ↦ by
    simpa using hSN.conj_mem r hr g⁻¹
  have htail :
      ((u ^ 4)⁻¹ * r * u ^ 4) * ((u ^ 3)⁻¹ * r * u ^ 3) *
        ((u ^ 2)⁻¹ * r * u ^ 2) * (u⁻¹ * r * u) * r ∈ S :=
    S.mul_mem
      (S.mul_mem
        (S.mul_mem (S.mul_mem (conjS (u ^ 4)) (conjS (u ^ 3))) (conjS (u ^ 2)))
        (conjS u))
      hr
  have hdecomp : (u * r) ^ 5 =
      u ^ 5 * (((u ^ 4)⁻¹ * r * u ^ 4) * ((u ^ 3)⁻¹ * r * u ^ 3) *
        ((u ^ 2)⁻¹ * r * u ^ 2) * (u⁻¹ * r * u) * r) := by
    rw [hexp u r]
    group
  have hNS : (Subgroup.normalClosure ({u ^ 5} : Set G) ⊔ S).Normal := inferInstance
  have hNS' : (Subgroup.normalClosure ({(u * r) ^ 5} : Set G) ⊔ S).Normal := inferInstance
  apply le_antisymm
  · apply sup_le _ le_sup_right
    apply @Subgroup.normalClosure_le_normal G _ _ _ hNS
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, hdecomp]
    exact (Subgroup.normalClosure ({u ^ 5} : Set G) ⊔ S).mul_mem
      (Subgroup.mem_sup_left (Subgroup.subset_normalClosure (Set.mem_singleton _)))
      (Subgroup.mem_sup_right htail)
  · apply sup_le _ le_sup_right
    apply @Subgroup.normalClosure_le_normal G _ _ _ hNS'
    intro y hy
    have hu5 : u ^ 5 = (u * r) ^ 5 *
        (((u ^ 4)⁻¹ * r * u ^ 4) * ((u ^ 3)⁻¹ * r * u ^ 3) *
          ((u ^ 2)⁻¹ * r * u ^ 2) * (u⁻¹ * r * u) * r)⁻¹ := by
      rw [hdecomp, mul_inv_cancel_right]
    rw [Set.mem_singleton_iff.mp hy, hu5]
    exact (Subgroup.normalClosure ({(u * r) ^ 5} : Set G) ⊔ S).mul_mem
      (Subgroup.mem_sup_left (Subgroup.subset_normalClosure (Set.mem_singleton _)))
      (Subgroup.mem_sup_right (S.inv_mem htail))

/-- Lower-central-series triple-commutator bridge `(⊤).lowerCentralSeries c ≤ N →
(⊤).lowerCentralSeries (c + 3) ≤ ⁅⁅⁅N, ⊤⁆, ⊤⁆, ⊤⁆` (`γ₁₃(F₂) ≤ N ⇒ γ₁₆(F₂) ≤ [N, F₂, F₂, F₂]`
for `#757 -> E₂`) and central mod-`5` Frattini fifth-power invariance `(u * r) ^ 5 = u ^ 5`. -/
theorem lcs_shift_le_iterated_commutator_and_central_fifth :
    (∀ {F : Type*} [Group F] (N : Subgroup F) (c : ℕ),
      (⊤ : Subgroup F).lowerCentralSeries c ≤ N →
      (⊤ : Subgroup F).lowerCentralSeries (c + 3) ≤
        ⁅⁅⁅N, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆) ∧
    (∀ {E : Type*} [Group E] (N : Subgroup E),
      (∀ r ∈ N, ∀ g : E, r * g = g * r) →
      (∀ r ∈ N, r ^ 5 = 1) →
      ∀ (u r : E), r ∈ N → (u * r) ^ 5 = u ^ 5) := by
  refine ⟨fun {F} _ N c hc ↦ ?_, fun {E} _ N hcent hexp5 u r hr ↦ ?_⟩
  · have h1 : (⊤ : Subgroup F).lowerCentralSeries (c + 1) ≤ ⁅N, (⊤ : Subgroup F)⁆ := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono hc le_rfl
    have h2 : (⊤ : Subgroup F).lowerCentralSeries (c + 2) ≤
        ⁅⁅N, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆ := by
      rw [show c + 2 = (c + 1) + 1 from rfl, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono h1 le_rfl
    rw [show c + 3 = (c + 2) + 1 from rfl, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono h2 le_rfl
  · have hcomm : Commute u r := (hcent r hr u).symm
    rw [hcomm.mul_pow, hexp5 r hr, mul_one]

/-- Signed `a`-exponent of a letter. -/
def letterExpA : SignLetter → ℤ
  | .a => 1
  | .A => -1
  | .b => 0
  | .B => 0

/-- Signed `b`-exponent of a letter. -/
def letterExpB : SignLetter → ℤ
  | .a => 0
  | .A => 0
  | .b => 1
  | .B => -1

/-- Net integral `a`-exponent of a word. -/
def wordExpA (w : List SignLetter) : ℤ := (w.map letterExpA).sum

/-- Net integral `b`-exponent of a word. -/
def wordExpB (w : List SignLetter) : ℤ := (w.map letterExpB).sum

/-- Elementary cyclic reduction move in `D = C₅ * C₅`: free cancellation `c d → ε`, run shortening
`c c c → c⁻¹ c⁻¹`, or cyclic rotation `rotWord k`. -/
inductive DRedStep : List SignLetter → List SignLetter → Prop
  | cancel (u v : List SignLetter) (c d : SignLetter) (hinv : c.isInv d = true) :
      DRedStep (u ++ [c, d] ++ v) (u ++ v)
  | shortenThree (u v : List SignLetter) (c : SignLetter) :
      DRedStep (u ++ [c, c, c] ++ v) (u ++ [c.inv, c.inv] ++ v)
  | rotate (k : ℕ) (w : List SignLetter) :
      DRedStep w (rotWord k w)

private lemma wordExpA_append (u v : List SignLetter) :
    wordExpA (u ++ v) = wordExpA u + wordExpA v := by
  simp [wordExpA, List.map_append, List.sum_append]

private lemma wordExpB_append (u v : List SignLetter) :
    wordExpB (u ++ v) = wordExpB u + wordExpB v := by
  simp [wordExpB, List.map_append, List.sum_append]

private lemma wordExp_rotWord (k : ℕ) (w : List SignLetter) :
    (rotWord k w).length = w.length ∧
    wordExpA (rotWord k w) = wordExpA w ∧
    wordExpB (rotWord k w) = wordExpB w := by
  cases w with
  | nil => simp [rotWord]
  | cons c cs =>
      set l := c :: cs
      set m := k % l.length
      have hsplit : l.take m ++ l.drop m = l := List.take_append_drop m l
      have hlen : (l.drop m ++ l.take m).length = l.length := by
        calc
          (l.drop m ++ l.take m).length = (l.drop m).length + (l.take m).length :=
            List.length_append
          _ = (l.take m).length + (l.drop m).length := Nat.add_comm _ _
          _ = (l.take m ++ l.drop m).length := List.length_append.symm
          _ = l.length := by rw [hsplit]
      have hexpA : wordExpA (l.drop m ++ l.take m) = wordExpA l := by
        calc
          wordExpA (l.drop m ++ l.take m) = wordExpA (l.drop m) + wordExpA (l.take m) :=
            wordExpA_append _ _
          _ = wordExpA (l.take m) + wordExpA (l.drop m) := add_comm _ _
          _ = wordExpA (l.take m ++ l.drop m) := (wordExpA_append _ _).symm
          _ = wordExpA l := by rw [hsplit]
      have hexpB : wordExpB (l.drop m ++ l.take m) = wordExpB l := by
        calc
          wordExpB (l.drop m ++ l.take m) = wordExpB (l.drop m) + wordExpB (l.take m) :=
            wordExpB_append _ _
          _ = wordExpB (l.take m) + wordExpB (l.drop m) := add_comm _ _
          _ = wordExpB (l.take m ++ l.drop m) := (wordExpB_append _ _).symm
          _ = wordExpB l := by rw [hsplit]
      exact ⟨hlen, hexpA, hexpB⟩

private lemma dRedStep_one_step {w₁ w₂ : List SignLetter} (h : DRedStep w₁ w₂) :
    w₂.length ≤ w₁.length ∧
    (wordExpA w₁ - wordExpA w₂).natAbs + (wordExpB w₁ - wordExpB w₂).natAbs ≤
      5 * (w₁.length - w₂.length) ∧
    ∀ {D : Type*} [Group D] (x y : D), x ^ 5 = 1 → y ^ 5 = 1 →
      ∃ g : D, g * evalWord x y w₂ * g⁻¹ = evalWord x y w₁ := by
  cases h with
  | cancel u v c d hinv =>
      have hlen : (u ++ v).length ≤ (u ++ [c, d] ++ v).length := by simp; omega
      have hdiff : (u ++ [c, d] ++ v).length - (u ++ v).length = 2 := by simp; omega
      have hA : wordExpA (u ++ [c, d] ++ v) = wordExpA (u ++ v) := by
        cases c <;> cases d <;> simp [SignLetter.isInv] at hinv <;>
          simp [wordExpA, letterExpA, List.map_append, List.sum_append]
      have hB : wordExpB (u ++ [c, d] ++ v) = wordExpB (u ++ v) := by
        cases c <;> cases d <;> simp [SignLetter.isInv] at hinv <;>
          simp [wordExpB, letterExpB, List.map_append, List.sum_append]
      refine ⟨hlen, ?_, fun {D} _ x y _ _ ↦ ⟨1, ?_⟩⟩
      · rw [hA, hB, sub_self, sub_self, hdiff]; decide
      · have happ : ∀ p q : List SignLetter,
            evalWord x y (p ++ q) = evalWord x y p * evalWord x y q := fun p q ↦ by
          simp [evalWord, List.map_append, List.prod_append]
        rw [one_mul, inv_one, mul_one, happ, happ, happ]
        have hcd : evalWord x y [c, d] = 1 := by
          simp [evalWord, evalLetter_eq_inv_of_isInv x y hinv]
        rw [hcd, mul_one]
  | shortenThree u v c =>
      have hlen : (u ++ [c.inv, c.inv] ++ v).length ≤ (u ++ [c, c, c] ++ v).length := by
        simp
      have hdiff : (u ++ [c, c, c] ++ v).length - (u ++ [c.inv, c.inv] ++ v).length = 1 := by
        simp; omega
      refine ⟨hlen, ?_, fun {D} _ x y hx5 hy5 ↦ ⟨1, ?_⟩⟩
      · rw [hdiff]
        cases c <;>
          simp [wordExpA, wordExpB, letterExpA, letterExpB, SignLetter.inv,
            List.map_append, List.sum_append] <;> omega
      · have happ : ∀ p q : List SignLetter,
            evalWord x y (p ++ q) = evalWord x y p * evalWord x y q := fun p q ↦ by
          simp [evalWord, List.map_append, List.prod_append]
        have hpow5_eq : ∀ z : D, z ^ 5 = 1 → z⁻¹ * z⁻¹ = z * (z * z) := fun z hz ↦ by
          calc
            z⁻¹ * z⁻¹ = (z * (z * (z * (z * z))))⁻¹ * (z * (z * z)) := by group
            _ = (z ^ 5)⁻¹ * (z * (z * z)) := by
              have hz5 : z ^ 5 = z * (z * (z * (z * z))) := by
                simp [pow_succ, pow_zero, mul_assoc]
              rw [hz5]
            _ = z * (z * z) := by rw [hz, inv_one, one_mul]
        have hpow5_inv : ∀ z : D, z ^ 5 = 1 → z * z = z⁻¹ * (z⁻¹ * z⁻¹) := fun z hz ↦ by
          simpa using hpow5_eq z⁻¹ (by rw [inv_pow, hz, inv_one])
        have hmid : evalWord x y [c.inv, c.inv] = evalWord x y [c, c, c] := by
          cases c with
          | a => simpa [evalWord, evalLetter, SignLetter.inv] using hpow5_eq x hx5
          | A => simpa [evalWord, evalLetter, SignLetter.inv] using hpow5_inv x hx5
          | b => simpa [evalWord, evalLetter, SignLetter.inv] using hpow5_eq y hy5
          | B => simpa [evalWord, evalLetter, SignLetter.inv] using hpow5_inv y hy5
        rw [one_mul, inv_one, mul_one]
        simp only [happ, hmid]
  | rotate k =>
      obtain ⟨hlen, hA, hB⟩ := wordExp_rotWord k w₁
      refine ⟨le_of_eq hlen, ?_, fun {D} _ x y _ _ ↦ ?_⟩
      · rw [hA, hB, sub_self, sub_self]; simp
      · cases w₁ with
        | nil => exact ⟨1, by simp [rotWord]⟩
        | cons c cs =>
            set l := c :: cs
            set m := k % l.length
            have happ : ∀ p q : List SignLetter,
                evalWord x y (p ++ q) = evalWord x y p * evalWord x y q := fun p q ↦ by
              simp [evalWord, List.map_append, List.prod_append]
            have hsplit : evalWord x y l = evalWord x y (l.take m) * evalWord x y (l.drop m) := by
              conv_lhs => rw [← List.take_append_drop m l]
              exact happ _ _
            refine ⟨evalWord x y (l.take m), ?_⟩
            change evalWord x y (l.take m) * evalWord x y (l.drop m ++ l.take m) *
                (evalWord x y (l.take m))⁻¹ = evalWord x y l
            rw [happ, hsplit]
            group

/-- Any finite sequence of `D = C₅ * C₅` cyclic reduction steps preserves conjugacy in every group
with `x ^ 5 = 1 ∧ y ^ 5 = 1` and bounds the `L¹` integral exponent shift by `5` times the letter
loss (`S167` §5). -/
theorem d_reduction_length_loss_ge_ab_shift_div_five
    {w w' : List SignLetter} (hred : Relation.ReflTransGen DRedStep w w') :
    w'.length ≤ w.length ∧
    (wordExpA w - wordExpA w').natAbs + (wordExpB w - wordExpB w').natAbs ≤
      5 * (w.length - w'.length) ∧
    ∀ {D : Type*} [Group D] (x y : D), x ^ 5 = 1 → y ^ 5 = 1 →
      ∃ g : D, g * evalWord x y w' * g⁻¹ = evalWord x y w := by
  induction hred with
  | refl =>
      refine ⟨le_rfl, by simp, fun x y _ _ ↦ ⟨1, by simp⟩⟩
  | @tail u v _ huv ih =>
      obtain ⟨hlen1, hexp1, hconj1⟩ := ih
      obtain ⟨hlen2, hexp2, hconj2⟩ := dRedStep_one_step huv
      have hlen : v.length ≤ w.length := le_trans hlen2 hlen1
      have htriA : (wordExpA w - wordExpA v).natAbs ≤
          (wordExpA w - wordExpA u).natAbs + (wordExpA u - wordExpA v).natAbs := by
        have heq : wordExpA w - wordExpA v =
            (wordExpA w - wordExpA u) + (wordExpA u - wordExpA v) := by ring
        rw [heq]
        exact Int.natAbs_add_le _ _
      have htriB : (wordExpB w - wordExpB v).natAbs ≤
          (wordExpB w - wordExpB u).natAbs + (wordExpB u - wordExpB v).natAbs := by
        have heq : wordExpB w - wordExpB v =
            (wordExpB w - wordExpB u) + (wordExpB u - wordExpB v) := by ring
        rw [heq]
        exact Int.natAbs_add_le _ _
      have hexp : (wordExpA w - wordExpA v).natAbs + (wordExpB w - wordExpB v).natAbs ≤
          5 * (w.length - v.length) := by
        omega
      refine ⟨hlen, hexp, fun {D} _ x y hx5 hy5 ↦ ?_⟩
      obtain ⟨g₁, hg₁⟩ := hconj1 x y hx5 hy5
      obtain ⟨g₂, hg₂⟩ := hconj2 x y hx5 hy5
      refine ⟨g₁ * g₂, ?_⟩
      calc
        (g₁ * g₂) * evalWord x y v * (g₁ * g₂)⁻¹
            = g₁ * (g₂ * evalWord x y v * g₂⁻¹) * g₁⁻¹ := by group
        _ = g₁ * evalWord x y u * g₁⁻¹ := by rw [hg₂]
        _ = evalWord x y w := hg₁

/-- Signed integer `+1` or `-1` attached to a `Bool` cell orientation (`false ↦ +1`, `true ↦ -1`). -/
def signCoeff (neg : Bool) : ℤ := if neg then -1 else 1

/-- Multi-cell `F₂ → D` normalization lower bound (`S167` §5): across any finite list of signed
cells `(neg_i, w_{F,i}, w_{D,i})` where each `w_{F,i}` reduces in `D` to `w_{D,i}` and the total
signed `F₂` exponent vector vanishes (`∑ ε_i exp(w_{F,i}) = (0, 0)`), the original `F₂` cell
perimeter `5 * ∑ |w_{F,i}|` is bounded below by `5 * ∑ |w_{D,i}| + ‖∑ ε_i exp(w_{D,i})‖₁`. -/
theorem d_certificate_normalization_lower_bound
    (cells : List (Bool × List SignLetter × List SignLetter))
    (hred : ∀ c ∈ cells, Relation.ReflTransGen DRedStep c.2.1 c.2.2)
    (hzeroA : (cells.map fun c ↦ signCoeff c.1 * wordExpA c.2.1).sum = 0)
    (hzeroB : (cells.map fun c ↦ signCoeff c.1 * wordExpB c.2.1).sum = 0) :
    5 * (cells.map fun c ↦ c.2.2.length).sum +
      (cells.map fun c ↦ signCoeff c.1 * wordExpA c.2.2).sum.natAbs +
      (cells.map fun c ↦ signCoeff c.1 * wordExpB c.2.2).sum.natAbs ≤
    5 * (cells.map fun c ↦ c.2.1.length).sum := by
  have hgen :
      ∀ L : List (Bool × List SignLetter × List SignLetter),
        (∀ c ∈ L, Relation.ReflTransGen DRedStep c.2.1 c.2.2) →
        (L.map fun c ↦ c.2.2.length).sum ≤ (L.map fun c ↦ c.2.1.length).sum ∧
        ((L.map fun c ↦ signCoeff c.1 * (wordExpA c.2.1 - wordExpA c.2.2)).sum).natAbs +
        ((L.map fun c ↦ signCoeff c.1 * (wordExpB c.2.1 - wordExpB c.2.2)).sum).natAbs ≤
          5 * ((L.map fun c ↦ c.2.1.length).sum - (L.map fun c ↦ c.2.2.length).sum) := by
    intro L hL
    induction L with
    | nil => simp
    | cons hd tl ih =>
        obtain ⟨hl_tl, he_tl⟩ := ih (fun c hc ↦ hL c (List.mem_cons_of_mem hd hc))
        obtain ⟨hl_hd, he_hd, _⟩ :=
          d_reduction_length_loss_ge_ab_shift_div_five.{0} (hL hd List.mem_cons_self)
        have hsignA :
            (signCoeff hd.1 * (wordExpA hd.2.1 - wordExpA hd.2.2)).natAbs =
              (wordExpA hd.2.1 - wordExpA hd.2.2).natAbs := by
          cases hd.1 <;> simp [signCoeff]; omega
        have hsignB :
            (signCoeff hd.1 * (wordExpB hd.2.1 - wordExpB hd.2.2)).natAbs =
              (wordExpB hd.2.1 - wordExpB hd.2.2).natAbs := by
          cases hd.1 <;> simp [signCoeff]; omega
        simp only [List.map_cons, List.sum_cons]
        refine ⟨by omega, ?_⟩
        have htriA := Int.natAbs_add_le
          (signCoeff hd.1 * (wordExpA hd.2.1 - wordExpA hd.2.2))
          ((tl.map fun c ↦ signCoeff c.1 * (wordExpA c.2.1 - wordExpA c.2.2)).sum)
        have htriB := Int.natAbs_add_le
          (signCoeff hd.1 * (wordExpB hd.2.1 - wordExpB hd.2.2))
          ((tl.map fun c ↦ signCoeff c.1 * (wordExpB c.2.1 - wordExpB c.2.2)).sum)
        rw [hsignA] at htriA
        rw [hsignB] at htriB
        omega
  obtain ⟨hlen, hdiff⟩ := hgen cells hred
  have hsumA :
      (cells.map fun c ↦ signCoeff c.1 * (wordExpA c.2.1 - wordExpA c.2.2)).sum =
        (cells.map fun c ↦ signCoeff c.1 * wordExpA c.2.1).sum -
          (cells.map fun c ↦ signCoeff c.1 * wordExpA c.2.2).sum := by
    clear hred hzeroA hzeroB hgen hlen hdiff
    induction cells with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  have hsumB :
      (cells.map fun c ↦ signCoeff c.1 * (wordExpB c.2.1 - wordExpB c.2.2)).sum =
        (cells.map fun c ↦ signCoeff c.1 * wordExpB c.2.1).sum -
          (cells.map fun c ↦ signCoeff c.1 * wordExpB c.2.2).sum := by
    clear hred hzeroA hzeroB hgen hlen hdiff hsumA
    induction cells with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  rw [hsumA, hzeroA, zero_sub, Int.natAbs_neg, hsumB, hzeroB, zero_sub, Int.natAbs_neg] at hdiff
  omega

/-! ## Section 3: Solvable-Target Ceiling, Finite-Cover Readings & Disjoint Escape Sets -/

private lemma derivedSeriesStep_le_loc {G : Type*} [Group G] (n : ℕ) (K : Subgroup G) :
    derivedSeriesStep n K ≤ K := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      refine (?_ : ⁅derivedSeriesStep n K, derivedSeriesStep n K⁆ ≤ derivedSeriesStep n K).trans ih
      rw [Subgroup.commutator_le]
      intro a ha b hb
      exact (derivedSeriesStep n K).mul_mem
        ((derivedSeriesStep n K).mul_mem ((derivedSeriesStep n K).mul_mem ha hb)
          ((derivedSeriesStep n K).inv_mem ha))
        ((derivedSeriesStep n K).inv_mem hb)

private lemma derivedSeriesStep_mono_loc {G : Type*} [Group G] {H K : Subgroup G}
    (h : H ≤ K) : ∀ n : ℕ, derivedSeriesStep n H ≤ derivedSeriesStep n K
  | 0 => h
  | n + 1 => Subgroup.commutator_mono
      (derivedSeriesStep_mono_loc h n) (derivedSeriesStep_mono_loc h n)

private lemma derivedSeriesStep_eq_self_of_perfect_loc {G : Type*} [Group G] {K : Subgroup G}
    (hK : ⁅K, K⁆ = K) : ∀ n : ℕ, derivedSeriesStep n K = K
  | 0 => rfl
  | n + 1 => by
      dsimp [derivedSeriesStep]
      rw [derivedSeriesStep_eq_self_of_perfect_loc hK n, hK]

/-- **Solvable-Target Abelianization Ceiling for `K`-Vanishing Homomorphisms (`Private.md` `n ≤ 1317`
without normal closure):**
If `G₀` is solvable (`derivedSeriesStep d ⊤ = ⊥`), `Φ : J →* G₀`, and `K ≤ J` is *any* (not
necessarily normal!) subgroup such that `Φ` **vanishes on `K`** (`∀ q ∈ K, Φ q = 1`) and `K` spans
`J / [J, J]` (`K ⊔ ⁅⊤, ⊤⁆ = ⊤`), then `Φ` vanishes identically on all of `J`. -/
theorem solvable_target_trivial_of_abelianization_spanning_vanish
    {J G₀ : Type*} [Group J] [Group G₀] (d : ℕ)
    (hsolv : derivedSeriesStep d (⊤ : Subgroup G₀) = ⊥)
    (Φ : J →* G₀) (K : Subgroup J)
    (hK : ∀ q ∈ K, Φ q = 1)
    (hspan : K ⊔ ⁅(⊤ : Subgroup J), ⊤⁆ = ⊤) :
    ∀ x : J, Φ x = 1 := by
  let M : Subgroup G₀ := (⊤ : Subgroup J).map Φ
  have hM_perf : ⁅M, M⁆ = M := by
    apply le_antisymm (derivedSeriesStep_le_loc 1 M)
    have hpull : (⊤ : Subgroup J) ≤ (⁅M, M⁆).comap Φ := by
      rw [← hspan]
      apply sup_le
      · intro q hq
        change Φ q ∈ ⁅M, M⁆
        rw [hK q hq]
        exact (⁅M, M⁆).one_mem
      · rw [Subgroup.commutator_le]
        intro u _ v _
        change Φ (u * v * u⁻¹ * v⁻¹) ∈ ⁅M, M⁆
        have hmap_comm : Φ (u * v * u⁻¹ * v⁻¹) = Φ u * Φ v * (Φ u)⁻¹ * (Φ v)⁻¹ := by
          simp
        rw [hmap_comm]
        exact Subgroup.commutator_mem_commutator ⟨u, trivial, rfl⟩ ⟨v, trivial, rfl⟩
    rintro _ ⟨x, _, rfl⟩
    exact hpull trivial
  intro x
  have hxM : Φ x ∈ M := ⟨x, trivial, rfl⟩
  rw [← derivedSeriesStep_eq_self_of_perfect_loc hM_perf d] at hxM
  have hxBot : Φ x ∈ (⊥ : Subgroup G₀) := by
    rw [← hsolv]
    exact derivedSeriesStep_mono_loc (le_top : M ≤ ⊤) d hxM
  exact Subgroup.mem_bot.mp hxBot

/-- Single-letter step of a finite-cover/sheeted `a`-telescoping reading on a state set `X`
equipped with an action `act : G → X → X` (`act 1 = id`, `act (g * h) x = act h (act g x)` or
right coset walk `stepX : SignLetter → X → X`): reads `f(s) * (f(step s))⁻¹` on `a, A` and `1`
on `b, B`. -/
def coverStepRead {X G₀ : Type*} [Group G₀] (stepX : SignLetter → X → X)
    (f : X → G₀) (c : SignLetter) (s : X) : G₀ :=
  match c with
  | .a | .A => f s * (f (stepX c s))⁻¹
  | .b | .B => 1

/-- End-state of a word walk on `X`. -/
def coverWalkEnd {X : Type*} (stepX : SignLetter → X → X) : X → List SignLetter → X
  | s, [] => s
  | s, c :: cs => coverWalkEnd stepX (stepX c s) cs

/-- Telescoping `a`-move reading along a word walk starting at sheet `s : X`. -/
def coverWalkRead {X G₀ : Type*} [Group G₀] (stepX : SignLetter → X → X)
    (f : X → G₀) : X → List SignLetter → G₀
  | _, [] => 1
  | s, c :: cs => coverStepRead stepX f c s * coverWalkRead stepX f (stepX c s) cs

private lemma coverWalkEnd_append {X : Type*} (stepX : SignLetter → X → X)
    (s : X) (u v : List SignLetter) :
    coverWalkEnd stepX s (u ++ v) = coverWalkEnd stepX (coverWalkEnd stepX s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (stepX c s)

private lemma coverWalkRead_append {X G₀ : Type*} [Group G₀] (stepX : SignLetter → X → X)
    (f : X → G₀) (s : X) (u v : List SignLetter) :
    coverWalkRead stepX f s (u ++ v) =
      coverWalkRead stepX f s u * coverWalkRead stepX f (coverWalkEnd stepX s u) v := by
  induction u generalizing s with
  | nil => simp [coverWalkRead, coverWalkEnd]
  | cons c cs ih =>
      simp only [List.cons_append, coverWalkRead, coverWalkEnd]
      rw [ih (stepX c s), mul_assoc]

/-- **Finite-Cover Base-Sheet Reading Multiplicativity, Free-Cancellation Soundness & Non-Abelian
Right-Shift Gauge Invariance:**
For any reversible sheet transition `stepX : SignLetter → X → X` (`stepX c.inv (stepX c s) = s`)
and any labeling `f : X → G₀` into a (possibly non-abelian) group `G₀`:
1. `coverWalkRead` (reading `f(s) * (f(stepX c s))⁻¹` on `a, A` and `1` on `b, B`) is
   multiplicative on concatenated words whose first factor returns to base sheet `s₀`;
2. `coverWalkRead` and `coverWalkEnd` are invariant under `freeRed` (so `coverWalkRead` descends to
   a homomorphism on the loop stabilizer of `s₀` in `F₂`; descending further to `D = C₅ * C₅` uses
   `5`-cycle closure of `stepX` on `a, b`); and
3. Right-multiplying all sheet labels by a constant `g₀ : G₀` (`f' x = f x * g₀`, which gauges
   `f'(s₀) = 1` via `g₀ = (f s₀)⁻¹`) leaves `coverWalkRead` **identically unchanged** on every
   path (even non-closed paths!). -/
theorem finite_cover_base_sheet_reading_hom_and_gauge
    {X G₀ : Type*} [Group G₀] (stepX : SignLetter → X → X)
    (hrev : ∀ (c : SignLetter) (s : X), stepX c.inv (stepX c s) = s)
    (f : X → G₀) :
    (∀ (s₀ : X) (u v : List SignLetter),
      coverWalkEnd stepX s₀ u = s₀ →
      coverWalkRead stepX f s₀ (u ++ v) =
        coverWalkRead stepX f s₀ u * coverWalkRead stepX f s₀ v) ∧
    (∀ (s : X) (w : List SignLetter),
      coverWalkEnd stepX s (freeRed w) = coverWalkEnd stepX s w ∧
      coverWalkRead stepX f s (freeRed w) = coverWalkRead stepX f s w) ∧
    (∀ (g₀ : G₀) (s : X) (w : List SignLetter),
      coverWalkRead stepX (fun x ↦ f x * g₀) s w = coverWalkRead stepX f s w) := by
  have hstep_cancel : ∀ (c d : SignLetter) (s : X), c.isInv d = true →
      stepX d (stepX c s) = s ∧
      coverStepRead stepX f c s * coverStepRead stepX f d (stepX c s) = 1 := by
    intro c d s hinv
    have hd : d = c.inv := by
      cases c <;> cases d <;> simp [SignLetter.isInv] at hinv <;> rfl
    subst hd
    refine ⟨hrev c s, ?_⟩
    have ha : stepX .A (stepX .a s) = s := hrev .a s
    have hA : stepX .a (stepX .A s) = s := hrev .A s
    cases c with
    | a => simp [coverStepRead, SignLetter.inv, ha]
    | A => simp [coverStepRead, SignLetter.inv, hA]
    | b => simp [coverStepRead, SignLetter.inv]
    | B => simp [coverStepRead, SignLetter.inv]
  have hpush : ∀ (c : SignLetter) (rest : List SignLetter) (s : X),
      coverWalkEnd stepX s (freePush c rest) = coverWalkEnd stepX (stepX c s) rest ∧
      coverWalkRead stepX f s (freePush c rest) =
        coverStepRead stepX f c s * coverWalkRead stepX f (stepX c s) rest := by
    intro c rest s
    cases rest with
    | nil => simp [freePush, coverWalkEnd, coverWalkRead]
    | cons d tl =>
        by_cases hinv : c.isInv d = true
        · obtain ⟨hend, hmul⟩ := hstep_cancel c d s hinv
          simp only [freePush, hinv, ↓reduceIte, coverWalkEnd, coverWalkRead]
          rw [hend, ← mul_assoc, hmul, one_mul]
          exact ⟨rfl, rfl⟩
        · have hf : c.isInv d = false := Bool.eq_false_iff.mpr hinv
          simp [freePush, hf, coverWalkEnd, coverWalkRead]
  refine ⟨fun s₀ u v hu ↦ ?_, fun s w ↦ ?_, fun g₀ s w ↦ ?_⟩
  · rw [coverWalkRead_append, hu]
  · induction w generalizing s with
    | nil => exact ⟨rfl, rfl⟩
    | cons c cs ih =>
        obtain ⟨he1, hr1⟩ := hpush c (freeRed cs) s
        obtain ⟨he2, hr2⟩ := ih (stepX c s)
        exact ⟨he1.trans he2, hr1.trans (by rw [hr2]; rfl)⟩
  · induction w generalizing s with
    | nil => rfl
    | cons c cs ih =>
        simp only [coverWalkRead]
        rw [ih (stepX c s)]
        congr 1
        cases c <;> simp [coverStepRead]

/-- **General `r`-Stage Disjoint Escape-Set Hitting Lower Bound (`FreeFold.md` on arbitrary
covers):** If `E : Fin r → Finset X` are pairwise disjoint sheet/point sets such that triviality
of `f` on any `E j` forces `read f ∈ Q_img f`, then under the explicit separation hypothesis
`read f ∉ Q_img f`, `f : X → G₀` activates at least one non-identity point in each `E j` and has at
least `r` active points across `⋃_j E_j`. -/
theorem disjoint_escape_sets_hitting_lower_bound
    {X G₀ α : Type*} [DecidableEq X] [One G₀] {r : ℕ}
    (E : Fin r → Finset X)
    (hdisj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (read : (X → G₀) → α) (Q_img : (X → G₀) → Set α)
    (hfold : ∀ (f : X → G₀) (j : Fin r), (∀ x ∈ E j, f x = 1) → read f ∈ Q_img f)
    (f : X → G₀) [DecidablePred fun x : X ↦ f x ≠ 1]
    (hsep : read f ∉ Q_img f) :
    (∀ j : Fin r, ∃ x ∈ E j, f x ≠ 1) ∧
    r ≤ ((Finset.univ.biUnion E).filter fun x ↦ f x ≠ 1).card := by
  have hhit : ∀ j : Fin r, ∃ x ∈ E j, f x ≠ 1 := by
    intro j
    by_contra hall
    push Not at hall
    exact hsep (hfold f j hall)
  refine ⟨hhit, ?_⟩
  have hcard_each : ∀ j : Fin r, 1 ≤ ((E j).filter fun x ↦ f x ≠ 1).card := by
    intro j
    obtain ⟨x, hxE, hxf⟩ := hhit j
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxE, hxf⟩⟩
  have hdisj_filt :
      (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun j ↦ (E j).filter fun x ↦ f x ≠ 1) := by
    intro i _ j _ hij
    exact Finset.disjoint_filter_filter (hdisj hij)
  have hbi :
      ((Finset.univ.biUnion E).filter fun x ↦ f x ≠ 1) =
        Finset.univ.biUnion (fun j ↦ (E j).filter fun x ↦ f x ≠ 1) := by
    ext x
    simp [Finset.mem_biUnion, Finset.mem_filter]
  rw [hbi, Finset.card_biUnion hdisj_filt]
  calc
    r = ∑ _j : Fin r, 1 := by simp
    _ ≤ ∑ j : Fin r, ((E j).filter fun x ↦ f x ≠ 1).card :=
      Finset.sum_le_sum fun j _ ↦ hcard_each j

/-! ## Section 4: Ideal-Level Selected-Slice Filter & Class-8 Alternating-Form Mod-Kernel-Abelian Subgroups -/

/-- **Ideal-Level Selected-Slice Full-Rank Criterion:**
Over any integral domain `R`, if `A` is an `M × n` matrix and at least one pre-selected `n × n`
row slice `slices j : Fin n → Fin M` has `det ≠ 0`, then `ker A = {0}` (justifying the microsecond
selected-slice split-prime filter without `M × n` rectangular Gaussian elimination). -/
theorem selected_slices_nonvanishing_certifies_full_rank
    {R : Type*} [CommRing R] [IsDomain R] {M n k : ℕ}
    (A : Fin M → Fin n → R) (slices : Fin k → Fin n → Fin M)
    (hdet : ∃ j : Fin k, Matrix.det (Matrix.of fun r c ↦ A (slices j r) c) ≠ 0)
    (v : Fin n → R) (hv : ∀ i : Fin M, ∑ c : Fin n, A i c * v c = 0) :
    v = 0 := by
  obtain ⟨j, hj⟩ := hdet
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun r c ↦ A (slices j r) c
  have hBv : B.mulVec v = 0 := by
    ext r
    exact hv (slices j r)
  have hadj : (B.adjugate * B).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul] at hadj
  ext c
  have hc : B.det * v c = 0 := by
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using congrFun hadj c
  exact (mul_eq_zero.mp hc).resolve_left hj

/-- General `3 × 3` alternating bilinear form (`skewForm3 α β γ x x = 0` identically) over a
commutative ring `R`. -/
def skewForm3 {R : Type*} [CommRing R] (α β γ : R) (x y : Fin 3 → R) : R :=
  α * (x 0 * y 1 - x 1 * y 0) + β * (x 0 * y 2 - x 2 * y 0) + γ * (x 1 * y 2 - x 2 * y 1)

/-- **Class-8 Three-Dimensional Alternating-Form & Normal Mod-Kernel-Abelian Subgroup Theorem:**
1. Over any integral domain `R`, every alternating bilinear form `skewForm3 α β γ` on `R³`
   admits two `R`-linearly-independent vectors `u, v : Fin 3 → R` whose `R`-span is completely
   isotropic (`skewForm3 α β γ (s₁ • u + t₁ • v) (s₂ • u + t₂ • v) = 0`).
2. In any group `Q` (such as `Q₈ = R(2,5)/γ₉(R(2,5))` with `G₄ = γ₄(Q₈)`, `G₅ = γ₅(Q₈)`, and
   `K_Z = ker χ_Z ≤ Z(Q₈)`), any subgroup `A` satisfying `G₅ ≤ A`, `A ≤ G₄`,
   `⁅(⊤ : Subgroup Q), G₄⁆ ≤ G₅`, and `⁅A, A⁆ ≤ K_Z` is **normal in all of `Q`** and is **abelian
   modulo `K_Z`** (`∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ K_Z`). -/
theorem class8_three_dim_alternating_isotropic_normal_abelian :
    (∀ {R : Type*} [CommRing R] [IsDomain R] (α β γ : R),
      ∃ u v : Fin 3 → R,
        (∀ s t : R, s • u + t • v = 0 → s = 0 ∧ t = 0) ∧
        (∀ s₁ t₁ s₂ t₂ : R,
          skewForm3 α β γ (s₁ • u + t₁ • v) (s₂ • u + t₂ • v) = 0)) ∧
    (∀ {Q : Type*} [Group Q] (G₅ G₄ K_Z A : Subgroup Q),
      G₅ ≤ A → A ≤ G₄ → ⁅(⊤ : Subgroup Q), G₄⁆ ≤ G₅ → ⁅A, A⁆ ≤ K_Z →
      A.Normal ∧ ∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ K_Z) := by
  refine ⟨fun {R} _ _ α β γ ↦ ?_, fun {Q} _ G₅ G₄ K_Z A h5A hA4 hQ4 hAA ↦ ?_⟩
  · classical
    by_cases hγ : γ ≠ 0
    · refine ⟨![γ, -β, α], ![0, 1, 0], fun s t hst ↦ ?_, fun s₁ t₁ s₂ t₂ ↦ ?_⟩
      · have h0 : s * γ = 0 := by simpa using congrFun hst 0
        have hs : s = 0 := (mul_eq_zero.mp h0).resolve_right hγ
        have h1 : t = 0 := by simpa [hs] using congrFun hst 1
        exact ⟨hs, h1⟩
      · simp [skewForm3]; ring
    · push Not at hγ
      by_cases hβ : β ≠ 0
      · refine ⟨![0, -β, α], ![1, 0, 0], fun s t hst ↦ ?_, fun s₁ t₁ s₂ t₂ ↦ ?_⟩
        · have ht : t = 0 := by simpa using congrFun hst 0
          have h1 : s * (-β) = 0 := by simpa [ht] using congrFun hst 1
          have hs : s = 0 := (mul_eq_zero.mp h1).resolve_right (neg_ne_zero.mpr hβ)
          exact ⟨hs, ht⟩
        · simp [skewForm3, hγ]; ring
      · push Not at hβ
        by_cases hα : α ≠ 0
        · refine ⟨![0, 0, α], ![1, 0, 0], fun s t hst ↦ ?_, fun s₁ t₁ s₂ t₂ ↦ ?_⟩
          · have ht : t = 0 := by simpa using congrFun hst 0
            have h2 : s * α = 0 := by simpa [ht] using congrFun hst 2
            have hs : s = 0 := (mul_eq_zero.mp h2).resolve_right hα
            exact ⟨hs, ht⟩
          · simp [skewForm3, hγ, hβ]
        · push Not at hα
          refine ⟨![1, 0, 0], ![0, 1, 0], fun s t hst ↦ ?_, fun s₁ t₁ s₂ t₂ ↦ ?_⟩
          · exact ⟨by simpa using congrFun hst 0, by simpa using congrFun hst 1⟩
          · simp [skewForm3, hγ, hβ, hα]
  · refine ⟨⟨fun a ha q ↦ ?_⟩, fun x hx y hy ↦ hAA (Subgroup.commutator_mem_commutator hx hy)⟩
    have hcomm : q * a * q⁻¹ * a⁻¹ ∈ A :=
      h5A (hQ4 (Subgroup.commutator_mem_commutator (Subgroup.mem_top q) (hA4 ha)))
    have heq : q * a * q⁻¹ = (q * a * q⁻¹ * a⁻¹) * a := by
      group
    rw [heq]
    exact A.mul_mem hcomm ha

end BurnsideFrontier

#print axioms BurnsideFrontier.cycRedWord_conj_and_fifth_power
#print axioms BurnsideFrontier.j1_23_and_25_certificates_cyclic_perimeter_330
#print axioms BurnsideFrontier.fifth_power_light_absorption_and_normal_span
#print axioms BurnsideFrontier.lcs_shift_le_iterated_commutator_and_central_fifth
#print axioms BurnsideFrontier.d_reduction_length_loss_ge_ab_shift_div_five
#print axioms BurnsideFrontier.d_certificate_normalization_lower_bound
#print axioms BurnsideFrontier.solvable_target_trivial_of_abelianization_spanning_vanish
#print axioms BurnsideFrontier.finite_cover_base_sheet_reading_hom_and_gauge
#print axioms BurnsideFrontier.disjoint_escape_sets_hitting_lower_bound
#print axioms BurnsideFrontier.selected_slices_nonvanishing_certifies_full_rank
#print axioms BurnsideFrontier.class8_three_dim_alternating_isotropic_normal_abelian
