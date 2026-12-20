-- codex-2f29
import Induction
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Conditional bridge from the Star reduction to the ordinary free Burnside group. -/
namespace Star

abbrev F := FreeGroup Bool

def powers : Subgroup F := Subgroup.normalClosure (Set.range fun g : F ↦ g ^ 5)
instance : powers.Normal := by unfold powers; infer_instance

abbrev B := F ⧸ powers
def π := QuotientGroup.mk' powers

def v (i : ℕ) : F :=
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  let c := a⁻¹ * b * a
  (c ^ i)⁻¹ * (b ^ i)⁻¹ * (a * b * a⁻¹) * (b ^ i * b⁻¹) * c ^ (i + 1)

def test : F := orbit (v 0) (v 3) * (rhs (v 1) (v 2) (v 3))⁻¹

theorem spell {x : F} (hx : π x = 1) :
    ∃ l : List F, (l.map (fun q ↦ q ^ 5)).prod = x := by
  have h : x ∈ powers := (QuotientGroup.eq_one_iff x).mp hx
  clear hx
  unfold powers Subgroup.normalClosure at h
  induction h using Subgroup.closure_induction with
  | one => exact ⟨[], rfl⟩
  | mem x hx =>
    obtain ⟨y, ⟨z, rfl⟩, h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨a, rfl⟩ := isConj_iff.mp h
    refine ⟨[a * z * a⁻¹], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [pow_succ, pow_zero, mul_assoc, inv_mul_cancel_left, one_mul]
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨p, rfl⟩ := h₁
    obtain ⟨q, rfl⟩ := h₂
    exact ⟨p ++ q, by simp⟩
  | inv x _ ih =>
    obtain ⟨l, rfl⟩ := ih
    refine ⟨(l.map fun q ↦ q⁻¹).reverse, ?_⟩
    simp [List.prod_reverse_noncomm, Function.comp_def, inv_pow]

variable {G : Type} [Group G] {D : Subgroup G} {E : Charge D k} {M : Mark D E}

structure Identifies (ρ : F →* G) (M : Mark D E) : Prop where
  a : ρ (v 0) = M.a
  b : ρ (v 1) = M.b
  c : ρ (v 2) = M.c
  d : ρ (v 3) = M.d
  e : ρ (v 4) = M.e

/-- This conclusion is in the ordinary group. The open input is the spanning assertion. -/
theorem test_survives (ρ : F →* G) (marked : Identifies ρ M) (T : Tower M)
    (allPowers : ∀ x : G, x ^ 5 ∈ D) (cover : Covered T) : π test ≠ 1 := by
  intro h
  obtain ⟨l, hl⟩ := spell h
  have eq : ρ test = delta M := by
    simp only [test, delta, rhs, orbit, map_mul, map_inv, marked.a, marked.b, marked.c, marked.d]
  apply exclude_product T cover allPowers (l.map ρ)
  have he := congrArg ρ hl
  simpa only [map_list_prod, List.map_map, Function.comp_def, map_pow, eq] using he

/-- The finite comparison is a separate HWW input, kept explicit. -/
theorem infinite_of_cover (ρ : F →* G) (marked : Identifies ρ M) (T : Tower M)
    (allPowers : ∀ x : G, x ^ 5 ∈ D) (cover : Covered T)
    (finiteComparison : Finite B → π test = 1) : Infinite B :=
  not_finite_iff_infinite.mp fun fin ↦ test_survives ρ marked T allPowers cover (finiteComparison fin)

end Star
