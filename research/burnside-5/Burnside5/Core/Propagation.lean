-- Burnside5/Core/Propagation.lean
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace Burnside5

namespace Burnside.Propagation

section Systems

variable {k E F I : Type*} [Field k] [AddCommGroup E] [AddCommGroup F]
    [Module k E] [Module k F] (L : E →ₗ[k] F) (Q : I → E →ₗ[k] F) (b : F)

/-- Allowed values of the nonlinear term after linearization on a subspace. -/
def images (W : Submodule k E) : Submodule k F := ⨆ i, W.map (Q i)

/-- The linear span of a nonempty affine coset includes its displacement. -/
theorem cosetSpan (a : E) (V : Submodule k E) :
    Submodule.span k {x | x-a ∈ V} = V ⊔ Submodule.span k ({a} : Set E) := by
  let W := Submodule.span k {x | x-a ∈ V}
  have ha : a ∈ W := Submodule.subset_span (show a-a ∈ V by simp)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    change x-a ∈ V at hx
    change x ∈ V ⊔ Submodule.span k ({a} : Set E)
    have ha' : a ∈ Submodule.span k ({a} : Set E) := Submodule.subset_span (Set.mem_singleton a)
    simpa only [sub_add_cancel] using
      (V ⊔ Submodule.span k ({a} : Set E)).add_mem
        (Submodule.mem_sup_left hx) (Submodule.mem_sup_right ha')
  · refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro v hv
      have hv' : v+a ∈ W := Submodule.subset_span (show v+a-a ∈ V by simpa using hv)
      simpa only [add_sub_cancel_right] using W.sub_mem hv' ha
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ha

/-- Keep points in the current set that solve the relaxed linear system. -/
def step (S : Set E) : Set E :=
  {x | x ∈ S ∧ b - L x ∈ images Q (Submodule.span k S)}

theorem step_mono : Monotone (step L Q b) := by
  intro S T h x hx
  have hST : images Q (Submodule.span k S) ≤ images Q (Submodule.span k T) :=
    iSup_mono fun _ => Submodule.map_mono (Submodule.span_mono h)
  exact ⟨h hx.1, hST hx.2⟩

def allowed : ℕ → Set E
  | 0 => Set.univ
  | n+1 => step L Q b (allowed n)

theorem descending : Antitone (allowed L Q b) :=
  antitone_nat_of_succ_le fun _ _ h => h.1

theorem fixed {n : ℕ} (h : allowed L Q b (n+1) = allowed L Q b n) (m : ℕ) :
    allowed L Q b (n+m) = allowed L Q b n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, allowed, ih]; exact h

/-- The subspace of permitted changes when a parameter survives the next step. -/
def directions (a : E) (V : Submodule k E) : Submodule k E :=
  V ⊓ (images Q (V ⊔ Submodule.span k ({a} : Set E))).comap L

theorem affineStep (a : E) (V : Submodule k E)
    (ha : a ∈ step L Q b {x | x-a ∈ V}) :
    step L Q b {x | x-a ∈ V} = {x | x-a ∈ directions L Q a V} := by
  let W := images Q (V ⊔ Submodule.span k ({a} : Set E))
  have hb : b-L a ∈ W := by
    have h := ha.2
    rw [cosetSpan] at h
    exact h
  ext x
  unfold step
  rw [cosetSpan]
  change x-a ∈ V ∧ b-L x ∈ W ↔ x-a ∈ V ∧ L (x-a) ∈ W
  rw [map_sub]
  refine and_congr_right fun _ => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [show L x - L a = (b - L a) - (b - L x) by abel]
    exact W.sub_mem hb hx
  · rw [show b - L x = (b - L a) - (L x - L a) by abel]
    exact W.sub_mem hb hx

/-- Each nonempty round is a single affine coset. -/
theorem affineRounds (n : ℕ) {a : E} (ha : a ∈ allowed L Q b n) :
    ∃ V : Submodule k E, allowed L Q b n = {x | x-a ∈ V} := by
  induction n with
  | zero =>
    refine ⟨⊤, ?_⟩
    ext x
    simp [allowed]
  | succ n ih =>
    obtain ⟨V,hV⟩ := ih ha.1
    rw [allowed, hV] at ha ⊢
    exact ⟨directions L Q a V, affineStep L Q b a V ha⟩

variable [Fintype I]

def solves (x : E) (u : I → k) : Prop :=
  L x + ∑ i, u i • Q i x = b

theorem necessary {x : E} {u : I → k} (h : solves L Q b x u)
    {W : Submodule k E} (hx : x ∈ W) : b - L x ∈ images Q W := by
  unfold solves at h
  rw [sub_eq_of_eq_add' h.symm]
  apply Submodule.sum_mem
  intro i _
  exact (images Q W).smul_mem _ ((le_iSup (fun j => W.map (Q j)) i)
    (Submodule.mem_map_of_mem hx))

theorem affineNecessary {x a : E} {u : I → k} (h : solves L Q b x u)
    {V : Submodule k E} (hx : x-a ∈ V) :
    b - L x ∈ ⨆ i, (V ⊔ Submodule.span k ({a} : Set E)).map (Q i) := by
  rw [← cosetSpan]
  exact necessary L Q b h (Submodule.subset_span hx)

theorem survives {x : E} {u : I → k} (h : solves L Q b x u) (n : ℕ) :
    x ∈ allowed L Q b n := by
  induction n with
  | zero => exact Set.mem_univ _
  | succ n ih => exact ⟨ih, necessary L Q b h (Submodule.subset_span ih)⟩

theorem noSolution {n : ℕ} (h : allowed L Q b n = ∅) :
    ¬ ∃ x u, solves L Q b x u := by
  rintro ⟨x, u, hu⟩
  have hx := survives L Q b hu n
  rw [h] at hx
  exact hx

end Systems

section Pairs

variable {R : Type*} [CommRing R]

/-- Difference of two binomial second moments, weighted by t and -t. -/
theorem midpointDiagonal (h t x u : R) :
    t * (h*x*(x-1) - h*u*(u-1)) = (h*(x+u)-h) * (t*(x-u)) := by ring

/-- Two first moments and a common pair of midpoints determine the mixed entry. -/
theorem midpointMixed (h t x y u v : R) (hh : 2*h = 1) :
    t * (x*y-u*v) =
      h*(x+u) * (t*(y-v)) + h*(y+v) * (t*(x-u)) := by
  calc
    _ = (2*h) * (t * (x*y-u*v)) := by rw [hh, one_mul]
    _ = _ := by ring

end Pairs

abbrev K := ZMod 5

def midpoint (x u : K) := 3*(x+u)
def second (x : K) := 3*x*(x-1)
def moment (t x u : K) := t*(x-u)

/-- The coefficients used for an opposite pair over the field of five elements. -/
theorem pair (t x y u v : K) :
    moment t (second x) (second u) = (midpoint x u - 3) * moment t x u ∧
    moment t (x*y) (u*v) =
    midpoint x u * moment t y v + midpoint y v * moment t x u :=
  ⟨midpointDiagonal 3 t x u, midpointMixed 3 t x y u v (by decide)⟩

def phases (p : K × K × K × K) : Prop :=
  2*p.1 - 2*p.2.1 + p.2.2.1 = 3 ∧ p.1 - 2*p.2.1 + p.2.2.2 = 0

theorem phases_iff (a b c d : K) : phases (a,b,c,d) ↔
    c = 3 - 2*a + 2*b ∧ d = -a + 2*b := by
  unfold phases
  dsimp only
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · calc
        c = (2*a - 2*b + c) - 2*a + 2*b := by ring
        _ = _ := by rw [h₁]
    · calc
        d = (a - 2*b + d) - a + 2*b := by ring
        _ = _ := by rw [h₂, zero_sub]
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- Enumerating the first two parameters visits each feasible phase tuple once. -/
def phaseEquiv : K × K ≃ {p : K × K × K × K // phases p} where
  toFun := fun ⟨a,b⟩ =>
    ⟨(a,b,3-2*a+2*b,-a+2*b), (phases_iff _ _ _ _).mpr ⟨rfl,rfl⟩⟩
  invFun := fun p => (p.val.1,p.val.2.1)
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨a,b,c,d⟩,hp⟩
    obtain ⟨rfl,rfl⟩ := (phases_iff a b c d).mp hp
    rfl

instance (p : K × K × K × K) : Decidable (phases p) := by
  unfold phases
  infer_instance

theorem phaseCount : Fintype.card {p : K × K × K × K // phases p} = 25 := by
  rw [← Fintype.card_congr phaseEquiv, Fintype.card_prod, ZMod.card]

end Burnside.Propagation

end Burnside5
