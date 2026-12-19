-- group-betti/GroupBetti/Avoidance.lean
import GroupBetti.Shortcut
import GroupBetti.ChainWordConsequences
import GroupBetti.ChainLength
import GroupBetti.HeatTransfer

/-! # From geometric tests to mixed avoidance and order estimates -/
noncomputable section
namespace GroupBetti.MW
open Finset
open scoped Classical ENNReal
variable {G I : Type*} [Group G]

structure Length (len : G → ℕ) : Prop where
  one : len 1 = 0
  inv : ∀ a, len a⁻¹ = len a
  mul : ∀ a b, len (a*b) ≤ len a + len b

def radius (n M T : ℕ) := 2*((M+1)*(2*n+T))

variable {P : I → ℕ → G} {A S : Finset G} {n M T t : ℕ}
    {len : G → ℕ} {f : G → ℝ} {y : G} {ε : ℝ} {D E J : Finset G}

theorem Tests.no_chain (h : Tests P A n M (radius n M T) t len f y ε D E J)
    (hl : Length len) (ha : ∀ a ∈ A, len a ≤ T)
    (hs : ∀ u i, i < n → len ((P u i)⁻¹ * P u (i+1)) ≤ 1) :
    ∀ d : ℕ, 1 ≤ d → d ≤ M → Chain P A n d → False := by
  intro d hd hm C
  have hp := Chain.prefix_of_steps len hl.one hl.mul h.start hs
  have ba := C.anchor_length len T hl.one hl.inv hl.mul ha hp
  have bv := C.vertex_length len T hl.one hl.inv hl.mul ha hp
  have b (x z : G) (hx : len x ≤ (d+1)*(2*n+T)) (hz : len z ≤ (d+1)*(2*n+T)) :
      len (x⁻¹*z) ≤ radius n M T := by
    refine (hl.mul _ _).trans ?_
    rw [hl.inv, radius, two_mul]
    exact (Nat.add_le_add hx hz).trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)))
  exact C.shortcut h ⟨fun i j r s hi hj hr hs => b _ _ (bv i r hi hr) (bv j s hj hs),
    fun i j hi hi' hj hj' => b _ _ (ba i hi hi') (ba j hj hj')⟩ hd hm

theorem Tests.avoidance (h : Tests P A n M (radius n M T) t len f y ε D E J)
    (hl : Length len) (ha : ∀ a ∈ A, len a ≤ T)
    (hs : ∀ u i, i < n → len ((P u i)⁻¹ * P u (i+1)) ≤ 1)
    (hne : ∀ i, P i n ∉ A ∧ (P i n)⁻¹ ∉ A) :
    Avoid (fun u => P u n) A M :=
  avoid_of_no_chain P h.start hne (h.no_chain hl ha hs)

theorem Tests.order (h : Tests P A n M (radius n M T) t len f y ε D E J)
    (hl : Length len) (ha : ∀ a ∈ A, len a ≤ T)
    (hs : ∀ u i, i < n → len ((P u i)⁻¹ * P u (i+1)) ≤ 1)
    (hne : ∀ i, P i n ∉ A ∧ (P i n)⁻¹ ∉ A)
    (h1 : 1 ∈ A) (u : I) (hfinite : IsOfFinOrder (P u n)) :
    M < orderOf (P u n) :=
  ((h.avoidance hl ha hs hne).ordinary h1).order_gt u hfinite

/-- Scalar regular cocycles have a canonical potential, without summability
of the potential. -/
theorem potential {b : G → G → ℝ} (hb : HeatTransfer.RegularCocycle b) :
    ∃ f : G → ℝ, b = signal f := by
  refine ⟨fun x => b x⁻¹ 1, ?_⟩
  funext g x
  simp [signal, hb x⁻¹ g]

/-- A deterministic finite set of coordinates suffices at each threshold. -/
def Levels (f : G → ℝ) (ε : ℝ) (S D : Finset G) : Prop :=
  ∀ s ∈ S, ∀ x, x ∉ D → |signal f s x| ≤ ε

/-- Two sets of level tests and the admissible chords. -/
structure Labels (f : G → ℝ) (y : G) (ε : ℝ) (S A : Finset G)
    (len : G → ℕ) (B : ℕ) (D E J : Finset G) : Prop where
  incl : D ⊆ E
  init : 1 ∈ J
  cut : ∀ a ∈ D, len (y * a⁻¹) ≤ B → y * a⁻¹ ∈ J
  step : Levels f ε S D
  cf : ∀ c ∈ A, ∀ x, x ∉ D → |signal f c x| ≤ ε ∧ |signal f c⁻¹ x| ≤ ε
  endpt : Levels f ε J E

def threshold (n M : ℕ) (ε : ℝ) := ((M:ℝ)+2)*(2*n+2)*ε

theorem Labels.avoid (h : Labels f y ε S A len (radius n M T) D E J)
    (hl : Length len) (ha : ∀ a ∈ A, len a ≤ T) (hs : ∀ a ∈ S, len a ≤ 1)
    (hε : 0 ≤ ε) (ht : 1 ≤ t)
    (h0 : ∀ u, P u 0 = 1) (hm : ∀ u i, i < n → (P u i)⁻¹ * P u (i+1) ∈ S)
    (hne : ∀ i, P i n ∉ A ∧ (P i n)⁻¹ ∉ A)
    (hv : ∀ u, 2 * (2 * (4 * t + 1)) < (level f P y n (threshold n M ε) u).card)
    (hf : ∀ u, Overlap.GoodFixed (P u) y n t E)
    (ho : ∀ u v, u ≠ v → Overlap.GoodFixed (P u) y n t (along P n E v))
    (hg : ∀ u, Overlap.GoodSelf (P u) y n t (radius n M T) E len) :
    Avoid (fun u => P u n) A M := by
  have H : Tests P A n M (radius n M T) t len f y ε D E J :=
    ⟨h0,hε,ht,h.incl,h.init,h.cut,fun u i hi => h.step _ (hm u i hi),h.cf,h.endpt,hv,hf,ho,hg⟩
  exact H.avoidance hl ha (fun u i hi => hs _ (hm u i hi)) hne

end GroupBetti.MW
