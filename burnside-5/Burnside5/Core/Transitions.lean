-- Burnside5/Core/Transitions.lean
import Burnside5.Core.Residual
import Burnside5.Core.Words
import Burnside5.Core.SquareIndex
import Burnside5.Core.Triangle
import Burnside5.Core.Input
import Burnside5.Core.Row

namespace Burnside5

/-!
Substitutions on the centralizer quotient. Every generating pair lifts to
an endomorphism. The x ↦ xV substitution is justified by proving that the
new pair generates the quotient before applying the previous identities.
-/

namespace Burnside.Residual
open Subgroup Words

variable {B G : Type*} [Group B] [Group G]

/-- Every generating pair is an endomorphic image of the marked pair. -/
def PairLifts (x y : G) : Prop :=
  ∀ a b : G, closure ({a, b} : Set G) = ⊤ → ∃ f : G →* G, f x = a ∧ f y = b

variable {x y : G}

theorem top_of_contains_pair (gen : closure ({x, y} : Set G) = ⊤)
    (H : Subgroup G) (hx : x ∈ H) (hy : y ∈ H) : H = ⊤ := by
  apply top_unique
  rw [← gen]
  exact (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hx, hy⟩)

/-- The only universal property of the original free pair that we need
here is the existence of endomorphisms with prescribed values. -/
theorem pairLifts [Group.FG B] [(K B).FiniteIndex] (five : Five B)
    {r s : B} (free : ∀ a b : B, ∃ f : B →* B, f r = a ∧ f s = b) :
    PairLifts (QuotientGroup.mk' (C B) r) (QuotientGroup.mk' (C B) s) := by
  let π := QuotientGroup.mk' (C B)
  intro x y gen
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (C B) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (C B) y
  obtain ⟨α, hr, hs⟩ := free a b
  have hα : Function.Surjective (π.comp α) := by
    apply MonoidHom.range_eq_top.mp
    apply top_of_contains_pair gen
    · exact ⟨r, by simp only [MonoidHom.comp_apply, hr, π]⟩
    · exact ⟨s, by simp only [MonoidHom.comp_apply, hs, π]⟩
  exact ⟨descend five α hα, by rw [descend_mk, hr], by rw [descend_mk, hs]⟩

private theorem left_mem (x y : G) : x ∈ closure ({x, y} : Set G) :=
  subset_closure (by simp)

private theorem right_mem (x y : G) : y ∈ closure ({x, y} : Set G) :=
  subset_closure (by simp)

private theorem shear_generates (gen : closure ({x, y} : Set G) = ⊤) :
    closure ({x, x*y} : Set G) = ⊤ := by
  apply top_of_contains_pair gen _ (left_mem x (x*y))
  let H := closure ({x, x*y} : Set G)
  simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem (left_mem x (x*y))) (right_mem x (x*y))

/-- The three lifts required by the square argument are generating pairs. -/
theorem PairLifts.square (lift : PairLifts x y) (gen : closure ({x, y} : Set G) = ⊤) :
    Square.Lifts x y where
  swap := lift y x (top_of_contains_pair gen _ (right_mem y x) (left_mem y x))
  invert := lift x⁻¹ y (top_of_contains_pair gen _
    (by simpa only [inv_inv] using (closure ({x⁻¹, y} : Set G)).inv_mem (left_mem x⁻¹ y))
    (right_mem x⁻¹ y))
  shear := lift x (x*y) (shear_generates gen)

theorem basis_generates (five : Five G) (gen : closure ({x, y} : Set G) = ⊤)
    {u v : G} (p : Triangle.Basis x y u v) : closure ({u, v} : Set G) = ⊤ := by
  induction p with
  | start => exact gen
  | @swap u v h ih =>
      exact top_of_contains_pair ih _ (right_mem v u) (left_mem v u)
  | @reverse u v h ih =>
      apply top_of_contains_pair ih _ _ (right_mem u⁻¹ v)
      simpa only [inv_inv] using (closure ({u⁻¹, v} : Set G)).inv_mem (left_mem u⁻¹ v)
  | @shear u v h ih => exact shear_generates ih
  | @square u v h ih =>
      apply top_of_contains_pair ih _ _ (right_mem (u^2) v)
      have hs : (u^2)^3 = u := by
        rw [← pow_mul, show 2*3 = 5+1 by decide, pow_succ, five u, one_mul]
      have ht := (closure ({u^2, v} : Set G)).pow_mem (left_mem (u^2) v) 3
      rw [hs] at ht
      exact ht
  | @inner u v h g ih =>
      have t := generated_of_surjective ih (MulAut.conj g⁻¹).toMonoidHom
        (MulAut.conj g⁻¹).surjective
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, cj] using t

/-- The second local commutator in the extra substitution. -/
def V (x y : G) : G := cm (c x y) (cj (c x y) y)

private theorem map_cm (f : G →* G) (a b : G) : f (cm a b) = cm (f a) (f b) := by
  simp only [cm, cj, map_inv, map_mul]

private theorem map_T (f : G →* G) (a b : G) : f (T a b) = T (f a) (f b) := by
  simp only [T, D, c, map_cm, cj, map_inv, map_mul]

private theorem map_V (f : G →* G) (a b : G) : f (V a b) = V (f a) (f b) := by
  simp only [V, c, map_cm, cj, map_inv, map_mul]

private theorem cm_mem {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H) : cm a b ∈ H :=
  H.mul_mem (H.inv_mem ha) (H.mul_mem (H.mul_mem (H.inv_mem hb) ha) hb)

/-- The swap sends T to V once the two endpoint commutations hold. -/
theorem swap_T (s : Square.Lifts x y) (hac : Ac x y = 1) :
    T y x = V x y := by
  have hc : Commute (T x y) (c x y) := Square.cm_eq_one.mp hac
  have he : Triangle.Adm (c x y) (D x y) := ⟨hc, Square.other_endpoint s hc⟩
  obtain ⟨f, fx, fy⟩ := s.swap
  have h := congrArg f he.cm_inv
  have hd : f (D x y) = (cj (c x y) y)⁻¹ := by
    rw [D, c, show f (cj (cm x y) x) = cj (cm (f x) (f y)) (f x) by
           simp only [cj, map_mul, map_inv, map_cm], fx, fy, Triangle.cm_swap x y]
    unfold cj
    group
  have hfc : f (c x y) = (c x y)⁻¹ := by rw [c, map_cm, fx, fy, Triangle.cm_swap x y]
  change f (cm (c x y)⁻¹ (D x y)⁻¹) = f (T x y) at h
  rw [map_cm, map_inv, map_inv, hd, hfc, inv_inv, inv_inv, map_T, fx, fy] at h
  exact h.symm

theorem swap_commutations (s : Square.Lifts x y) (hac : Ac x y = 1)
    (htx : cm (T x y) x = 1) : Commute (V x y) y ∧ Commute (V x y) (c x y) := by
  obtain ⟨f, fx, fy⟩ := s.swap
  have ha := congrArg f hac
  have ht := congrArg f htx
  rw [Ac, map_cm, map_T, c, map_cm, fx, fy, swap_T s hac, Triangle.cm_swap x y, map_one] at ha
  rw [map_cm, map_T, fx, fy, swap_T s hac, map_one] at ht
  exact ⟨Square.cm_eq_one.mp ht, Commute.inv_right_iff.mp (Square.cm_eq_one.mp ha)⟩

theorem modified_c (hy : Commute (V x y) y) (hc : Commute (V x y) (c x y)) :
    c (x * V x y) y = c x y := by
  rw [c, Triangle.cm_mul_left, Square.cm_eq_one.mpr hy, mul_one]
  exact Triangle.cj_fix hc.symm

/-- The image of the new pair contains c, hence V, hence x. -/
theorem modified_generates (gen : closure ({x, y} : Set G) = ⊤)
    (hy : Commute (V x y) y) (hc : Commute (V x y) (c x y)) :
    closure ({x * V x y, y} : Set G) = ⊤ := by
  let H := closure ({x * V x y, y} : Set G)
  have h₁ : x * V x y ∈ H := left_mem _ _
  have h₂ : y ∈ H := right_mem _ _
  have h₃ : c x y ∈ H := by
    rw [← modified_c hy hc]
    exact cm_mem h₁ h₂
  have h₄ : V x y ∈ H :=
    cm_mem h₃ (H.mul_mem (H.mul_mem (H.inv_mem h₂) h₃) h₂)
  apply top_of_contains_pair gen H _ h₂
  simpa only [mul_inv_cancel_right] using H.mul_mem h₁ (H.inv_mem h₄)

theorem modified_T (hy : Commute (V x y) y) (hc : Commute (V x y) (c x y)) :
    T (x * V x y) y = cj (T x y) (V x y) := by
  rw [T, D, modified_c hy hc, T, D, Triangle.cj_cm, Triangle.cj_fix hc.symm]
  rw [show cj (cj (c x y) x) (V x y) = cj (c x y) (x * V x y) by unfold cj; group]

private theorem cancel_shift {t v : G} (h : Commute t x)
    (hh : Commute (cj t v) (x * v)) : Commute t v := by
  have e := hh.map (MulAut.conj v)
  have et : MulAut.conj v (cj t v) = t := by rw [MulAut.conj_apply, cj]; group
  have ex : MulAut.conj v (x * v) = v*x := by rw [MulAut.conj_apply]; group
  rw [et, ex] at e
  have k := e.mul_right h.inv_right
  simpa only [mul_inv_cancel_right] using k

/-- Application of the extra substitution. No full-invariance assumption on C
is needed. The generating-pair property suffices. -/
theorem commute_TV (gen : closure ({x, y} : Set G) = ⊤) (lift : PairLifts x y)
    (hac : Ac x y = 1) (htx : cm (T x y) x = 1) : Commute (T x y) (V x y) := by
  obtain ⟨hy, hc⟩ := swap_commutations (lift.square gen) hac htx
  obtain ⟨α, hx, hαy⟩ := lift _ _ (modified_generates gen hy hc)
  have h := congrArg α htx
  rw [map_cm, map_T, hx, hαy, modified_T hy hc, map_one] at h
  exact cancel_shift (Square.cm_eq_one.mp htx) (Square.cm_eq_one.mp h)

/-- The commutations propagate to all substitutions used in the triangles. -/
theorem triangle_orbit (five : Five G) (gen : closure ({x, y} : Set G) = ⊤)
    (lift : PairLifts x y) (hac : Ac x y = 1) (htx : cm (T x y) x = 1) :
    Triangle.Orbit x y where
  A := by
    intro u v p
    obtain ⟨f, fx, fy⟩ := lift u v (basis_generates five gen p)
    have h := congrArg f hac
    rw [Ac, map_cm, map_T, c, map_cm, fx, fy, map_one] at h
    exact h
  Z := by
    intro u v p
    obtain ⟨f, fx, fy⟩ := lift u v (basis_generates five gen p)
    have h := (commute_TV gen lift hac htx).map f
    rw [map_T, map_V, fx, fy] at h
    exact Square.cm_eq_one.mpr h

/-- Once the square has class at most three, the square argument applies.
Its centralizer hypothesis follows from the six-vertex index certificate. -/
theorem finite_of_row [Group.FG B] [(K B).FiniteIndex] (five : Five B)
    {x y : B ⧸ C B} (gen : closure ({x, y} : Set (B ⧸ C B)) = ⊤)
    (lift : PairLifts x y) (hac : Ac x y = 1) (htx : cm (T x y) x = 1)
    (bridge : Triangle.Orbit x y → (Square.squareSubgroup x y).lowerCentralSeries 3 = ⊥) :
    Finite B := by
  have five' := five_of_surjective five _ (QuotientGroup.mk'_surjective (C B))
  have hi := (Square.six_index five' gen).1
  have horbit := triangle_orbit five' gen lift hac htx
  exact finite_of_cm_eq_one five gen (Square.finish (lift.square gen)
    (bridge horbit) hac (centralizes_finiteIndex five (closure (Square.six x y))))

theorem centralizes_pair [Group.FG B] [(K B).FiniteIndex] (five : Five B)
    {x y : B ⧸ C B} (gen : closure ({x, y} : Set (B ⧸ C B)) = ⊤)
    (a : B ⧸ C B) (hx : cm a x = 1) (hy : cm a y = 1) : a = 1 := by
  have ha : a ∈ centralizer ({x, y} : Set (B ⧸ C B)) := by
    apply mem_centralizer_iff.mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact cm_eq_one_iff.mp hx
    · exact cm_eq_one_iff.mp hy
  rw [← centralizer_closure, gen, coe_top, centralizer_univ, centerless five] at ha
  exact ha

theorem PairLifts.rho (lift : PairLifts x y) (five : Five G)
    (gen : closure ({x, y} : Set G) = ⊤) :
    ∃ r : G →* G, r x = x^2 ∧ r y = y :=
  lift _ _ (basis_generates five gen (.square .start))

theorem PairLifts.sigma (lift : PairLifts x y) (five : Five G)
    (gen : closure ({x, y} : Set G) = ⊤) :
    ∃ s : G →* G, s x = x ∧ s y = y^2 :=
  lift _ _ (basis_generates five gen (.swap (.square (.swap .start))))

theorem PairLifts.shears (lift : PairLifts x y)
    (gen : closure ({x, y} : Set G) = ⊤) (m : ℕ) :
    ∃ t : G →* G, t x = x ∧ t y = x^m * y := by
  let H := closure ({x, x^m*y} : Set G)
  have hx : x ∈ H := left_mem _ _
  have hy : x^m * y ∈ H := right_mem _ _
  apply lift
  apply top_of_contains_pair gen H hx
  simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem (H.pow_mem hx m)) hy

theorem finite_of_correction [Group.FG B] [(K B).FiniteIndex] (five : Five B)
    {x y : B ⧸ C B} (gen : closure ({x, y} : Set (B ⧸ C B)) = ⊤)
    (lift : PairLifts x y) (row : Row.ClassTwo x y) (kill : Row.Kill x y) (hf : F x y = 1)
    (bridge : Triangle.Orbit x y → (Square.squareSubgroup x y).lowerCentralSeries 3 = ⊥) :
    Finite B := by
  have h := five_of_surjective five _ (QuotientGroup.mk'_surjective (C B))
  obtain ⟨r, rx, ry⟩ := lift.rho h gen
  obtain ⟨s, sx, sy⟩ := lift.sigma h gen
  obtain ⟨f, fx, fy⟩ := (lift.square gen).swap
  have ht := Row.final h x y row r s f rx ry sx sy fx fy (lift.shears gen) kill hf
  obtain ⟨_, hc, rot, comm⟩ := row
  have ha : Ac x y = 1 := Square.cm_eq_one.mpr (comm _ hc _ (rot _ hc) _ hc)
  exact finite_of_row five gen lift ha ht bridge

/-- Assembly from the two quotient identities, retaining precisely the
local subgroup implications that must be discharged separately. -/
theorem finite_of_L_and_F [Group.FG B] [(K B).FiniteIndex] (five : Five B)
    {x y : B ⧸ C B} (gen : closure ({x, y} : Set (B ⧸ C B)) = ⊤)
    (lift : PairLifts x y) (hl : L x y = 1) (hf : F x y = 1)
    (seed : A x y = 1 → A (x^2) y = 1 → Row.ClassTwo x y)
    (kill : Row.Kill x y)
    (bridge : Triangle.Orbit x y → (Square.squareSubgroup x y).lowerCentralSeries 3 = ⊥) :
    Finite B := by
  have h := five_of_surjective five _ (QuotientGroup.mk'_surjective (C B))
  obtain ⟨s, sx, sy⟩ := (lift.square gen).swap
  obtain ⟨t, tx, ty⟩ := (lift.square gen).shear
  obtain ⟨r, rx, ry⟩ := lift.rho h gen
  have ha := (Input.L_iff_A h x y (centralizes_pair five gen) s t sx sy tx ty).mp hl
  have ha' := congrArg r ha
  rw [Input.map_A, rx, ry, map_one] at ha'
  exact finite_of_correction five gen lift (seed ha ha') kill hf bridge

end Burnside.Residual

end Burnside5
