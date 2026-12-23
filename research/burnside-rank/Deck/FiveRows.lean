import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Basic.Finite.Defs
import Mathlib.Tactic.Group

/-!
# Five rows of conjugates

The word and automorphism calculations use only the exponent law and the indicated
images of the marks. The partner and finite residual inputs are hypotheses in
`Assumptions`. Conjugation is on the right, so `byElt x g` denotes `g⁻¹ x g`.
-/

namespace Wheel125.FiveRows

variable {G : Type*} [Group G]

def byElt (x g : G) : G := g⁻¹ * x * g

def pair (x y : G) : Subgroup G := Subgroup.closure ({x, y} : Set G)

def K (c t : G) : Subgroup G := pair c (byElt c t)

def W (x y : G) : G :=
  x * (y⁻¹)^2 * x^2 * (y⁻¹)^2 * x^2 * y⁻¹ * x * y^2 * x^2 * y^2 * x^2 * y

def H (c t : G) : G := W (c * byElt c t) (byElt c t * c)

def Central (x : G) (P : Subgroup G) : Prop := ∀ p ∈ P, x * p = p * x

def Together (L : Subgroup G) (w : G) : Prop :=
  ∀ J : Subgroup G, L ≤ J → w ∈ J → ∀ g : G, g ∈ J

private theorem left (x y : G) : x ∈ pair x y :=
  Subgroup.subset_closure (Set.mem_insert _ _)

private theorem right (x y : G) : y ∈ pair x y :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem pair_le {x y : G} {J : Subgroup G} (hx : x ∈ J) (hy : y ∈ J) :
    pair x y ≤ J :=
  (Subgroup.closure_le J).mpr (Set.pair_subset_iff.mpr ⟨hx, hy⟩)

private theorem pair_map {x y : G} {P : G → Prop}
    (hx : P x) (hy : P y) (hone : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹)
    {z : G} (hz : z ∈ pair x y) : P z := by
  refine Subgroup.closure_induction (p := fun g _ ↦ P g) ?_ hone
    (fun a b _ _ ha hb ↦ hmul a b ha hb) (fun a _ ha ↦ hinv a ha) hz
  intro a ha
  exact ((Set.pair_subset_iff (s := {b | P b})).mpr ⟨hx, hy⟩) ha

private def mid (p q : G) : G := (p * q⁻¹)^2 * p

private theorem mid_symm (five : ∀ x : G, x^5 = 1) (p q : G) : mid p q = mid q p := by
  calc
    _ = (p * q⁻¹)^5 * mid q p := by
      simp only [mid, pow_succ, pow_zero, one_mul]
      group
    _ = _ := by rw [five, one_mul]

private theorem split (x y : G) :
    W x y = mid (x * y⁻¹) (x⁻¹ * y) * (mid (y⁻¹ * x⁻¹) (y * x))⁻¹ := by
  simp only [W, mid, pow_two, mul_inv_rev, inv_inv, mul_assoc]

/-- Both midpoint factors are fixed under simultaneous inversion. -/
theorem W_inv (five : ∀ x : G, x^5 = 1) (x y : G) : W x⁻¹ y⁻¹ = W x y := by
  rw [split, split, inv_inv, inv_inv, mid_symm five (x⁻¹ * y) _, mid_symm five (y * x) _]

/-- The actual substitution from the two original marks. -/
theorem marked (five : ∀ x : G, x^5 = 1) (a b : G) :
    H (a * (b^2)⁻¹) (b^2) = W (a * b * a) ((b^2)⁻¹ * a^2 * (b^2)⁻¹) := by
  have he : byElt (a * (b^2)⁻¹) (b^2) = (b^2)⁻¹ * a := by unfold byElt; group
  have hb : (b^2)⁻¹ * (b^2)⁻¹ = b := by
    calc
      _ = (b^5)⁻¹ * b := by group
      _ = _ := by rw [five, inv_one, one_mul]
  unfold H
  rw [he, ← mul_assoc, mul_assoc a _ _, hb]
  congr 1
  simp only [pow_two, mul_assoc]

variable {c t : G} {s θ : G ≃* G}

/-- Simultaneous inversion sends c to e⁻¹ and t to t⁻¹. -/
theorem original_inversion {a b : G} (sa : s a = a⁻¹) (sb : s b = b⁻¹) :
    s (a * (b^2)⁻¹) = (byElt (a * (b^2)⁻¹) (b^2))⁻¹ ∧ s (b^2) = (b^2)⁻¹ := by
  simp only [map_mul, map_inv, map_pow, sa, sb, byElt]
  constructor <;> group

private theorem reflected (sc : s c = (byElt c t)⁻¹) (st : s t = t⁻¹) :
    s (byElt c t) = c⁻¹ := by
  simp only [byElt, map_mul, map_inv, sc, st]
  group

theorem reflect_K (sc : s c = (byElt c t)⁻¹) (st : s t = t⁻¹) {z : G} (hz : z ∈ K c t) :
    s z ∈ K c t := by
  refine pair_map (P := fun x ↦ s x ∈ K c t) ?_ ?_ ?_ ?_ ?_ hz
  · rw [sc]
    exact (K c t).inv_mem (right _ _)
  · rw [reflected sc st]
    exact (K c t).inv_mem (left _ _)
  · rw [map_one]
    exact (K c t).one_mem
  · intro a b ha hb
    rw [map_mul]
    exact (K c t).mul_mem ha hb
  · intro a ha
    rw [map_inv]
    exact (K c t).inv_mem ha

theorem reflect_H (five : ∀ x : G, x^5 = 1) (sc : s c = (byElt c t)⁻¹)
    (st : s t = t⁻¹) : s (H c t) = H c t := by
  have hw (x y : G) : s (W x y) = W (s x) (s y) := by simp only [W, map_mul, map_inv, map_pow]
  unfold H
  rw [hw, map_mul, map_mul, reflected sc st, sc, ← mul_inv_rev, ← mul_inv_rev, W_inv five]

private theorem sheared (tc : θ c = c) (tt : θ t = c * t) : θ (byElt c t) = byElt c t := by
  simp only [byElt, map_mul, map_inv, tc, tt]
  group

theorem shear_K (tc : θ c = c) (tt : θ t = c * t) {z : G} (hz : z ∈ K c t) : θ z = z := by
  exact pair_map (P := fun x ↦ θ x = x) tc (sheared tc tt) (map_one θ)
    (fun a b ha hb ↦ by rw [map_mul, ha, hb]) (fun a ha ↦ by rw [map_inv, ha]) hz

theorem shear_H (tc : θ c = c) (tt : θ t = c * t) : θ (H c t) = H c t := by
  have hw (x y : G) : θ (W x y) = W (θ x) (θ y) := by simp only [W, map_mul, map_inv, map_pow]
  unfold H
  rw [hw, map_mul, map_mul, sheared tc tt, tc]

/-- The order matters here. -/
theorem two_comparisons (c d : G) : (c * d) * byElt (c * d) d = c^2 * d^2 := by
  simp only [byElt, pow_two]
  group

/-- In the application U is the subgroup of finite partners of H, and P is the finite
residual of K. The last three fields are the adjacent two-pair theorem, the propagation
rule for perfect subgroups and the non-FC conclusion applied to the normal closure of P. -/
structure Assumptions (c t : G) (s θ : G ≃* G) (U P : Subgroup G) : Prop where
  five : ∀ x : G, x^5 = 1
  gen : ∀ g : G, g ∈ pair c t
  sc : s c = (byElt c t)⁻¹
  st : s t = t⁻¹
  tc : θ c = c
  tt : θ t = c * t
  partners : ∀ α : G ≃* G, α (H c t) = H c t → ∀ u ∈ U, α u ∈ U
  avoid : c ∈ U → byElt c t ∉ U
  residual : ∀ α : G ≃* G, (∀ x ∈ K c t, α x ∈ K c t) → ∀ p ∈ P, α p ∈ P
  adjacent : ∀ x y g : G, pair x y = K c t →
    byElt x g⁻¹ ∈ U → byElt (byElt x y) g⁻¹ ∈ U → Central (byElt (H c t) g) P
  propagate : ∀ v w : G, Central v P → Central (byElt v w) P → Together (K c t) w →
    ∀ g : G, Central (byElt v g) P
  nonfc : ¬ ∀ g : G, Central (byElt (H c t) g) P

namespace Assumptions

variable {U P : Subgroup G} (A : Assumptions c t s θ U P)

include A

private theorem involution (x : G) : s (s x) = x := by
  refine pair_map (P := fun y ↦ s (s y) = y) ?_ ?_ ?_ ?_ ?_ (A.gen x)
  · rw [A.sc, map_inv, reflected A.sc A.st, inv_inv]
  · rw [A.st, map_inv, A.st, inv_inv]
  · rw [map_one, map_one]
  · intro a b ha hb
    rw [map_mul, map_mul, ha, hb]
  · intro a ha
    rw [map_inv, map_inv, ha]

private theorem shear_mem {u : G} (hu : u ∈ U) : θ u ∈ U :=
  A.partners θ (shear_H A.tc A.tt) u hu

private theorem reflect_mem {u : G} (hu : u ∈ U) : s u ∈ U :=
  A.partners s (reflect_H A.five A.sc A.st) u hu

private theorem reflect_central {g : G} (h : Central (byElt (H c t) g) P) :
    Central (byElt (H c t) (s g)) P := by
  intro p hp
  have sp := A.residual s (fun _ hx ↦ reflect_K A.sc A.st hx) p hp
  have he := congrArg s (h (s p) sp)
  simp only [byElt, map_mul, map_inv, A.involution p, reflect_H A.five A.sc A.st] at he
  exact he

private theorem cube_square (x : G) : (x^2)^3 = x := by
  rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, A.five, one_mul]

private theorem generate {q : G} (hq : q ∈ K c t) :
    Together (K c t) (t⁻¹ * q * t⁻¹) := by
  intro J hK hw g
  have hj : q ∈ J := hK hq
  have sq : (t⁻¹ * q)^2 ∈ J := by
    rw [pow_two, ← mul_assoc]
    exact J.mul_mem hw hj
  have hi := J.pow_mem sq 3
  rw [A.cube_square] at hi
  have ht := J.mul_mem hi (J.inv_mem hj)
  rw [mul_inv_cancel_right, J.inv_mem_iff] at ht
  exact pair_le (hK (left c (byElt c t))) ht (A.gen g)

/-- The two centralizations at reflected positions contradict the propagation input. -/
private theorem impossible {z : G} (hz : z ∈ K c t)
    (h : Central (byElt (H c t) (z * t)) P) : False := by
  let v := byElt (H c t) (z * t)
  let q := z⁻¹ * s z
  let w := t⁻¹ * q * t⁻¹
  have hq : q ∈ K c t :=
    (K c t).mul_mem ((K c t).inv_mem hz) (reflect_K A.sc A.st hz)
  have he : byElt v w = byElt (H c t) (s (z * t)) := by
    simp only [v, w, q, byElt, map_mul, A.st]
    group
  have hv : Central (byElt v w) P := he.symm ▸ A.reflect_central h
  have hc := A.propagate v w h hv (A.generate hq)
  apply A.nonfc
  intro g
  have eq : byElt v ((z * t)⁻¹ * g) = byElt (H c t) g := by
    unfold v byElt
    group
  rw [← eq]
  exact hc _

omit A in
private theorem adjacent_basis (c t : G) : pair (byElt c t * c) c = K c t := by
  apply le_antisymm
  · exact pair_le ((K c t).mul_mem (right _ _) (left _ _)) (left _ _)
  · have hc := right (byElt c t * c) c
    have he := (pair _ _).mul_mem (left (byElt c t * c) c) ((pair _ _).inv_mem hc)
    rw [mul_inv_cancel_right] at he
    exact pair_le hc he

private theorem comparison {z z' : G} (hz : z ∈ K c t) (hz' : z' ∈ K c t)
    (h : z * t^2 * z' ∈ U) (i : ℕ) :
    z * (c^i * (t * c * t⁻¹)^i) * z⁻¹ ∈ U := by
  have hi : z * (c^i * t)^2 * z' ∈ U := by
    induction i with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ i ih =>
      have hit := A.shear_mem ih
      rw [map_mul, map_mul, map_pow, map_mul, map_pow, shear_K A.tc A.tt hz,
        shear_K A.tc A.tt hz', A.tc, A.tt, ← mul_assoc (c^i) c, ← pow_succ] at hit
      exact hit
  have eq : z * (c^i * (t * c * t⁻¹)^i) * z⁻¹ =
      z * (c^i * t)^2 * z' * (z * t^2 * z')⁻¹ := by
    rw [conj_pow]
    simp only [pow_two]
    group
  rw [eq]
  exact U.mul_mem hi (U.inv_mem h)

/-- Neither flank of the square has to be fixed by the reflection. -/
theorem double_coset {z z' : G} (hz : z ∈ K c t) (hz' : z' ∈ K c t) :
    z * t^2 * z' ∉ U := by
  intro h
  let d := t * c * t⁻¹
  let f := c * d
  have first : z * f * z⁻¹ ∈ U := by
    simpa only [pow_one] using A.comparison hz hz' h 1
  have both : z * (c^2 * d^2) * z⁻¹ ∈ U := A.comparison hz hz' h 2
  rw [← two_comparisons] at both
  have second : z * byElt f d * z⁻¹ ∈ U := by
    have eq : z * byElt f d * z⁻¹ = (z * f * z⁻¹)⁻¹ * (z * (f * byElt f d) * z⁻¹) := by
      group
    rw [eq]
    exact U.mul_mem (U.inv_mem first) both
  apply A.impossible hz
  apply A.adjacent (byElt c t * c) c (z * t) (adjacent_basis c t)
  · have eq : byElt (byElt c t * c) (z * t)⁻¹ = z * f * z⁻¹ := by
      simp only [byElt, f, d]
      group
    rw [eq]
    exact first
  · have eq : byElt (byElt (byElt c t * c) c) (z * t)⁻¹ = z * byElt f d * z⁻¹ := by
      simp only [byElt, f, d]
      group
    rw [eq]
    exact second

private theorem fixed_axis {z : G} (hz : z ∈ K c t) (hs : s z = z) :
    z * c * z⁻¹ ∉ U := by
  intro hc
  have he : z * byElt c t * z⁻¹ ∈ U := by
    have hu := U.inv_mem (A.reflect_mem hc)
    rw [map_mul, map_mul, map_inv, A.sc, hs] at hu
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hu
  have hall {x : G} (hx : x ∈ K c t) : z * x * z⁻¹ ∈ U := by
    refine pair_map (P := fun y ↦ z * y * z⁻¹ ∈ U) hc he ?_ ?_ ?_ hx
    · simpa only [mul_one, mul_inv_cancel] using U.one_mem
    · intro a b ha hb
      rw [show z * (a * b) * z⁻¹ = (z * a * z⁻¹) * (z * b * z⁻¹) by group]
      exact U.mul_mem ha hb
    · intro a ha
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using U.inv_mem ha
  have zu := hall hz
  rw [mul_inv_cancel_right] at zu
  apply A.avoid
  · exact (U.mul_mem_cancel_left zu).mp ((U.mul_mem_cancel_right (U.inv_mem zu)).mp hc)
  · exact (U.mul_mem_cancel_left zu).mp ((U.mul_mem_cancel_right (U.inv_mem zu)).mp he)

/-- A single step after a reflection-fixed element of K is separated by the shear. -/
theorem one_step {z y : G} (hz : z ∈ K c t) (hs : s z = z) (hy : y ∈ K c t) :
    z * t * y ∉ U := by
  intro hu
  have hm := U.mul_mem (A.shear_mem hu) (U.inv_mem hu)
  rw [map_mul, map_mul, shear_K A.tc A.tt hz, shear_K A.tc A.tt hy, A.tt] at hm
  apply A.fixed_axis hz hs
  rw [show z * c * z⁻¹ = z * (c * t) * y * (z * t * y)⁻¹ by group]
  exact hm

abbrev I := Fin 5
abbrev Cell := I × I

omit A in
private theorem mod_power {x : G} (hx : x^5 = 1) (n : ℕ) : x^(n % 5) = x^n := by
  calc
    _ = x^(n % 5 + 5 * (n / 5)) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private theorem diff (x : G) (i j : I) : x^(i - j).val = x^i.val * (x^j.val)⁻¹ := by
  have ha (l k : I) : x^(l + k).val = x^l.val * x^k.val := by
    rw [Fin.val_add, mod_power (A.five x), pow_add]
  apply mul_right_cancel (b := x^j.val)
  rw [← ha, sub_add_cancel, inv_mul_cancel_right]

private theorem root {x : G} {i : I} (hi : i ≠ 0) (h : x^i.val ∈ U) : x ∈ U := by
  have inv : ∀ a : I, a ≠ 0 → ∃ b : I, a * b = 1 := by decide
  obtain ⟨j, hj⟩ := inv i hi
  have k := U.pow_mem h j.val
  rw [← pow_mul, ← mod_power (A.five x), ← Fin.val_mul, hj, show (1 : I).val = 1 from rfl,
    pow_one] at k
  exact k

def pos (c t : G) (z : I → G) (p : Cell) := z p.2 * c^p.1.val * t^p.2.val

variable {z : I → G} (hz : ∀ i, z i ∈ K c t) (hs : ∀ i, s (z i) = z i)

private theorem aligned {p r : Cell} :
    pos c t z p * (pos c t z r)⁻¹ =
      z p.2 * c^p.1.val * t^(p.2 - r.2).val * (z r.2 * c^r.1.val)⁻¹ := by
  rw [A.diff]
  unfold pos
  group

include hz hs in
private theorem forward {p r : Cell} (d : p.2 - r.2 = 1 ∨ p.2 - r.2 = 2) :
    pos c t z p * (pos c t z r)⁻¹ ∉ U := by
  rw [A.aligned]
  have cy (i : I) : c^i.val ∈ K c t := (K c t).pow_mem (left _ _) _
  have flank := (K c t).inv_mem ((K c t).mul_mem (hz r.2) (cy r.1))
  rcases d with d|d
  · rw [d, show (1 : I).val = 1 from rfl, pow_one]
    have move : c^p.1.val * t = t * (byElt c t)^p.1.val := by
      unfold byElt
      have h := conj_pow (a := t⁻¹) (b := c) (i := p.1.val)
      rw [inv_inv] at h
      rw [h, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [mul_assoc (z p.2) _ t, move, ← mul_assoc, mul_assoc]
    exact A.one_step (hz p.2) (hs p.2)
      ((K c t).mul_mem ((K c t).pow_mem (right _ _) _) flank)
  · rw [d, show (2 : I).val = 2 from rfl]
    exact A.double_coset ((K c t).mul_mem (hz p.2) (cy p.1)) flank

include hz hs in
/-- Each row may be independently prefixed by a reflection-fixed element of K. -/
theorem separated {p r : Cell} (ne : p ≠ r) : pos c t z p * (pos c t z r)⁻¹ ∉ U := by
  have cases : ∀ i j : I, i = j ∨ (i - j = 1 ∨ i - j = 2) ∨ (j - i = 1 ∨ j - i = 2) :=
    by decide
  rcases cases p.2 r.2 with d|d|d
  · have ne1 : p.1 ≠ r.1 := fun e ↦ ne (Prod.ext e d)
    rw [A.aligned, d, sub_self, show (0 : I).val = 0 from rfl, pow_zero, mul_one]
    have eq : z r.2 * c^p.1.val * (z r.2 * c^r.1.val)⁻¹ =
        (z r.2 * c * (z r.2)⁻¹)^(p.1 - r.1).val := by
      rw [conj_pow, A.diff]
      group
    rw [eq]
    exact fun h ↦ A.fixed_axis (hz r.2) (hs r.2) (A.root (sub_ne_zero.mpr ne1) h)
  · exact A.forward hz hs d
  · intro hm
    have h := U.inv_mem hm
    rw [mul_inv_rev, inv_inv] at h
    exact A.forward hz hs d h

/-- All 25 entries in the undecorated grid belong to distinct right cosets. -/
theorem grid {p r : Cell} (ne : p ≠ r) :
    (c^p.1.val * t^p.2.val) * (c^r.1.val * t^r.2.val)⁻¹ ∉ U := by
  simpa only [pos, one_mul] using A.separated
    (z := fun _ ↦ 1) (fun _ ↦ (K c t).one_mem) (fun _ ↦ map_one s) ne

/-- The extra implication is adjacent ascent followed by simultaneous conjugation. -/
theorem clique
    (adj : ∀ x y, Finite (pair (byElt (H c t) x) (byElt (H c t) y)) → x * y⁻¹ ∈ U)
    {p r : Cell} (ne : p ≠ r) :
    Infinite (pair (byElt (H c t) (c^p.1.val * t^p.2.val))
      (byElt (H c t) (c^r.1.val * t^r.2.val))) := by
  exact not_finite_iff_infinite.mp fun h ↦ A.grid ne (adj _ _ h)

end Assumptions

#print axioms marked
#print axioms original_inversion
#print axioms reflect_H
#print axioms reflect_K
#print axioms shear_H
#print axioms shear_K
#print axioms two_comparisons
#print axioms Assumptions.double_coset
#print axioms Assumptions.separated
#print axioms Assumptions.clique

end Wheel125.FiveRows
