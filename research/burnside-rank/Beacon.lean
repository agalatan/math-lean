import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Detecting positions with the fifth of ab

codex-2f29.  The voltage is defined on the actual free product by a lifted
action. It is additive on loops and independent of the word spelling.
-/

namespace Wheel125.Beacon

open Monoid.Coprod
open scoped Classical

abbrev C := Multiplicative (ZMod 5)
abbrev D := Monoid.Coprod C C
abbrev Bits := ZMod 2
abbrev Plane := ZMod 5 × ZMod 5

def a : D := inl (Multiplicative.ofAdd (1 : ZMod 5))
def b : D := inr (Multiplicative.ofAdd (1 : ZMod 5))
def pentagon : D := (a*b)^5

def flip : C →* C where
  toFun i := i⁻¹
  map_one' := inv_one
  map_mul' i j := by rw [mul_inv_rev, mul_comm]

def s : D →* D := Monoid.Coprod.map flip flip

/-- A right D-set with its two exponent coordinates and reflection. -/
structure Chart (Ω : Type*) where
  go : Ω → D → Ω
  one : ∀ q, go q 1 = q
  mul : ∀ q u v, go q (u*v) = go (go q u) v
  proj : Ω → Plane
  proj_a : ∀ q, proj (go q a) = proj q + (1,0)
  proj_b : ∀ q, proj (go q b) = proj q + (0,1)
  rev : Ω → Ω
  invol : ∀ q, rev (rev q) = q
  project_rev : ∀ q, proj (rev q) = -proj q
  reflect : ∀ q w, go (rev q) (s w) = rev (go q w)

namespace Chart

variable {Ω : Type*} (X : Chart Ω)

private theorem twice (x : Bits) : x+x=0 := by
  exact (show ∀ x : ZMod 2, x+x=0 by decide) x

theorem cancel_step (q : Ω) (w : D) : X.go (X.go q w) w⁻¹ = q := by
  rw [← X.mul, mul_inv_cancel, X.one]

/-- On one cyclic factor climb to the binary cover by toggling at both
endpoints. Inverse arguments implement the right-action convention. -/
def factor (t : C →* D) (c : Ω → Bits) : C →* Function.End (Ω × Bits) where
  toFun i x :=
    let y := X.go x.1 (t i⁻¹)
    (y, x.2 + c x.1 + c y)
  map_one' := by
    funext x
    change (X.go x.1 (t (1 : C)⁻¹), x.2 + c x.1 + c (X.go x.1 (t (1 : C)⁻¹))) = x
    simp [X.one, add_assoc, twice]
  map_mul' i j := by
    funext x
    change (X.go x.1 (t (i*j)⁻¹), x.2 + c x.1 + c (X.go x.1 (t (i*j)⁻¹))) =
      (X.go (X.go x.1 (t j⁻¹)) (t i⁻¹),
       x.2 + c x.1 + c (X.go x.1 (t j⁻¹)) + c (X.go x.1 (t j⁻¹)) +
        c (X.go (X.go x.1 (t j⁻¹)) (t i⁻¹)))
    rw [mul_inv_rev, map_mul, X.mul, add_assoc (x.2 + c x.1), twice, add_zero]

noncomputable def edge (P q : Ω) : Bits :=
  (if q = X.go P a then 1 else 0) + (if q = X.rev (X.go P a) then 1 else 0)

theorem edge_rev (P q : Ω) : X.edge P (X.rev q) = X.edge P q := by
  have e (x : Ω) : X.rev q = x ↔ q = X.rev x := by
    constructor
    · rintro rfl; rw [X.invol]
    · intro h; rw [h, X.invol]
  simp only [edge, e, X.invol]
  rw [add_comm]

noncomputable def action (P : Ω) : D →* Function.End (Ω × Bits) :=
  Monoid.Coprod.lift (X.factor inl (fun _ ↦ 0)) (X.factor inr (X.edge P))

noncomputable def run (P : Ω) (w : D) (x : Ω × Bits) : Ω × Bits :=
  X.action P w⁻¹ x

theorem run_mul (P : Ω) (g h : D) (x : Ω × Bits) :
    X.run P (g*h) x = X.run P h (X.run P g x) := by
  rw [run, mul_inv_rev, map_mul]
  rfl

theorem run_left (P q : Ω) (i : C) (v : Bits) :
    X.run P (inl i) (q,v) = (X.go q (inl i),v) := by
  simp only [run, ← map_inv, action, lift_apply_inl]
  change (X.go q (inl (i⁻¹)⁻¹), v + 0 + 0) = _
  rw [inv_inv, add_zero, add_zero]

theorem run_right (P q : Ω) (i : C) (v : Bits) :
    X.run P (inr i) (q,v) =
      (X.go q (inr i), v + X.edge P q + X.edge P (X.go q (inr i))) := by
  simp only [run, ← map_inv, action, lift_apply_inr]
  change (X.go q (inr (i⁻¹)⁻¹), v + X.edge P q + X.edge P (X.go q (inr (i⁻¹)⁻¹))) = _
  rw [inv_inv]

noncomputable def read (P q : Ω) (w : D) : Bits := (X.run P w (q,0)).2

theorem run_eq (P q : Ω) (v : Bits) (w : D) :
    X.run P w (q,v) = (X.go q w, v + X.read P q w) := by
  induction w using Monoid.Coprod.induction_on generalizing q v with
  | inl i => simp [read, X.run_left]
  | inr i => simp [read, X.run_right, add_assoc]
  | mul g h ih jh =>
    have e : X.read P q (g*h) = X.read P q g + X.read P (X.go q g) h := by
      unfold read
      rw [X.run_mul, ih, jh, zero_add]
      rfl
    rw [X.run_mul, ih, jh, e, X.mul, add_assoc]

theorem read_mul (P q : Ω) (g h : D) :
    X.read P q (g*h) = X.read P q g + X.read P (X.go q g) h := by
  unfold read
  rw [X.run_mul, X.run_eq, X.run_eq, zero_add]
  rfl

theorem read_left (P q : Ω) (i : C) : X.read P q (inl i) = 0 := by
  simp [read, X.run_left]

theorem read_right (P q : Ω) (i : C) :
    X.read P q (inr i) = X.edge P q + X.edge P (X.go q (inr i)) := by
  simp [read, X.run_right]

theorem read_reflect (P q : Ω) (w : D) : X.read P (X.rev q) (s w) = X.read P q w := by
  induction w using Monoid.Coprod.induction_on generalizing q with
  | inl i => simp [s, X.read_left]
  | inr i =>
    have e : X.go (X.rev q) (inr (flip i)) = X.rev (X.go q (inr i)) := X.reflect q (inr i)
    simp [s, X.read_right, X.edge_rev, e]
  | mul g h ih jh =>
    rw [map_mul, X.read_mul, X.read_mul, X.reflect, ih, jh]

theorem read_one (P q : Ω) : X.read P q 1 = 0 := by
  simpa [X.one] using (X.read_mul P q 1 1).symm

theorem read_loop_mul (P Q : Ω) (g h : D) (loop : X.go Q g = Q) :
    X.read P Q (g*h) = X.read P Q g + X.read P Q h := by
  rw [X.read_mul, loop]

/-- Binary norm words based at a fixed point have zero reading. -/
theorem read_norm (P Q : Ω) (w : D) (fixed : X.rev Q = Q) (loop : X.go Q w = Q) :
    X.read P Q (w * s w) = 0 := by
  have inv := X.read_reflect P Q w
  rw [fixed] at inv
  rw [X.read_loop_mul _ _ _ _ loop, inv, twice]

theorem read_conjugate (P Q : Ω) (g w : D) (loop : X.go (X.go Q g) w = X.go Q g) :
    X.read P Q (g * w * g⁻¹) = X.read P (X.go Q g) w := by
  have cancel := X.read_mul P Q g g⁻¹
  rw [mul_inv_cancel, X.read_one] at cancel
  rw [X.read_mul, X.mul, loop, X.read_mul, add_right_comm,
      ← cancel, zero_add]

theorem pair_proj (Q : Ω) (hQ : X.proj Q = 0) (n : ℕ) :
    X.proj (X.go Q ((a*b)^n)) = ((n:ZMod 5),(n:ZMod 5)) := by
  induction n with
  | zero => simp [X.one, hQ]; rfl
  | succ n ih =>
    rw [pow_succ, X.mul, X.mul, X.proj_b, X.proj_a, ih]
    ext <;> simp

private theorem edge_off (P q : Ω) (hP : X.proj P = 0)
    (h : X.proj q ≠ (1,0)) (hr : X.proj q ≠ -(1,0)) : X.edge P q = 0 := by
  have ha : q ≠ X.go P a := by
    intro e
    apply h
    rw [e, X.proj_a, hP, zero_add]
  have hb : q ≠ X.rev (X.go P a) := by
    intro e
    apply hr
    rw [e, X.project_rev, X.proj_a, hP, zero_add]
  simp [edge, ha, hb]

private theorem first_edge (P Q : Ω) (hP : X.proj P = 0) (hQ : X.proj Q = 0) :
    X.edge P (X.go Q a) = if Q = P then 1 else 0 := by
  have ha : X.go Q a = X.go P a ↔ Q = P := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    simpa [X.cancel_step] using congrArg (fun q ↦ X.go q a⁻¹) h
  have hb : X.go Q a ≠ X.rev (X.go P a) := by
    intro h
    have e := congrArg X.proj h
    rw [X.project_rev, X.proj_a, X.proj_a, hQ, hP, zero_add] at e
    exact (by decide : ((1,0) : Plane) ≠ -(1,0)) e
  simp [edge, ha, hb]

private theorem pair_read (P Q : Ω) (hP : X.proj P = 0) (hQ : X.proj Q = 0)
    (n : ℕ) (hn : n < 5) :
    X.read P (X.go Q ((a*b)^n)) (a*b) =
      if n = 0 then (if Q = P then 1 else 0) else 0 := by
  let q := X.go Q ((a*b)^n)
  have hq : X.proj q = ((n:ZMod 5),(n:ZMod 5)) := X.pair_proj Q hQ n
  have endoff : X.edge P (X.go (X.go q a) b) = 0 := by
    have e : X.proj (X.go (X.go q a) b) = ((n:ZMod 5)+1,(n:ZMod 5)+1) := by
      rw [X.proj_b, X.proj_a, hq]; ext <;> simp
    apply X.edge_off _ _ hP
    · rw [e]; exact (by decide : ∀ i : ZMod 5, (i,i) ≠ ((1,0) : Plane)) _
    · rw [e]; exact (by decide : ∀ i : ZMod 5, (i,i) ≠ -((1,0) : Plane)) _
  have f : X.read P q (a*b) = X.edge P (X.go q a) := by
    rw [X.read_mul, show X.read P q a = 0 from X.read_left _ _ _,
      show X.read P (X.go q a) b = X.edge P (X.go q a) + X.edge P (X.go (X.go q a) b) from X.read_right _ _ _, endoff, add_zero, zero_add]
  rw [f]
  split
  next h =>
    simp [q, h, X.one, X.first_edge _ _ hP hQ]
  next h =>
    have nz : (n : ZMod 5) ≠ 0 := by
      intro e
      have v := congrArg ZMod.val e
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn, ZMod.val_zero] at v
      exact h v
    apply X.edge_off _ _ hP
    · intro e; apply nz
      simpa [X.proj_a, hq] using congrArg Prod.snd e
    · intro e; apply nz
      simpa [X.proj_a, hq] using congrArg Prod.snd e

/-- Only the first b step contributes, and only at the selected point. -/
theorem kronecker (P Q : Ω) (hP : X.proj P = 0) (hQ : X.proj Q = 0) :
    X.read P Q pentagon = if Q = P then 1 else 0 := by
  have f (n : ℕ) (hn : n < 5) :
      X.read P Q ((a*b)^(n+1)) = X.read P Q ((a*b)^n) +
        (if n = 0 then (if Q = P then 1 else 0) else 0) := by
    rw [pow_succ, X.read_mul, X.pair_read P Q hP hQ n hn]
  rw [pentagon, f 4 (by decide), f 3 (by decide), f 2 (by decide), f 1 (by decide),
      f 0 (by decide)]
  simp [X.read_one]

/-- Transporting a closed pentagon gives the binary delta on its starting point. -/
theorem based_kronecker (P Q : Ω) (g : D)
    (hP : X.proj P = 0) (hQ : X.proj (X.go Q g) = 0)
    (loop : X.go (X.go Q g) pentagon = X.go Q g) :
    X.read P Q (g * pentagon * g⁻¹) = if X.go Q g = P then 1 else 0 := by
  rw [X.read_conjugate P Q g pentagon loop, X.kronecker P _ hP hQ]

/-- The actual subgroup of based loops. -/
def loops (Q : Ω) : Subgroup D where
  carrier := {g | X.go Q g = Q}
  one_mem' := X.one Q
  mul_mem' {g h} hg hh := by
    change X.go Q g = Q at hg
    change X.go Q (g*h) = Q
    rw [X.mul, hg]
    exact hh
  inv_mem' {g} hg := by
    have e := X.cancel_step Q g
    rw [show X.go Q g = Q from hg] at e
    exact e

def reflectedLoop {Q : Ω} (fixed : X.rev Q = Q) (w : X.loops Q) : X.loops Q := by
  refine ⟨s w.val, ?_⟩
  have e := X.reflect Q w.val
  rw [fixed, show X.go Q w.val = Q from w.property, fixed] at e
  exact e

/-- Kill squares (hence also commutators) and all reflection norms. -/
def relations {Q : Ω} (fixed : X.rev Q = Q) : Subgroup (X.loops Q) :=
  Subgroup.normalClosure
    (Set.range (fun w : X.loops Q ↦ w*w) ∪
      Set.range (fun w : X.loops Q ↦ w * X.reflectedLoop fixed w))

instance relations_normal {Q : Ω} (fixed : X.rev Q = Q) : (X.relations fixed).Normal := by
  unfold relations
  infer_instance

noncomputable def character (P Q : Ω) : X.loops Q →* Multiplicative Bits where
  toFun w := Multiplicative.ofAdd (X.read P Q w.val)
  map_one' := congrArg Multiplicative.ofAdd (X.read_one P Q)
  map_mul' w t := congrArg Multiplicative.ofAdd (X.read_loop_mul P Q w.val t.val w.property)

theorem kills {Q : Ω} (P : Ω) (fixed : X.rev Q = Q) :
    X.relations fixed ≤ (X.character P Q).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨w,rfl⟩ | ⟨w,rfl⟩)
  · apply MonoidHom.mem_ker.mpr
    change Multiplicative.ofAdd (X.read P Q (w.val*w.val)) = Multiplicative.ofAdd 0
    rw [X.read_loop_mul P Q _ _ w.property, twice]
  · apply MonoidHom.mem_ker.mpr
    exact congrArg Multiplicative.ofAdd (X.read_norm P Q w.val fixed w.property)

/-- The descended character on binary homology modulo the reflection norm. -/
noncomputable def coord {Q : Ω} (P : Ω) (fixed : X.rev Q = Q) :
    (X.loops Q ⧸ X.relations fixed) →* Multiplicative Bits :=
  QuotientGroup.lift _ (X.character P Q) (X.kills P fixed)

def transported (Q : Ω) (g : D) (loop : X.go (X.go Q g) pentagon = X.go Q g) :
    X.loops Q := by
  refine ⟨g * pentagon * g⁻¹, ?_⟩
  change X.go Q (g * pentagon * g⁻¹) = Q
  rw [X.mul, X.mul, loop, X.cancel_step]

theorem coord_transport {Q : Ω} (P : Ω) (fixed : X.rev Q = Q) (g : D)
    (hP : X.proj P = 0) (hQ : X.proj (X.go Q g) = 0)
    (loop : X.go (X.go Q g) pentagon = X.go Q g) :
    Multiplicative.toAdd (X.coord P fixed
      (QuotientGroup.mk (X.transported Q g loop))) =
      if X.go Q g = P then 1 else 0 :=
  X.based_kronecker P Q g hP hQ loop

end Chart

end Wheel125.Beacon

#print axioms Wheel125.Beacon.Chart.read_mul
#print axioms Wheel125.Beacon.Chart.read_reflect
#print axioms Wheel125.Beacon.Chart.read_norm
#print axioms Wheel125.Beacon.Chart.based_kronecker
#print axioms Wheel125.Beacon.Chart.coord_transport
