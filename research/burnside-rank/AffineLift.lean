import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# A normalized affine lift from a voltage and a kernel character

codex-2f29.  The data start after choosing the rotation coordinate d.  Values of
the kernel character outside its domain are arbitrary and never used.  For the
binary application take F of order 16 and send the two labels to zero and one.
-/

namespace Wheel125.AffineLift

variable {G F : Type*} [Group G] [Field F]

/-- A character on ker d, a chosen step H and a fifth-root character. -/
structure Data (G F : Type*) [Group G] [Field F] where
  d : G → ZMod 5
  d_mul : ∀ x y, d (x * y) = d x + d y
  H : G
  d_H : d H = 1
  label : G → F
  label_mul : ∀ x y, d x = 0 → d y = 0 → label (x * y) = label x + label y
  χ : ZMod 5 → F
  χ_add : ∀ i j, χ (i+j) = χ i * χ j
  χ_zero : χ 0 = 1
  χ_ne : χ 1 ≠ 1

namespace Data

variable (A : Data G F)

theorem d_one : A.d 1 = 0 := by
  simpa using (A.d_mul 1 1).symm

theorem d_inv (x : G) : A.d x⁻¹ = - A.d x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← A.d_mul, inv_mul_cancel, A.d_one]

def rep (i : ZMod 5) : G := A.H ^ i.val

theorem d_rep (i : ZMod 5) : A.d (A.rep i) = i := by
  have aux (n : ℕ) : A.d (A.H ^ n) = n := by
    induction n with
    | zero => simp [A.d_one]
    | succ n ih => rw [pow_succ, A.d_mul, A.d_H, ih, Nat.cast_succ]
  rw [rep, aux, ZMod.natCast_zmod_val]

def step (i : ZMod 5) (g : G) : G :=
  A.rep i * g * (A.rep (i + A.d g))⁻¹

theorem d_step (i : ZMod 5) (g : G) : A.d (A.step i g) = 0 := by
  simp [step, A.d_mul, A.d_inv, A.d_rep]

theorem step_mul (i : ZMod 5) (g h : G) :
    A.step i (g*h) = A.step i g * A.step (i+A.d g) h := by
  simp only [step, A.d_mul, add_assoc]
  group

/-- Weighted label sum on the five lifts. -/
def raw (g : G) : F :=
  ∑ i : ZMod 5, A.χ (-i) * A.label (A.step i g)

theorem raw_mul (g h : G) : A.raw (g*h) = A.raw g + A.χ (A.d g) * A.raw h := by
  have move (i : ZMod 5) :
      A.χ (-i) * A.label (A.step (i+A.d g) h) =
      A.χ (A.d g) * (A.χ (-(i+A.d g)) * A.label (A.step (i+A.d g) h)) := by
    rw [← mul_assoc, ← A.χ_add, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  unfold raw
  simp only [A.step_mul, A.label_mul _ _ (A.d_step _ _) (A.d_step _ _),
    mul_add, Finset.sum_add_distrib, move]
  rw [Finset.mul_sum]
  exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.addRight (A.d g))
    (fun i ↦ A.χ (A.d g) * (A.χ (-i) * A.label (A.step i h))))

/-- Recenter at the fixed point of the affine transformation of H. -/
def shift (g : G) : F :=
  A.raw g + (1 - A.χ (A.d g)) * (A.raw A.H / (A.χ 1 - 1))

theorem shift_mul (g h : G) :
    A.shift (g*h) = A.shift g + A.χ (A.d g) * A.shift h := by
  unfold shift
  rw [A.raw_mul, A.d_mul, A.χ_add]
  ring

theorem shift_H : A.shift A.H = 0 := by
  rw [shift, A.d_H, ← neg_sub, neg_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr A.χ_ne)]
  simp

/-- The cocycle on the kernel is the Fourier sum of ordinary conjugates. -/
theorem shift_kernel {g : G} (hg : A.d g = 0) :
    A.shift g = ∑ i : ZMod 5, A.χ (-i) * A.label (A.rep i * g * (A.rep i)⁻¹) := by
  simp [shift, raw, step, hg, A.χ_zero]

theorem shift_one : A.shift 1 = 0 := by
  simpa [A.d_one, A.χ_zero] using (A.shift_mul 1 1).symm

def act (g : G) (x : F) : F := A.χ (A.d g) * x + A.shift g

theorem act_one (x : F) : A.act 1 x = x := by
  simp [act, A.d_one, A.χ_zero, A.shift_one]

theorem act_mul (g h : G) (x : F) : A.act (g*h) x = A.act g (A.act h x) := by
  simp only [act, A.shift_mul, A.d_mul, A.χ_add]
  ring

/-- The normalized affine action, packaged as a homomorphism to permutations. -/
def lift : G →* Equiv.Perm F where
  toFun g :=
    { toFun := A.act g
      invFun := A.act g⁻¹
      left_inv := fun x ↦ by rw [← A.act_mul, inv_mul_cancel, A.act_one]
      right_inv := fun x ↦ by rw [← A.act_mul, mul_inv_cancel, A.act_one] }
  map_one' := by ext x; exact A.act_one x
  map_mul' := fun g h ↦ by ext x; exact A.act_mul g h x

theorem lift_apply (g : G) (x : F) : A.lift g x = A.χ (A.d g) * x + A.shift g := rfl

theorem lift_H (x : F) : A.lift A.H x = A.χ 1 * x := by
  rw [A.lift_apply, A.d_H, A.shift_H, add_zero]

theorem lift_kernel {g : G} (hg : A.d g = 0) (x : F) :
    A.lift g x = x + A.shift g := by
  rw [A.lift_apply, hg, A.χ_zero, one_mul]

theorem lift_mark {g : G} (hg : A.d g = 0) (j : ZMod 5)
    (label : ∀ i, A.label (A.rep i * g * (A.rep i)⁻¹) = if i = j then 1 else 0)
    (x : F) : A.lift g x = x + A.χ (-j) := by
  rw [A.lift_kernel hg, A.shift_kernel hg]
  simp [label]

theorem lift_reflection (s : G →* G)
    (ds : ∀ g, A.d (s g) = A.d g)
    (ls : ∀ g, A.d g = 0 → A.label (s g) = A.label g)
    (α β : G) (da : A.d α = 0) (db : A.d β = 0)
    (la : ∀ i, A.label (A.rep i * α * (A.rep i)⁻¹) = if i = 0 then 1 else 0)
    (lb : ∀ i, A.label (A.rep i * β * (A.rep i)⁻¹) = if i = 1 then 1 else 0)
    (sH : s A.H = α⁻¹ * A.H * β) (g : G) : A.lift (s g) = A.lift g := by
  have inv (k t : G) (dk : A.d k = 0) (dt : A.d t = 0) :
      A.label (k * t * k⁻¹) = A.label t := by
    have dkt : A.d (k * t * k⁻¹) = 0 := by simp [A.d_mul, A.d_inv, dk, dt]
    have e := (A.label_mul (k * t * k⁻¹) k dkt dk).symm
    rw [inv_mul_cancel_right, A.label_mul _ _ dk dt, add_comm (A.label k)] at e
    exact add_right_cancel e
  have ker (t : G) (dt : A.d t = 0) : A.lift (s t) = A.lift t := by
    ext x
    rw [A.lift_kernel ((ds t).trans dt), A.lift_kernel dt,
      A.shift_kernel ((ds t).trans dt), A.shift_kernel dt]
    refine congrArg (x + ·) (Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) ?_)
    let k := A.rep i * (s (A.rep i))⁻¹
    let u := A.rep i * t * (A.rep i)⁻¹
    have dk : A.d k = 0 := by simp [k, A.d_mul, A.d_inv, ds]
    have du : A.d u = 0 := by simp [u, A.d_mul, A.d_inv, dt]
    rw [show A.rep i * s t * (A.rep i)⁻¹ = k * s u * k⁻¹ by
          simp only [k, u, map_mul, map_inv]; group,
        inv _ _ dk ((ds u).trans du), ls u du]
  have hH : A.lift (s A.H) = A.lift A.H := by
    rw [sH, map_mul, map_mul, map_inv, mul_assoc]
    apply inv_mul_eq_iff_eq_mul.mpr
    ext x
    simp only [Equiv.Perm.mul_apply, A.lift_H, A.lift_mark db 1 lb, A.lift_mark da 0 la]
    rw [mul_add, ← A.χ_add, add_neg_cancel, neg_zero]
  let t := g * (A.rep (A.d g))⁻¹
  have dt : A.d t = 0 := by simp [t, A.d_mul, A.d_inv, A.d_rep]
  have decomp : g = t * A.rep (A.d g) := by simp [t]
  rw [decomp]
  rw [map_mul s t _, map_mul A.lift (s t) _, map_mul A.lift t _, ker t dt, rep,
      map_pow s, map_pow A.lift, map_pow A.lift, hH]

/-- Restricting the data along an earlier stage recovers the restricted action.
Here the voltage and kernel label must agree on that stage. -/
theorem lift_restrict {G' : Type*} [Group G'] (B : Data G' F) (f : G →* G')
    (hd : ∀ g, B.d (f g) = A.d g) (hH : f A.H = B.H)
    (hl : ∀ g, A.d g = 0 → B.label (f g) = A.label g)
    (hw : B.χ = A.χ) : B.lift.comp f = A.lift := by
  have rep_map (i : ZMod 5) : B.rep i = f (A.rep i) := by simp [rep, hH]
  have r (g : G) : B.raw (f g) = A.raw g := by
    apply Finset.sum_congr rfl
    intro i _
    have step_map : B.step i (f g) = f (A.step i g) := by
      simp only [step, rep_map, hd, map_mul, map_inv]
    rw [step_map, hl _ (A.d_step i g), hw]
  ext g x
  rw [MonoidHom.comp_apply, B.lift_apply, A.lift_apply]
  simp only [shift, r, hd, hw, ← hH]

end Data

/-- A normalized affine representation from a binary character and a fifth root.
The final two translations come from singleton readings at indices zero and one. -/
theorem binaryLift [CharP F 2] (ζ : F) (z5 : ζ ^ 5 = 1) (nz : ζ ≠ 1)
    (d : G → ZMod 5) (d_mul : ∀ g h, d (g*h) = d g + d h) (H : G) (dH : d H = 1)
    (label : G → ZMod 2)
    (add : ∀ g h, d g = 0 → d h = 0 → label (g*h) = label g + label h)
    (s : G →* G) (ds : ∀ g, d (s g) = d g)
    (ls : ∀ g, d g = 0 → label (s g) = label g)
    (α β : G) (da : d α = 0) (db : d β = 0)
    (la : ∀ i : ZMod 5, label (H^i.val * α * (H^i.val)⁻¹) = if i = 0 then 1 else 0)
    (lb : ∀ i : ZMod 5, label (H^i.val * β * (H^i.val)⁻¹) = if i = 1 then 1 else 0)
    (sH : s H = α⁻¹ * H * β) :
    ∃ ρ : G →* Equiv.Perm F, (∀ g, ρ (s g) = ρ g) ∧
      (∀ g x, ρ g x = ζ^(d g).val * x + ρ g 0) ∧
      (∀ x, ρ H x = ζ * x) ∧ (∀ x, ρ α x = x + 1) ∧
      (∀ x, ρ β x = x + ζ⁻¹) := by
  let c : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  let A : Data G F :=
    { d, d_mul, H, d_H := dH
      label := fun g ↦ c (label g)
      label_mul := fun g h dg dh ↦ by rw [add _ _ dg dh, map_add]
      χ := fun i ↦ ζ^i.val
      χ_add := fun i j ↦ by
        rw [ZMod.val_add, ← pow_add]
        have e (k : ℕ) : ζ^(k%5) = ζ^k := by
          calc
            _ = ζ^(k%5 + 5*(k/5)) := by rw [pow_add, pow_mul, z5, one_pow, mul_one]
            _ = _ := by rw [Nat.mod_add_div]
        exact e _
      χ_zero := by simp
      χ_ne := by simpa only [show (1 : ZMod 5).val = 1 by decide, pow_one] using nz }
  have ha (i : ZMod 5) : A.label (A.rep i * α * (A.rep i)⁻¹) = if i = 0 then 1 else 0 := by
    change c (label (H^i.val * α * (H^i.val)⁻¹)) = _
    rw [la]; split <;> simp
  have hb (i : ZMod 5) : A.label (A.rep i * β * (A.rep i)⁻¹) = if i = 1 then 1 else 0 := by
    change c (label (H^i.val * β * (H^i.val)⁻¹)) = _
    rw [lb]; split <;> simp
  have r : A.χ 1 = ζ := by change ζ^(1 : ZMod 5).val = ζ; rw [show (1 : ZMod 5).val = 1 by decide, pow_one]
  have ri : A.χ (-1) = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← r, ← A.χ_add, neg_add_cancel, A.χ_zero]
  refine ⟨A.lift, A.lift_reflection s ds (fun g hg ↦ congrArg c (ls g hg))
    α β da db ha hb sH, ?_, ?_, ?_, ?_⟩
  · intro g x
    rw [A.lift_apply, A.lift_apply, mul_zero, zero_add]
  · intro x
    simpa only [r] using A.lift_H x
  · intro x
    simpa only [neg_zero, A.χ_zero] using A.lift_mark (g := α) da 0 ha x
  · intro x
    simpa only [ri] using A.lift_mark (g := β) db 1 hb x

end Wheel125.AffineLift

#print axioms Wheel125.AffineLift.Data.lift_mark
#print axioms Wheel125.AffineLift.Data.lift_reflection
#print axioms Wheel125.AffineLift.Data.lift_restrict
#print axioms Wheel125.AffineLift.binaryLift

namespace Wheel125.AffineLift.Data

variable {G F : Type*} [Group G] [Field F] (A : Data G F)

private theorem weight_total : ∑ i : ZMod 5, A.χ (-i) = 0 := by
  have move := Equiv.sum_comp (Equiv.addRight (-1 : ZMod 5)) (fun i ↦ A.χ (-i))
  have e : A.χ 1 * (∑ i : ZMod 5, A.χ (-i)) = ∑ i : ZMod 5, A.χ (-i) := by
    rw [Finset.mul_sum]
    simpa only [Equiv.coe_addRight, neg_add_rev, neg_neg, A.χ_add] using move
  apply (mul_eq_zero.mp (show (A.χ 1 - 1) * (∑ i : ZMod 5, A.χ (-i)) = 0 by
    rw [sub_mul, one_mul, e, sub_self])).resolve_left
  exact sub_ne_zero.mpr A.χ_ne

private theorem weight_inj : Function.Injective A.χ := by
  intro i j h
  have e : A.χ (i-j) = 1 := by
    rw [sub_eq_add_neg, A.χ_add, h, ← A.χ_add, add_neg_cancel, A.χ_zero]
  have gen : ∀ d : ZMod 5, d ≠ 0 →
      d = 1 ∨ d+d = 1 ∨ d+d+d = 1 ∨ d+d+d+d = 1 := by decide
  by_contra ne
  apply A.χ_ne
  rcases gen (i-j) (sub_ne_zero.mpr ne) with h | h | h | h <;>
    rw [← h] <;> simp only [A.χ_add, e, mul_one]

/-- Binary labels have exactly one undetected direction, the constant tuple. -/
theorem weighted_binary [CharP F 2] (v : ZMod 5 → F)
    (bits : ∀ i, v i = 0 ∨ v i = 1) :
    (∑ i : ZMod 5, A.χ (-i) * v i) = 0 ↔ ∀ i, v i = v 0 := by
  classical
  have small (s : Finset (ZMod 5)) (n : s.card ≤ 2)
      (z : ∑ i ∈ s, A.χ (-i) = 0) : s = ∅ := by
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with c | c | c
    · exact Finset.card_eq_zero.mp c
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp c
      rw [Finset.sum_singleton] at z
      have impossible : (1 : F) = 0 := by
        rw [← A.χ_zero, ← neg_add_cancel i, A.χ_add, z, zero_mul]
      exact (one_ne_zero impossible).elim
    · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp c
      rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton] at z
      have two : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
      have same : A.χ (-i) = A.χ (-j) := by
        have dbl : A.χ (-j) + A.χ (-j) = 0 := by rw [← two_mul, two, zero_mul]
        exact add_right_cancel (z.trans dbl.symm)
      exact (hij (neg_injective (A.weight_inj same))).elim
  constructor
  · intro z
    let s := Finset.univ.filter (fun i ↦ v i = 1)
    have mem (i : ZMod 5) : i ∈ s ↔ v i = 1 := by simp [s]
    have sum : ∑ i ∈ s, A.χ (-i) = 0 := by
      unfold s
      rw [Finset.sum_filter]
      refine Eq.trans ?_ z
      apply Finset.sum_congr rfl
      intro i _
      rcases bits i with h | h <;> simp [h]
    by_cases b : s.card ≤ 2
    · have h (i : ZMod 5) : v i = 0 := by
        apply (bits i).resolve_right
        rw [← mem, small s b sum]
        simp
      simp [h]
    · have card : sᶜ.card = 5 - s.card := by simp [Finset.card_compl, ZMod.card]
      have h : sᶜ = ∅ := small sᶜ (by omega) (by
        simpa [sum, A.weight_total] using Finset.sum_compl_add_sum s (fun i ↦ A.χ (-i)))
      have one (i : ZMod 5) : v i = 1 := by
        rw [← mem]
        by_contra hn
        have hh : i ∈ sᶜ := Finset.mem_compl.mpr hn
        simp [h] at hh
      simp [one]
  · intro hv
    have e : ∑ i : ZMod 5, A.χ (-i) * v i = ∑ i : ZMod 5, A.χ (-i) * v 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
    rw [e, ← Finset.sum_mul, A.weight_total, zero_mul]

/-- Two lifts with common rotation coordinate and step agree exactly when
their shifts agree on the kernel. -/
theorem lift_restrict_iff {G' : Type*} [Group G'] (B : Data G' F) (f : G →* G')
    (hd : ∀ g, B.d (f g) = A.d g) (hH : f A.H = B.H) (hw : B.χ = A.χ) :
    B.lift.comp f = A.lift ↔ ∀ g, A.d g = 0 → B.shift (f g) = A.shift g := by
  constructor
  · intro h g _
    simpa [B.lift_apply, A.lift_apply] using congrArg (fun p : G →* Equiv.Perm F ↦ p g 0) h
  · intro e
    have ker (t : G) (dt : A.d t = 0) : B.lift (f t) = A.lift t := by
      ext x
      rw [B.lift_apply, A.lift_apply, hd, hw, e t dt]
    have H : B.lift (f A.H) = A.lift A.H := by
      ext x
      rw [hH, B.lift_H, A.lift_H, hw]
    apply MonoidHom.ext
    intro g
    let t := g * (A.rep (A.d g))⁻¹
    have dt : A.d t = 0 := by simp [t, A.d_mul, A.d_inv, A.d_rep]
    have decomp : g = t * A.rep (A.d g) := by simp [t]
    rw [MonoidHom.comp_apply, decomp, map_mul f t _, map_mul B.lift (f t) _,
      map_mul A.lift t _, ker t dt, rep, map_pow f, map_pow B.lift, map_pow A.lift, H]


/-- The extra labels need only be invariant under one step on the older
kernel. A uniform change on each orbit is both necessary and sufficient. -/
theorem lift_compatible [CharP F 2] {G' : Type*} [Group G'] (B : Data G' F) (f : G →* G')
    (hd : ∀ g, B.d (f g) = A.d g) (hH : f A.H = B.H) (hw : B.χ = A.χ)
    (bits : ∀ g, A.d g = 0 →
      B.label (f g) - A.label g = 0 ∨ B.label (f g) - A.label g = 1) :
    B.lift.comp f = A.lift ↔
      ∀ g, A.d g = 0 →
        B.label (f (A.H * g * A.H⁻¹)) - A.label (A.H * g * A.H⁻¹) =
        B.label (f g) - A.label g := by
  let δ (g : G) := B.label (f g) - A.label g
  have inv (g t : G) (hg : A.d g = 0) : A.d (t * g * t⁻¹) = 0 := by
    simp [A.d_mul, A.d_inv, hg]
  have atKer (g : G) (hg : A.d g = 0) :
      B.shift (f g) = A.shift g ↔ ∀ i, δ (A.rep i * g * (A.rep i)⁻¹) = δ g := by
    let v (i : ZMod 5) := δ (A.rep i * g * (A.rep i)⁻¹)
    have vb (i) : v i = 0 ∨ v i = 1 := bits _ (inv g _ hg)
    have vz : v 0 = δ g := by simp [v, rep]
    have w : B.shift (f g) - A.shift g = ∑ i : ZMod 5, A.χ (-i) * v i := by
      rw [B.shift_kernel ((hd g).trans hg), A.shift_kernel hg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v, δ, rep, hw, map_mul, map_inv, map_pow, hH, mul_sub]
    rw [← sub_eq_zero, w, A.weighted_binary v vb, vz]
  rw [A.lift_restrict_iff B f hd hH hw]
  constructor
  · intro h g hg
    simpa only [rep, show (1 : ZMod 5).val = 1 by decide, pow_one]
      using (atKer g hg).mp (h g hg) 1
  · intro h g hg
    have e (k : ℕ) : δ (A.H^k * g * (A.H^k)⁻¹) = δ g := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show A.H^(k+1) * g * (A.H^(k+1))⁻¹ =
              A.H * (A.H^k * g * (A.H^k)⁻¹) * A.H⁻¹ by rw [pow_succ']; group]
        exact (h _ (inv g _ hg)).trans ih
    exact (atKer g hg).mpr fun i ↦ e i.val

end Wheel125.AffineLift.Data

#print axioms Wheel125.AffineLift.Data.weighted_binary
#print axioms Wheel125.AffineLift.Data.lift_restrict_iff
#print axioms Wheel125.AffineLift.Data.lift_compatible
