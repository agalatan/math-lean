-- codex-2f29
import Lines

/-! Completeness of the two binary line rules for a normalized chart. -/
namespace Star

variable {G : Type} [Group G] {K D : Subgroup G} {E : Charge D k}
variable {X Y : Charge K k} {a b : G} {M : Mark D E}

private theorem cpow (X : Charge K k) (ha : a ∈ K) (n : ℕ) :
    X.h (a ^ n) = n * X.h a := by
  induction n with
  | zero => simp [X.zero]
  | succ n ih =>
    rw [pow_succ, X.mul (K.pow_mem ha n) ha, ih, Nat.cast_succ]; ring

private theorem turn_mem (X : Charge K k) (ha : a ∈ K) {d : G} (hd : d ∈ kernel X) :
    orbit a d ∈ kernel X := by
  refine ⟨K.mul_mem (K.mul_mem ha hd.1) (K.inv_mem ha), ?_⟩
  rw [orbit, X.mul (K.mul_mem ha hd.1) (K.inv_mem ha), X.mul ha hd.1, X.inv ha, hd.2]
  ring

private theorem split_power (X : Charge K k) (ha : a ∈ K) (hx : X.h a = 1)
    {d : G} (hd : d ∈ K) : d * (a ^ (X.h d).val)⁻¹ ∈ kernel X := by
  have p := K.pow_mem ha (X.h d).val
  refine ⟨K.mul_mem hd (K.inv_mem p), ?_⟩
  rw [X.mul hd (K.inv_mem p), X.inv p, cpow X ha, hx, mul_one, ZMod.natCast_zmod_val]
  exact add_neg_cancel _

/-- An additive function on each kernel, invariant under one generator across
the first kernel, extends to a character on the whole group. -/
private theorem extend (ha : a ∈ kernel Y) (hx : X.h a = 1) (u : G → k)
    (hu : ∀ {x y}, x ∈ kernel X → y ∈ kernel X → u (x * y) = u x + u y)
    (hv : ∀ {x y}, x ∈ kernel Y → y ∈ kernel Y → u (x * y) = u x + u y)
    (hi : ∀ d ∈ kernel X, u (orbit a d) = u d) :
    ∃ L : Charge K k, ∀ d ∈ kernel X, L.h d = u d := by
  let t (x : G) := a ^ (X.h x).val
  let g (x : G) := u (x * (t x)⁻¹) + u (t x)
  have st (x : G) : t x ∈ kernel Y := (kernel Y).pow_mem ha _
  have split {x s : G} (hd : x ∈ kernel X) (hs : s ∈ kernel Y) :
      g (x * s) = u x + u s := by
    let r := t (x * s)
    have dr := split_power X ha.1 hx (K.mul_mem hd.1 hs.1)
    have ds : s * r⁻¹ ∈ kernel X := by
      have m := (kernel X).mul_mem ((kernel X).inv_mem hd) dr
      rwa [← mul_assoc, inv_mul_cancel_left] at m
    have sr : r ∈ kernel Y := st _
    have vi : u r⁻¹ = -u r := (⟨u,hv⟩ : Charge (kernel Y) k).inv sr
    change u (x * s * r⁻¹) + u r = _
    rw [mul_assoc, hu hd ds, hv hs ((kernel Y).inv_mem sr), vi]
    abel
  have inv (d : G) (hd : d ∈ kernel X) (i : ℕ) : u (orbit (a^i) d) = u d := by
    induction i with
    | zero => simp [orbit]
    | succ i ih =>
      rw [pow_succ', show orbit (a * a ^ i) d = orbit a (orbit (a ^ i) d) by
        unfold orbit; group, hi _ (turn_mem X (K.pow_mem ha.1 i) hd), ih]
  have add {x y : G} (hx' : x ∈ K) (hy' : y ∈ K) : g (x * y) = g x + g y := by
    let p := x * (t x)⁻¹
    let q := y * (t y)⁻¹
    have hp : p ∈ kernel X := split_power X ha.1 hx hx'
    have hq : q ∈ kernel X := split_power X ha.1 hx hy'
    have eq : x * y = p * orbit (t x) q * (t x * t y) := by
      unfold p q orbit; group
    have conj := turn_mem X (st x).1 hq
    rw [eq, split ((kernel X).mul_mem hp conj) ((kernel Y).mul_mem (st x) (st y)),
      hu hp conj, hv (st x) (st y), show u (orbit (t x) q) = u q from inv q hq _]
    change _ = (u p + u (t x)) + (u q + u (t y))
    abel
  refine ⟨⟨g,add⟩, fun d hd ↦ ?_⟩
  have e := split hd (kernel Y).one_mem
  have z : u 1 = 0 := (⟨u,hv⟩ : Charge (kernel Y) k).zero
  rw [mul_one, z, add_zero] at e
  exact e

/-- A function additive on each kernel differs on ker X from a global character
by a scalar multiple of the logarithmic central coordinate. -/
theorem Chart.decompose (C : Chart E)
    (ha : a ∈ kernel C.Y) (hx : C.X.h a = 1)
    (hb : b ∈ kernel C.X) (hy : C.Y.h b = 1) (u : G → k)
    (hu : ∀ {x y}, x ∈ kernel C.X → y ∈ kernel C.X → u (x * y) = u x + u y)
    (hv : ∀ {x y}, x ∈ kernel C.Y → y ∈ kernel C.Y → u (x * y) = u x + u y) :
    ∃ (L : Charge C.K k) (t : k), ∀ d ∈ kernel C.X, u d = L.h d + t * E.h d := by
  let j : Charge (kernel C.X) k :=
    { h := fun d ↦ u (orbit a d) - u d
      mul := by
        intro x y h₁ h₂
        rw [show orbit a (x * y) = orbit a x * orbit a y by unfold orbit; group,
          hu (turn_mem _ ha.1 h₁) (turn_mem _ ha.1 h₂), hu h₁ h₂]
        abel }
  have shift (d : G) (hd : d ∈ kernel C.X) : j.h d = C.Y.h d * j.h b := by
    let r := b ^ (C.Y.h d).val
    have hr : r ∈ kernel C.X := (kernel C.X).pow_mem hb _
    have hs : d * r⁻¹ ∈ kernel C.Y := split_power C.Y hb.1 hy hd.1
    have z : j.h (d * r⁻¹) = 0 := by
      have vi : u a⁻¹ = -u a := (⟨u,hv⟩ : Charge (kernel C.Y) k).inv ha
      change u (a * (d * r⁻¹) * a⁻¹) - u (d * r⁻¹) = 0
      rw [hv ((kernel C.Y).mul_mem ha hs) ((kernel C.Y).inv_mem ha), hv ha hs, vi]
      abel
    rw [j.mul hd ((kernel C.X).inv_mem hr), j.inv hr, ← sub_eq_add_neg, sub_eq_zero] at z
    rw [z]
    unfold r
    rw [cpow j hb, ZMod.natCast_zmod_val]
  let w (d : G) := u d - j.h b * E.h d
  have wu {x y : G} (h₁ : x ∈ kernel C.X) (h₂ : y ∈ kernel C.X) :
      w (x * y) = w x + w y := by
    unfold w
    rw [hu h₁ h₂, C.coord h₁.1 h₂.1, h₁.2, h₂.2]; ring
  have wv {x y : G} (h₁ : x ∈ kernel C.Y) (h₂ : y ∈ kernel C.Y) :
      w (x * y) = w x + w y := by
    unfold w
    rw [hv h₁ h₂, C.coord h₁.1 h₂.1, h₁.2, h₂.2]; ring
  have wi (d : G) (hd : d ∈ kernel C.X) : w (orbit a d) = w d := by
    have hh := C.K.inv_mem ha.1
    have e := C.coord ha.1 hh
    rw [mul_inv_cancel, E.zero, C.X.inv ha.1, C.Y.inv ha.1, ha.2] at e
    have ei : E.h a⁻¹ = -E.h a := by
      simp only [neg_zero, mul_zero, zero_mul, sub_zero, add_zero] at e
      exact eq_neg_of_add_eq_zero_right e.symm
    have se : E.h (orbit a d) = E.h d + C.Y.h d := by
      rw [orbit, C.coord (C.K.mul_mem ha.1 hd.1) hh, C.coord ha.1 hd.1, ei,
        C.X.mul ha.1 hd.1, C.Y.mul ha.1 hd.1, C.X.inv ha.1, C.Y.inv ha.1, ha.2, hx, hd.2]
      ring_nf
      simp [show (6 : k) = 1 by decide]
    have su : u (orbit a d) - u d = C.Y.h d * j.h b := shift d hd
    unfold w
    rw [se, sub_eq_iff_eq_add.mp su]; ring
  obtain ⟨L,eq⟩ := extend ha hx w wu wv wi
  refine ⟨L, j.h b, fun d hd ↦ ?_⟩
  rw [eq d hd]
  exact (sub_add_cancel _ _).symm

/-- On an incidence relation at any single stage, vanishing of the first character
is equivalent to a certificate using only binary products in the two kernels.
The certificate may use arbitrary auxiliary members of the kernels. -/
theorem twoLines_iff (T : Tower M) (n : ℕ) (sub : T.sub n ≤ M.chart.K)
    (ha : a ∈ kernel M.chart.Y) (hx : M.chart.X.h a = 1)
    (hb : b ∈ kernel M.chart.X) (hy : M.chart.Y.h b = 1)
    {r : Rows G} (hr : relation T n r) :
    r ∈ Submodule.span k (twoLines M.chart.X M.chart.Y) ↔ readRows E.h r = 0 := by
  constructor
  · intro h
    have incl : Submodule.span k (twoLines M.chart.X M.chart.Y) ≤ (readRows E.h).ker := by
      exact Submodule.span_le.mpr fun _ h' ↦
        LinearMap.mem_ker.mpr (rule_zero M (twoLines_rules M h'))
    exact LinearMap.mem_ker.mp (incl h)
  intro z
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra hn
  obtain ⟨f, ne, kill⟩ := Submodule.exists_le_ker_of_notMem hn
  have add (x y : G)
      (h : (x ∈ kernel M.chart.X ∧ y ∈ kernel M.chart.X) ∨
        (x ∈ kernel M.chart.Y ∧ y ∈ kernel M.chart.Y)) :
      f (atom (x * y)) = f (atom x) + f (atom y) := by
    have row : atom (x * y) - (atom x + atom y) ∈ twoLines M.chart.X M.chart.Y :=
      ⟨x, y, h, rfl⟩
    have e := LinearMap.mem_ker.mp (kill (Submodule.subset_span row))
    rwa [map_sub, map_add, sub_eq_zero] at e
  obtain ⟨L, t, eq⟩ := M.chart.decompose ha hx hb hy (fun x ↦ f (atom x))
    (fun h₁ h₂ ↦ add _ _ (Or.inl ⟨h₁,h₂⟩))
    (fun h₁ h₂ ↦ add _ _ (Or.inr ⟨h₁,h₂⟩))
  have inc : Submodule.span k (atom '' {g | shortPower T n g}) ≤
      (f - (readRows L.h + t • readRows E.h)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,h,rfl⟩
    obtain ⟨q,_,rfl⟩ := h
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, read_atom, read_atom, smul_eq_mul, sub_eq_zero]
    exact eq _ ⟨M.chart.powers q, M.chart.xp q⟩
  have e := LinearMap.mem_ker.mp (inc hr.1)
  have zero : readRows L.h r = 0 :=
    hr.2 ⟨L.h, fun h₁ h₂ ↦ L.mul (sub h₁) (sub h₂)⟩
  rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, zero, z, smul_zero,
    add_zero, sub_zero] at e
  exact ne e

/-- Under the usual normalization, the two binary rules and the complete row
induction have exactly the same strength. -/
theorem covered_iff_twoLines (T : Tower M) (sub : ∀ n, T.sub n ≤ M.chart.K)
    (ha : a ∈ kernel M.chart.Y) (hx : M.chart.X.h a = 1)
    (hb : b ∈ kernel M.chart.X) (hy : M.chart.Y.h b = 1) :
    Covered T ↔ ∀ n r, relation T n r →
      r ∈ Submodule.span k (twoLines M.chart.X M.chart.Y) := by
  constructor
  · intro h n r hr
    exact (twoLines_iff T n (sub n) ha hx hb hy hr).mpr (induction_step T h n r hr)
  · intro h n r hr
    refine ⟨0, Or.inl rfl, ?_⟩
    rw [sub_zero]
    exact Submodule.span_mono (twoLines_rules M) (h n r hr)

end Star
