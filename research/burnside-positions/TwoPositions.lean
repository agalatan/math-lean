-- codex-2f29, math-lean, research on the ordinary Burnside problem
import Burnside5.Core.EngelCriterion
import Burnside5.Core.ShiftCentralizer
import Mathlib.GroupTheory.Nilpotent

/-!
# Two positions in a row of conjugates

For a group of exponent dividing five write b = a^t, c = b^t and H = ⟨b,c⟩.
If z ∈ H commutes with two different indexed terms of (a, a^b, ..., a^(b^4)),
then ⟨z,b⟩ is finite. No assertion about finite quotients of B(2,5) is assumed.

The proof uses the triple of translates from Burnside5.Core.TripleCentral.
We use its normal core in the free group of exponent five so that the
centralizing element need not belong to H. The hypotheses do not require z
to lie in the finite residual of H.
-/

namespace Burnside5.Burnside.TwoPositions
open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem vanish (p q : G) (n : ℕ) (hp : p ∈ upperCentralSeries G n) :
    Engel.seq p q n = 1 := by
  induction n generalizing p with
  | zero => exact mem_bot.mp hp
  | succ n ih =>
    have step : cm p q ∈ upperCentralSeries G n := by
      have m := mem_upperCentralSeries_succ_iff.mp
        ((upperCentralSeries G (n + 1)).inv_mem hp) q⁻¹
      simpa only [commutatorElement_def, inv_inv, cm, cj, mul_assoc] using m
    have eq (k : ℕ) : Engel.seq p q (k + 1) = Engel.seq (cm p q) q k := by
      induction k with
      | zero => rfl
      | succ k hk => exact congrArg (fun w ↦ cm w q) hk
    rw [eq]
    exact ih _ step

/-- The termination argument needs no explicit bound for finite quotients. -/
theorem engel_of_finite (h : Five G) (x y : G)
    (fin : Finite (closure ({x, y} : Set G))) : ∃ n : ℕ, Engel.seq x y n = 1 := by
  let L := closure ({x, y} : Set G)
  let u : L := ⟨x, subset_closure (by simp)⟩
  let v : L := ⟨y, subset_closure (by simp)⟩
  have pg : IsPGroup 5 L := fun i ↦ ⟨1, by rw [pow_one]; exact Subtype.ext (h i.val)⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨n, hn⟩ := pg.isNilpotent.nilpotent'
  have e := congrArg L.subtype (vanish u v n (by rw [hn]; exact mem_top _))
  rw [Engel.naturality, map_one] at e
  exact ⟨n, e⟩

private theorem enter_normal (h : Five G) (U : Subgroup G) [U.Normal] [U.FiniteIndex] (u v : G) :
    ∃ n, Engel.seq u v n ∈ U := by
  let π := QuotientGroup.mk' U
  have five := Residual.five_of_surjective h π (QuotientGroup.mk'_surjective U)
  have pg : IsPGroup 5 (G ⧸ U) := fun x ↦ ⟨1, by rw [pow_one]; exact five x⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨n, hn⟩ := pg.isNilpotent.nilpotent'
  refine ⟨n, (QuotientGroup.eq_one_iff _).mp ?_⟩
  change π (Engel.seq u v n) = 1
  rw [Engel.naturality]
  exact vanish _ _ _ (by rw [hn]; exact mem_top _)

theorem eventually_mem (h : Five G) (U : Subgroup G) [U.FiniteIndex] (u v : G) :
    ∃ n : ℕ, 0 < n ∧ Engel.seq u v n ∈ U := by
  obtain ⟨n, hn⟩ := enter_normal h U.normalCore u v
  have norm : U.normalCore.Normal := inferInstance
  exact ⟨n + 1, Nat.succ_pos _, normalCore_le U
    (U.normalCore.mul_mem (U.normalCore.inv_mem hn) (norm.conj_mem' _ hn v))⟩

private def window : Subgroup Free.B :=
  closure ({cj Free.x Free.y⁻¹, Free.x, cj Free.x Free.y} : Set Free.B)

private theorem window_index : window.FiniteIndex := by
  have h := Triple.pure_shift Free.five Free.generated 4
  have inv : Free.y ^ 4 = Free.y⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Free.five]
  have next : Free.y ^ 6 = Free.y := by rw [pow_succ, Free.five, one_mul]
  change (closure ({cj Free.x (Free.y ^ 4), cj Free.x (Free.y ^ 5),
    cj Free.x (Free.y ^ 6)} : Set Free.B)).FiniteIndex at h
  rw [inv, Free.five, next, show cj Free.x 1 = Free.x by simp [cj]] at h
  exact h

-- Compare the two evaluations before and after conjugation by the second generator.
private theorem fixes_core (h : Five G) {x y w : G} (hx : Commute w x)
    (hy : Commute w (cj x y)) (u : Free.B) (hu : u ∈ window.normalCore) :
    Commute w (Free.lift h x y u) := by
  let f := Free.lift h x y
  let g := Free.lift h x (y * w)
  have fx : f Free.x = x := Free.lift_x _ _ _
  have fy : f Free.y = y := Free.lift_y _ _ _
  have gx : g Free.x = x := Free.lift_x _ _ _
  have gy : g Free.y = y * w := Free.lift_y _ _ _
  have agree : Set.EqOn g f (window : Set Free.B) := by
    apply MonoidHom.eqOn_closure
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · simp only [cj, map_mul, map_inv, gx, gy, fx, fy, inv_inv, mul_inv_rev]
      rw [mul_assoc y w x, hx.eq]
      group
    · exact gx.trans fx.symm
    · simp only [cj, map_mul, map_inv, gx, gy, fx, fy]
      change cj x (y * w) = cj x y
      rw [show cj x (y * w) = cj (cj x y) w by unfold cj; group, Triangle.cj_fix hy.symm]
  have hn : window.normalCore.Normal := inferInstance
  have hs := agree (normalCore_le window (hn.conj_mem _ hu Free.y))
  change g (Free.y * u * Free.y⁻¹) = f (Free.y * u * Free.y⁻¹) at hs
  rw [map_mul, map_mul, map_inv, gy, agree (normalCore_le window hu),
    map_mul, map_mul, map_inv, fy] at hs
  change w * f u = f u * w
  calc
    _ = y⁻¹ * (y * w * f u * (y * w)⁻¹) * y * w := by group
    _ = _ := by rw [hs]; group

-- Every iterated commutator of w with an element of the image still centralizes the core.
private theorem fixes_iterate (h : Five G) {x y w : G} (hx : Commute w x)
    (hy : Commute w (cj x y)) (v : Free.B) (n : ℕ) (u : Free.B)
    (hu : u ∈ window.normalCore) :
    Commute (Engel.seq w (Free.lift h x y v) n) (Free.lift h x y u) := by
  induction n generalizing u with
  | zero => exact fixes_core h hx hy u hu
  | succ n ih =>
    rw [Engel.seq, cm]
    apply (ih u hu).inv_left.mul_left
    have hn : window.normalCore.Normal := inferInstance
    have c := Triangle.cj_comm (ih _ (hn.conj_mem _ hu v)) (Free.lift h x y v)
    rwa [map_mul, map_mul, map_inv, show ∀ p q : G, cj (p * q * p⁻¹) p = q by
      intro p q; unfold cj; group] at c

/-- An external centralizer of two adjacent elements controls a pair in the image.
The shifted element is z^t. Both b and b^t must belong to ⟨x,y⟩. -/
theorem finite_of_shift (h : Five G) {b z t x y : G}
    (hb : b ∈ closure ({x, y} : Set G)) (hc : cj b t ∈ closure ({x, y} : Set G))
    (hz : z ∈ closure ({x, y} : Set G))
    (hx : Commute (cj z t) x) (hy : Commute (cj z t) (cj x y)) :
    Finite (closure ({z, b} : Set G)) := by
  rw [← Free.range_lift h x y] at hb hc hz
  obtain ⟨r, hr⟩ := hb
  obtain ⟨s, hs⟩ := hc
  obtain ⟨v, hv⟩ := hz
  have := window_index
  obtain ⟨n, hn⟩ := enter_normal Free.five window.normalCore v r
  let e := Engel.seq z b n
  have et : Engel.seq (cj z t) (cj b t) n = cj e t := by
    have nat := Engel.naturality (MulAut.conj t⁻¹).toMonoidHom z b n
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, cj, e] using nat.symm
  have aux (u : Free.B) (hu : u ∈ window.normalCore) :
      Commute (cj e t) (Free.lift h x y u) := by
    have m := fixes_iterate h hx hy s n u hu
    rwa [hs, et] at m
  have ce := aux _ hn
  have norm : window.normalCore.Normal := inferInstance
  have cb := aux _ (norm.conj_mem' _ hn r)
  change Commute (cj e t) (Free.lift h x y (cj (Engel.seq v r n) r)) at cb
  rw [Engel.naturality, hv, hr] at ce
  simp only [cj, map_mul, map_inv, Engel.naturality, hv, hr] at cb
  exact (Engel.iterate h z b n).mp
    ((Single.adjacent h e b).mp (ShiftCentralizer.finite h e (cj e b) t cb ce))

private theorem span_power (h : Five G) {c : G} {k : ℕ} (hk : k % 5 ≠ 0)
    (H : Subgroup G) (hp : c ^ k ∈ H) : c ∈ H := by
  have inv : ∀ i : Fin 5, i.val ≠ 0 → ∃ j : Fin 5, i.val * j.val % 5 = 1 := by decide
  obtain ⟨j, hj⟩ := inv ⟨k % 5, Nat.mod_lt _ (by decide)⟩ hk
  change k % 5 * j.val % 5 = 1 at hj
  rw [Nat.mod_mul_mod] at hj
  have m := H.pow_mem hp j.val
  rw [← pow_mul, ← Nat.mod_add_div (k * j.val) 5, pow_add, pow_mul, h, one_pow, mul_one,
    hj, pow_one] at m
  exact m

private theorem move (a b t : G) (i : ℕ) :
    cj (cj a (b ^ i)) t = cj (cj a t) ((cj b t) ^ i) := by
  have e := map_pow (MulAut.conj t⁻¹) b i
  simp only [MulAut.conj_apply, inv_inv] at e
  unfold cj
  rw [← e]
  group

/-- Two arbitrary positions suffice. The entries are indexed modulo five. -/
theorem finite_of_two (h : Five G) {a t z : G} {i j : ℕ} (ne : i % 5 ≠ j % 5)
    (hz : z ∈ closure ({cj a t, cj (cj a t) t} : Set G))
    (hi : Commute z (cj a ((cj a t) ^ i))) (hj : Commute z (cj a ((cj a t) ^ j))) :
    Finite (closure ({z, cj a t} : Set G)) := by
  suffices ordered : ∀ r k : ℕ, k % 5 ≠ 0 →
      Commute z (cj a ((cj a t) ^ r)) → Commute z (cj a ((cj a t) ^ (r + k))) →
      Finite (closure ({z, cj a t} : Set G)) by
    rcases le_total i j with hij | hji
    · exact ordered i (j - i) (by omega) hi (by rwa [Nat.add_sub_of_le hij])
    · exact ordered j (i - j) (by omega) hj (by rwa [Nat.add_sub_of_le hji])
  intro r k hk p q
  let b := cj a t
  let c := cj b t
  let x := cj b (c ^ r)
  let H := closure ({x, c ^ k} : Set G)
  have hc : c ∈ H := span_power h hk H (subset_closure (by simp))
  have hb : b ∈ H := by
    have hx : x ∈ H := subset_closure (by simp)
    have m := H.pow_mem hc r
    rw [show b = c ^ r * x * (c ^ r)⁻¹ by unfold x cj; group]
    exact H.mul_mem (H.mul_mem m hx) (H.inv_mem m)
  have le : closure ({b, c} : Set G) ≤ H := (closure_le _).mpr
    (Set.pair_subset_iff.mpr ⟨hb, hc⟩)
  have p' := Triangle.cj_comm p t
  have q' := Triangle.cj_comm q t
  rw [move] at p' q'
  change Commute (cj z t) (cj b (c ^ (r + k))) at q'
  rw [pow_add, show cj b (c ^ r * c ^ k) = cj x (c ^ k) by unfold x cj; group] at q'
  exact finite_of_shift h hb hc (le hz) p' q'

theorem seq_mem (x y : G) (n : ℕ) :
    Engel.seq x y n ∈ closure ({y, x} : Set G) := by
  let H := closure ({y, x} : Set G)
  have hy : y ∈ H := subset_closure (by simp)
  induction n with
  | zero => exact subset_closure (by simp [Engel.seq])
  | succ n ih =>
    exact H.mul_mem (H.inv_mem ih) (H.mul_mem (H.mul_mem (H.inv_mem hy) ih) hy)

/-- If two conjugates of any Engel term commute with a, the original pair is finite.
For the sixth term this strengthens the consecutive-position test in the draft. -/
theorem finite_of_two_engel (h : Five G) (a t : G) (n : ℕ) {i j : ℕ}
    (ne : i % 5 ≠ j % 5) :
    let b := cj a t
    let d := Engel.seq (cj b t) b n
    Commute a (cj d (b ^ i)⁻¹) → Commute a (cj d (b ^ j)⁻¹) →
    Finite (closure ({a, t} : Set G)) := by
  intro b d p q
  have turn (k : ℕ) (e : Commute a (cj d (b ^ k)⁻¹)) :
      Commute d (cj a (b ^ k)) := by
    have m := Triangle.cj_comm e.symm (b ^ k)
    rwa [show cj (cj d (b ^ k)⁻¹) (b ^ k) = d by unfold cj; group] at m
  have fd := finite_of_two h ne (seq_mem (cj b t) b n) (turn i p) (turn j q)
  have f := (Engel.iterate h (cj b t) b n).mp fd
  rw [Set.pair_comm] at f
  have ft := (Single.adjacent h b t).mp f
  let L := closure ({b, t} : Set G)
  have hb : b ∈ L := subset_closure (by simp)
  have ht : t ∈ L := subset_closure (by simp)
  have ha : a ∈ L := by
    rw [show a = t * b * t⁻¹ by unfold b cj; group]
    exact L.mul_mem (L.mul_mem ht hb) (L.inv_mem ht)
  have le : closure ({a, t} : Set G) ≤ L := (closure_le _).mpr
    (Set.pair_subset_iff.mpr ⟨ha, ht⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

/-! ## An orbit test on the ordinary free generators -/

/-- The subgroup generated by b and the next conjugate of b by c. -/
def strip (a t : G) : Subgroup G :=
  let b := cj a t
  closure ({b, cj b (cj b t)} : Set G)

private theorem strip_le (a t : G) :
    strip a t ≤ closure ({cj a t, cj (cj a t) t} : Set G) := by
  let b := cj a t
  let c := cj b t
  let H := closure ({b, c} : Set G)
  have hb : b ∈ H := subset_closure (by simp)
  have hc : c ∈ H := subset_closure (by simp)
  exact (closure_le _).mpr (Set.pair_subset_iff.mpr
    ⟨hb, H.mul_mem (H.mul_mem (H.inv_mem hc) hb) hc⟩)

/-- The substitution t ↦ a⁻¹t acts on the entire subgroup ⟨b,c⟩ as conjugation
by b⁻¹. Thus one commutation suffices at the ordinary free generators. -/
theorem shear_action {a t z : G} (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ closure ({cj a t, cj (cj a t) t} : Set G)) :
    f z = cj z (cj a t)⁻¹ := by
  let b := cj a t
  let c := cj b t
  let g := (MulAut.conj b).toMonoidHom
  have fb : f b = b := by unfold b cj; rw [map_mul, map_mul, map_inv, fa, ft]; group
  have agree : Set.EqOn f g (closure ({b, c} : Set G) : Set G) := by
    apply MonoidHom.eqOn_closure
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · change f b = b * b * b⁻¹
      rw [fb, mul_inv_cancel_right]
    · change f (t⁻¹ * b * t) = b * c * b⁻¹
      rw [map_mul, map_mul, map_inv, ft, fb]
      unfold c b cj
      group
  change f z = (b⁻¹)⁻¹ * z * b⁻¹
  rw [inv_inv]
  exact agree hz

theorem shear_of_map {a t z : G} (f : G →* G) (fa : f a = a) (ft : f t = a⁻¹ * t)
    (hz : z ∈ closure ({cj a t, cj (cj a t) t} : Set G))
    (p : Commute z a) : Commute z (cj a (cj a t)) := by
  let b := cj a t
  have e : Commute (f z) (f a) :=
    (map_mul f _ _).symm.trans ((congrArg f p.eq).trans (map_mul f _ _))
  rw [fa, shear_action f fa ft hz] at e
  have m := Triangle.cj_comm e b
  rwa [show cj (cj z b⁻¹) b = z by unfold cj; group] at m

theorem shear {z : Free.B}
    (hz : z ∈ closure ({cj Free.x Free.y, cj (cj Free.x Free.y) Free.y} : Set Free.B))
    (p : Commute z Free.x) : Commute z (cj Free.x (cj Free.x Free.y)) :=
  shear_of_map (Free.lift Free.five Free.x (Free.x⁻¹ * Free.y))
    (Free.lift_x _ _ _) (Free.lift_y _ _ _) hz p

theorem finite_of_one {z : Free.B}
    (hz : z ∈ closure ({cj Free.x Free.y, cj (cj Free.x Free.y) Free.y} : Set Free.B))
    (p : Commute z Free.x) : Finite (closure ({z, cj Free.x Free.y} : Set Free.B)) := by
  apply finite_of_two Free.five (i := 0) (j := 1) (by decide) hz
  · simpa [cj] using p
  · simpa only [pow_one] using shear hz p

/-- Inside the smaller subgroup we can choose the second element freely. -/
theorem finite_partner {z u : Free.B} (hz : z ∈ strip Free.x Free.y)
    (hu : u ∈ strip Free.x Free.y) (p : Commute z Free.x) :
    Finite (closure ({z, u} : Set Free.B)) := by
  have q := shear (strip_le _ _ hz) p
  have r := Triangle.cj_comm q Free.y
  let b := cj Free.x Free.y
  let c := cj b Free.y
  rw [show cj (cj Free.x b) Free.y = cj b c by unfold c b cj; group] at r
  have le : strip Free.x Free.y ≤ centralizer ({cj z Free.y} : Set Free.B) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨mem_centralizer_singleton_iff.mpr (Triangle.cj_comm p Free.y).symm,
       mem_centralizer_singleton_iff.mpr r.symm⟩)
  exact ShiftCentralizer.finite Free.five z u Free.y
    (mem_centralizer_singleton_iff.mp (le hu)).symm
    (mem_centralizer_singleton_iff.mp (le hz)).symm

private theorem recover (h : Five G) {x : G} {i j : Fin 5} (ne : i ≠ j)
    (H : Subgroup G) (hp : x ^ i.val * (x ^ j.val)⁻¹ ∈ H) : x ∈ H := by
  have inv : (x ^ j.val)⁻¹ = x ^ (5 - j.val) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel (by omega), h]
  rw [inv, ← pow_add] at hp
  exact span_power h (by omega) H hp

/-- The noncommutative difference of two different cells in a product table
recovers a generating pair together with one of its original generators. -/
theorem finite_of_difference (h : Five G) {x y : G} {r s : Fin 5 × Fin 5} (ne : r ≠ s)
    (fx : Finite (closure ({x ^ r.1.val * y ^ r.2.val * (x ^ s.1.val * y ^ s.2.val)⁻¹,
      x} : Set G)))
    (fy : Finite (closure ({x ^ r.1.val * y ^ r.2.val * (x ^ s.1.val * y ^ s.2.val)⁻¹,
      y} : Set G))) : Finite (closure ({x, y} : Set G)) := by
  let v (i : Fin 5 × Fin 5) := x ^ i.1.val * y ^ i.2.val
  let z := v r * (v s)⁻¹
  by_cases e : r.2 = s.2
  · have e' : r.1 ≠ s.1 := fun m ↦ ne (Prod.ext m e)
    let T := closure ({z, y} : Set G)
    have : Finite T := fy
    have hz' : z ∈ T := subset_closure (by simp)
    have he : z = x ^ r.1.val * (x ^ s.1.val)⁻¹ := by unfold z v; rw [e]; group
    rw [he] at hz'
    have hle : closure ({x, y} : Set G) ≤ T := (closure_le _).mpr
      (Set.pair_subset_iff.mpr ⟨recover h e' T hz', subset_closure (by simp)⟩)
    exact Finite.of_injective _ (Subgroup.inclusion_injective hle)
  · let T := closure ({z, x} : Set G)
    have : Finite T := fx
    have hz' : z ∈ T := subset_closure (by simp)
    have hx' : x ∈ T := subset_closure (by simp)
    have hy' : y ^ r.2.val * (y ^ s.2.val)⁻¹ ∈ T := by
      have m := T.mul_mem (T.mul_mem (T.inv_mem (T.pow_mem hx' r.1.val)) hz')
        (T.pow_mem hx' s.1.val)
      rwa [show (x ^ r.1.val)⁻¹ * z * x ^ s.1.val = y ^ r.2.val * (y ^ s.2.val)⁻¹ by
        unfold z v; group] at m
    have hle : closure ({x, y} : Set G) ≤ T := (closure_le _).mpr
      (Set.pair_subset_iff.mpr ⟨hx', recover h e T hy'⟩)
    exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

/-- Two indices give the same conjugate only when the two parameters generate
a finite subgroup. The parameters may be any elements of the strip. -/
theorem finite_of_collision {x y : Free.B} (hx : x ∈ strip Free.x Free.y)
    (hy : y ∈ strip Free.x Free.y) {r s : Fin 5 × Fin 5} (ne : r ≠ s)
    (eq : cj Free.x (x ^ r.1.val * y ^ r.2.val) = cj Free.x (x ^ s.1.val * y ^ s.2.val)) :
    Finite (closure ({x, y} : Set Free.B)) := by
  let L := strip Free.x Free.y
  let v (i : Fin 5 × Fin 5) := x ^ i.1.val * y ^ i.2.val
  have hv (i) : v i ∈ L := L.mul_mem (L.pow_mem hx _) (L.pow_mem hy _)
  let z := v r * (v s)⁻¹
  have hz : z ∈ L := L.mul_mem (hv _) (L.inv_mem (hv _))
  have p : Commute z Free.x := by
    change cj Free.x (v r) = cj Free.x (v s) at eq
    change z * Free.x = Free.x * z
    calc
      _ = v r * cj Free.x (v s) * (v s)⁻¹ := by unfold z cj; group
      _ = _ := by rw [← eq]; unfold z cj; group
  exact finite_of_difference Free.five ne (finite_partner hz hx p) (finite_partner hz hy p)

private theorem deep_in_strip (a t : G) (n : ℕ) :
    Engel.seq (cj (cj a t) t) (cj a t) (n + 1) ∈ strip a t := by
  let b := cj a t
  let c := cj b t
  let L := strip a t
  have hb : b ∈ L := subset_closure (by simp [b])
  induction n with
  | zero =>
    have hbc : cj b c ∈ L := subset_closure (by simp [b, c])
    change cm c b ∈ L
    rw [Triangle.cm_swap b c, cm]
    exact L.inv_mem (L.mul_mem (L.inv_mem hb) hbc)
  | succ n ih =>
    exact L.mul_mem (L.inv_mem ih) (L.mul_mem (L.mul_mem (L.inv_mem hb) ih) hb)

/-- At positive depth m use the pair d = Eₘ(c,b) and d^b as conjugating parameters.
There are 25 indexed outputs, including the original generator. -/
def table (m : ℕ) (r : Fin 5 × Fin 5) : Free.B :=
  let b := cj Free.x Free.y
  let d := Engel.seq (cj b Free.y) b m
  cj Free.x (d ^ r.1.val * (cj d b) ^ r.2.val)

/-- A single collision at any positive depth forces finiteness of B(2,5). -/
theorem finite_of_table {m : ℕ} (hm : 0 < m) {r s : Fin 5 × Fin 5} (ne : r ≠ s)
    (eq : table m r = table m s) : Finite Free.B := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let a := Free.x
  let t := Free.y
  let b := cj a t
  let c := cj b t
  let d := Engel.seq c b (n + 1)
  let L := strip a t
  have hd : d ∈ L := deep_in_strip a t n
  have hb : b ∈ L := subset_closure (by simp [b])
  have he : cj d b ∈ L := L.mul_mem (L.mul_mem (L.inv_mem hb) hd) hb
  have f := (Single.adjacent Free.five d b).mp (finite_of_collision hd he ne eq)
  have bc := (Engel.iterate Free.five c b (n + 1)).mp f
  rw [Set.pair_comm] at bc
  have bt := (Single.adjacent Free.five b t).mp bc
  let T := closure ({b, t} : Set Free.B)
  have gen : closure ({a, t} : Set Free.B) ≤ T := by
    have h₁ : b ∈ T := subset_closure (by simp)
    have h₂ : t ∈ T := subset_closure (by simp)
    have ha : a ∈ T := by
      rw [show a = t * b * t⁻¹ by unfold b cj; group]
      exact T.mul_mem (T.mul_mem h₂ h₁) (T.inv_mem h₂)
    exact (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha, h₂⟩)
  rw [Free.generated] at gen
  exact Finite.of_surjective T.subtype (fun g ↦ ⟨⟨g, gen (mem_top g)⟩, rfl⟩)

/-- Exact alternative. If finite, one whole table is constant. Otherwise every
positive-depth table is injective. Neither branch is asserted. -/
theorem free_iff : Finite Free.B ↔ ∃ m : ℕ, 0 < m ∧ ¬ Function.Injective (table m) := by
  constructor
  · intro fin
    have pg : IsPGroup 5 Free.B := fun x ↦ ⟨1, by rw [pow_one]; exact Free.five x⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨n, hn⟩ := pg.isNilpotent.nilpotent'
    let b := cj Free.x Free.y
    let c := cj b Free.y
    have h : Engel.seq c b n = 1 := vanish c b n (by rw [hn]; exact mem_top _)
    have hs : Engel.seq c b (n + 1) = 1 := by rw [Engel.seq, h]; simp [cm, cj]
    refine ⟨n + 1, Nat.succ_pos _, fun inj ↦ ?_⟩
    have const (r) : table (n + 1) r = Free.x := by
      change cj Free.x ((Engel.seq c b (n + 1)) ^ r.1.val *
        (cj (Engel.seq c b (n + 1)) b) ^ r.2.val) = _
      rw [hs]
      simp [cj]
    exact (by decide : ((0, 0) : Fin 5 × Fin 5) ≠ (1, 0))
      (inj ((const _).trans (const _).symm))
  · rintro ⟨m, hm, fail⟩
    by_contra inf
    exact fail fun _ _ he ↦ Classical.byContradiction fun ne ↦ inf (finite_of_table hm ne he)

end Burnside5.Burnside.TwoPositions
