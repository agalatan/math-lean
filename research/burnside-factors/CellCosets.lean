-- codex-8e3d, #337
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
The finite stabilizer step and the two matching rows argument of CellCosets.md.
The finiteness of the stabilizer and the trivial common centralizer are inputs.
-/
namespace CellCosets

open Subgroup

variable {G : Type*} [Group G]

def Five (G : Type*) [Group G] := ∀ x : G, x ^ 5 = 1

def act (x t : G) := t * x * t⁻¹

def first (a b : G) := act b a

def cell (a b : G) := act (first a b) a * (first a b)⁻¹

def row (a b : G) (i : Fin 5) := act (cell a b) (b ^ i.val)⁻¹

def entry (σ : G ≃* G) (a b : G) (i j : Fin 5) := (σ ^ j.val) (row a b i)

private theorem sameAct {x s t : G} :
    act x s = act x t ↔ Commute (t⁻¹ * s) x := by
  unfold act
  change _ ↔ (t⁻¹ * s) * x = x * (t⁻¹ * s)
  constructor
  · intro h
    calc
      _ = t⁻¹ * (s * x * s⁻¹) * s := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      _ = t * (t⁻¹ * s * x) * s⁻¹ := by group
      _ = _ := by rw [h]; group

-- As in Burnside5.Burnside.RadicalEq, use the action of the normalizer.
private theorem fixed {F : Subgroup G} (h : Five G) [Finite F] {y : G}
    (hy : y ∈ normalizer F) (hn : ∃ t ∈ F, t ≠ 1) :
    ∃ t ∈ F, Commute t y ∧ t ≠ 1 := by
  let N := normalizer (F : Set G)
  let M := F.subgroupOf N
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Finite M := Finite.of_injective _ (subgroupOfEquivOfLe F.le_normalizer).injective
  obtain ⟨t,ht,ht1⟩ := hn
  have : Nontrivial M := ⟨⟨1, ⟨⟨t,F.le_normalizer ht⟩,ht⟩,
    fun e => ht1 (congrArg (fun w : M => (w.val : G)) e.symm)⟩⟩
  have p : IsPGroup 5 N := fun x => ⟨1, by
    rw [pow_one]
    exact Subtype.ext (by simpa using h x.val)⟩
  have dvd : 5 ∣ Nat.card M := by
    obtain ⟨n,hn,he⟩ := (p.to_subgroup M).nontrivial_iff_card.mp inferInstance
    rw [he]
    exact dvd_pow_self _ hn.ne'
  obtain ⟨z,hz,ne⟩ :=
    (p.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point M
      dvd (a := 1) (fun g => smul_one g)
  have hc : z.val ∈ center N := by
    apply mem_center_iff.mpr
    intro g
    apply mul_inv_eq_iff_eq_mul.mp
    exact congrArg Subtype.val (hz (ConjAct.toConjAct g))
  refine ⟨z.val.val, z.property, ?_, fun e => ne (Subtype.ext (Subtype.ext e.symm))⟩
  exact congrArg Subtype.val ((mem_center_iff.mp hc ⟨y,hy⟩).symm)

def FreeCell (D : Subgroup G) (d : G) :=
  ∀ t ∈ D, Commute t d → t = 1

theorem finite_stabilizer (h : Five G) {D : Subgroup G} {y d : G}
    (σ : G ≃* G) (fixD : ∀ t ∈ D, σ t = t) (hy : y ∈ D) (step : σ d = act d y)
    (fin : Finite ↥(D ⊓ centralizer ({d} : Set G)))
    (rigid : ∀ t : G, Commute t y → Commute t d → t = 1) :
    FreeCell D d := by
  let F := D ⊓ centralizer ({d} : Set G)
  have form (t : G) : t ∈ F ↔ t ∈ D ∧ Commute t d :=
    and_congr_right fun _ => mem_centralizer_singleton_iff
  have norm : y ∈ normalizer F := by
    refine mem_normalizer_iff''.mpr fun t => ?_
    have ht : t ∈ D ↔ y⁻¹ * t * y ∈ D := by
      refine ⟨fun h₁ => D.mul_mem (D.mul_mem (D.inv_mem hy) h₁) hy, fun h₂ => ?_⟩
      convert D.mul_mem (D.mul_mem hy h₂) (D.inv_mem hy) using 1
      group
    rw [form, form, ← ht]
    apply and_congr_right
    intro htD
    have e : Commute t d ↔ Commute t (act d y) := by
      change t * d = d * t ↔ _
      rw [← σ.injective.eq_iff, map_mul, map_mul, fixD t htD, step]
      rfl
    rw [e]
    have eq := sameAct (x := d) (s := t * y) (t := y)
    rw [← mul_assoc] at eq
    rw [← eq]
    change t * act d y = act d y * t ↔ _
    rw [← mul_inv_eq_iff_eq_mul]
    unfold act
    group
  intro t ht comm
  by_contra ne
  obtain ⟨z,hz,cy,nz⟩ := fixed h norm ⟨t,(form t).mpr ⟨ht,comm⟩,ne⟩
  exact nz (rigid z cy ((form z).mp hz).2)

theorem columnStep (σ : G ≃* G) {a b : G} (ha : σ a = a * b) (hb : σ b = b) :
    σ (cell a b) = act (cell a b) (first a b) := by
  unfold cell first act
  simp only [map_mul, map_inv, ha, hb]
  group

private theorem powers (h : Five G) {b e : G} {r : ℕ}
    (hn : 0 < r) (hr : r < 5) (eq : b ^ r = e ^ r) : b = e := by
  have inv (s k : ℕ) (n : r * s = 5 * k + 1) : b = e := by
    have t := congrArg (fun w : G => w ^ s) eq
    change (b ^ r) ^ s = (e ^ r) ^ s at t
    rw [← pow_mul, ← pow_mul, n, pow_succ, pow_succ e, pow_mul, pow_mul e, h, h] at t
    simpa only [one_pow, one_mul] using t
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with a|a|a|a
  · exact inv 1 0 (by omega)
  · exact inv 3 1 (by omega)
  · exact inv 2 1 (by omega)
  · exact inv 4 3 (by omega)

private theorem eqOfRows (h : Five G) {D : Subgroup G} {a b a' b' : G}
    (hb : b ∈ D) (hb' : b' ∈ D) (free : FreeCell D (cell a b))
    {i k : Fin 5} (hik : i < k)
    (hi : row a b i = row a' b' i) (hk : row a b k = row a' b' k) :
    b = b' ∧ cell a b = cell a' b' := by
  let t (j : Fin 5) := b' ^ j.val * (b ^ j.val)⁻¹
  have tm (j : Fin 5) : t j ∈ D :=
    D.mul_mem (D.pow_mem hb' _) (D.inv_mem (D.pow_mem hb _))
  have p (j : Fin 5) (e : row a b j = row a' b' j) : act (cell a b) (t j) = cell a' b' := by
    calc
      _ = act (row a b j) (b' ^ j.val) := by unfold act t row; unfold act; group
      _ = _ := by rw [e]; unfold row act; group
  have te := free _ (D.mul_mem (D.inv_mem (tm k)) (tm i))
    (sameAct.mp ((p i hi).trans (p k hk).symm))
  let r := k.val - i.val
  have n : k.val = i.val + r := by unfold r; omega
  have eq : b ^ r = b' ^ r := by
    have same := inv_mul_eq_one.mp te
    unfold t at same
    rw [n, pow_add, pow_add, mul_inv_rev] at same
    apply mul_right_cancel (b := (b ^ i.val)⁻¹)
    apply mul_left_cancel (a := b' ^ i.val)
    calc
      _ = b' ^ i.val * (b ^ i.val)⁻¹ * b ^ i.val * b ^ r * (b ^ i.val)⁻¹ := by group
      _ = _ := by rw [← same]; group
  have be := powers h (by unfold r; omega) (by unfold r; omega) eq
  subst b'
  exact ⟨rfl, by simpa [t,act] using p i hi⟩

/-- The two columns may differ. The action on the first cell for each pair
is the only shear behavior needed in addition to the definition of entry. -/
theorem two_rows (h : Five G) {D : Subgroup G} {a b a' b' : G}
    (σ : G ≃* G) (hb : b ∈ D) (hb' : b' ∈ D)
    (hy : first a b ∈ D) (hy' : first a' b' ∈ D)
    (hs : σ (cell a b) = act (cell a b) (first a b))
    (hs' : σ (cell a' b') = act (cell a' b') (first a' b'))
    (free : FreeCell D (cell a b))
    (rigid : ∀ t : G, Commute t (first a b) → Commute t (cell a b) → t = 1)
    {i j k l : Fin 5} (hik : i < k)
    (hi : entry σ a b i j = entry σ a' b' i j)
    (hk : entry σ a b k l = entry σ a' b' k l) : a = a' ∧ b = b' := by
  obtain ⟨be, de⟩ := eqOfRows h hb hb' free hik ((σ ^ j.val).injective hi)
    ((σ ^ l.val).injective hk)
  subst b'
  have step : act (cell a b) (first a b) = act (cell a b) (first a' b) := by
    rw [← hs, de, hs']
  have ye : first a b = first a' b :=
    (inv_mul_eq_one.mp (free _ (D.mul_mem (D.inv_mem hy') hy) (sameAct.mp step))).symm
  have ze : act (first a b) a = act (first a b) a' := by
    unfold cell at de
    rw [← ye] at de
    exact mul_right_cancel de
  have eqY : act (first a b) (a' * a⁻¹) = first a b := by
    calc
      _ = first a' b := by unfold first act; group
      _ = _ := ye.symm
  have eqZ : act (act (first a b) a) (a' * a⁻¹) = act (first a b) a := by
    calc
      _ = act (first a b) a' := by unfold act; group
      _ = _ := ze.symm
  have cy : Commute (a' * a⁻¹) (first a b) := mul_inv_eq_iff_eq_mul.mp eqY
  have cz : Commute (a' * a⁻¹) (act (first a b) a) := mul_inv_eq_iff_eq_mul.mp eqZ
  exact ⟨(mul_inv_eq_one.mp (rigid _ cy (cz.mul_right cy.inv_right))).symm, rfl⟩

def literal (a b : G) (i j : Fin 5) :=
  act (first a b * b⁻¹) ((b ^ i.val)⁻¹ * a * b ^ j.val)

theorem entry_eq (σ : G ≃* G) {a b : G} (ha : σ a = a * b) (hb : σ b = b)
    (i j : Fin 5) : entry σ a b i j = literal a b i j := by
  have move (n : ℕ) : (σ ^ n) a = a * b ^ n ∧ (σ ^ n) b = b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change (σ ^ n) (σ a) = _ ∧ (σ ^ n) (σ b) = _
      rw [ha, hb, map_mul, ih.1, ih.2, pow_succ, mul_assoc]
      exact ⟨rfl, rfl⟩
  unfold entry literal row cell first act
  simp only [map_mul, map_inv, map_pow, (move j.val).1, (move j.val).2]
  group

/-- Two matching literal cells in distinct rows determine both marks under
the indicated finite stabilizer and common centralizer hypotheses. -/
theorem matching_marks (h : Five G) {D : Subgroup G} {a b : G}
    (σ : G ≃* G) (fixD : ∀ t ∈ D, σ t = t) (ha : σ a = a * b) (hb : b ∈ D)
    (hy : first a b ∈ D)
    (fin : Finite ↥(D ⊓ centralizer ({cell a b} : Set G)))
    (rigid : ∀ t : G, Commute t (first a b) → Commute t (cell a b) → t = 1)
    {p q : G} (hp : p ∈ D) (hq : q ∈ D)
    {i j k l : Fin 5} (hik : i < k)
    (hi : literal a b i j = literal (p * a * q) (q⁻¹ * b * q) i j)
    (hk : literal a b k l = literal (p * a * q) (q⁻¹ * b * q) k l) :
    a = p * a * q ∧ b = q⁻¹ * b * q := by
  have hb' := D.mul_mem (D.mul_mem (D.inv_mem hq) hb) hq
  have ha' : σ (p * a * q) = p * a * q * (q⁻¹ * b * q) := by
    rw [map_mul, map_mul, fixD p hp, ha, fixD q hq]
    group
  have hy' : first (p * a * q) (q⁻¹ * b * q) ∈ D := by
    have e : first (p * a * q) (q⁻¹ * b * q) = p * first a b * p⁻¹ := by
      unfold first act
      group
    rw [e]
    exact D.mul_mem (D.mul_mem hp hy) (D.inv_mem hp)
  have hs := columnStep σ ha (fixD _ hb)
  have fr := finite_stabilizer h σ fixD hy hs fin rigid
  refine two_rows h σ hb hb' hy hy' hs (columnStep σ ha' (fixD _ hb')) fr rigid
    (j := j) (l := l) hik ?_ ?_
  · rwa [entry_eq σ ha (fixD _ hb), entry_eq σ ha' (fixD _ hb')]
  · rwa [entry_eq σ ha (fixD _ hb), entry_eq σ ha' (fixD _ hb')]

#print axioms finite_stabilizer
#print axioms columnStep
#print axioms two_rows
#print axioms entry_eq
#print axioms matching_marks

end CellCosets
