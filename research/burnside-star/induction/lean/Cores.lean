-- codex-2f29
import Criterion
import Mathlib.Algebra.Group.Conj

/-! A normal filtration by core length. The only step condition below is a
subgroup inclusion. No values of a lifted central coordinate occur in it. -/
namespace Star

open Subgroup
variable {G : Type} [Group G] {K D : Subgroup G} {E : Charge D k}

theorem Charge.zero (h : Charge K k) : h.h 1 = 0 := by
  have e := h.mul K.one_mem K.one_mem
  rw [one_mul] at e
  exact add_left_cancel (show h.h 1 + h.h 1 = h.h 1 + 0 by rw [← e, add_zero])

def kernel (l : Charge K k) : Subgroup G where
  carrier := {x | x ∈ K ∧ l.h x = 0}
  one_mem' := ⟨K.one_mem, l.zero⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨K.mul_mem hx hy, by rw [l.mul hx hy, hx', hy', add_zero]⟩
  inv_mem' := by
    rintro x ⟨hx,h⟩
    exact ⟨K.inv_mem hx, by rw [l.inv hx, h, neg_zero]⟩

/-- Kernel of abelianization modulo five. -/
def phi (H : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ H ∧ ∀ l : Charge H k, l.h x = 0}
  one_mem' := ⟨H.one_mem, fun l => l.zero⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨H.mul_mem hx hy, fun l => by rw [l.mul hx hy, hx' l, hy' l, add_zero]⟩
  inv_mem' := by
    rintro x ⟨hx,h⟩
    exact ⟨H.inv_mem hx, fun l => by rw [l.inv hx, h l, neg_zero]⟩

theorem phi_mono {S : Subgroup G} (h : S ≤ K) : phi S ≤ phi K := by
  intro x hx
  exact ⟨h hx.1, fun l => hx.2 ⟨l.h, fun ha hb => l.mul (h ha) (h hb)⟩⟩

def safe (X Y : Charge K k) : Subgroup G := phi (kernel X) ⊔ phi (kernel Y)

/-- The subgroup with both zero incidence and zero central value. -/
def clearPart (C : Chart E) : Subgroup G where
  carrier := {x | x ∈ phi C.K ∧ E.h x = 0}
  one_mem' := ⟨(phi C.K).one_mem, E.zero⟩
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,j⟩
    exact ⟨(phi C.K).mul_mem hx hy, by
      rw [C.coord hx.1 hy.1, h, j, hx.2 C.X, hx.2 C.Y]; ring⟩
  inv_mem' := by
    rintro x ⟨hx,h⟩
    refine ⟨(phi C.K).inv_mem hx, ?_⟩
    have e := C.coord hx.1 (C.K.inv_mem hx.1)
    rw [mul_inv_cancel, E.zero, h, hx.2 C.X, hx.2 C.Y] at e
    simpa using e.symm

theorem safe_le (C : Chart E) : safe C.X C.Y ≤ clearPart C := by
  have aux (S : Subgroup G) (h : C.line S) : phi S ≤ clearPart C := by
    intro x hx
    exact ⟨phi_mono h.1 hx, hx.2 (C.restrict S h)⟩
  apply sup_le
  · apply aux
    exact ⟨fun _ h => h.1, fun _ hx _ hy => by rw [hx.2, hy.2, zero_mul, mul_zero]⟩
  · apply aux
    exact ⟨fun _ h => h.1, fun _ hx _ hy => by rw [hx.2, hy.2, zero_mul, mul_zero]⟩

variable (len : G → ℕ)

/-- At stage n every conjugate of a fifth with root shorter than n is available. -/
def stage (n : ℕ) : Subgroup G := normalClosure {g | ∃ q, len q < n ∧ q^5 = g}
instance (n : ℕ) : (stage len n).Normal := normalClosure_normal

theorem stage_mono {n m : ℕ} (h : n ≤ m) : stage len n ≤ stage len m := by
  apply normalClosure_mono
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨q,lt_of_lt_of_le hq h,rfl⟩

theorem stage_zero : stage len 0 = ⊥ := by
  apply le_bot_iff.mp
  apply normalClosure_le_normal
  rintro _ ⟨q,hq,_⟩
  exact False.elim (Nat.not_lt_zero _ hq)

theorem present {q : G} {n : ℕ} (h : len q < n) : q^5 ∈ stage len n :=
  subset_normalClosure ⟨q,h,rfl⟩

/-- The outstanding inclusion only uses incidence, the two characters and root lengths. -/
def Drop (X Y : Charge K k) : Prop :=
  ∀ n, stage len (n+1) ⊓ phi K ≤ stage len n ⊔ safe X Y

theorem descend (C : Chart E) (d : Drop len C.X C.Y) (n : ℕ) :
    stage len n ⊓ phi C.K ≤ clearPart C := by
  induction n with
  | zero => rw [stage_zero, bot_inf_eq]; exact bot_le
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_left.mp (d n hx)
    have h := safe_le C hz
    have v := (phi C.K).mul_mem hx.2 ((phi C.K).inv_mem h.1)
    rw [mul_inv_cancel_right] at v
    exact (clearPart C).mul_mem (ih ⟨hy,v⟩) h

/-- No finiteness hypothesis on the allowed conjugators. -/
theorem list_stage (l : List G) : ∃ n, (l.map (fun q => q^5)).prod ∈ stage len n := by
  induction l with
  | nil => exact ⟨0, (stage len 0).one_mem⟩
  | cons q l ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max (len q + 1) n, ?_⟩
    rw [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (present len (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)))
      (stage_mono len (le_max_right _ _) hn)


/-- Select roots of length n only, up to conjugacy and taking powers in the previous
quotient. The witnesses for short representatives may be arbitrarily long. -/
def Selected (n : ℕ) (R : Set G) : Prop :=
  (∀ q ∈ R, len q = n) ∧
  ∀ q : G, len q = n →
    q^5 ∈ stage len n ∨
    ∃ r ∈ R, ∃ t : G, ∃ i : ℕ, q / (t * r^i * t⁻¹) ∈ stage len n

def newFifths (R : Set G) := normalClosure ((fun r => r^5) '' R)

instance (R : Set G) : (newFifths R).Normal := normalClosure_normal

private theorem pass_power {L : Subgroup G} [L.Normal] {q r t : G} {i : ℕ}
    (hr : r^5 ∈ L) (hq : q / (t * r^i * t⁻¹) ∈ L) : q^5 ∈ L := by
  let p := QuotientGroup.mk' L
  have f : p q = p (t * r^i * t⁻¹) := QuotientGroup.eq_iff_div_mem.mpr hq
  have g : p (r^5) = 1 := (QuotientGroup.eq_one_iff _).mpr hr
  apply (QuotientGroup.eq_one_iff _).mp
  change p (q^5) = 1
  rw [map_pow, f, map_mul, map_mul, map_inv, map_pow, conj_pow, ← pow_mul,
    Nat.mul_comm, pow_mul, ← map_pow, g, one_pow, mul_one, mul_inv_cancel]

theorem shorter {n : ℕ} {q r t : G} {i : ℕ} (hr : len r < n)
    (hq : q / (t * r^i * t⁻¹) ∈ stage len n) : q^5 ∈ stage len n :=
  pass_power (present len hr) hq

theorem thin {n : ℕ} {R : Set G} (h : Selected len n R) :
    stage len (n+1) = stage len n ⊔ newFifths R := by
  apply le_antisymm
  · let L := stage len n ⊔ newFifths R
    have old : stage len n ≤ L := le_sup_left
    have fresh : newFifths R ≤ L := le_sup_right
    change stage len (n+1) ≤ L
    apply normalClosure_le_normal
    rintro _ ⟨q,hq,rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with lt | eq
    · exact old (present len lt)
    rcases h.2 q eq with e | ⟨r, hr, t, i, e⟩
    · exact old e
    exact pass_power (fresh (subset_normalClosure ⟨r, hr, rfl⟩)) (old e)
  · refine sup_le (stage_mono len (Nat.le_succ n)) ?_
    apply normalClosure_le_normal
    rintro _ ⟨q,hq,rfl⟩
    exact present len (Nat.lt_succ_iff.mpr (h.1 q hq).le)

/-- It suffices to check only relative dependencies on the selected new roots.
Each z is a product of their conjugate fifths and inverses. -/
theorem drop_of_selected {X Y : Charge K k} (R : ℕ → Set G)
    (h : ∀ n, Selected len n (R n))
    (step : ∀ n, ∀ z ∈ newFifths (R n),
      (∃ y ∈ stage len n, y * z ∈ phi K) → z ∈ stage len n ⊔ safe X Y) :
    Drop len X Y := by
  intro n x hx
  have hnew := hx.1
  rw [thin len (h n)] at hnew
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_left.mp hnew
  have inc : stage len n ≤ stage len n ⊔ safe X Y := le_sup_left
  exact Subgroup.mul_mem _ (inc hy) (step n z hz ⟨y,hy,hx.2⟩)

variable {M : Mark D E}

theorem test_survives_drop (ρ : F →* G) (marked : Identifies ρ M)
    (a : M.a ∈ M.chart.K) (b : M.b ∈ M.chart.K) (c : M.c ∈ M.chart.K) (d : M.d ∈ M.chart.K)
    (drop : Drop len M.chart.X M.chart.Y) : π test ≠ 1 := by
  intro ht
  obtain ⟨roots,hr⟩ := spell ht
  obtain ⟨n,hn⟩ := list_stage len (roots.map ρ)
  have he : ρ test = delta M := by
    simp only [test, delta, rhs, orbit, map_mul, map_inv, marked.a, marked.b, marked.c, marked.d]
  have eq := congrArg ρ hr
  rw [map_list_prod, List.map_map, he] at eq
  simp only [List.map_map, Function.comp_def, map_pow] at hn eq
  rw [eq] at hn
  have hp : delta M ∈ phi M.chart.K := by
    refine ⟨?_, fun l => delta_incidence M l a b c d⟩
    exact M.chart.K.mul_mem
      (M.chart.K.mul_mem (M.chart.K.mul_mem a d) (M.chart.K.inv_mem a))
      (M.chart.K.inv_mem (rhs_mem b c d))
  have hz : E.h (delta M) = 0 := (descend len M.chart drop n ⟨hn,hp⟩).2
  rw [delta_value] at hz
  exact (by decide : (1 : k) ≠ 0) (neg_eq_zero.mp hz)

end Star
