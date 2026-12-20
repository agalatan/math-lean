import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Positive integral walks in a two-generator subgroup. -/
namespace IntegralWalk
open MonoidAlgebra
noncomputable section
variable {G : Type*} [Group G] {I : Type*} [Fintype I]

def row (v : I → G) : MonoidAlgebra ℤ G := ∑ i, of ℤ G (v i)

def coordinate (x : G) : MonoidAlgebra ℤ G →+ ℤ where
  toFun w := w.coeff x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem step (v : I → G) (n : ℕ) (x : G) :
    (row v ^ (n + 1)).coeff x = ∑ i, (row v ^ n).coeff (x * (v i)⁻¹) := by
  rw [pow_succ]
  change coordinate x (row v ^ n * ∑ i, of ℤ G (v i)) = _
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (row v ^ n * of ℤ G (v i)).coeff x = _
  rw [of_apply, coeff_mul_single_apply, mul_one]

theorem nonneg (v : I → G) (n : ℕ) (x : G) : 0 ≤ (row v ^ n).coeff x := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_def, coeff_single, Finsupp.single_apply]
    split <;> decide
  | succ n ih =>
    rw [step]
    exact Finset.sum_nonneg fun _ _ => ih _

theorem shift (v : I → G) (n : ℕ) (x : G) (i : I) :
    (row v ^ n).coeff x ≤ (row v ^ (n + 1)).coeff (x * v i) := by
  rw [step]
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => (row v ^ n).coeff (x * v i * (v j)⁻¹))
    (fun _ _ => nonneg v n _) (Finset.mem_univ i)
  simpa only [mul_inv_cancel_right] using h

theorem monotone (v : I → G) (e : I) (he : v e = 1) (x : G) :
    Monotone fun n : ℕ => (row v ^ n).coeff x :=
  monotone_nat_of_le_succ (fun n => by simpa only [he, mul_one] using shift v n x e)

private def stabilizer (S : G → Prop) : Subgroup G where
  carrier := {g | ∀ x, S x ↔ S (x*g)}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro g h hg hh x
    rw [← mul_assoc]
    exact (hg x).trans (hh _)
  inv_mem' := by
    intro g hg x
    simpa only [inv_mul_cancel_right] using (hg (x*g⁻¹)).symm

/-- Each new length has a nonzero coefficient at a point absent at all smaller lengths. -/
theorem fresh (v : I → G) (e : I) (he : v e = 1)
    (a b : G) (inf : ¬Finite (Subgroup.closure ({a,b} : Set G)))
    (ha : a ∈ Set.range v) (ha' : a⁻¹ ∈ Set.range v)
    (hb : b ∈ Set.range v) (hb' : b⁻¹ ∈ Set.range v)
    (n : ℕ) : ∃ x, (row v ^ n).coeff x ≠ 0 ∧
        ∀ j < n, (row v ^ j).coeff x = 0 := by
  classical
  cases n with
  | zero => exact ⟨1, by simp, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ n =>
    by_contra! h
    let S := fun x => 0 < (row v ^ n).coeff x
    have stay (x : G) (i : I) (hx : S x) : S (x * v i) := by
      obtain ⟨j,hj,hpos⟩ := h _ (ne_of_gt (lt_of_lt_of_le hx (shift v n x i)))
      exact lt_of_lt_of_le (lt_of_le_of_ne (nonneg v j _) (Ne.symm hpos))
        (monotone v e he _ (Nat.le_of_lt_succ hj))
    have stable {g : G} (hg : g ∈ Set.range v) (hi : g⁻¹ ∈ Set.range v) :
        g ∈ stabilizer S := by
      obtain ⟨i,rfl⟩ := hg
      obtain ⟨j,hj⟩ := hi
      intro x
      exact ⟨stay x i, fun ht => by simpa only [hj, mul_inv_cancel_right] using stay _ j ht⟩
    have sub : Subgroup.closure ({a,b} : Set G) ≤ stabilizer S :=
      (Subgroup.closure_le _).mpr (Set.pair_subset_iff.mpr ⟨stable ha ha', stable hb hb'⟩)
    have one : S 1 := lt_of_lt_of_le (by simp : 0 < (row v ^ 0).coeff 1)
      (monotone v e he 1 (Nat.zero_le n))
    let f : Subgroup.closure ({a,b} : Set G) → (row v ^ n).coeff.support :=
      fun x => ⟨x.1,Finsupp.mem_support_iff.mpr (ne_of_gt
        (show S x.1 by simpa using ((sub x.2) 1).mp one))⟩
    exact inf (Finite.of_injective f (fun x y eq => Subtype.ext (show (f x).val = (f y).val by rw [eq])))

theorem independent (v : I → G) (e : I) (he : v e = 1)
    (a b : G) (inf : ¬Finite (Subgroup.closure ({a,b} : Set G)))
    (ha : a ∈ Set.range v) (ha' : a⁻¹ ∈ Set.range v)
    (hb : b ∈ Set.range v) (hb' : b⁻¹ ∈ Set.range v) :
    LinearIndependent ℤ (fun n : ℕ => row v ^ n) := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s c eq i hi
  by_contra hn
  let t := s.filter (fun j => c j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let n := t.max' ht
  have hn' := Finset.mem_filter.mp (show n ∈ t from t.max'_mem ht)
  obtain ⟨x,hx,earlier⟩ := fresh v e he a b inf ha ha' hb hb' n
  have eq' := congrArg (coordinate x) eq
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem n hn'.1] at eq'
  · change (c n • row v ^ n).coeff x = 0 at eq'
    rw [coeff_smul_apply, smul_eq_mul] at eq'
    exact (mul_ne_zero hn'.2 hx) eq'
  · intro j hj ne
    change (c j • row v ^ j).coeff x = 0
    rw [coeff_smul_apply, smul_eq_mul]
    by_cases hz : c j = 0
    · rw [hz, zero_mul]
    · have hle : j ≤ n := t.le_max' j (Finset.mem_filter.mpr ⟨hj,hz⟩)
      rw [earlier j (lt_of_le_of_ne hle ne), mul_zero]


def norm (a : G) : MonoidAlgebra ℤ G := ∑ i : Fin 5, of ℤ G (a^i.val)

/-- The powers of the compressed walk are linearly independent over the integers. -/
theorem compressed (a b : G) (a5 : a^5 = 1) (b5 : b^5 = 1)
    (inf : ¬Finite (Subgroup.closure ({a,b} : Set G))) :
    LinearIndependent ℤ (fun n : ℕ => (norm a * norm b * norm a) ^ n) := by
  let v : Fin 5 × Fin 5 × Fin 5 → G := fun i => a^i.2.2.val * b^i.2.1.val * a^i.1.val
  have eq : norm a * norm b * norm a = row v := by
    simp only [norm, row, v, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      map_mul]
  have rev (g : G) (h : g^5 = 1) : g^4 = g⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h)
  rw [eq]
  refine independent v (0,0,0) ?_ a b inf ⟨(1,0,0),?_⟩ ⟨(4,0,0),?_⟩
      ⟨(0,1,0),?_⟩ ⟨(0,4,0),?_⟩ <;> simp [v,rev a a5, rev b b5]
#print axioms compressed

#print axioms fresh
#print axioms independent
end
end IntegralWalk
