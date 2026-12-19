-- codex-2f29. An explicit full orbit for the commuting plane of PR 126.
import Burnside5.Core.EngelCriterion

namespace Burnside5.Burnside.PlaneOrbit
open Subgroup Free Engel Residual

private theorem fixed {G : Type*} [Group G] (h : Five G) {a y : G} {i j : Fin 5}
    (ne : i ≠ j) (eq : cj a (y ^ i.val) = cj a (y ^ j.val)) : Commute a y := by
  suffices ordered : ∀ r k : ℕ, k % 5 ≠ 0 →
      cj a (y ^ r) = cj a (y ^ (r+k)) → Commute a y by
    have d : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases le_total i.val j.val with le | le
    · exact ordered i.val (j.val-i.val) (by omega) (by rwa [Nat.add_sub_of_le le])
    · exact ordered j.val (i.val-j.val) (by omega) (by rw [Nat.add_sub_of_le le]; exact eq.symm)
  intro r k nz e
  rw [Nat.add_comm r k, pow_add] at e
  have hc : Commute a (y^k) := by
    have f : a = (y^k)⁻¹ * a * y^k := by
      simpa only [cj, mul_inv_rev, mul_assoc, inv_inv, mul_inv_cancel_left,
        inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one, one_mul] using
        congrArg (fun z => y^r * z * (y^r)⁻¹) e
    rw [mul_assoc] at f
    exact (eq_inv_mul_iff_mul_eq.mp f).symm
  have inv : ∀ i : Fin 5, i.val ≠ 0 → ∃ j : Fin 5, i.val * j.val % 5 = 1 := by decide
  obtain ⟨j,hj⟩ := inv ⟨k%5,Nat.mod_lt _ (by decide)⟩ nz
  change k%5 * j.val % 5 = 1 at hj
  rw [Nat.mod_mul_mod] at hj
  have hc' := hc.pow_right j.val
  rw [← pow_mul, ← Nat.mod_add_div (k*j.val) 5, pow_add, pow_mul, h, one_pow, mul_one,
    hj, pow_one] at hc'
  exact hc'

def left (n : ℕ) := seq (cj y x) y n
def right (n : ℕ) := seq (cj y x⁻¹) y n
def shift : B →* B := lift five (x*y) y

private theorem act (t : B) (n : ℕ) : seq (cj t y) y n = cj (seq t y n) y := by
  have c := naturality (MulAut.conj y⁻¹).toMonoidHom t y n
  change cj (seq t y n) y = seq (cj t y) (cj y y) n at c
  rw [Triangle.cj_fix (Commute.refl _)] at c
  exact c.symm

theorem shift_left (n : ℕ) : shift (left n) = cj (left n) y := by
  unfold left shift
  rw [naturality]
  simp only [cj,map_mul,map_inv,lift_x,lift_y,mul_inv_rev]
  simpa only [cj,mul_assoc] using act (cj y x) n

theorem shift_right (n : ℕ) : shift (right n) = right n := by
  unfold right shift
  rw [naturality]
  simp only [cj,map_mul,map_inv,lift_x,lift_y,inv_inv,mul_inv_rev]
  congr 1
  group

private theorem large (t : B) (ht : t=x ∨ t=x⁻¹)
    (fin : Finite (closure ({cj y t,y} : Set B))) : Finite B := by
  rw [Set.pair_comm, Single.adjacent five] at fin
  have gen : closure ({y,t} : Set B) = ⊤ := by
    rw [← top_le_iff, ← generated]
    apply (closure_le _).mpr
    refine Set.pair_subset_iff.mpr ⟨?_,subset_closure (by simp)⟩
    rcases ht with rfl | rfl
    · exact subset_closure (by simp)
    · exact inv_mem_iff.mp (subset_closure (by simp))
  rw [gen] at fin
  exact Finite.of_surjective (⊤ : Subgroup B).subtype (fun g => ⟨⟨g,mem_top g⟩,rfl⟩)

def row (u : B) (i : Fin 5) : B := cj u (y^i.val)

/-- Five disjoint translates of the whole fixed subgroup of the shear. -/
theorem distinguish (inf : ¬Finite B) (n : ℕ) (i j : Fin 5) (b c : B)
    (hb : shift b = b) (hc : shift c = c)
    (eq : (row (left n) i)⁻¹ * b = (row (left n) j)⁻¹ * c) : i = j ∧ b = c := by
  have get (k : Fin 5) (v : B) (hv : shift v = v) :
      let p := (row (left n) k)⁻¹ * v
      p * (shift p)⁻¹ = row (left (n+1)) k := by
    dsimp only
    have hy : shift y = y := lift_y _ _ _
    simp only [row,cj,map_mul,map_inv,map_pow,hv,shift_left,hy]
    unfold left
    rw [seq]
    unfold cm cj
    group
  have e := congrArg (fun p => p * (shift p)⁻¹) eq
  rw [get i b hb,get j c hc] at e
  have ij : i = j := by
    by_contra ne
    have cm0 := Triangle.cm_one_iff.mpr (fixed five ne e)
    have z : seq (cj y x) y (n+2) = 1 := cm0
    exact inf (large x (.inl rfl) (finite_of_zero five z))
  subst j
  exact ⟨rfl,mul_left_cancel eq⟩

def grid (n m : ℕ) (ij : Fin 5 × Fin 5) : B :=
  (row (left n) ij.1)⁻¹ * row (right m) ij.2

theorem full (inf : ¬Finite B) (n m : ℕ) : Function.Injective (grid n m) := by
  have fix (k : Fin 5) : shift (row (right m) k) = row (right m) k := by
    have hy : shift y = y := lift_y _ _ _
    simp only [row,cj,map_mul,map_inv,map_pow,shift_right,hy]
  intro i j e
  obtain ⟨eq,r⟩ := distinguish inf n i.1 j.1 _ _ (fix i.2) (fix j.2) e
  refine Prod.ext eq ?_
  by_contra ne
  have cm0 := Triangle.cm_one_iff.mpr (fixed five ne r)
  have z : seq (cj y x⁻¹) y (m+1) = 1 := cm0
  exact inf (large x⁻¹ (.inr rfl) (finite_of_zero five z))

private theorem advance (u : B) (i : Fin 5) : cj (row u i) y = row u (i+1) := by
  have p : y^i.val * y = y^(i+1 : Fin 5).val := by
    rw [← pow_succ]
    have eq : (i+1 : Fin 5).val = (i.val+1)%5 := rfl
    rw [eq]
    exact (show y^(i.val+1) = y^((i.val+1)%5) by
      conv => lhs; rw [← Nat.mod_add_div (i.val+1) 5, pow_add, pow_mul, five, one_pow, mul_one])
  unfold row cj
  rw [← p]
  group

theorem shift_grid (n m : ℕ) (i j : Fin 5) :
    shift (grid n m (i,j)) = grid n m (i+1,j) := by
  have hy : shift y = y := lift_y _ _ _
  have l : shift (row (left n) i) = row (left n) (i+1) := by
    rw [← advance]
    simp only [row,cj,map_mul,map_inv,map_pow,shift_left,hy]
    group
  have r : shift (row (right m) j) = row (right m) j := by
    simp only [row,cj,map_mul,map_inv,map_pow,shift_right,hy]
  simp only [grid,map_mul,map_inv,l,r]

theorem y_grid (n m : ℕ) (i j : Fin 5) :
    cj (grid n m (i,j)) y = grid n m (i+1,j+1) := by
  simp only [grid, ← advance]
  unfold cj
  group

theorem residual {n m : ℕ} (hn : 6 ≤ n) (hm : 6 ≤ m) (p : Fin 5 × Fin 5) :
    grid n m p ∈ K B := by
  have norm : (K B).Normal := inferInstance
  exact (K B).mul_mem
    ((K B).inv_mem (norm.conj_mem' _ (deep_mem five _ _ hn) _))
    (norm.conj_mem' _ (deep_mem five _ _ hm) _)

theorem collapse (hf : Finite B) (i : Fin 5 × Fin 5) : grid 6 6 i = 1 := by
  have l : left 6 = 1 := six_of_finite five _ _
  have r : right 6 = 1 := six_of_finite five _ _
  simp [grid,l,r,row,cj]

theorem ordinary_iff : ¬Finite B ↔ Function.Injective (grid 6 6) := by
  refine ⟨fun h => full h _ _, fun inj hf => ?_⟩
  have p := inj ((collapse hf (0,0)).trans (collapse hf (1,0)).symm)
  exact (by decide : (0,0) ≠ ((1,0) : Fin 5 × Fin 5)) p

end Burnside5.Burnside.PlaneOrbit
