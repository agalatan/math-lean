-- Burnside5/Pentagon/Pentagon.lean
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Commute.Hom

/-! The pentagon in a group carrying the shear. Conjugation by s on the left
takes a to a b⁻¹, so right conjugation takes a to a b. -/
namespace Pentagon
variable {G K : Type*} [Group G] [Group K] {a b s c g : G}

structure Shear (a b s : G) : Prop where
  x : MulAut.conj s a = a * b⁻¹
  y : MulAut.conj s b = b
  torsion : s ^ 5 = 1

structure Cover (π : G →* K) (a b s : G) : Prop extends Shear a b s where
  ker : ∀ x : G, π x = 1 → x ^ 5 = 1
  proj_a : π a = 1
  proj_b : π b = 1
  cyclic : ∀ x : G, ∃ n : ℕ, π x = π s ^ n

/-- All of a centralizer has exponent dividing five under the cyclic-image
condition. No condition on the size of the ambient group is needed. -/
theorem centralizer_five (π : G →* K) (hπ : ∀ x : G, π x = 1 → x ^ 5 = 1)
    (hc : c ^ 5 = 1) (cyclic : ∀ x, ∃ n : ℕ, π x = π c ^ n)
    (h : Commute g c) : g ^ 5 = 1 := by
  obtain ⟨n, hn⟩ := cyclic g
  have t := hπ (g * (c ^ n)⁻¹) (by rw [map_mul,map_inv,map_pow,hn,mul_inv_cancel])
  rw [((h.pow_right n).inv_right).mul_pow, inv_pow, pow_right_comm c n 5,
      hc,one_pow,inv_one,mul_one] at t
  exact t

def u (a s : G) (i : ℤ) := MulAut.conj (a ^ i)⁻¹ s
def fp (a s : G) (i : ℤ) := u a s (i-1) * (u a s i)⁻¹ * u a s (i+1)
def fm (a s : G) (i : ℤ) := u a s (i+1) * (u a s i)⁻¹ * u a s (i-1)

@[simp] theorem u_zero : u a s 0 = s := by simp [u]

theorem shift (i j : ℤ) : MulAut.conj (a ^ j)⁻¹ (u a s i) = u a s (i+j) := by
  simp only [u, zpow_add, mul_inv_rev,map_mul,MulAut.mul_apply]

theorem shift_fp (i j : ℤ) : MulAut.conj (a ^ j)⁻¹ (fp a s i) = fp a s (i+j) := by
  unfold fp
  rw [map_mul,map_mul,map_inv (MulAut.conj (a^j)⁻¹),shift,shift,shift,show i-1+j=i+j-1 by omega,show i+1+j=i+j+1 by omega]

theorem shift_fm (i j : ℤ) : MulAut.conj (a ^ j)⁻¹ (fm a s i) = fm a s (i+j) := by
  unfold fm
  rw [map_mul,map_mul,map_inv (MulAut.conj (a^j)⁻¹),shift,shift,shift,show i-1+j=i+j-1 by omega,show i+1+j=i+j+1 by omega]

theorem u_one (h : Shear a b s) : u a s 1 = b⁻¹ * s := by
  calc u a s 1 = a⁻¹ * MulAut.conj s a * s := by
        simp only [u,zpow_one,MulAut.conj_apply,inv_inv]; group
       _ = _ := by rw [h.x,inv_mul_cancel_left]

theorem u_neg_one (h : Shear a b s) : u a s (-1) = (a*b*a⁻¹)*s := by
  calc u a s (-1) = a * (MulAut.conj s a)⁻¹ * s := by
        simp only [u,zpow_neg,zpow_one,MulAut.conj_apply,inv_inv]; group
       _ = _ := by rw [h.x]; group

theorem u_two (h : Shear a b s) : u a s 2 = (a⁻¹*b⁻¹*a*b⁻¹)*s := by
  calc u a s 2 = (a ^ 2)⁻¹ * (MulAut.conj s a)^2 * s := by
        simp only [u,show (2 : ℤ) = ↑(2 : ℕ) by rfl,zpow_natCast,
          MulAut.conj_apply,inv_inv,pow_two]; group
       _ = _ := by simp only [h.x,pow_two]; group

theorem adjacent (h : Shear a b s) (i : ℤ) : Commute (u a s i) (u a s (i+1)) := by
  have hs : Commute s b := by
    have e := h.y
    rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at e
  have t : Commute (u a s 0) (u a s 1) := by
    rw [u_zero,u_one h]
    exact hs.inv_right.mul_right (Commute.refl _)
  simpa only [shift,zero_add,add_comm 1 i] using Commute.map t (MulAut.conj (a^i)⁻¹)

theorem outer_fp (h : Shear a b s) (i : ℤ) : Commute (u a s i) (fp a s i) := by
  have left := (adjacent h (i-1)).symm
  rw [sub_add_cancel] at left
  exact (left.mul_right (Commute.refl _).inv_right).mul_right (adjacent h i)

theorem outer_fm (h : Shear a b s) (i : ℤ) : Commute (u a s i) (fm a s i) := by
  have left := (adjacent h (i-1)).symm
  rw [sub_add_cancel] at left
  exact ((adjacent h i).mul_right (Commute.refl _).inv_right).mul_right left

def Z (a b : G) := a*b*a⁻¹*b⁻¹
def T (a b : G) := a⁻¹*a⁻¹*b⁻¹*a*a*b⁻¹

theorem fp_zero (h : Shear a b s) : fp a s 0 = Z a b * s := by
  change u a s (-1) * (u a s 0)⁻¹ * u a s 1 = _
  rw [u_neg_one h,u_zero,u_one h]; unfold Z; group

theorem fm_zero (h : Shear a b s) : fm a s 0 = b⁻¹*a*b*a⁻¹*s := by
  change u a s 1 * (u a s 0)⁻¹ * u a s (-1) = _
  rw [u_neg_one h,u_zero,u_one h]; group

theorem fm_two (h : Shear a b s) : fm a s 2 = T a b * s := by
  rw [show (2:ℤ)=0+2 by rfl,← shift_fm, fm_zero h]
  calc _ = (a ^ 2)⁻¹ * (b⁻¹*a*b*a⁻¹) * (MulAut.conj s a)^2 * s := by
          simp only [show (2 : ℤ) = ↑(2 : ℕ) by rfl,zpow_natCast,
            MulAut.conj_apply,inv_inv,pow_two]; group
       _ = _ := by simp only [h.x,pow_two]; unfold T; group


variable {π : G →* K}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The three fifth powers explaining commutation of the two new vertices. -/
theorem three_relations (h : Cover π a b s) :
    T a b * Z a b = Z a b * T (a * b⁻¹) b := by
  let p := a⁻¹*a⁻¹*b⁻¹*a*a*b⁻¹*a
  let q := a⁻¹*b*a⁻¹*a⁻¹*b
  have t : T a b * Z a b * (Z a b * T (a * b⁻¹) b)⁻¹ =
      p * ((b*a⁻¹)^5 * (a*b⁻¹*a)^5 * q * (a⁻¹)^5 * q⁻¹) * p⁻¹ := by
    unfold T Z p q
    simp only [pow_succ,pow_zero,one_mul]
    group; simp only [show a^(2:ℤ)=a*a by rw [show (2:ℤ)=↑(2:ℕ) by rfl,zpow_natCast,pow_two],mul_assoc]
  apply mul_inv_eq_one.mp
  rw [t,h.ker (b*a⁻¹),h.ker (a*b⁻¹*a),h.ker (a⁻¹)]
  · group
  all_goals simp [h.proj_a,h.proj_b]

theorem inner_base (h : Cover π a b s) : Commute (fp a s 0) (fm a s 2) := by
  rw [fp_zero h.toShear,fm_two h.toShear]
  have z : MulAut.conj s (Z a b) = Z a b := by
    simp only [Z,map_mul,map_inv,h.x,h.y]; group
  have t : MulAut.conj s (T a b) = T (a*b⁻¹) b := by
    simp only [T,map_mul,map_inv,h.x,h.y]
  apply Commute.symm
  change T a b * s * (Z a b * s) = Z a b * s * (T a b * s)
  calc _ = T a b * MulAut.conj s (Z a b) * s * s := by rw [MulAut.conj_apply]; group
       _ = Z a b * MulAut.conj s (T a b) * s * s := by rw [z,t,three_relations h]
       _ = _ := by rw [MulAut.conj_apply]; group

theorem inner (h : Cover π a b s) (i : ℤ) : Commute (fp a s i) (fm a s (i+2)) := by
  have t := Commute.map (inner_base h) (MulAut.conj (a^i)⁻¹)
  rwa [shift_fp,shift_fm,zero_add,add_comm 2 i] at t

theorem reverse_inner (h : Cover π a b s) (i : ℤ) : Commute (fm a s i) (fp a s (i+2)) := by
  have t := Commute.map (inner h i) (MulAut.conj (u a s (i+1)))
  have f : MulAut.conj (u a s (i+1)) (fp a s i) = fm a s i := by
    rw [MulAut.conj_apply,fp,fm]
    have w := (adjacent h.toShear (i-1)).inv_right.eq
    rw [sub_add_cancel] at w
    rw [w]
    group
  have d : MulAut.conj (u a s (i+1)) (fm a s (i+2)) = fp a s (i+2) := by
    rw [MulAut.conj_apply,fp,fm,show i+2-1=i+1 by omega]
    have w := (adjacent h.toShear (i+2)).inv_left.eq
    rw [← w]
    group
  rwa [f,d] at t

theorem proj_u (h : Cover π a b s) (i : ℤ) : π (u a s i) = π s := by
  rw [u,MulAut.conj_apply]; simp [h.proj_a]

theorem u_torsion (h : Shear a b s) (i : ℤ) : u a s i ^ 5 = 1 := by
  rw [u, ← map_pow, h.torsion, map_one]

theorem fm_torsion (h : Cover π a b s) (i : ℤ) : fm a s i ^ 5 = 1 := by
  apply centralizer_five π h.ker (u_torsion h.toShear i) _ (outer_fm h.toShear i).symm
  rw [proj_u h]; exact h.cyclic

theorem fp_torsion (h : Cover π a b s) (i : ℤ) : fp a s i ^ 5 = 1 := by
  apply centralizer_five π h.ker (u_torsion h.toShear i) _ (outer_fp h.toShear i).symm
  rw [proj_u h]; exact h.cyclic

theorem proj_fm (h : Cover π a b s) (i : ℤ) : π (fm a s i) = π s := by
  simp only [fm,map_mul,map_inv,proj_u h,mul_inv_cancel,one_mul]

/-- Every word in the pair in the J1 proof has fifth power one. -/
theorem family (h : Cover π a b s) (i : ℤ)
    (hg : g ∈ Subgroup.closure ({fp a s i,u a s (i+2)} : Set G)) : g ^ 5 = 1 := by
  have sub : Subgroup.closure ({fp a s i,u a s (i+2)} : Set G) ≤
      Subgroup.centralizer ({fm a s (i+2)} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rcases hx with rfl|hx
    · exact inner h i
    · rw [Set.mem_singleton_iff.mp hx]
      exact outer_fm h.toShear _
  apply centralizer_five π h.ker (fm_torsion h (i+2)) _
    (Subgroup.mem_centralizer_singleton_iff.mp (sub hg))
  rw [proj_fm h]; exact h.cyclic

theorem J1_shear (h : Cover π a b s) : (fp a s 0 * u a s 2) ^ 5 = 1 := by
  apply family h 0
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))


#print axioms inner
#print axioms family
#print axioms J1_shear
end Pentagon
