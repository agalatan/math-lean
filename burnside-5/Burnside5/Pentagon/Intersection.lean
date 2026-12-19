-- Burnside5/Pentagon/Intersection.lean
import Burnside5.Pentagon.Commuting
import Burnside5.Pentagon.Identity
import Burnside5.Pentagon.Witness

/-! Any four rotated verbal subgroups detect the same intersection.
The signed pair supplies a specific element in this intersection. -/
namespace Pentagon.Intersection
open Realization Commuting Plane Wreath Subgroup
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def rot (i : ℕ) := MulAut.conj (a^i)
def fifths (H : Subgroup S) := closure ((fun w : S => w^5) '' (H : Set S))
def Ki (i : ℕ) := (K a s).comap (rot i).toMonoidHom
def Wi (i : ℕ) := (fifths (K a s)).comap (rot i).toMonoidHom
def common := ⨅ i : Fin 5, Wi i.val

theorem verbal (i : ℕ) : Wi i = fifths (Ki i) := by
  have E : (fun w : S => w^5) '' (Ki i : Set S) =
      (rot i).symm '' ((fun w : S => w^5) '' (K a s : Set S)) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨rot i (x^5),⟨rot i x,hx,(map_pow _ _ _).symm⟩,MulEquiv.symm_apply_apply _ _⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨(rot i).symm x,?_,(map_pow _ _ _).symm⟩
      change rot i ((rot i).symm x) ∈ K a s
      rwa [MulEquiv.apply_symm_apply]
  rw [Wi,fifths,fifths,E]
  have F (A : Subgroup S) : A.comap (rot i).toMonoidHom =
      A.map (rot i).symm.toMonoidHom := by
    ext z
    change rot i z ∈ A ↔ ∃ x ∈ A, (rot i).symm x = z
    constructor
    · exact fun hz => ⟨rot i z,hz,MulEquiv.symm_apply_apply _ _⟩
    · rintro ⟨x,hx,rfl⟩
      rwa [MulEquiv.apply_symm_apply]
  rw [F,MonoidHom.map_closure]
  rfl

theorem Wi_degree (i : ℕ) : Wi i ≤ proj.ker := by
  rw [verbal,fifths]
  apply (closure_le _).mpr
  rintro _ ⟨x,_,rfl⟩
  rw [SetLike.mem_coe,MonoidHom.mem_ker,map_pow]
  obtain ⟨m,e⟩ := cyclic (proj x)
  rw [e,pow_right_comm,t_five,one_pow]

theorem norm_one {w : S} (hw : proj w = 1) :
    rot 0 w * rot 1 w * rot 2 w * rot 3 w * rot 4 w = 1 := by
  have e : (w*a)^5 = 1 := cover.ker _ (by rw [map_mul,hw,cover.proj_a,one_mul])
  have t : ∀ i : ℕ, MulAut.conj a (rot i w) = rot (i+1) w := by
    intro i
    rw [rot,rot,pow_succ',map_mul,MulAut.mul_apply]
  have j : rot 0 w = w := by simp [rot]
  have r : MulAut.conj a w = rot 1 w := by simp [rot]
  rw [j,←expand5 w _ _ _ _ a (cover.ker _ cover.proj_a) r (t 1) (t 2) (t 3)]
  exact e

theorem four (m : Fin 5) (w : S) (h : ∀ i : Fin 5, i ≠ m → w ∈ Wi i.val) : w ∈ common := by
  let T := fifths (K a s)
  have f : ∀ i : Fin 5, i ≠ m → rot i.val w ∈ T := fun i hi => h i hi
  have hw : proj w = 1 := by
    by_cases q : (0 : Fin 5) = m
    · exact Wi_degree 1 (h 1 (by omega))
    · exact Wi_degree 0 (h 0 q)
  have e : rot 0 w * rot 1 w * rot 2 w * rot 3 w * rot 4 w ∈ T := by
    rw [norm_one hw]; exact T.one_mem
  apply mem_iInf.mpr
  intro i
  by_cases hi : i = m
  · subst i
    fin_cases m
    · have u : rot 4 w ∈ T := f 4 (by decide)
      have v : rot 3 w ∈ T := f 3 (by decide)
      have z : rot 2 w ∈ T := f 2 (by decide)
      have t : rot 1 w ∈ T := f 1 (by decide)
      rw [T.mul_mem_cancel_right u,T.mul_mem_cancel_right v,
        T.mul_mem_cancel_right z,T.mul_mem_cancel_right t] at e
      exact e
    · have u : rot 4 w ∈ T := f 4 (by decide)
      have v : rot 3 w ∈ T := f 3 (by decide)
      have z : rot 2 w ∈ T := f 2 (by decide)
      have t : rot 0 w ∈ T := f 0 (by decide)
      rw [T.mul_mem_cancel_right u,T.mul_mem_cancel_right v,
        T.mul_mem_cancel_right z,T.mul_mem_cancel_left t] at e
      exact e
    · have u : rot 4 w ∈ T := f 4 (by decide)
      have v : rot 3 w ∈ T := f 3 (by decide)
      have h01 : rot 0 w * rot 1 w ∈ T := T.mul_mem (f 0 (by decide)) (f 1 (by decide))
      rw [T.mul_mem_cancel_right u,T.mul_mem_cancel_right v,T.mul_mem_cancel_left h01] at e
      exact e
    · have u : rot 4 w ∈ T := f 4 (by decide)
      have h012 : rot 0 w * rot 1 w * rot 2 w ∈ T :=
        T.mul_mem (T.mul_mem (f 0 (by decide)) (f 1 (by decide))) (f 2 (by decide))
      rw [T.mul_mem_cancel_right u,T.mul_mem_cancel_left h012] at e
      exact e
    · have h0123 : rot 0 w * rot 1 w * rot 2 w * rot 3 w ∈ T :=
        T.mul_mem (T.mul_mem (T.mul_mem (f 0 (by decide)) (f 1 (by decide)))
        (f 2 (by decide))) (f 3 (by decide))
      rw [T.mul_mem_cancel_left h0123] at e
      exact e
  · exact h i hi
theorem rot_U (i : ℕ) {w : S} (e : w ∈ U a s) : rot i w ∈ U a s := by
  induction i with
  | zero => simpa [rot] using e
  | succ i ih =>
    rw [rot,pow_succ',map_mul,MulAut.mul_apply]
    have T : U a s ≤ (U a s).comap (MulAut.conj a).toMonoidHom := by
      apply (closure_le _).mpr
      intro z hz
      have step (i : ℤ) : MulAut.conj a (u a s i) = u a s (i-1) := by
        have r := shift (a := a) (s := s) i (-1)
        rw [zpow_neg,zpow_one,inv_inv] at r
        exact r
      change MulAut.conj a z ∈ U a s
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with h|h|h|h|h <;> rw [h,step]
      · rw [←u_period cover (0-1)]
        exact subset_closure (by right; right; right; right; rfl)
      · exact subset_closure (Or.inl rfl)
      · exact subset_closure (Or.inr (Or.inl rfl))
      · exact subset_closure (Or.inr (Or.inr (Or.inl rfl)))
      · exact subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    exact T ih

def probe (i j : ℕ) :=
  (A0^i * (g A0 S0 * k A0 S0 ^ j) * (A0^i)⁻¹).left 0

theorem concrete_membership (i j : ℕ) (e : probe i j = 1) : g a s ^ 5 ∈ Wi i := by
  have t0 : u a s 0 ∈ U a s := subset_closure (by simp)
  have t1 : u a s 1 ∈ U a s := subset_closure (by simp)
  have t2 : u a s 2 ∈ U a s := subset_closure (by simp)
  have t3 : u a s 3 ∈ U a s := subset_closure (by simp)
  have t4 : u a s 4 ∈ U a s := subset_closure (by simp)
  have hg : g a s ∈ U a s := by
    let V := U a s
    exact V.mul_mem (V.mul_mem (V.mul_mem (V.mul_mem t3 t2) (V.inv_mem t0)) t2) (V.inv_mem t4)
  have hk : k a s ∈ U a s := by
    let V := U a s
    exact V.mul_mem (V.mul_mem (V.mul_mem t1 t2) (V.inv_mem t3)) (V.inv_mem t4)
  have hu := rot_U i ((U a s).mul_mem hg ((U a s).pow_mem hk j))
  let w : U a s := ⟨_,hu⟩
  have hw : w ∈ pick.ker := by
    change (send (rot i (g a s * k a s^j))).left 0 = 1
    rw [rot,MulAut.conj_apply]
    simp only [g,k,map_mul send,map_inv send,map_pow send,send_a,send_u]
    exact e
  rw [kernel_eq] at hw
  change rot i (g a s ^ 5) ∈ fifths (K a s)
  rw [←mixed cover j,map_pow]
  exact subset_closure ⟨(w:S),hw,rfl⟩

theorem signed_common : g a s ^ 5 ∈ common := by
  apply four 2
  intro i hi
  fin_cases i
  · exact concrete_membership 0 1 (by decide +kernel)
  · exact concrete_membership 1 4 (by decide +kernel)
  · exact (hi rfl).elim
  · exact concrete_membership 3 0 (by decide +kernel)
  · exact concrete_membership 4 3 (by decide +kernel)

#print axioms verbal
#print axioms four
#print axioms signed_common
end Pentagon.Intersection
