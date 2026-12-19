-- group-betti/GroupBetti/OverlapBlocks.lean
import GroupBetti.Overlap

/-! # What remains random in a forbidden intersection
On each fixed choice of hit and witness indices we identify a block whose product
is determined by the outside steps or conjugates one fixed nonidentity element to
another. This part is independent of the path law. -/

namespace GroupBetti.MW.Overlap
variable {G : Type*} [Group G]

theorem seg_mul (P : ℕ → G) (a b c : ℕ) :
    seg P a b * seg P b c = seg P a c := by unfold seg; group

theorem seg_inv (P : ℕ → G) (a b : ℕ) :
    (seg P a b)⁻¹ = seg P b a := by unfold seg; group

theorem seg_split (P : ℕ → G) (a b i j : ℕ) :
    seg P i j = seg P i a * seg P a b * seg P b j := by rw [seg_mul, seg_mul]

/-- Equality of exterior increments to the left and right of a block. -/
def Out (u v : ℕ) (P Q : ℕ → G) : Prop :=
  ∀ i j, (i ≤ u ∧ j ≤ u) ∨ (v ≤ i ∧ v ≤ j) → seg P i j = seg Q i j

theorem Out.refl (u v : ℕ) (P : ℕ → G) : Out u v P P :=
  fun _ _ _ => rfl

theorem Out.symm {u v : ℕ} {P Q : ℕ → G} (h : Out u v P Q) : Out u v Q P :=
  fun i j hij => (h i j hij).symm

theorem Out.trans {u v : ℕ} {P Q R : ℕ → G}
    (h : Out u v P Q) (h' : Out u v Q R) : Out u v P R :=
  fun i j hij => (h i j hij).trans (h' i j hij)

theorem Out.middle {P Q : ℕ → G} {u v j k : ℕ}
    (h : Out u v P Q) (hj : j ≤ u) (hk : v ≤ k) (e : seg P j k = seg Q j k) :
    seg P u v = seg Q u v := by
  rw [seg_split P u v j k, seg_split Q u v j k,
      h j u (Or.inl ⟨hj,le_rfl⟩), h v k (Or.inr ⟨le_rfl,hk⟩)] at e
  exact mul_left_cancel (mul_right_cancel e)

theorem BadPair.eqn {P : ℕ → G} {y a b : G} {t B j k i l : ℕ} {len : G → ℕ}
    (h : BadPair P y t B len j k i l a b) :
    seg P j k = y * a⁻¹ * seg P i l * b * y⁻¹ := by
  have eq := congrArg (fun x => (P j)⁻¹ * x * P l * b * y⁻¹) h.2.1
  dsimp [shift] at eq
  unfold seg
  group at eq ⊢
  exact eq.symm

theorem BadPair.block {P Q : ℕ → G} {y a b : G} {t B j k i l u v : ℕ} {len : G → ℕ}
    (hP : BadPair P y t B len j k i l a b) (hQ : BadPair Q y t B len j k i l a b)
    (h : Out u v P Q)
    (unmatched :
      (j ≤ u ∧ v ≤ k ∧ ((i ≤ u ∧ l ≤ u) ∨ (v ≤ i ∧ v ≤ l))) ∨
      (((i ≤ u ∧ v ≤ l) ∨ (l ≤ u ∧ v ≤ i)) ∧ ((j ≤ u ∧ k ≤ u) ∨ (v ≤ j ∧ v ≤ k)))) :
    seg P u v = seg Q u v := by
  rcases unmatched with ⟨hju,hvk,ext⟩ | ⟨hor,ext⟩
  · apply h.middle hju hvk
    rw [hP.eqn, hQ.eqn, h i l ext]
  · have eq := h j k ext
    rw [hP.eqn,hQ.eqn] at eq
    have e : seg P i l = seg Q i l := mul_left_cancel (mul_right_cancel (mul_right_cancel eq))
    rcases hor with ⟨hi,hl⟩ | ⟨hl,hi⟩
    · exact h.middle hi hl e
    · exact h.middle hl hi (by rw [← seg_inv, ← seg_inv Q, e])

def shoulder (P : ℕ → G) (u j i : ℕ) (y a : G) : G :=
  seg P u j * y * a⁻¹ * seg P i u

theorem shoulder_eq (P : ℕ → G) (u j i : ℕ) (y a : G) :
    shoulder P u j i y a = (P u)⁻¹ * shift P y j i a * P u := by
  unfold shoulder shift seg
  group

theorem BadPair.aligned {P : ℕ → G} {y a b : G} {t B j k i l : ℕ} {len : G → ℕ}
    (h : BadPair P y t B len j k i l a b) (u v : ℕ) :
    seg P u v * shoulder P v k l y b * (seg P u v)⁻¹ = shoulder P u j i y a := by
  rw [shoulder_eq, shoulder_eq, h.2.1]
  unfold seg
  group

theorem Out.shoulders {P Q : ℕ → G} {u v j k i l : ℕ} (y a b : G)
    (h : Out u v P Q) (hj : j ≤ u) (hi : i ≤ u) (hk : v ≤ k) (hl : v ≤ l) :
    shoulder P u j i y a = shoulder Q u j i y a ∧
    shoulder P v k l y b = shoulder Q v k l y b := by
  unfold shoulder
  rw [h u j (Or.inl ⟨le_rfl,hj⟩),h i u (Or.inl ⟨hi,le_rfl⟩),
      h v k (Or.inr ⟨le_rfl,hk⟩),h l v (Or.inr ⟨hl,le_rfl⟩)]
  exact ⟨rfl,rfl⟩

theorem BadPair.ne_one {P : ℕ → G} {y a b : G} {t B j k i l : ℕ} {len : G → ℕ}
    (h : BadPair P y t B len j k i l a b) (v : ℕ) :
    shoulder P v k l y b ≠ 1 := by
  rw [shoulder_eq]
  intro e
  apply h.2.2.1
  have e' := congrArg (fun x => P v * x * (P v)⁻¹) e
  group at e'
  exact e'

theorem BadPair.short {P : ℕ → G} {y a b : G} {t B j k i l : ℕ} {len : G → ℕ}
    (h : BadPair P y t B len j k i l a b) (v n : ℕ)
    (hc : ∀ x, len ((P v)⁻¹ * x * P v) ≤ len x + 2*n) :
    len (shoulder P v k l y b) ≤ B + 2*n := by
  rw [shoulder_eq]
  exact (hc _).trans (Nat.add_le_add_right h.2.2.2.1 _)

/-- Classify distant index configurations using a block of length at least t. -/
theorem classify {t j k i l n : ℕ} (ht : 1 ≤ t) (hjk : j + 4*t < k)
    (hrev : ¬ (i < k + t ∧ k < i + t)) (hk : k ≤ n) (hi : i ≤ n) (hl : l ≤ n) :
    ∃ u v, u+t ≤ v ∧ v ≤ n ∧
      (((j ≤ u ∧ v ≤ k ∧ ((i ≤ u ∧ l ≤ u) ∨ (v ≤ i ∧ v ≤ l))) ∨
        (((i ≤ u ∧ v ≤ l) ∨ (l ≤ u ∧ v ≤ i)) ∧ ((j ≤ u ∧ k ≤ u) ∨ (v ≤ j ∧ v ≤ k)))) ∨
       (j ≤ u ∧ i ≤ u ∧ v ≤ k ∧ v ≤ l)) := by
  by_cases h₁ : j+t ≤ min i l
  · exact ⟨j,j+t,le_rfl,by omega,Or.inl (Or.inl ⟨le_rfl,by omega, Or.inr (by omega)⟩)⟩
  by_cases h₂ : max i l + t ≤ k
  · exact ⟨k-t,k,by omega,hk,Or.inl (Or.inl ⟨by omega,le_rfl, Or.inl (by omega)⟩)⟩
  by_cases h₃ : min i l + t ≤ j
  · refine ⟨min i l,j,h₃,by omega,Or.inl (Or.inr ⟨?_, Or.inr ⟨le_rfl,by omega⟩⟩)⟩
    omega
  by_cases h₄ : k+t ≤ max i l
  · refine ⟨k,max i l,h₄,by omega,Or.inl (Or.inr ⟨?_, Or.inl ⟨by omega,le_rfl⟩⟩)⟩
    omega
  exact ⟨max j i,min k l,by omega,by omega,Or.inr (by omega)⟩

end GroupBetti.MW.Overlap
