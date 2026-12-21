-- codex-2f29
import Phase
import HWW

/-! A four-entry positive-definite criterion in the ordinary Burnside group.
The HWW part inherits the repository's native collector checks. -/
namespace StarPhase
open scoped ComplexOrder
open Matrix
noncomputable section

variable {G : Type*} [Group G]

/-- Left invariant kernel in the convention of right increments. -/
def gram (φ : G → ℂ) : Matrix G G ℂ := Matrix.of fun g h => φ (g⁻¹ * h)

/-- The normalized complex positive-definite functions on G. -/
def PD (φ : G → ℂ) : Prop := φ 1 = 1 ∧ (gram φ).PosSemidef

def LocalPD (φ : G → ℂ) : Prop := φ 1 = 1 ∧ Tri (gram φ)

theorem PD.localPD {φ : G → ℂ} (h : PD φ) : LocalPD φ :=
  ⟨h.1, fun t => h.2.submatrix t⟩

theorem LocalPD.left {φ : G → ℂ} (h : LocalPD φ) {x : G}
    (unit : star (φ x) * φ x = 1) (g : G) : φ (g * x) = φ g * φ x := by
  have one : ∀ i, gram φ i i = 1 := fun i => by simp [gram,h.1]
  have u : star (gram φ 1 x) * gram φ 1 x = 1 := by
    simpa only [gram, Matrix.of_apply, inv_one, one_mul] using unit
  simpa only [gram, Matrix.of_apply, inv_one, one_mul, inv_inv, mul_one]
    using propagate h.2 one 1 x g⁻¹ u

/-- Value-one constraints propagate to the entire generated subgroup. -/
theorem LocalPD.closure {φ : G → ℂ} (h : LocalPD φ) {s : Set G}
    (mark : ∀ x ∈ s, φ x = 1) {g : G} (hg : g ∈ Subgroup.closure s) : φ g = 1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact mark x hx
  | one => exact h.1
  | mul x y _ _ hx hy => rw [h.left (x := y) (by rw [hy, star_one, one_mul]) x, hx, hy, one_mul]
  | inv x _ hx =>
    have e : star (φ x) = φ x⁻¹ := by simpa [gram] using hermitian h.2 1 x
    rw [← e, hx, star_one]

/-- The coset kernel used when all the fixed phases are one. -/
def hit (S : Subgroup G) (x : G) : ℂ := by classical exact if x ∈ S then 1 else 0

theorem hit_pd (S : Subgroup G) : PD (hit S) := by
  classical
  refine ⟨by simp [hit], Blocks.psd ?_⟩
  constructor
  · intro i
    simp [gram, hit]
  · intro i j
    have e : j⁻¹ * i ∈ S ↔ i⁻¹ * j ∈ S := by simpa using S.inv_mem_iff (x := i⁻¹ * j)
    simp [gram, hit, e]
  · intro i j edge k
    have ij : i⁻¹ * j ∈ S := by
      by_contra bad
      exact edge (by simp [gram, hit, bad])
    have e : k⁻¹ * j ∈ S ↔ k⁻¹ * i ∈ S := by
      constructor
      · intro a
        simpa [mul_assoc] using S.mul_mem a (S.inv_mem ij)
      · intro a
        simpa [mul_assoc] using S.mul_mem a ij
    simp only [gram, Matrix.of_apply, hit, e, ij, ite_true, mul_one]

/-- Coset indicator supplies a full positive kernel with a zero at the target. -/
theorem escape_iff (s : Set G) (y : G) :
    y ∉ Subgroup.closure s ↔
      ∃ φ : G → ℂ, PD φ ∧ (∀ x ∈ s, φ x = 1) ∧ φ y = 0 := by
  constructor
  · intro h
    exact ⟨hit (Subgroup.closure s), hit_pd _, fun x hx => by
      unfold hit; exact ite_eq_left (Subgroup.subset_closure hx), by simp [hit, h]⟩
  · rintro ⟨φ,h,p,e⟩ hy
    exact zero_ne_one (e.symm.trans (h.localPD.closure p hy))

theorem local_escape_iff (s : Set G) (y : G) :
    y ∉ Subgroup.closure s ↔
      ∃ φ : G → ℂ, LocalPD φ ∧ (∀ x ∈ s, φ x = 1) ∧ φ y ≠ 1 := by
  constructor
  · intro h
    obtain ⟨φ,hφ,p,e⟩ := (escape_iff s y).mp h
    exact ⟨φ,hφ.localPD,p,by rw [e]; exact zero_ne_one⟩
  · rintro ⟨φ,h,p,e⟩ hy
    exact e (h.closure p hy)

open Star

/-- The three middle Star marks. -/
def marks : Set Star.B := {π (v 1), π (v 2), π (v 3)}

def target : Star.B := orbit (π (v 0)) (π (v 3))

theorem finite_mem (fin : Finite Star.B) : target ∈ Subgroup.closure marks := by
  have e := finite_comparison fin
  simp only [test, orbit, rhs, map_mul, map_inv, mul_inv_eq_one] at e
  have hb : π (v 1) ∈ Subgroup.closure marks := Subgroup.subset_closure (by simp [marks])
  have hc : π (v 2) ∈ Subgroup.closure marks := Subgroup.subset_closure (by simp [marks])
  have hd : π (v 3) ∈ Subgroup.closure marks := Subgroup.subset_closure (by simp [marks])
  unfold target orbit
  rw [e]
  repeat' first | assumption | apply Subgroup.mul_mem | apply Subgroup.inv_mem

/-- Four entries suffice. No character, trace or finite rank assumption. -/
theorem infinite_of_four {φ : Star.B → ℂ} (h : LocalPD φ)
    (b : φ (π (v 1)) = 1) (c : φ (π (v 2)) = 1) (d : φ (π (v 3)) = 1)
    (t : φ target ≠ 1) : Infinite Star.B := by
  apply not_finite_iff_infinite.mp
  intro fin
  apply t
  apply h.closure _ (finite_mem fin)
  intro x hx
  simp only [marks, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- The nonmembership test itself is enough for infinitude. -/
theorem infinite_of_escape (avoid : target ∉ Subgroup.closure marks) : Infinite Star.B :=
  not_finite_iff_infinite.mp fun fin => avoid (finite_mem fin)

/-- The only open input of this reduction is separation at all lengths. -/
theorem infinite_of_all_words
    (avoid : ∀ l : List Star.B, (∀ g ∈ l, g ∈ marks ∨ g⁻¹ ∈ marks) → l.prod ≠ target) :
    Infinite Star.B := by
  apply infinite_of_escape
  intro h
  have spell (g : Star.B) (hg : g ∈ Subgroup.closure marks) :
      ∃ l : List Star.B, (∀ x ∈ l, x ∈ marks ∨ x⁻¹ ∈ marks) ∧ l.prod = g := by
    induction hg using Subgroup.closure_induction with
    | mem g hm => exact ⟨[g], by simpa using Or.inl (b := g⁻¹ ∈ marks) hm, by simp⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨l,hl,rfl⟩ := hx
      obtain ⟨r,hr,rfl⟩ := hy
      refine ⟨l ++ r, fun z hz => ?_, by simp⟩
      exact (List.mem_append.mp hz).elim (hl z) (hr z)
    | inv x _ hx =>
      obtain ⟨l,hl,rfl⟩ := hx
      refine ⟨(l.map Inv.inv).reverse, ?_, by simp [List.prod_reverse_noncomm]⟩
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
      simpa using (hl a ha).symm
  obtain ⟨l,hl,e⟩ := spell target h
  exact avoid l hl e

#print axioms StarPhase.infinite_of_all_words
#print axioms StarPhase.round_psd
#print axioms StarPhase.escape_iff
#print axioms StarPhase.local_escape_iff
#print axioms StarPhase.infinite_of_four

end
end StarPhase
