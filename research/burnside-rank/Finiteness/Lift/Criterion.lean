import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Data.ZMod.QuotientGroup

/-! Conditional PC criterion. Partner closure and Engel descent are explicit inputs.
The finite projection is separate from the ordinary-group argument. -/
namespace PC34
open Subgroup
variable {G : Type*} [Group G]

def cm (v t : G) := v⁻¹ * (t⁻¹ * v * t)
def u (a b : G) := cm (cm (cm b a) b) b
def T (a b : G) := cm (cm (cm (cm (u a b) a) a) a) a
def Pair (v t : G) : Prop := Finite (closure ({v,t} : Set G))

theorem pair_map {v t : G} (h : Pair v t) (f : G →* G) :
    Pair (f v) (f t) := by
  have hf : ((closure ({v,t} : Set G) : Set G)).Finite := h
  have im := hf.image f
  rw [← Subgroup.coe_map, MonoidHom.map_closure, Set.image_pair] at im
  exact im

theorem finite_of_pair {a b : G}
    (gen : closure ({a,b} : Set G) = ⊤)
    (shear : G →* G) (ha : shear a = b * a) (hb : shear b = b)
    (step : ∀ v t : G, Pair (cm v t) t → Pair v t)
    (join : ∀ v r s : G, Pair v r → Pair v s → Pair v (s * r⁻¹))
    (h : Pair (T a b) a) : Finite G := by
  have ua : Pair (u a b) a := step _ _ (step _ _ (step _ _ (step _ _ h)))
  have ub := pair_map ua shear
  have fix : shear (u a b) = u a b := by
    simp only [u, cm, map_mul, map_inv, ha, hb]
    group
  rw [fix,ha] at ub
  have p := join _ _ _ ua ub
  rw [mul_inv_cancel_right] at p
  have q : Pair (cm b a) b := step _ _ (step _ _ p)
  have he : closure ({cm b a,b} : Set G) = closure ({cm a b,b} : Set G) := by
    have swap : cm b a = (cm a b)⁻¹ := by unfold cm; group
    rw [swap]
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · exact ⟨(closure ({cm a b,b} : Set G)).inv_mem (subset_closure (by simp)),
        subset_closure (by simp)⟩
    · refine ⟨?_, subset_closure (by simp)⟩
      change cm a b ∈ closure ({(cm a b)⁻¹,b} : Set G)
      simpa only [inv_inv] using (closure ({(cm a b)⁻¹,b} : Set G)).inv_mem
        (show (cm a b)⁻¹ ∈ _ from subset_closure (by simp))
  unfold Pair at q
  rw [he] at q
  have hf := step a b q
  unfold Pair at hf
  rw [gen] at hf
  exact Finite.of_surjective (⊤ : Subgroup G).subtype fun z ↦ ⟨⟨z,mem_top z⟩,rfl⟩

theorem test_iff {a b : G}
    (gen : closure ({a,b} : Set G) = ⊤)
    (five : ∀ g : G, g ^ 5 = 1)
    (shear : G →* G) (ha : shear a = b * a) (hb : shear b = b)
    (step : ∀ v t : G, Pair (cm v t) t → Pair v t)
    (join : ∀ v r s : G, Pair v r → Pair v s → Pair v (s * r⁻¹))
    (z : G) (row16 : Finite G → T a b = z^2)
    (row34 : Finite G → cm z a = 1) :
    Finite G ↔ cm (T a b) a = 1 := by
  constructor
  · intro hf
    have hc : a⁻¹ * z * a = z := by
      have hh := congrArg (z * ·) (row34 hf)
      simpa only [cm, mul_inv_cancel_left,mul_one] using hh
    rw [row16 hf, cm, show a⁻¹ * z^2 * a = z^2 from
      calc a⁻¹ * z^2 * a = (a⁻¹ * z * a)^2 := by rw [pow_two,pow_two]; group
           _ = z^2 := by rw [hc]]
    exact inv_mul_cancel _
  · intro eq
    apply finite_of_pair gen shear ha hb step join
    apply step
    rw [eq]
    have fa : Finite (zpowers a) :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, five a⟩).finite_zpowers
    have le : closure ({1,a} : Set G) ≤ zpowers a :=
      (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨one_mem _, mem_zpowers _⟩)
    exact Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp fa).subset le)

/-- Start at the trivial tail. Each step adds one cyclic generator.
Only the two original actor memberships are required. -/
theorem tail_finite {a b : G}
    (gen : closure ({a,b} : Set G) = ⊤)
    (five : ∀ g : G, g ^ 5 = 1)
    (n : ℕ) (H : ℕ → Subgroup G) (v : ℕ → G)
    (base : H 0 = ⊥) (last : H n = ⊤)
    (add : ∀ i < n, H (i+1) = zpowers (v i) ⊔ H i)
    (rows : ∀ i < n, ∀ t ∈ ({a,b} : Set G), cm (v i) t ∈ H i) :
    Finite G := by
  have aux : ∀ j ≤ n, Finite (H j) ∧ (H j).Normal := by
    intro j hj
    induction j with
    | zero => rw [base]; exact ⟨inferInstance,inferInstance⟩
    | succ i ih =>
      have hi : i < n := hj
      obtain ⟨hf,hn⟩ := ih (by omega)
      let S := zpowers (v i) ⊔ H i
      have hv : Finite (zpowers (v i)) :=
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, five _⟩).finite_zpowers
      have hs : Finite S := by
        apply Set.finite_coe_iff.mpr
        apply ((Set.finite_coe_iff.mp hv).image2 (· * ·) (Set.finite_coe_iff.mp hf)).subset
        intro x hx
        exact Set.mem_image2.mpr (mem_sup_of_normal_right.mp hx)
      rw [add i hi]
      refine ⟨hs,normalizer_eq_top_iff.mp ?_⟩
      apply top_unique
      rw [← gen]
      apply (closure_le _).mpr
      intro t ht
      have hh : t⁻¹ * v i * t ∈ S := by
        have h : v i * cm (v i) t ∈ S :=
          mul_mem_sup (mem_zpowers _) (rows _ hi _ ht)
        simpa only [cm, mul_inv_cancel_left] using h
      have push : ∀ x ∈ S, t⁻¹ * x * t ∈ S := by
        intro x hx
        obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_right.mp hx
        obtain ⟨m,rfl⟩ := hy
        have h1 := S.zpow_mem hh m
        rw [show t⁻¹ * v i * t = t⁻¹ * v i * (t⁻¹)⁻¹ by rw [inv_inv],conj_zpow,inv_inv] at h1
        have h2 : t⁻¹ * z * t ∈ S := mem_sup_right (hn.conj_mem' z hz t)
        convert S.mul_mem h1 h2 using 1
        group
      refine mem_normalizer_iff''.mpr (fun x ↦ ⟨push x, fun hx ↦ ?_⟩)
      have h := push _ (push _ (push _ (push _ hx)))
      have eq : t⁻¹ * (t⁻¹ * (t⁻¹ * (t⁻¹ * (t⁻¹ * x * t) * t) * t) * t) * t =
          (t^5)⁻¹ * x * t^5 := by simp only [pow_succ, pow_zero, one_mul]; group
      rw [eq,five,inv_one,one_mul,mul_one] at h
      exact h
  have hf := (aux n le_rfl).1
  rw [last] at hf
  exact Finite.of_surjective (⊤ : Subgroup G).subtype fun z ↦ ⟨⟨z,mem_top z⟩,rfl⟩

#print axioms test_iff
#print axioms tail_finite
end PC34
