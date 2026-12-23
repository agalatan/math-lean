import Criterion
/-!
The natural lift from the 46-letter neighbor. The hypotheses keep the
external finite-pair theorem, the finite table, Engel descent and the
known finiteness of the quotient by U explicit.
-/
namespace PC34
open Subgroup
variable {G : Type*} [Group G]

def rel (p d : G) :=
  p * d⁻¹ * p⁻¹ * d⁻¹ * p⁻¹ * d * p⁻¹ * d * p * d * p * d⁻¹

def near (a b : G) := rel (cm b a) (cm (cm b a) a)
def lift (a b : G) := cm (cm (near a b) (b^2)) b

theorem fixed_near {a b : G} (f : G →* G) (ha : f a = a) (hb : f b = a*b) :
    f (near a b) = near a b := by
  have fix : f (cm b a) = cm b a := by
    simp only [cm,map_mul,map_inv,ha,hb]
    group
  have fixd : f (cm (cm b a) a) = cm (cm b a) a := by
    unfold cm at *
    rw [map_mul,map_inv,fix,map_mul,map_mul,map_inv,ha,fix]
  simp only [near,rel,map_mul,map_inv,fix,fixd]

theorem natural_test {a b : G}
    (gen : closure ({a,b} : Set G) = ⊤)
    (five : ∀ g : G, g ^ 5 = 1)
    (shear : G →* G) (ha : shear a = a) (hb : shear b = a*b)
    (step : ∀ v t : G, Pair (cm v t) t → Pair v t)
    (partners : ∀ h x y : G, closure ({x,y} : Set G) = ⊤ →
      Pair h x → Pair h y → Finite (normalClosure ({h} : Set G)))
    (down : (normalClosure ({near a b} : Set G)).FiniteIndex)
    (table : Finite G → cm (lift a b) b = 1) :
    Finite G ↔ cm (lift a b) b = 1 := by
  refine ⟨table, fun eq ↦ ?_⟩
  have cyc : Pair (cm (lift a b) b) b := by
    rw [eq]
    have fb : Finite (zpowers b) :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, five b⟩).finite_zpowers
    have le : closure ({1,b} : Set G) ≤ zpowers b :=
      (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨one_mem _, mem_zpowers _⟩)
    exact Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp fb).subset le)
  have f1 : Pair (cm (near a b) (b^2)) b := step _ _ (step _ _ cyc)
  have power (w : G) : Pair w b ↔ Pair w (b^2) := by
    have he : closure ({w,b} : Set G) = closure ({w,b^2} : Set G) := by
      apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
      · refine ⟨subset_closure (Set.mem_insert _ _), ?_⟩
        have h := (closure ({w,b^2} : Set G)).pow_mem
          (show b^2 ∈ _ from subset_closure (by simp)) 3
        rwa [← pow_mul,show 2*3=5+1 by decide,pow_succ b 5,five,one_mul] at h
      · exact ⟨subset_closure (Set.mem_insert _ _),
          (closure ({w,b} : Set G)).pow_mem (subset_closure (by simp)) _⟩
    unfold Pair
    rw [he]
  have p := (power (near a b)).mpr (step _ _ ((power _).mp f1))
  have p' := pair_map p shear
  rw [fixed_near shear ha hb,hb] at p'
  have gen' : closure ({b,a*b} : Set G) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    have h : b ∈ closure ({b,a*b} : Set G) := subset_closure (by simp)
    have h' : a*b ∈ closure ({b,a*b} : Set G) := subset_closure (by simp)
    have hh := (closure ({b,a*b} : Set G)).mul_mem h' ((closure ({b,a*b} : Set G)).inv_mem h)
    exact ⟨by simpa using hh,h⟩
  exact (finite_iff_finite_and_finiteIndex _).mpr ⟨partners _ _ _ gen' p p',down⟩

#print axioms natural_test
end PC34
