-- ResidualPairs.lean
import Collisions
open Burnside Subgroup
namespace Collisions
open Residual
variable {G : Type} [Group G]

def diff (t y : G) (i : ℕ) :=
  W (Engel.seq y t 3) t i * (W (Engel.seq y t 3) t (5-i))⁻¹

theorem at_zero (h : Five G) (t y : G) {i : ℕ} (hi : i=1 ∨ i=2) :
    diff t y i = 1 ↔ Finite (closure ({t,y} : Set G)) := by
  rw [diff, mul_inv_eq_one]
  constructor
  · intro H
    rw [Set.pair_comm, ← Engel.iterate h y t 3]
    rcases hi with rfl|rfl
    · exact finite_of_collision h _ _ (by decide : (1:Fin 5) ≠ 4) H
    · exact finite_of_collision h _ _ (by decide : (2:Fin 5) ≠ 3) H
  · intro f
    have Hc := (Short.commutator_iff h t y).mp f
    let u := Engel.seq y t 3
    have adj : Commute u (cj u t) := by
      change Commute u (u⁻¹ * cj u t) at Hc
      simpa using (Commute.refl u).mul_right Hc
    rcases hi with rfl|rfl
    · exact swap h _ _ adj
    · have E := isMulCommutative_iff.mp (Fibonacci.commuting_row h adj)
        (⟨cj u (t^3),subset_closure (by simp [Normalizer.f])⟩ : Normalizer.N t u)
        ⟨cj u (t^2),subset_closure (by simp [Normalizer.c])⟩
      have e : t^3=(t^2)⁻¹ := by rw [← mul_eq_one_iff_eq_inv,←pow_add]; exact h t
      have a : W u t 2 = cj u (t^3) * cj u (t^2) := by unfold W cj; rw [e]; group
      have b : W u t 3 = cj u (t^2) * cj u (t^3) := by unfold W cj; rw [e]; group
      exact a.trans ((congrArg Subtype.val E).trans b.symm)

theorem naturality {D : Type} [Group D] (q : G →* D) (t y : G) (i : ℕ) :
    q (diff t y i) = diff (q t) (q y) i := by
  simp only [diff,W,map_mul,map_inv,map_pow,Engel.naturality]

theorem finite_mod (h : Five G) {t y : G} (gen : closure ({t,y} : Set G) = ⊤)
    {i : ℕ} (hi : i=1 ∨ i=2) (N : Subgroup G) [N.Normal] :
    diff t y i ∈ N ↔ Finite (G ⧸ N) := by
  let q := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have eq : diff t y i ∈ N ↔ q (diff t y i) = 1 := (QuotientGroup.eq_one_iff _).symm
  rw [eq,naturality,at_zero (five_of_surjective h q sur) _ _ hi,
    generated_of_surjective gen q sur]
  exact ⟨fun _ => Finite.of_surjective (⊤ : Subgroup (G ⧸ N)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩), fun _ => inferInstance⟩

theorem in_residual (h : Five G) {t y : G} (gen : closure ({t,y} : Set G) = ⊤)
    {i : ℕ} (hi : i=1 ∨ i=2) : diff t y i ∈ K G := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  exact (finite_mod h gen hi N).mpr (finiteIndex_iff_finite_quotient.mp inferInstance)

theorem normal_generators (h : Five G) {t y : G} (gen : closure ({t,y} : Set G) = ⊤)
    {i : ℕ} (hi : i=1 ∨ i=2) :
    normalClosure ({diff t y i} : Set G) = K G ∧
    normalClosure ({⟨diff t y i,in_residual h gen hi⟩} : Set (K G)) = ⊤ := by
  have Q := (finite_mod h gen hi (normalClosure ({diff t y i} : Set G))).mp
      (subset_normalClosure (Set.mem_singleton _))
  have := finiteIndex_iff_finite_quotient.mpr Q
  refine ⟨le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr
    (in_residual h gen hi))) (K_le _),?_⟩
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp Q

#print axioms normal_generators
end Collisions
