-- codex-2f29, math-lean, research on the ordinary Burnside problem
import TwoPositions

/-!
# Five commutators in the finite residual

Any two distinct positions normally generate the residual internally at depth ≥ 6.
Equivalently, a nontrivial homomorphism on the residual can kill at most one position.

The reduction through `internal_of_mem` uses only the standard axioms. The last
specializations use the project's finite quotient rank certificate.
-/

namespace Burnside5.Burnside.TwoPositions
open Subgroup Residual

variable {G : Type*} [Group G] {a t : G}

/-- Use negative exponents in the conjugator to match the row of a indexed by +i. -/
def entry (a t : G) (n : ℕ) (i : Fin 5) : G :=
  let b := cj a t
  let d := Engel.seq (cj b t) b n
  cm a (cj d (b ^ i.val)⁻¹)

theorem quotient_pair (h : Five G) (gen : closure ({a, t} : Set G) = ⊤)
    (n : ℕ) {i j : Fin 5} (ne : i ≠ j) :
    Finite (G ⧸ normalClosure ({entry a t n i, entry a t n j} : Set G)) := by
  let L := normalClosure ({entry a t n i, entry a t n j} : Set G)
  let q := QuotientGroup.mk' L
  have sur := QuotientGroup.mk'_surjective L
  have kill (r : Fin 5) (m : entry a t n r ∈ L) :
      let b := cj (q a) (q t)
      let d := Engel.seq (cj b (q t)) b n
      Commute (q a) (cj d (b ^ r.val)⁻¹) := by
    have e : q (entry a t n r) = 1 := (QuotientGroup.eq_one_iff _).mpr m
    have eq : entry (q a) (q t) n r = 1 := by
      simpa only [entry, cm, cj, map_inv, map_mul, map_pow, Engel.naturality] using e
    exact (cm_eq_one_iff.mp eq).symm
  have f := finite_of_two_engel (five_of_surjective h q sur) (q a) (q t) n
    (i := i.val) (j := j.val) (by omega)
    (kill i (subset_normalClosure (by simp))) (kill j (subset_normalClosure (by simp)))
  rw [generated_of_surjective gen q sur] at f
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

theorem internal_of_mem [(K G).FiniteIndex] (h : Five G)
    (gen : closure ({a, t} : Set G) = ⊤) (n : ℕ)
    (mem : ∀ i, entry a t n i ∈ K G) {i j : Fin 5} (ne : i ≠ j) :
    normalClosure ({⟨entry a t n i, mem i⟩, ⟨entry a t n j, mem j⟩} : Set (K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_, gen, by simp⟩
  apply (JI.ambient_iff_internal h _).mp
  simpa only [Set.image_insert_eq, Set.image_singleton, Subgroup.subtype_apply] using
    quotient_pair h gen n ne

/-- Membership and finite index are separated so that the structural implication
can be used with any independent proof of those hypotheses. -/
theorem sparse_of_mem [(K G).FiniteIndex] (h : Five G)
    (gen : closure ({a, t} : Set G) = ⊤) (n : ℕ)
    (mem : ∀ i, entry a t n i ∈ K G) {D : Type*} [Group D] (f : K G →* D)
    (nontriv : ∃ k, f k ≠ 1) :
    {i : Fin 5 | f ⟨entry a t n i, mem i⟩ = 1}.Subsingleton := by
  intro i hi j hj
  by_contra ne
  have sub : ({⟨entry a t n i, mem i⟩, ⟨entry a t n j, mem j⟩} : Set (K G)) ⊆ f.ker :=
    Set.pair_subset_iff.mpr ⟨hi, hj⟩
  have le := normalClosure_le_normal sub
  rw [internal_of_mem h gen n mem ne] at le
  obtain ⟨k, hk⟩ := nontriv
  exact hk (le (mem_top k))

section Certificate

variable {H : Type} [Group H] {x y : H} {n : ℕ}

theorem mem_residual (h : Five H) (x y : H) (hn : 6 ≤ n) (i : Fin 5) :
    entry x y n i ∈ K H := by
  let b := cj x y
  let c := cj b y
  let d := Engel.seq c b n
  let z := cj d (b ^ i.val)⁻¹
  have hd : d ∈ K H := Engel.deep_mem h c b hn
  have norm : (K H).Normal := inferInstance
  have hz : z ∈ K H := norm.conj_mem' _ hd (b ^ i.val)⁻¹
  change cm x z ∈ K H
  rw [Triangle.cm_swap z x, cm]
  exact (K H).inv_mem ((K H).mul_mem ((K H).inv_mem hz) (norm.conj_mem' _ hz x))

/-- The two positions need not be adjacent, and the depth can be arbitrary from six on. -/
theorem ordinary (h : Five H) (gen : closure ({x, y} : Set H) = ⊤)
    (hn : 6 ≤ n) {i j : Fin 5} (ne : i ≠ j) :
    normalClosure ({entry x y n i, entry x y n j} : Set H) = K H := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient_pair h gen n ne)
  exact le_antisymm (normalClosure_le_normal (Set.pair_subset_iff.mpr
    ⟨mem_residual h x y hn i, mem_residual h x y hn j⟩)) (K_le _)

theorem internal (h : Five H) (gen : closure ({x, y} : Set H) = ⊤)
    (hn : 6 ≤ n) {i j : Fin 5} (ne : i ≠ j) :
    normalClosure ({⟨entry x y n i, mem_residual h x y hn i⟩,
      ⟨entry x y n j, mem_residual h x y hn j⟩} : Set (K H)) = ⊤ := by
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact internal_of_mem h gen n (mem_residual h x y hn) ne

/-- At least four of the five indexed commutators survive under every nontrivial
homomorphism on the finite residual. The count is over positions and allows repeated values. -/
theorem four_survive (h : Five H) (gen : closure ({x, y} : Set H) = ⊤)
    (hn : 6 ≤ n) {D : Type*} [Group D] (f : K H →* D) (nontriv : ∃ k, f k ≠ 1) :
    {i : Fin 5 | f ⟨entry x y n i, mem_residual h x y hn i⟩ = 1}.Subsingleton := by
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact sparse_of_mem h gen n (mem_residual h x y hn) f nontriv

/-- With the existing finite quotient certificate the depth can be fixed at six. -/
theorem sixth_table_iff : Finite Free.B ↔ ¬ Function.Injective (table 6) := by
  constructor
  · intro fin inj
    let b := cj Free.x Free.y
    let c := cj b Free.y
    have hz := Engel.six_of_finite Free.five c b
    have const (r) : table 6 r = Free.x := by
      change cj Free.x ((Engel.seq c b 6) ^ r.1.val * (cj (Engel.seq c b 6) b) ^ r.2.val) = _
      rw [hz]
      simp [cj]
    exact (by decide : ((0, 0) : Fin 5 × Fin 5) ≠ (1, 0))
      (inj ((const _).trans (const _).symm))
  · exact fun he ↦ free_iff.mpr ⟨6, by decide, he⟩

end Certificate

end Burnside5.Burnside.TwoPositions
