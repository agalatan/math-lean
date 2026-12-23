import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Comparing a binary transition with its base transition

codex-2f29.  The four spaces and the commutative square below are parameters.
In the intended application p,q are the two quotient maps between binary
homology spaces modulo reflection norms.  The source surjectivity, transfer
identity and coordinate readings on marked cycles are geometric inputs.
-/

namespace Wheel125.Transition

open LinearMap Module

abbrev K := ZMod 2

variable {V W B C : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- The gap is the dimension of the kernel of the later projection
on the image of the upstairs transition. -/
theorem projection_square [FiniteDimensional K W]
    (i : V →ₗ[K] W) (j : B →ₗ[K] C) (p : V →ₗ[K] B) (q : W →ₗ[K] C)
    (onto : Function.Surjective p) (comm : ∀ x, q (i x) = j (p x)) :
    finrank K (range i) = finrank K (range j) +
      finrank K ↥(range i ⊓ ker q) := by
  let f := q.comp (range i).subtype
  have im : range f = range j := by
    ext z
    constructor
    · rintro ⟨⟨w,⟨v,rfl⟩⟩,rfl⟩
      exact ⟨p v, (comm v).symm⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨v,rfl⟩ := onto b
      exact ⟨⟨i v,mem_range_self i v⟩, comm v⟩
  have k : (ker f).map (range i).subtype = range i ⊓ ker q := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hw,hq⟩
      exact ⟨⟨w,hw⟩,hq,rfl⟩
  rw [← k, Submodule.finrank_map_subtype_eq, ← im]
  exact f.finrank_range_add_finrank_ker.symm

/-- An injective later projection gives exact equality (including the identity
projection at a loss). -/
theorem equal_at_loss [FiniteDimensional K W]
    (i : V →ₗ[K] W) (j : B →ₗ[K] C) (p : V →ₗ[K] B) (q : W →ₗ[K] C)
    (onto : Function.Surjective p) (comm : ∀ x, q (i x) = j (p x))
    (inj : Function.Injective q) :
    finrank K (range i) = finrank K (range j) := by
  rw [projection_square i j p q onto comm, ker_eq_bot.mpr inj, inf_bot_eq, finrank_bot, add_zero]

private theorem twice (x : W) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun c : K ↦ c • x) (show (1 : K) + 1 = 0 by decide)

/-- Identify the projection kernel with the image of T−1. The transfer
identity is needed only on the upstairs image. -/
theorem moving_part (S : Submodule K W) (q : W →ₗ[K] C) (T : Module.End K W)
    (tr : C →ₗ[K] W) (stable : ∀ x ∈ S, T x ∈ S)
    (fixed : ∀ x ∈ S, q (T x) = q x)
    (norm : ∀ x ∈ S, tr (q x) = x + T x + T (T x) + T (T (T x)) + T (T (T (T x)))) :
    S ⊓ ker q = S.map (T - LinearMap.id) := by
  ext x
  constructor
  · rintro ⟨hx,hq⟩
    have e := (norm x hx).symm
    rw [mem_ker.mp hq, map_zero] at e
    refine ⟨T x + T (T (T x)), S.add_mem (stable x hx)
      (stable _ (stable _ (stable x hx))), ?_⟩
    change T (T x + T (T (T x))) - (T x + T (T (T x))) = x
    rw [map_add]
    calc
      _ = (x + T x + T (T x) + T (T (T x)) + T (T (T (T x)))) -
        (T x + T x) - (T (T (T x)) + T (T (T x))) - x := by abel
      _ = x := by
        rw [e, twice, twice, sub_zero, sub_zero, sub_eq_iff_eq_add, twice]
  · rintro ⟨y,hy,rfl⟩
    refine ⟨S.sub_mem (stable y hy) hy, mem_ker.mpr ?_⟩
    change q (T y - y) = 0
    rw [map_sub, fixed y hy, sub_self]

theorem rank_gap [FiniteDimensional K W]
    (i : V →ₗ[K] W) (j : B →ₗ[K] C) (p : V →ₗ[K] B) (q : W →ₗ[K] C)
    (onto : Function.Surjective p) (comm : ∀ x, q (i x) = j (p x))
    (T : Module.End K W) (tr : C →ₗ[K] W) (stable : ∀ x ∈ range i, T x ∈ range i)
    (fixed : ∀ x ∈ range i, q (T x) = q x)
    (norm : ∀ x ∈ range i,
      tr (q x) = x + T x + T (T x) + T (T (T x)) + T (T (T (T x)))) :
    finrank K (range i) = finrank K (range j) +
      finrank K ((range i).map (T - LinearMap.id)) := by
  rw [projection_square i j p q onto comm, moving_part _ q T tr stable fixed norm]


/-- Strict comparison is equivalent to movement on the old image. -/
theorem rank_strict_iff [FiniteDimensional K W]
    (i : V →ₗ[K] W) (j : B →ₗ[K] C) (p : V →ₗ[K] B) (q : W →ₗ[K] C)
    (onto : Function.Surjective p) (comm : ∀ x, q (i x) = j (p x))
    (T : Module.End K W) (tr : C →ₗ[K] W) (stable : ∀ x ∈ range i, T x ∈ range i)
    (fixed : ∀ x ∈ range i, q (T x) = q x)
    (norm : ∀ x ∈ range i,
      tr (q x) = x + T x + T (T x) + T (T (T x)) + T (T (T (T x)))) :
    finrank K (range j) < finrank K (range i) ↔ ∃ x ∈ range i, T x ≠ x := by
  rw [rank_gap i j p q onto comm T tr stable fixed norm, lt_add_iff_pos_right,
    Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  constructor
  · intro nonzero
    by_contra! h
    apply nonzero
    apply bot_unique
    rintro y ⟨x,hx,rfl⟩
    change T x - x = 0
    exact sub_eq_zero.mpr (h x hx)
  · rintro ⟨x,hx,ne⟩ eq
    have mem : T x - x ∈ (range i).map (T - LinearMap.id) := ⟨x,hx,rfl⟩
    rw [eq, Submodule.mem_bot] at mem
    exact ne (sub_eq_zero.mp mem)

/-- If D kills one family and is injective on the other, the separate
independence proofs combine. No orthogonality of the readings in the
opposite direction is assumed. -/
theorem joint {I J U : Type*} [Fintype I] [Fintype J] [AddCommGroup U] [Module K U]
    (D : W →ₗ[K] U) (x : I → W) (y : J → W)
    (ix : LinearIndependent K x) (iy : LinearIndependent K (D ∘ y))
    (kill : ∀ a, D (x a) = 0) : LinearIndependent K (Sum.elim x y) := by
  rw [Fintype.linearIndependent_iff] at ix iy ⊢
  intro f h
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have hy : ∀ b, f (.inr b) = 0 := by
    apply iy (fun b ↦ f (.inr b))
    have e := congrArg D h
    simpa [map_sum, kill, Function.comp_def] using e
  have hx : ∀ a, f (.inl a) = 0 := by
    apply ix (fun a ↦ f (.inl a))
    simpa [hy] using h
  exact Sum.rec hx hy

/-- Two families of independent differences give an additive lower bound
on the rank gap, using only the projection square and the stated readings. -/
theorem two_family_bound [FiniteDimensional K W]
    {I J U : Type*} [Fintype I] [Fintype J] [AddCommGroup U] [Module K U]
    (i : V →ₗ[K] W) (j : B →ₗ[K] C) (p : V →ₗ[K] B) (q : W →ₗ[K] C)
    (onto : Function.Surjective p) (comm : ∀ x, q (i x) = j (p x))
    (D : W →ₗ[K] U) (x : I → W) (y : J → W)
    (mx : ∀ a, x a ∈ range i ∧ q (x a) = 0)
    (my : ∀ b, y b ∈ range i ∧ q (y b) = 0)
    (ix : LinearIndependent K x) (iy : LinearIndependent K (D ∘ y))
    (kill : ∀ a, D (x a) = 0) :
    finrank K (range j) + (Fintype.card I + Fintype.card J) ≤ finrank K (range i) := by
  rw [projection_square i j p q onto comm]
  apply Nat.add_le_add_left
  let z := Sum.elim x y
  have bound : Submodule.span K (Set.range z) ≤ range i ⊓ ker q := by
    rw [Submodule.span_le]
    rintro w ⟨a,rfl⟩
    cases a with
    | inl a => exact ⟨(mx a).1,mem_ker.mpr (mx a).2⟩
    | inr b => exact ⟨(my b).1,mem_ker.mpr (my b).2⟩
  have e := Submodule.finrank_mono bound
  have independent : LinearIndependent K z := joint D x y ix iy kill
  rw [finrank_span_eq_card independent, Fintype.card_sum] at e
  exact e

/-- In a family of five-point fibers, the first four coordinate
readings recover the coefficients of the four differences to the last. -/
theorem fibre_differences {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → Fin 5 → W) (read : I → Fin 4 → W →ₗ[K] K)
    (delta : ∀ a k b l, read a k (v b l) = if (a,k.castSucc) = (b,l) then 1 else 0) :
    LinearIndependent K (fun t : I × Fin 4 ↦ v t.1 t.2.castSucc - v t.1 4) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  rintro ⟨a,k⟩
  have d (t : I × Fin 4) :
      read a k (v t.1 t.2.castSucc - v t.1 4) =
      if (a,k) = t then 1 else 0 := by
    rcases t with ⟨b,l⟩
    have ne : k.castSucc ≠ (4 : Fin 5) :=
      (show ∀ l : Fin 4, l.castSucc ≠ (4 : Fin 5) by decide) k
    simp [map_sub, delta, Prod.mk.injEq, ne]
  have e := congrArg (read a k) h
  simpa only [map_sum, map_smul, d, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_zero] using e

/-- The explicit lower bound in FourFifths §4. The inputs are lifts of
two lists of five-point fibers, not a rank assumption. The old positions v are
read after subtracting a common base (which may be a last position). The new
coordinates w are read after D, the binary norm map in the application. -/
theorem coordinate_gap [FiniteDimensional K W]
    {U : Type*} [AddCommGroup U] [Module K U] (b c : ℕ)
    (i : V →ₗ[K] W) (j : B →ₗ[K] C) (p : V →ₗ[K] B) (q : W →ₗ[K] C)
    (onto : Function.Surjective p) (comm : ∀ x, q (i x) = j (p x))
    (D : W →ₗ[K] U)
    (v : Fin b → Fin 5 → W) (w : Fin (4*c) → Fin 5 → W)
    (vin : ∀ a l, v a l ∈ range i) (win : ∀ a l, w a l ∈ range i)
    (vf : ∀ a l, q (v a l) = q (v a 4)) (wf : ∀ a l, q (w a l) = q (w a 4))
    (kill : ∀ a l, D (v a l) = 0)
    (rv : Fin b → Fin 4 → W →ₗ[K] K) (rw' : Fin (4*c) → Fin 4 → U →ₗ[K] K)
    (dv : ∀ a k t l, rv a k (v t l) = if (a,k.castSucc) = (t,l) then 1 else 0)
    (dw : ∀ a k t l, rw' a k (D (w t l)) = if (a,k.castSucc) = (t,l) then 1 else 0) :
    finrank K (range j) + (4*b + 16*c) ≤ finrank K (range i) := by
  let x (t : Fin b × Fin 4) := v t.1 t.2.castSucc - v t.1 4
  let y (t : Fin (4*c) × Fin 4) := w t.1 t.2.castSucc - w t.1 4
  have mx (t) : x t ∈ range i ∧ q (x t) = 0 := by
    refine ⟨(range i).sub_mem (vin _ _) (vin _ _), ?_⟩
    dsimp only [x]
    rw [map_sub, vf, sub_self]
  have my (t) : y t ∈ range i ∧ q (y t) = 0 := by
    refine ⟨(range i).sub_mem (win _ _) (win _ _), ?_⟩
    dsimp only [y]
    rw [map_sub, wf, sub_self]
  have ix : LinearIndependent K x := fibre_differences v rv dv
  have iy : LinearIndependent K (D ∘ y) := by
    simpa only [Function.comp_def, y, map_sub] using
      fibre_differences (fun t l ↦ D (w t l)) rw' dw
  have kx (t) : D (x t) = 0 := by simp [x, kill]
  have h := two_family_bound i j p q onto comm D x y mx my ix iy kx
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

end Wheel125.Transition

#print axioms Wheel125.Transition.projection_square
#print axioms Wheel125.Transition.equal_at_loss
#print axioms Wheel125.Transition.moving_part
#print axioms Wheel125.Transition.rank_gap
#print axioms Wheel125.Transition.two_family_bound
#print axioms Wheel125.Transition.fibre_differences
#print axioms Wheel125.Transition.coordinate_gap

#print axioms Wheel125.Transition.rank_strict_iff
