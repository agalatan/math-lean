-- Burnside5/Core/SOSLW62.lean
import Burnside5.Core.HeisenbergCriteria

namespace Burnside5

/-! A direct Engel criterion for the exact LW62 campaign word. The implication
from a certificate uses no numerical sum-of-squares calculation. -/
namespace Burnside.SOSLW62
open Subgroup Engel J1TenCertificate J1TenCertificate.Letter

variable {G : Type*} [Group G] {x y : G}

/-- Literal input of the collapse job `fin_SOS_LW62`. -/
def target62 : Word :=
  [A, A, B, A, b, a, B, a, b, A, B, A, b, a, a, B, a, b, A, A, B, A, b, a,
   B, a, b, A, B, A, b, a, a, B, a, b, A, B, A, b, a, B, a, b, A, A, B, A,
   b, a, a, B, a, b, A, B, A, b, a, B, a, b]

theorem spelling : target62.length = 62 ∧
    target62.map encode =
      "AABAbaBabABAbaaBabAABAbaBabABAbaaBabABAbaBabAABAbaaBabABAbaBab".toList := by
  decide +kernel

/-- The left and right sides of an alternative linear equality search. -/
def lhs : Word := target62.take 31
def rhs : Word := ((target62.drop 31).map inverse).reverse

theorem split_spelling :
    lhs.map encode = "AABAbaBabABAbaaBabAABAbaBabABAb".toList ∧
    rhs.map encode = "BAbABabaBAbAABabaaBAbABabaBAbAA".toList := by
  decide +kernel

def conjWord : Word := [A, A, B, A, b, a, B, a, b, A, B, A, b, a, a, a]
private def qw : Word := [A, B, a, b, A, B, A, b, a, a]
private def dw : Word := [A] ++ qw ++ [a]

private theorem append_eval (x y : G) (s t : Word) :
    eval x y (s ++ t) = eval x y s * eval x y t := by simp [eval]

private theorem inverse_eval (x y : G) (s : Word) :
    eval x y (s.map inverse).reverse = (eval x y s)⁻¹ := by
  induction s with
  | nil => simp [eval]
  | cons l s ih =>
    rw [List.map_cons, List.reverse_cons, append_eval, ih, eval_cons, eval_cons, eval_nil,
      mul_one, mul_inv_rev]
    cases l <;> simp [inverse, val]

theorem halves_iff (x y : G) :
    eval x y target62 = 1 ↔ eval x y lhs = eval x y rhs := by
  rw [rhs, inverse_eval, ← mul_eq_one_iff_eq_inv, ← append_eval, lhs, List.take_append_drop]

/-- Free reduction alone gives this conjugacy, before imposing any fifth powers. -/
theorem expansion (x y : G) :
    let q := seq y x 2
    let d := cj q x
    cj (eval x y target62) (eval x y conjWord) = q * d ^ 2 * q ^ 2 * d * q ^ 2 * d ^ 2 := by
  have red : run ((conjWord.map inverse).reverse ++ target62 ++ conjWord) [] =
      run (qw ++ dw ++ dw ++ qw ++ qw ++ dw ++ qw ++ qw ++ dw ++ dw) [] := by
    decide +kernel
  have eq := congrArg (eval x y) red
  have hq : eval x y qw = seq y x 2 := by
    simp only [qw, eval_cons, eval_nil, val, seq, cm, cj]
    group
  have hd : eval x y dw = cj (seq y x 2) x := by
    simp only [dw, append_eval, hq, eval_cons, eval_nil, val, mul_one, cj]
  simp only [eval_run, eval_nil, mul_one, append_eval, inverse_eval, hq, hd] at eq
  simpa only [cj, pow_two, mul_assoc] using eq

private theorem inv_four (h : Five G) (u : G) : (u⁻¹) ^ 4 = u := by
  calc
    (u⁻¹) ^ 4 = (u⁻¹) ^ 5 * u := by group
    _ = u := by rw [h, one_mul]

private theorem cube_square (h : Five G) (u : G) : (u ^ 2) ^ 3 = u := by
  calc
    (u ^ 2) ^ 3 = u ^ 5 * u := by group
    _ = u := by rw [h, one_mul]

private theorem shifted (h : Five G) (q d : G) :
    let z := (q ^ 2)⁻¹ * d ^ 2
    z * seq (q ^ 2) z 2 * z⁻¹ = q * d ^ 2 * q ^ 2 * d * q ^ 2 * d ^ 2 := by
  let z := (q ^ 2)⁻¹ * d ^ 2
  calc
    z * seq (q ^ 2) z 2 * z⁻¹ =
        (q⁻¹) ^ 4 * d ^ 2 * q ^ 2 * (d⁻¹) ^ 4 * q ^ 2 * d ^ 2 := by
      simp only [z, seq, cm, cj]
      group
    _ = _ := by rw [inv_four h, inv_four h]

private theorem square_cm (q x : G) : cm (q ^ 2) x = (q ^ 2)⁻¹ * (cj q x) ^ 2 := by
  unfold cm cj
  simp only [pow_two]
  group

theorem engel_iff (h : Five G) (x y : G) :
    let U := (seq y x 2) ^ 2
    eval x y target62 = 1 ↔ seq U (cm U x) 2 = 1 := by
  let q := seq y x 2
  let z := cm (q ^ 2) x
  have hz : z = (q ^ 2)⁻¹ * (cj q x) ^ 2 := square_cm q x
  have e : cj (eval x y target62) (eval x y conjWord) = z * seq (q ^ 2) z 2 * z⁻¹ := by
    rw [hz]
    exact (expansion x y).trans (shifted h q (cj q x)).symm
  change eval x y target62 = 1 ↔ seq (q ^ 2) z 2 = 1
  unfold cj at e
  constructor
  · intro ht
    calc
      _ = z⁻¹ * (z * seq (q ^ 2) z 2 * z⁻¹) * z := by group
      _ = 1 := by rw [← e, ht]; group
  · intro hs
    let c := eval x y conjWord
    calc
      _ = c * (c⁻¹ * eval x y target62 * c) * c⁻¹ := by group
      _ = 1 := by unfold c; rw [e, hs]; group

private theorem same_pair (h : Five G) (q x : G) :
    closure ({q, x} : Set G) = closure ({q ^ 2, x} : Set G) := by
  apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
  · refine ⟨?_, subset_closure (by simp)⟩
    have hq : q ^ 2 ∈ closure ({q ^ 2, x} : Set G) := subset_closure (Set.mem_insert _ _)
    have hp := pow_mem hq 3
    rw [cube_square h] at hp
    exact hp
  · exact ⟨pow_mem (subset_closure (Set.mem_insert _ _)) 2, subset_closure (by simp)⟩

/-- Any terminating Engel sequence for the squared mark and its difference suffices. -/
theorem finite_of_shifted_zero (h : Five G) {q : G} {n : ℕ}
    (hz : seq (q ^ 2) (cm (q ^ 2) x) n = 1) :
    Finite (closure ({q, x} : Set G)) := by
  rw [same_pair h]
  apply (Single.adjacent h (q ^ 2) x).mp
  have he : closure ({cm (q ^ 2) x, q ^ 2} : Set G) =
      closure ({q ^ 2, cj (q ^ 2) x} : Set G) := Fibonacci.stage_succ (q ^ 2) x 0
  rw [← he, Set.pair_comm]
  exact Engel.finite_of_zero h hz

theorem finite_of_eval (h : Five G) (hz : eval x y target62 = 1) :
    Finite (closure ({x, y} : Set G)) := by
  rw [Set.pair_comm]
  apply (Engel.iterate h y x 2).mp
  exact finite_of_shifted_zero h ((engel_iff h x y).mp hz)

theorem free_finite_of_eval (hz : eval Free.x Free.y target62 = 1) : Finite Free.B := by
  have fin := finite_of_eval Free.five hz
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

/-- Interface for a future list of fifth powers reducing to the literal word. -/
theorem finite_of_cert {rs : List Word} (ok : reduce rs [] = target62) : Finite Free.B :=
  free_finite_of_eval ((cert Free.x Free.y ok).symm.trans
    (J1TenCertificate.trivial Free.x Free.y Free.five rs))

theorem finite_of_halves (he : eval Free.x Free.y lhs = eval Free.x Free.y rhs) :
    Finite Free.B :=
  free_finite_of_eval ((halves_iff _ _).mpr he)

private theorem map_eval {H : Type*} [Group H] (f : G →* H) (x y : G) (w : Word) :
    f (eval x y w) = eval (f x) (f y) w := by
  induction w with
  | nil => simp [eval_nil]
  | cons l w ih =>
    rw [eval_cons, map_mul, ih, eval_cons]
    cases l <;> simp [val]

open Residual

theorem quotient (h : Five G) (gen : closure ({x, y} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure ({eval x y target62} : Set G)) := by
  let L := normalClosure ({eval x y target62} : Set G)
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective L
  have hz : eval (f x) (f y) target62 = 1 := by
    rw [← map_eval]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := finite_of_eval (five_of_surjective h f sur) hz
  rw [generated_of_surjective gen f sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

/-- The two earlier Heisenberg tests force this squared Engel law algebraically. -/
theorem of_two_commutations (h : Five G) (q d : G)
    (hp : Commute (cm q d) (q * d)) (hm : Commute (cm q d) (q⁻¹ * d)) :
    seq (q ^ 2) ((q ^ 2)⁻¹ * d ^ 2) 2 = 1 := by
  have hq := (hp.mul_right hm.inv_right).pow_right 3
  rw [show q * d * (q⁻¹ * d)⁻¹ = q ^ 2 by rw [pow_two]; group, cube_square h] at hq
  have hd := hq.mul_right hm
  rw [mul_inv_cancel_left] at hd
  have hc : cm (q ^ 2) d = cm q d * cm q d := by
    rw [pow_two, Triangle.cm_mul_left, Triangle.cj_fix hq]
  have hc' : cm (q ^ 2) ((q ^ 2)⁻¹ * d ^ 2) = cm (q ^ 2) (d ^ 2) := by
    unfold cm cj
    group
  have hd' : Commute (cm (q ^ 2) d) d := by rw [hc]; exact hd.mul_left hd
  have ht := (hq.pow_right 2).inv_right.mul_right (hd.pow_right 2)
  have ht' := ht.mul_left ht
  change cm (cm (q ^ 2) ((q ^ 2)⁻¹ * d ^ 2)) ((q ^ 2)⁻¹ * d ^ 2) = 1
  apply Triangle.cm_one_iff.mpr
  rw [hc', pow_two d, Triangle.cm_mul_right, Triangle.cj_fix hd', hc, ← pow_two d]
  exact ht'.mul_left ht'

section Converse
open HeisenbergCriteria
variable {H : Type} [Group H] {u v : H}

/-- Only the converse uses the HWW computation via the two previous criteria. -/
theorem pair_iff (h : Five H) (x y : H) :
    Finite (closure ({x, y} : Set H)) ↔ eval x y target62 = 1 := by
  refine ⟨fun fin ↦ ?_, finite_of_eval h⟩
  have hp := Triangle.cm_one_iff.mp ((zero52_iff x y).mp ((pair52_iff h x y).mp fin))
  have hm := Triangle.cm_one_iff.mp ((zero58_iff x y).mp ((pair58_iff h x y).mp fin))
  apply (engel_iff h x y).mpr
  let q := seq y x 2
  change seq (q ^ 2) (cm (q ^ 2) x) 2 = 1
  rw [square_cm]
  exact of_two_commutations h q (cj q x) hp hm

theorem free_iff : Finite Free.B ↔ eval Free.x Free.y target62 = 1 :=
  ⟨fun _ ↦ (pair_iff Free.five _ _).mp inferInstance, free_finite_of_eval⟩

theorem free_iff_halves : Finite Free.B ↔ eval Free.x Free.y lhs = eval Free.x Free.y rhs :=
  free_iff.trans (halves_iff _ _)

theorem mem (h : Five H) (x y : H) : eval x y target62 ∈ K H := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have hf := five_of_surjective h f (QuotientGroup.mk'_surjective N)
  have e := (pair_iff hf (f x) (f y)).mp inferInstance
  rw [← map_eval] at e
  exact (QuotientGroup.eq_one_iff _).mp e

theorem ordinary (h : Five H) (gen : closure ({u, v} : Set H) = ⊤) :
    normalClosure ({eval u v target62} : Set H) = K H := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient h gen)
  exact le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr (mem h u v)))
    (K_le _)

theorem internal (h : Five H) (gen : closure ({u, v} : Set H) = ⊤) :
    normalClosure ({⟨eval u v target62, mem h u v⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_, gen, by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (quotient h gen)

end Converse
end Burnside.SOSLW62
end Burnside5
