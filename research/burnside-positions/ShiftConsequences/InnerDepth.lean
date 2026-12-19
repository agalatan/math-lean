-- codex-2f29. An ordinary witness at any depth, without a finite-table bound.
import InnerEscape
namespace Burnside5.Burnside.InnerMatches
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

def mark (m n : G) : ℕ → G
  | 0 => n
  | d+1 => cj m (mark m n d)

theorem at_depth (five : Five G) (m n : G) (d j k h : ℕ)
    (hk : k % 5 ≠ 0) (hh : h % 5 ≠ 0)
    (first : diff m (mark m n d) j h = 1)
    (second : diff m (mark m n d) (j+k) h = 1) :
    Finite (closure ({m,n} : Set G)) := by
  rw [diff,inv_mul_eq_one] at first second
  have fin := finite_of_matches five m (mark m n d) j k h hk hh first second
  clear first second
  induction d with
  | zero => exact fin
  | succ d ih => exact ih ((Single.adjacent five m (mark m n d)).mp fin)

private theorem reach (m n : G) (d : ℕ) (e : n ∈ upperCentralSeries G d) :
    mark m n (d+1) = m := by
  induction d generalizing n with
  | zero =>
    rw [mem_bot.mp e]
    simp [mark,cj]
  | succ d ih =>
    let u := cm m n
    have hu : u ∈ upperCentralSeries G d := by
      have l := mem_upperCentralSeries_succ_iff.mp
        ((upperCentralSeries G (d+1)).inv_mem e) m⁻¹
      have r := (upperCentralSeries G d).inv_mem l
      simpa only [u,commutatorElement_def,inv_inv,mul_inv_rev,cm,cj,mul_assoc] using r
    have w (i : ℕ) : mark m n (i+2) = mark m u (i+1) := by
      induction i with
      | zero => simp only [mark,u,cm,cj]; group
      | succ i e => exact congrArg (cj m) e
    exact (w d).trans (ih u hu)

/-- Both directions are ordinary statements about the freely marked group.
There is no assumption identifying the largest finite quotient. -/
theorem witness (j k h : ℕ) (hk : k % 5 ≠ 0) (hh : h % 5 ≠ 0) :
    Finite Free.B ↔ ∃ d : ℕ, diff Free.x (mark Free.x Free.y d) j h = 1 ∧
                           diff Free.x (mark Free.x Free.y d) (j+k) h = 1 := by
  constructor
  · intro _
    have pg : IsPGroup 5 Free.B := fun i ↦ ⟨1,by rw [pow_one]; exact Free.five i⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨d,hd⟩ := pg.isNilpotent.nilpotent'
    refine ⟨d+1,?_⟩
    rw [reach Free.x Free.y d (by rw [hd]; exact mem_top _)]
    have e (i) : inner Free.x Free.x i = 1 := by
      unfold inner cm cj
      group
    simp only [diff,e,inv_one,mul_one,and_self]
  · rintro ⟨d,f,s⟩
    have fin := at_depth Free.five Free.x Free.y d j k h hk hh f s
    rw [Free.generated] at fin
    exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

#print axioms at_depth
#print axioms witness
end Burnside5.Burnside.InnerMatches
