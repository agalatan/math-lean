-- codex-2f29. Cosets for the residual Engel word, and the original quadratic test.
import Products
namespace Burnside5.Burnside.Cube
open Free Subgroup OneUnit
open scoped UniversalTrace
open CubeBase (A f)
open UniversalTrace (Small universal_scalar)
noncomputable section

def coset (a t : B) (p : Fin 5 × Fin 5) : Set B :=
  {z | ∃ n : ℕ, z = a^n*t*a^p.1.val*t*a^p.2.val}

private theorem residue (a : B) (i : ℕ) : a^i = a^(i%5) := by
  conv => lhs; arg 2; rw [← Nat.mod_add_div i 5]
  rw [pow_add,pow_mul,five,one_pow,mul_one]

theorem separated (a t : B) (hi : ¬Small a t) (p q : Fin 5 × Fin 5) (ne : p ≠ q) :
    Disjoint (coset a t p) (coset a t q) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,rfl⟩ ⟨j,h⟩
  rw [residue _ i,residue _ j] at h
  have v := no_collision a t hi ⟨j%5,Nat.mod_lt _ (by decide)⟩ q.1 q.2
    ⟨i%5,Nat.mod_lt _ (by decide)⟩ p.1 p.2 h
  exact ne (Prod.ext v.2.1 v.2.2)

def H := Engel.seq x y 6
def J := cj H y

theorem infinite_H (hi : ¬Finite B) : ¬Small H y := by
  intro sm
  apply hi
  have fin := (Engel.iterate five x y 6).mp sm
  rw [generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup B).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem infinite_HJ (hi : ¬Finite B) : ¬Small H J :=
  fun h => infinite_H hi ((Single.adjacent five H y).mp h)

theorem cosets_suffice (p q : Fin 5 × Fin 5) (ne : p ≠ q)
    (h : ¬Disjoint (coset H J p) (coset H J q)) : Finite B := by
  by_contra hi
  exact h (separated H J (infinite_HJ hi) p q ne)

theorem ordinary_cosets (p q : Fin 5 × Fin 5) (ne : p ≠ q) :
    Finite B ↔ ¬Disjoint (coset H J p) (coset H J q) := by
  refine ⟨fun h d => ?_,cosets_suffice p q ne⟩
  have v : H = 1 := Engel.free_finite_iff.mp h
  have w : J = 1 := by simp [J,cj,v]
  have at_one (i : Fin 5 × Fin 5) : (1:B) ∈ coset H J i :=
    ⟨0,by simp [v,w]⟩
  exact Set.disjoint_left.mp d (at_one p) (at_one q)

def moment : ZMod 5 := (bump H y * f H * bump H y * f H^2).coeff 1

theorem infinite_moment (hi : ¬Finite B) : moment = 1 :=
  universal_scalar H y (infinite_H hi)

theorem moment_suffices (h : moment = 0) : Finite B := by
  by_contra hi
  exact (by decide : (1:ZMod 5) ≠ 0) ((infinite_moment hi).symm.trans h)

theorem ordinary_moment : Finite B ↔ moment = 0 := by
  refine ⟨fun h => ?_,moment_suffices⟩
  have v : H = 1 := Engel.free_finite_iff.mp h
  have z : bump H y = 0 := by
    rw [bump,v,map_one,mul_one]
    have t : (f y-1)*norm y = f y^5-1 := by unfold norm;noncomm_ring
    rw [t,← map_pow,five,map_one,sub_self]
  rw [moment,z,zero_mul,zero_mul,zero_mul,MonoidAlgebra.coeff_zero,Finsupp.zero_apply]

#print axioms separated
#print axioms infinite_H
#print axioms infinite_HJ
#print axioms cosets_suffice
#print axioms ordinary_cosets
#print axioms infinite_moment
#print axioms moment_suffices
#print axioms ordinary_moment
end
end Burnside5.Burnside.Cube
