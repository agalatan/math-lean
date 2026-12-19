-- Burnside5/Core/FibonacciJI.lean
import Burnside5.Core.Fibonacci
import Burnside5.Core.JIBijection
import Burnside5.Core.JustInfinite

namespace Burnside5

/-!
The obstruction can be taken to be a just-infinite quotient, after
changing the generating pair to the last infinite stage. The resulting
quotient is not claimed to be a quotient of the original marked group.
-/
namespace Burnside.Fibonacci
open Subgroup Residual
variable {G : Type*} [Group G] {P : Type*} [Group P] {R : Type*} [Group R]

theorem map_pair (f : G →* P) (x y : G) (n : ℕ) :
    pair (f x) (f y) n = (f (pair x y n).1, f (pair x y n).2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pair,ih,cm,cj,map_inv,map_mul]

theorem map_a5 (f : G →* P) (x y : G) :
    f (a5 x y) = a5 (f x) (f y) := by
  rw [a5,a5,map_pair]

theorem finite_factor (A : Subgroup G) (f : G →* P) (q : G →* R)
    (le : f.ker ≤ q.ker) (hf : Finite (A.map f)) : Finite (A.map q) := by
  classical
  have reps (z : A.map f) : ∃ a : G, a ∈ A ∧ f a = z.val := mem_map.mp z.property
  choose r hr eq using reps
  apply Finite.of_surjective
    (fun z : A.map f => (⟨q (r z),mem_map_of_mem q (hr z)⟩ : A.map q))
  intro u
  obtain ⟨a,ha,ea⟩ := mem_map.mp u.property
  let z : A.map f := ⟨f a,mem_map_of_mem f ha⟩
  refine ⟨z,Subtype.ext ?_⟩
  change q (r z) = u.val
  rw [←ea,←inv_mul_eq_one,←map_inv,←map_mul]
  apply MonoidHom.mem_ker.mp
  apply le
  apply MonoidHom.mem_ker.mpr
  rw [map_mul,map_inv,eq]
  exact inv_mul_cancel _

/-- Finite adjacency survives passage to a just-infinite quotient. Its
noncommutativity follows from infinitude of the new ambient group. -/
theorem just_infinite_pair {a b : G} (h : Five G)
    (ii : ¬Finite (closure ({a,b} : Set G)))
    (ff : Finite (closure ({a,cj a b} : Set G))) :
    ∃ D : Subgroup Free.B, ∃ _ : D.Normal, JI.Kernel D ∧
      let q := QuotientGroup.mk' D
      let S := closure ({q Free.x,cj (q Free.x) (q Free.y)} : Set (Free.B ⧸ D))
      Finite S ∧ ¬ IsMulCommutative S := by
  let f := Free.lift h a b
  have inf : ¬f.ker.FiniteIndex := by
    intro hi
    have := finiteIndex_iff_finite_quotient.mp hi
    rw [← Free.range_lift h a b] at ii
    exact ii (Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange f).surjective)
  obtain ⟨D,le,hd⟩ := exists_maximal_infinite_index f.ker inferInstance inf
  have hn := hd.1
  let q := QuotientGroup.mk' D
  let A := closure ({Free.x,cj Free.x Free.y} : Set Free.B)
  have ff' : Finite (A.map f) := by
    simpa only [A,MonoidHom.map_closure,Set.image_pair,f,cj,map_inv,map_mul,
      Free.lift_x,Free.lift_y] using ff
  have sub : f.ker ≤ q.ker := le.trans (QuotientGroup.ker_mk' D).ge
  have fin := finite_factor A f q sub ff'
  refine ⟨D,hn,hd,?_,?_⟩
  · simpa only [A,MonoidHom.map_closure,Set.image_pair,cj,map_inv,map_mul] using fin
  · intro ab
    have h' := five_of_surjective Free.five q (QuotientGroup.mk'_surjective D)
    have gen' := generated_of_surjective Free.generated q (QuotientGroup.mk'_surjective D)
    apply ((JI.kernel_iff D).mp hd).1
    apply finite_marked h' gen'
    let S := closure ({q Free.x,cj (q Free.x) (q Free.y)} : Set (Free.B ⧸ D))
    let u : S := ⟨q Free.x,subset_closure (by simp)⟩
    let v : S := ⟨cj (q Free.x) (q Free.y),subset_closure (by simp)⟩
    exact congrArg (fun z : S => z.val) (isMulCommutative_iff.mp ab u v)

theorem just_infinite_obstruction
    (hi : ¬ Finite (Free.B ⧸ normalClosure ({a5 Free.x Free.y} : Set Free.B))) :
    ∃ D : Subgroup Free.B, ∃ _ : D.Normal, JI.Kernel D ∧
      let q := QuotientGroup.mk' D
      let S := closure ({q Free.x,cj (q Free.x) (q Free.y)} : Set (Free.B ⧸ D))
      Finite S ∧ ¬ IsMulCommutative S := by
  let L := normalClosure ({a5 Free.x Free.y} : Set Free.B)
  let q := QuotientGroup.mk' L
  have h := five_of_surjective Free.five q (QuotientGroup.mk'_surjective L)
  have gen := generated_of_surjective Free.generated q (QuotientGroup.mk'_surjective L)
  have zero : a5 (q Free.x) (q Free.y) = 1 := by
    rw [←map_a5]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  obtain ⟨a,b,ii,ff,_⟩ := obstruction h gen hi zero
  exact just_infinite_pair h ii ff

end Burnside.Fibonacci

namespace Burnside.Fibonacci
open Subgroup Residual

/-- It suffices to rule out finite nonabelian adjacent pairs in
just-infinite marked quotients. The conclusion concerns ordinary
normal generation, without applying substitutions to the relator. -/
theorem ordinary_of_ji (test : ∀ D : Subgroup Free.B, ∀ _ : D.Normal, JI.Kernel D →
    let q := QuotientGroup.mk' D
    let S := closure ({q Free.x,cj (q Free.x) (q Free.y)} : Set (Free.B ⧸ D))
    Finite S → IsMulCommutative S) :
    normalClosure ({a5 Free.x Free.y} : Set Free.B) = K Free.B := by
  apply le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr free_mem))
  have : Finite (Free.B ⧸ normalClosure ({a5 Free.x Free.y} : Set Free.B)) := by
    by_contra hi
    obtain ⟨D,hn,hd,ff,nc⟩ := just_infinite_obstruction hi
    exact nc (test D hn hd ff)
  have := finiteIndex_iff_finite_quotient.mpr this
  exact K_le _

end Burnside.Fibonacci

end Burnside5
