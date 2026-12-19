-- burnside-5/Burnside5/Core/MarkedCentralizer.lean
import Burnside5.Core.PrimitiveCentralizer
import Burnside5.Core.CompactCRT

namespace Burnside5.Burnside.PrimitiveCentralizer
open Subgroup Residual Fibers
variable {G : Type} [Group G]

/-- The closed condition on the kernel of a marking, encoded by its indicator. -/
def solos (l : G → Bool) (x : G) : Prop :=
  ∀ t, l (cm t x) = false ∨ ∃ j : Fin 5, l ((x^j.val)⁻¹*t) = true

def marks (x y : G) : Set (G → Bool) :=
  {l | l 1 = true ∧
    (∀ u v, l u = false ∨ l v = false ∨ l (u*v) = true) ∧
    (∀ u, l u = false ∨ l u⁻¹ = true) ∧
    (∀ u v, l u = false ∨ l (v*u*v⁻¹) = true) ∧
    l (cm x y) = false ∧ solos l x ∧ solos l y}

theorem marks_compact (x y : G) : CompactSpace (marks x y) := by
  have cyl (t : G) (b : Bool) : IsClosed {l : G → Bool | l t = b} :=
    (isClosed_discrete ({b} : Set Bool)).preimage (show Continuous (fun p : G → Bool => p t) from continuous_apply t)
  have cond (v : G) : IsClosed {l | solos l v} := by
    unfold solos
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro t
    rw [Set.ofPred_or,Set.ofPred_exists]
    exact (cyl _ false).union (isClosed_iUnion_of_finite (fun _ => cyl _ _))
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  unfold marks
  simp only [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_or]
  exact (cyl 1 true).inter ((isClosed_iInter fun u => isClosed_iInter fun v =>
      (cyl u false).union ((cyl v false).union (cyl (u*v) true))).inter
    ((isClosed_iInter fun u => (cyl u false).union (cyl u⁻¹ true)).inter
    ((isClosed_iInter fun u => isClosed_iInter fun v =>
      (cyl u false).union (cyl (v*u*v⁻¹) true)).inter
    ((cyl _ false).inter ((cond x).inter (cond y))))))

variable {x y : G}

def kernel (p : marks x y) : Subgroup G where
  carrier := {u | p.val u = true}
  one_mem' := p.property.1
  mul_mem' := by
    intro u v a b
    change p.val u = true at a
    change p.val v = true at b
    simpa [a,b] using p.property.2.1 u v
  inv_mem' := by
    intro u a
    change p.val u = true at a
    simpa [a] using p.property.2.2.1 u

instance (p : marks x y) : (kernel p).Normal where
  conj_mem := by
    intro u a v
    change p.val u = true at a
    change p.val (v*u*v⁻¹) = true
    simpa [a] using p.property.2.2.2.1 u v

private theorem solo_quot (p : marks x y) {v : G} (h : solos p.val v) :
    Solo (QuotientGroup.mk' (kernel p) v) := by
  let q := QuotientGroup.mk' (kernel p)
  intro z c
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (kernel p) z
  have e : p.val (cm t v) = true := by
    change cm t v ∈ kernel p
    apply (QuotientGroup.eq_one_iff _).mp
    change q (cm t v) = 1
    simpa only [q,cm,cj,map_inv,map_mul] using Triangle.cm_one_iff.mpr c
  obtain ⟨i,hi⟩ := (h t).resolve_left (by simp [e])
  refine ⟨i,?_⟩
  rw [← map_pow]
  exact QuotientGroup.eq.mpr hi

theorem simple_mark (stop : Terminates) (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (p : marks x y) : IsSimpleGroup (G ⧸ kernel p) ∧ ¬ Finite (G ⧸ kernel p) := by
  let q := QuotientGroup.mk' (kernel p)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  apply pair_simple stop (five_of_surjective h q sur)
    (solo_quot p p.property.2.2.2.2.2.1) (solo_quot p p.property.2.2.2.2.2.2)
    _ (generated_of_surjective gen q sur)
  intro e
  have t : q (cm x y) = 1 := by
    simpa only [q,cm,cj,map_inv,map_mul] using Triangle.cm_one_iff.mpr e
  have bad : p.val (cm x y) = true := (QuotientGroup.eq_one_iff _).mp t
  exact Bool.false_ne_true (p.property.2.2.2.2.1.symm.trans bad)

theorem ji_mark (stop : Terminates) (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (p : marks x y) : JI.Kernel (kernel p) := by
  obtain ⟨s,inf⟩ := simple_mark stop h gen p
  apply (JI.kernel_iff _).mpr
  refine ⟨inf,?_⟩
  intro N hn ne
  have e := ((isSimpleGroup_iff _).mp s).2 N
  rw [e.resolve_left ne]
  infer_instance

end Burnside5.Burnside.PrimitiveCentralizer
