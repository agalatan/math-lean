-- Burnside5/Core/Escape.lean
import Burnside5.Core.Separation

namespace Burnside.Edge
open Residual Subgroup Engel
variable {G : Type} [Group G] {a b x y u : G}

theorem extend_test {m : ℕ} (e : test a b m u) (k : ℕ) : test a b (m+k) u := by
  induction m generalizing u with
  | zero => rw [zero_add]; exact base_in e k
  | succ m ih => rw [Nat.succ_add,test]; exact ⟨ih e.1, ih e.2⟩

def avoids (a b u : G) := ∀ n : ℕ, ¬ test a b n u

theorem escape_step (h : avoids a b u) :
    ∃ c ∈ ({a,b} : Set G), avoids a b (cm u c) := by
  by_cases ha : avoids a b (cm u a)
  · exact ⟨a,by simp,ha⟩
  refine ⟨b,by simp,?_⟩
  unfold avoids at ha
  push Not at ha
  obtain ⟨m,hm⟩ := ha
  intro n hn
  apply h (m+n+1)
  exact ⟨extend_test hm n,by rw [add_comm]; exact extend_test hn m⟩

theorem branch (h : avoids a b u) :
    ∃ f : ℕ → G, f 0 = u ∧ (∀ n, f n ∉ closure ({a,b} : Set G)) ∧
      ∀ n, f (n+1) = cm (f n) a ∨ f (n+1) = cm (f n) b := by
  let T := {w : G // avoids a b w}
  have next (z : T) : ∃ w : T, w.val = cm z.val a ∨ w.val = cm z.val b := by
    obtain ⟨c,hc,e⟩ := escape_step z.property
    refine ⟨⟨cm z.val c,e⟩,?_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
    rcases hc with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  choose v hv using next
  let f : ℕ → T := Nat.rec (motive := fun _ => T) ⟨u,h⟩ (fun _ z => v z)
  exact ⟨fun n => (f n).val,rfl,fun n => (f n).property 0,fun n => hv (f n)⟩

theorem first_residual (h : Five G) (x y : G) :
    cm (seq y x 5) (cj (cj x y) y) ∈ K G ∧
    cm (seq y x 5) (cj (cj (cj x y) y) y) ∈ K G := by
  have eq (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
      cm (seq y x 5) (cj (cj x y) y) ∈ N ∧ cm (seq y x 5) (cj (cj (cj x y) y) y) ∈ N := by
    let q := QuotientGroup.mk' N
    have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
    obtain ⟨i,j⟩ := (finite_data (five_of_surjective h q sur) (q x) (q y)).2
    have d := And.intro (cm_eq_one_iff.mpr i.symm.eq) (cm_eq_one_iff.mpr j.symm.eq)
    rw [← QuotientGroup.eq_one_iff,← QuotientGroup.eq_one_iff]
    change q _ = 1 ∧ q _ = 1
    simpa only [cm,cj,map_mul,map_inv,Engel.naturality] using d
  exact ⟨mem_K_iff_normal.mpr (fun N _ _ => (eq N).1),
    mem_K_iff_normal.mpr (fun N _ _ => (eq N).2)⟩

theorem infinite_branch (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (free : ∀ a b : G, ∃ f : G →* G, f x = a ∧ f y = b) (hi : ¬ Finite G) :
    ∃ f : ℕ → G, f 0 = seq y x 5 ∧ (∀ n, f n ∉ opposite x y) ∧
      (∀ n, f (n+1) = cm (f n) (cj (cj x y) y) ∨ f (n+1) = cm (f n) (cj (cj (cj x y) y) y)) ∧
      ∀ n, f (n+1) ∈ K G := by
  have e : avoids (cj (cj x y) y) (cj (cj (cj x y) y) y) (seq y x 5) :=
    fun n a => hi ((branched h gen free n).mpr a)
  obtain ⟨f,zero,avoid,step⟩ := branch e
  refine ⟨f,zero,avoid,step,?_⟩
  intro n
  induction n with
  | zero =>
    rcases step 0 with q|q
    · rw [q,zero]; exact (first_residual h x y).1
    · rw [q,zero]; exact (first_residual h x y).2
  | succ n ih =>
    have go (c : G) : cm (f (n+1)) c ∈ K G :=
      (K G).mul_mem ((K G).inv_mem ih) ((inferInstance : (K G).Normal).conj_mem' _ ih c)
    rcases step (n+1) with q|q <;> rw [q] <;> exact go _

end Burnside.Edge
#print axioms Burnside.Edge.infinite_branch
