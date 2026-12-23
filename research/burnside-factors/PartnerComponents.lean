-- codex-8e3d, #772. The algebra and induction in PartnerComponents.md.
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

namespace PartnerComponents

open Subgroup
variable {G : Type*} [Group G]

def act (x s : G) := s⁻¹ * x * s

/-- Inputs from PartnerSubgroup and MixedPartners. T on a nonedge is unused. -/
structure System (G : Type*) [Group G] where
  F : G → Subgroup G
  T : G → G → Subgroup G
  sym : ∀ {x y}, x ∈ F y → y ∈ F x
  commuting : ∀ {x y}, Commute x y → x ∈ F y
  swap : ∀ {x y}, x ∈ F y → T x y = T y x
  lower : ∀ {x y}, x ∈ F y → F y ≤ T x y
  positions : ∀ {x y s}, x ∈ F y → (s ∈ T x y ↔ act x s ∈ F y)

def orbitGroup (x : G) (D : Subgroup G) : Subgroup G :=
  closure {u | ∃ d ∈ D, u = act x d}

lemma orbit_self (x : G) (D : Subgroup G) : x ∈ orbitGroup x D :=
  subset_closure (k := {u | ∃ d ∈ D, u = act x d}) ⟨1,D.one_mem,by simp [act]⟩

lemma orbit_act {x v s : G} {D : Subgroup G} (hv : v ∈ orbitGroup x D)
    (hs : s ∈ D) : act v s ∈ orbitGroup x D := by
  let f : G →* G := (MulAut.conj s⁻¹).toMonoidHom
  have hf (a : G) : f a = act a s := by simp [f,act]
  have h : orbitGroup x D ≤ (orbitGroup x D).comap f := by
    refine (closure_le _).mpr ?_
    rintro u ⟨d,hd,rfl⟩
    change f (act x d) ∈ orbitGroup x D
    rw [hf]
    exact subset_closure (k := {u | ∃ d ∈ D, u = act x d})
      ⟨d*s,D.mul_mem hd hs,by unfold act; group⟩
  rw [← hf]
  exact h hv

variable (S : System G)
variable {x y z : G}

lemma System.orbit_le (h : x ∈ S.F y) : orbitGroup x (S.T x y) ≤ S.F y := by
  refine (closure_le _).mpr ?_
  rintro u ⟨d,hd,rfl⟩
  exact (S.positions h).mp hd

lemma System.replace {v : G} (h : x ∈ S.F y) (hv : v ∈ orbitGroup x (S.T x y)) :
    v ∈ S.F y ∧ S.T x y ≤ S.T v y := by
  have hp := S.orbit_le h hv
  exact ⟨hp,fun _ hs => (S.positions hp).mpr (S.orbit_le h (orbit_act hv hs))⟩

lemma System.triple (h : x ∈ S.F y) (k : y ∈ S.F z) :
    (x ∈ S.F z ∧ S.T x y ⊔ S.T y z ≤ S.T x z) ∨
    ∃ p ≠ (1 : G), p ∈ orbitGroup x (S.T x y) ∧
        p ∈ S.F y ∧ S.T x y ⊔ S.T y z ≤ S.T p y := by
  let A := orbitGroup x (S.T x y)
  let C := orbitGroup z (S.T z y)
  rw [S.swap k]
  by_cases hn : ∃ p ≠ (1 : G), p ∈ A ∧ p ∈ C
  · obtain ⟨p,hp,ha,hc⟩ := hn
    obtain ⟨hpy,hD⟩ := S.replace h ha
    exact Or.inr ⟨p,hp,ha,hpy,sup_le hD (S.replace (S.sym k) hc).2⟩
  have comm : ∀ u ∈ A, ∀ v ∈ C, Commute u v := by
    intro u hu v hv
    have hc : u⁻¹ * v⁻¹ * u * v = 1 := by
      by_contra hn'
      apply hn
      refine ⟨_,hn',?_,?_⟩
      · have hv' := S.lower h (S.orbit_le (S.sym k) hv)
        simpa only [act,mul_assoc] using A.mul_mem (A.inv_mem hu) (orbit_act hu hv')
      · exact C.mul_mem (orbit_act (C.inv_mem hv)
          (S.lower (S.sym k) (S.orbit_le h hu))) hv
    change u * v = v * u
    calc
      _ = v * u * (u⁻¹ * v⁻¹ * u * v) := by group
      _ = _ := by rw [hc,mul_one]
  have hxz := S.commuting (comm x (orbit_self _ _) z (orbit_self _ _))
  left
  refine ⟨hxz,sup_le ?_ ?_⟩
  · intro s hs
    exact (S.positions hxz).mpr (S.commuting
      (comm _ (orbit_act (orbit_self _ _) hs) z (orbit_self _ _)))
  · rw [S.swap hxz]
    intro s hs
    exact (S.positions (S.sym hxz)).mpr (S.sym (S.commuting
      (comm x (orbit_self _ _) _ (orbit_act (orbit_self _ _) hs))))


/-- Nonempty walk indexed by the number of edges after the first,
its first two vertices, and the join of all its edge subgroups. -/
inductive Walk : ℕ → G → G → Subgroup G → Prop where
  | edge {x y : G} : x ≠ 1 → y ≠ 1 → x ∈ S.F y → Walk 0 x y (S.T x y)
  | step {n : ℕ} {x y z : G} {H : Subgroup G} : x ≠ 1 → x ∈ S.F y → Walk n y z H →
      Walk (n+1) x y (S.T x y ⊔ H)

variable {n : ℕ} {H : Subgroup G}

lemma Walk.start (w : Walk S n x y H) :
    x ≠ 1 ∧ x ∈ S.F y ∧ S.T x y ≤ H := by
  cases w with
  | edge hx _ h => exact ⟨hx,h,le_rfl⟩
  | step hx h _ => exact ⟨hx,h,le_sup_left⟩

lemma shorten (w : Walk S (n+1) x y H) :
    ∃ p q K, Walk S n p q K ∧ H ≤ K ∧ p ∈ orbitGroup x (S.T x y) := by
  induction n generalizing x y H with
  | zero =>
    cases w with
    | @step _ _ _ z _ hx h tail =>
      cases tail with
      | edge hy hz k =>
        rcases S.triple h k with ⟨m,le⟩ | ⟨p,hp,ha,m,le⟩
        · exact ⟨_,_,_,.edge hx hz m,le,orbit_self _ _⟩
        · exact ⟨_,_,_,.edge hp hy m,le,ha⟩
  | succ n ih =>
    cases w with
    | @step _ _ _ z _ hx h tail =>
      obtain ⟨q,r,K,shorter,le,hq⟩ := ih tail
      obtain ⟨_,k,_⟩ := Walk.start S tail
      rcases S.triple h k with ⟨m,l⟩ | ⟨p,hp,ha,m,l⟩
      · cases tail with
        | step _ _ rest =>
          refine ⟨_,_,_,.step hx m rest,?_,orbit_self _ _⟩
          rw [← sup_assoc]
          exact sup_le_sup_right l _
      · have ll : S.T y z ≤ S.T y p :=
          (le_sup_right.trans l).trans (S.swap m).le
        have hq' : q ∈ orbitGroup y (S.T y p) := by
          refine (closure_mono ?_ : orbitGroup y (S.T y z) ≤ orbitGroup y (S.T y p)) hq
          rintro u ⟨d,hd,rfl⟩
          exact ⟨d,ll hd,rfl⟩
        obtain ⟨hqp,hpq⟩ := S.replace (S.sym m) hq'
        refine ⟨_,_,_,.step hp (S.sym hqp) shorter,sup_le_sup ?_ le,ha⟩
        rw [S.swap (S.sym hqp)]
        exact (le_sup_left.trans l).trans ((S.swap m).le.trans hpq)

/-- One edge in any neighbour-closed set containing the start dominates the walk. -/
theorem compress (P : G → Prop)
    (closed : ∀ {u v}, P u → v ≠ 1 → u ∈ S.F v → P v)
    (w : Walk S n x y H) (px : P x) :
    ∃ p q : G, P p ∧ P q ∧ p ≠ 1 ∧ q ≠ 1 ∧ p ∈ S.F q ∧ H ≤ S.T p q := by
  induction n generalizing x y H with
  | zero =>
    cases w with
    | edge hx hy h => exact ⟨_,_,px,closed px hy h,hx,hy,h,le_rfl⟩
  | succ n ih =>
    obtain ⟨p,q,K,w',le,ha⟩ := shorten S w
    have hy : y ≠ 1 := by
      cases w with
      | step _ _ tail => exact (Walk.start S tail).1
    have h := (Walk.start S w).2.1
    have pp := closed (closed px hy h) (Walk.start S w').1 (S.sym (S.orbit_le h ha))
    obtain ⟨u,v,pu,pv,hu,hv,hh,uv⟩ := ih w' pp
    exact ⟨u,v,pu,pv,hu,hv,hh,le.trans uv⟩

end PartnerComponents

#print axioms PartnerComponents.compress
