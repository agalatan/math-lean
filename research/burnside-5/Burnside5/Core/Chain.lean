-- Burnside5/Core/Chain.lean
import Burnside5.Core.Descent
import Burnside5.Core.Depth

namespace Burnside5

namespace Burnside.Descent
open Subgroup Residual LF
variable {G : Type*} [Group G]

/-- At each step even the conjugator must lie in the new subgroup. -/
def Chain (z : G) (H : Subgroup G) (Z : ℕ → G) (A : ℕ → Subgroup G) : Prop :=
  Z 0 = z ∧ A 0 = H ∧ ∀ n : ℕ,
    A (n+1) = inside (Z n) (A n) ∧ A (n+1) ≤ A n ∧
    (A (n+1)).IsSubnormal ∧ Z (n+1) ∈ A (n+1) ∧
    ∃ a ∈ A (n+1), Z (n+1) = cm (Z n) (cj (Z n) a)

private structure State (G : Type*) [Group G] where
  z : G
  H : Subgroup G
  sub : H.IsSubnormal
  mem : z ∈ H
  bad : z ∉ radical G

theorem chain (h : Five G) {H : Subgroup G} (sub : H.IsSubnormal)
    {z : G} (hz : z ∈ H) (bad : z ∉ radical G) :
    ∃ Z A, Chain z H Z A ∧ ∀ n, Z n ∉ radical G := by
  have step (s : State G) :
      ∃ t : State G, t.H = inside s.z s.H ∧ t.H ≤ s.H ∧
        ∃ a ∈ t.H, t.z = cm s.z (cj s.z a) := by
    obtain ⟨sub',mem',le⟩ := next_sub s.sub s.mem
    obtain ⟨a,ha,e⟩ := descend h sub' mem' s.bad
    let N := inside s.z s.H
    have hc (z : G) (hz : z ∈ N) : cj z a ∈ N :=
      N.mul_mem (N.mul_mem (N.inv_mem ha) hz) ha
    have b : cm s.z (cj s.z a) ∈ N := by
      have l := hc _ mem'
      exact N.mul_mem (N.inv_mem mem') (N.mul_mem (N.mul_mem (N.inv_mem l) mem') l)
    exact ⟨⟨_,N,sub',b,e⟩,rfl,le,a,ha,rfl⟩
  choose f hf using step
  let seq : ℕ → State G := Nat.rec ⟨z,H,sub,hz,bad⟩ (fun _ s => f s)
  refine ⟨fun n => (seq n).z,fun n => (seq n).H,⟨rfl,rfl,?_⟩,fun n => (seq n).bad⟩
  intro n
  exact ⟨(hf (seq n)).1,(hf (seq n)).2.1,(seq (n+1)).sub,(seq (n+1)).mem,
    (hf (seq n)).2.2⟩
end Burnside.Descent

namespace Burnside.Descent
open Free Subgroup Residual LF

abbrev t := Words.T x y
abbrev N := normalClosure ({t} : Set B)
theorem t_mem : t ∈ N := subset_normalClosure (Set.mem_singleton _)

theorem T_test (H : Subgroup B) (sub : H.IsSubnormal) (ht : t ∈ H) (le : H ≤ N) :
    Finite B ↔ ∀ a ∈ H, cm t (cj t a) = 1 := by
  constructor
  · intro fin a ha
    have e := Depth.T_comm x y a (le ha)
    rw [← residual_gamma five generated,finite_iff_K_eq_bot.mp fin,mem_bot] at e
    exact e
  intro test
  by_contra hi
  obtain ⟨a,ha,ne⟩ := descend five sub ht (mt finite_iff_T_local.mpr hi)
  exact ne ((test a ha).symm ▸ (radical B).one_mem)

theorem finite_iff_T : Finite B ↔ ∀ a ∈ N, cm t (cj t a) = 1 :=
  T_test N (inferInstance : N.Normal).isSubnormal t_mem le_rfl

theorem W_test (H : Subgroup B) (sub : H.IsSubnormal) (hw : Old.W x y ∈ H) :
    Finite B ↔ ∀ a ∈ H, cm (Old.W x y) (cj (Old.W x y) a) = 1 := by
  constructor
  · intro fin a _
    have e := Depth.W_comm x y a
    rw [← residual_gamma five generated,finite_iff_K_eq_bot.mp fin,mem_bot] at e
    exact e
  intro test
  by_contra hi
  obtain ⟨a,ha,ne⟩ := descend five sub hw (mt finite_iff_W_local.mpr hi)
  exact ne ((test a ha).symm ▸ (radical B).one_mem)

theorem finite_iff_termination :
    Finite B ↔ ∀ Z A, Chain t ⊤ Z A → ∃ n, Z n = 1 := by
  constructor
  · intro fin Z A hc
    obtain ⟨e,_,s⟩ := hc
    obtain ⟨u,_,_,_,a,ha,p⟩ := s 0
    rw [e] at p u
    rw [u] at ha
    have le : inside t (A 0) ≤ N := by
      apply (closure_le _).mpr
      rintro _ ⟨v,_,rfl⟩
      exact (inferInstance : N.Normal).conj_mem' _ t_mem _
    exact ⟨1,p.trans (finite_iff_T.mp fin a (le ha))⟩
  intro term
  by_contra hi
  obtain ⟨Z,A,hc,ne⟩ := chain five .top (mem_top t) (mt finite_iff_T_local.mpr hi)
  obtain ⟨n,e⟩ := term _ _ hc
  exact ne n (e.symm ▸ (radical B).one_mem)

end Burnside.Descent

end Burnside5
