import Audit3.Arena

namespace Wheel125.Polynomial.Area
open BurnsideFrontier Subgroup

def graph (E : Set D) : Subgroup (D × N) :=
  closure {p | (∃ w, p = (embLevel2F2 w,tag w)) ∨ (p.1 ∈ E ∧ p.2 = 1)}

theorem mono {E T : Set D} (h : E ⊆ T) : graph E ≤ graph T := by
  apply closure_mono
  rintro p (hp|⟨he,hp⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨h he,hp⟩

theorem project {E : Set D} (ok : ∀ x ∈ E, burnside25Mk x = 1)
    {p : D × N} (hp : p ∈ graph E) :
    ∃ w, embLevel2B25 w = burnside25Mk p.1 ∧ tag w = p.2 := by
  induction hp using Subgroup.closure_induction with
  | mem p h =>
    rcases h with ⟨w,rfl⟩|⟨he,hp⟩
    · exact ⟨w,rfl,rfl⟩
    · exact ⟨1,(map_one _).trans (ok _ he).symm,(map_one _).trans hp.symm⟩
  | one => exact ⟨1,by simp⟩
  | mul p q _ _ a b =>
    obtain ⟨v,hv,gv⟩ := a
    obtain ⟨w,hw,gw⟩ := b
    exact ⟨v*w,by simp [hv,hw,gv,gw]⟩
  | inv p _ a =>
    obtain ⟨v,hv,gv⟩ := a
    exact ⟨v⁻¹,by simp [hv,gv]⟩


variable (A : Exhaustion)
theorem growsGraph {n m : ℕ} (h : n ≤ m) : graph (A.E n) ≤ graph (A.E m) :=
  mono (A.grows h)

theorem eventually {x : D} (h : burnside25Mk x = 1) :
    ∃ n, (x,(1 : N)) ∈ graph (A.E n) := by
  have hx : x ∈ burnside25Relators := (QuotientGroup.eq_one_iff x).mp h
  clear h
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨_,⟨q,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨t,rfl⟩ := isConj_iff.mp hc
    obtain ⟨n,hn⟩ := A.covers (t*q*t⁻¹)
    rw [conj_pow] at hn
    exact ⟨n,subset_closure (Or.inr ⟨hn,rfl⟩)⟩
  | one => exact ⟨0,(graph _).one_mem⟩
  | mul x y _ _ a b =>
    obtain ⟨n,hn⟩ := a
    obtain ⟨m,hm⟩ := b
    refine ⟨max n m,?_⟩
    simpa using (graph (A.E (max n m))).mul_mem
      (growsGraph A (le_max_left n m) hn) (growsGraph A (le_max_right n m) hm)
  | inv y _ a =>
    obtain ⟨n,hn⟩ := a
    exact ⟨n,by simpa using (graph (A.E n)).inv_mem hn⟩

/-- The vertical limit describes the exact relations on the ordinary marks. -/
theorem limit (v : N) :
    (∃ n, (1,v) ∈ graph (A.E n)) ↔ ∃ w, embLevel2B25 w = 1 ∧ tag w = v := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨w,hw,gw⟩ := project (A.ok n) hn
    exact ⟨w,by simpa using hw,gw⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨n,hn⟩ := eventually A (x := embLevel2F2 w) hw
  have lab : (embLevel2F2 w,tag w) ∈ graph (A.E n) :=
    subset_closure (Or.inl ⟨w,rfl⟩)
  exact ⟨n,by simpa using (graph (A.E n)).mul_mem ((graph _).inv_mem hn) lab⟩


theorem inLimit (t : Z) :
    (∃ n, (1,(⟨0,t⟩ : N)) ∈ graph (A.E n)) ↔ t ∈ defects := by
  rw [limit]
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w,hw,congrArg N.z he⟩
  rintro ⟨w, hw, he⟩
  exact ⟨w,hw,N.ext (central hw) he⟩

#print axioms inLimit
end Wheel125.Polynomial.Area
