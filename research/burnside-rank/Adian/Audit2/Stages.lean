import Audit2.Charges

namespace Wheel125.Polynomial
open BurnsideFrontier Subgroup

abbrev D := FreeGroup (Fin 2)
abbrev V := Fin 5 → C
def residues : F →* V := MonoidHom.pi digit

def vec (t : K) : V := fun i => Multiplicative.ofAdd (weight i * t)

/-- E is a set of allowed unlabelled elements in the free group on two letters.
Use fifth powers of bounded roots, including their stems in the budget. It is
also safe to include all conjugates of the generator powers at every stage. -/
def graph (E : Set D) : Subgroup (D × V) :=
  closure {p | (∃ w, p = (embLevel2F2 w,residues w)) ∨ (p.1 ∈ E ∧ p.2 = 1)}

theorem mono {E T : Set D} (h : E ⊆ T) : graph E ≤ graph T := by
  apply closure_mono
  rintro p (hp|⟨he,hp⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨h he,hp⟩

theorem project {E : Set D} (ok : ∀ x ∈ E, burnside25Mk x = 1)
    {p : D × V} (hp : p ∈ graph E) :
    ∃ w, embLevel2B25 w = burnside25Mk p.1 ∧ residues w = p.2 := by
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

theorem vertical {E : Set D} (ok : ∀ x ∈ E, burnside25Mk x = 1)
    {v : V} (hv : (1,v) ∈ graph E) :
    ∃ t, v = vec t := by
  obtain ⟨w,hw,gw⟩ := project ok hv
  change embLevel2B25 w = burnside25Mk 1 at hw
  rw [map_one] at hw
  refine ⟨(s123Chi w).toAdd, ?_⟩
  change residues w = v at gw
  rw [← gw]
  funext i
  exact Multiplicative.toAdd.injective (line hw i)

theorem scale (E : Set D) {t : K} (ht : t ≠ 0) (h : (1,vec t) ∈ graph E) (s : K) :
    (1,vec s) ∈ graph E := by
  have pick : ∀ a b : K, a ≠ 0 → ∃ n : Fin 5, ∀ i : Fin 5, vec a i ^ n.val = vec b i := by
    decide +kernel
  obtain ⟨n,hn⟩ := pick t s ht
  have hpow := (graph E).pow_mem h n.val
  have eq : vec t ^ n.val = vec s := by
    funext i
    exact hn i
  rw [Prod.pow_mk,one_pow,eq] at hpow
  exact hpow

/-- Exact dichotomy at every stage, including the unlimited stage. -/
theorem dichotomy {E : Set D} (ok : ∀ x ∈ E, burnside25Mk x = 1) :
    (∀ v : V, (1,v) ∈ graph E ↔ v = 1) ∨
    (∀ v : V, (1,v) ∈ graph E ↔ ∃ t, v = vec t) := by
  by_cases h : (1,vec 1) ∈ graph E
  · right
    intro v
    refine ⟨vertical ok,?_⟩
    rintro ⟨t,rfl⟩
    exact scale E (t := 1) (by decide) h t
  left
  intro v
  constructor
  · intro hv
    obtain ⟨t,rfl⟩ := vertical ok hv
    by_cases hz : t = 0
    · subst t
      funext i
      simp [vec]
    exact (h (scale E hz hv 1)).elim
  rintro rfl
  exact (graph E).one_mem

#print axioms dichotomy
end Wheel125.Polynomial
