-- codex-2f29, task 385
import Burnside5.Core.FC
import Mathlib.Tactic.Group

/-!
The last step of the two-neighbor argument, also for the quotient by FC.
The finite subgroup and the word transitions are hypotheses here.
-/
namespace FiniteBridge
open Burnside5.Burnside Subgroup
variable {G : Type*} [Group G] {ι : Type*} [Finite ι]

/-- A finite family of paths closed under the marked transitions up to
normalizers of X suffices for finiteness of the conjugacy class. -/
theorem finiteOrbit {S : Set G} (gen : closure S = ⊤)
    (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (X : Subgroup G) [Finite X] (x : G) (hx : x ∈ X)
    (p : ι → G) (base : ∃ i, p i = 1)
    (step : ∀ i, ∀ s ∈ S, ∃ j, p i * s * (p j)⁻¹ ∈ normalizer (X : Set G)) :
    (conjugatesOf x).Finite := by
  let L := normalizer (X : Set G)
  have extend (g : G) (hg : ∃ i, g * (p i)⁻¹ ∈ L) (s : G) (hs : s ∈ S) :
      ∃ j, g * s * (p j)⁻¹ ∈ L := by
    obtain ⟨i,hi⟩ := hg
    obtain ⟨j,hj⟩ := step i s hs
    exact ⟨j, by simpa [mul_assoc] using L.mul_mem hi hj⟩
  have covers (g : G) : ∃ i, g * (p i)⁻¹ ∈ L := by
    have hg : g ∈ closure S := gen.symm ▸ mem_top _
    refine closure_induction_right (p := fun h _ => ∃ i, h * (p i)⁻¹ ∈ L)
      ?_ (fun u _ v hv hu => extend u hu v hv)
      (fun u _ v hv hu => extend u hu v⁻¹ (sym v hv)) hg
    obtain ⟨i,hi⟩ := base
    exact ⟨i, by simp [hi]⟩
  let f : ι × X → G := fun u => (p u.1)⁻¹ * u.2.val * p u.1
  apply (Set.finite_range f).subset
  intro y hy
  obtain ⟨g,rfl⟩ := isConj_iff.mp hy
  obtain ⟨i,hi⟩ := covers g⁻¹
  have hn := mem_normalizer_iff.mp (L.inv_mem hi) x
  exact ⟨(i,⟨_,hn.mp hx⟩),by dsimp [f]; group⟩

/-- Apply the transition certificate after killing FC elements. -/
theorem fromQuotient [Group.FG G] (five : Five G) (x : G)
    {S : Set (G ⧸ FC.radical G)} (gen : closure S = ⊤)
    (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (X : Subgroup (G ⧸ FC.radical G)) [Finite X]
    (hx : QuotientGroup.mk' (FC.radical G) x ∈ X)
    (p : ι → G ⧸ FC.radical G) (base : ∃ i, p i = 1)
    (step : ∀ i, ∀ s ∈ S, ∃ j,
      p i * s * (p j)⁻¹ ∈ normalizer (X : Set (G ⧸ FC.radical G))) :
    (conjugatesOf x).Finite := by
  let y := QuotientGroup.mk' (FC.radical G) x
  have fin := finiteOrbit gen sym X y hx p base step
  have : (centralizer ({y} : Set (G ⧸ FC.radical G))).FiniteIndex :=
    (FC.finiteIndex_iff_finite_conjugates y).mpr fin
  have e : y = 1 := FC.rigid five (centralizer ({y} : Set (G ⧸ FC.radical G))) y
    (fun _ h => Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp h).symm)
  exact (FC.finiteIndex_iff_finite_conjugates x).mp
    ((FC.radical_iff_finiteIndex five x).mp (QuotientGroup.eq_one_iff _ |>.mp e))

#print axioms finiteOrbit
#print axioms fromQuotient
end FiniteBridge
