import OrbitColor
import Mathlib.Data.Fintype.Sets
/-! An effective obstruction to any bounded palette. -/
namespace OrbitColor

variable {X Y : Type}

/-- Finite analog of the iterated shift-graph bound. -/
theorem palette_embedding {C : Color X Y} (hc : Closes C)
    (I : Type) [LinearOrder I] (j : I ↪ X) :
    ∃ f : I → Set (Set (Set (Set Y))), Function.Injective f := by
  let d (a b c d : I) := {y | ∃ e : I, d < e ∧ y = C (j a) (j b) (j c) (j d) (j e)}
  have hd {a b c u v : I} (ab : a < b) (bc : b < c) (cu : c < u) (uv : u < v) :
      d a b c u ≠ d b c u v := by
    intro eq
    have mem : C (j a) (j b) (j c) (j u) (j v) ∈ d a b c u := ⟨v, uv, rfl⟩
    rw [eq] at mem
    obtain ⟨w, vw, hg⟩ := mem
    exact (ab.trans (bc.trans (cu.trans (uv.trans vw)))).ne (j.injective (hc _ _ _ _ _ _ hg)).symm
  let e (a b c : I) := {y | ∃ u : I, c < u ∧ y = d a b c u}
  have he {a b c u : I} (ab : a < b) (bc : b < c) (cu : c < u) : e a b c ≠ e b c u := by
    intro eq
    have mem : d a b c u ∈ e a b c := ⟨u, cu, rfl⟩
    rw [eq] at mem
    obtain ⟨v, uv, hg⟩ := mem
    exact hd ab bc cu uv hg
  let f (a b : I) := {y | ∃ c : I, b < c ∧ y = e a b c}
  have hf {a b c : I} (ab : a < b) (bc : b < c) : f a b ≠ f b c := by
    intro eq
    have mem : e a b c ∈ f a b := ⟨c,bc,rfl⟩
    rw [eq] at mem
    obtain ⟨u,cu,hg⟩ := mem
    exact he ab bc cu hg
  let g (a : I) := {y | ∃ b : I, a < b ∧ y = f a b}
  have hg {a b : I} (ab : a < b) : g a ≠ g b := by
    intro eq
    have mem : f a b ∈ g a := ⟨b,ab,rfl⟩
    rw [eq] at mem
    obtain ⟨c,bc,he⟩ := mem
    exact hf ab bc he
  refine ⟨g, fun a b e => ?_⟩
  exact le_antisymm (le_of_not_gt fun h => hg h e.symm) (le_of_not_gt fun h => hg h e)

/-- An infinite colored witness requires infinitely many colors. -/
theorem infinite_palette [Infinite X] {C : Color X Y} (h : Closes C) : Infinite Y := by
  classical
  obtain ⟨f,hf⟩ := palette_embedding h ℕ (Infinite.natEmbedding X)
  refine ⟨fun hfin => ?_⟩
  have := Finite.of_injective f hf
  exact (inferInstance : Infinite ℕ).false

#print axioms palette_embedding
#print axioms infinite_palette
end OrbitColor
