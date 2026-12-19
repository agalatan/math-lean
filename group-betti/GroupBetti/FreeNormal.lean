-- group-betti/GroupBetti/FreeNormal.lean
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI

/-! # Alternating Fourier indices in a binary free product -/

namespace GroupBetti.MW.VN
open Monoid.Coprod

/-- A nonempty alternating selection of nonidentity Fourier indices cannot
contribute to the trace. To use the indexed normal form, take two copies
of the ambient group and send each factor to the copy carrying its tag. -/
theorem alternating_ne_one {G H : Type*} [Group G] [Group H]
    (w : List (Bool × Monoid.Coprod G H)) (hw : w ≠ [])
    (hc : w.IsChain (fun a b => a.1 ≠ b.1))
    (hs : ∀ a ∈ w, a.2 ≠ 1 ∧ a.2 ∈
      (if a.1 then (inr : H →* Monoid.Coprod G H).range
       else (inl : G →* Monoid.Coprod G H).range)) :
    (w.map Prod.snd).prod ≠ 1 := by
  classical
  let M := fun _ : Bool => Monoid.Coprod G H
  let tag : (Bool × Monoid.Coprod G H) → (Σ i, M i) := fun a => ⟨a.1, a.2⟩
  let u : Monoid.CoprodI.Word M :=
    { toList := w.map tag
      ne_one := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact (hs b hb).1
      chain_ne := (List.isChain_map _).mpr hc }
  let j (b : Bool) := Monoid.CoprodI.of (M := M) (i := b)
  let f : Monoid.Coprod G H →* Monoid.CoprodI M :=
    lift ((j false).comp inl) ((j true).comp inr)
  have he : u.prod = f (w.map Prod.snd).prod := by
    change ((w.map tag).map _).prod = _
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨b, x⟩ hx
    have hm := (hs _ hx).2
    cases b
    · change x ∈ (inl : G →* Monoid.Coprod G H).range at hm
      obtain ⟨g, rfl⟩ := hm
      rfl
    · change x ∈ (inr : H →* Monoid.Coprod G H).range at hm
      obtain ⟨h, rfl⟩ := hm
      rfl
  intro h
  rw [h, map_one] at he
  have hu : u = Monoid.CoprodI.Word.empty :=
    Monoid.CoprodI.Word.equiv.symm.injective he
  exact hw (List.map_eq_nil_iff.mp (congrArg Monoid.CoprodI.Word.toList hu))

end GroupBetti.MW.VN
