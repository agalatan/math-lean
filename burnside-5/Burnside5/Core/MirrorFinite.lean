-- Burnside5/Core/MirrorFinite.lean
import Burnside5.Core.MirrorDepth
/-! An upper bound from one HWW row and the definition of its parents. -/
namespace Burnside.Mirror
open Subgroup
variable {G : Type*} [Group G]

private theorem liftParent {g : ℕ → G} {i j k a b : ℕ}
    (m : PC.Matches g PC.entry) (e : PC.parents[k]? = some (a,b))
    (ha : Depth.At i (g a)) (hb : Depth.At j (g b)) :
    Depth.At (i+j+1) (g (k+3)) := by
  obtain ⟨hlt,he⟩ := PC.parent_entry e
  have eq := m a b hlt
  rw [he,PC.vcons,show PC.value g [] = 1 by rfl,mul_one] at eq
  exact (ha.bracket hb).move eq.symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem entry61 : ∀ i ∈ PC.entry 6 1,
    i = 11 ∨ i = 16 ∨ i = 19 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem fourth_depth {g : ℕ → G} (m : PC.Matches g PC.entry) :
    Depth.At 5 (Engel.seq (g 2) (g 1) 4) := by
  have d1 := Depth.at_zero (g 1)
  have d2 := Depth.at_zero (g 2)
  have d3 := liftParent (k:=0) (a:=2) (b:=1) m (by rfl) d2 d1
  have d4 := liftParent (k:=1) (a:=3) (b:=1) m (by rfl) d3 d1
  have d5 := liftParent (k:=2) (a:=3) (b:=2) m (by rfl) d3 d2
  have d6 := liftParent (k:=3) (a:=4) (b:=1) m (by rfl) d4 d1
  have d7 := liftParent (k:=4) (a:=5) (b:=1) m (by rfl) d5 d1
  have d8 := liftParent (k:=5) (a:=5) (b:=2) m (by rfl) d5 d2
  have d9 := liftParent (k:=6) (a:=7) (b:=1) m (by rfl) d7 d1
  have d10 := liftParent (k:=7) (a:=8) (b:=1) m (by rfl) d8 d1
  have d11 := liftParent (k:=8) (a:=9) (b:=1) m (by rfl) d9 d1
  have d12 := liftParent (k:=9) (a:=9) (b:=2) m (by rfl) d9 d2
  have d13 := liftParent (k:=10) (a:=10) (b:=1) m (by rfl) d10 d1
  have d14 := liftParent (k:=11) (a:=10) (b:=2) m (by rfl) d10 d2
  have d15 := liftParent (k:=12) (a:=12) (b:=1) m (by rfl) d12 d1
  have d16 := liftParent (k:=13) (a:=13) (b:=1) m (by rfl) d13 d1
  have d17 := liftParent (k:=14) (a:=13) (b:=2) m (by rfl) d13 d2
  have d18 := liftParent (k:=15) (a:=14) (b:=1) m (by rfl) d14 d1
  have d19 := liftParent (k:=16) (a:=15) (b:=1) m (by rfl) d15 d1
  have d20 := liftParent (k:=17) (a:=17) (b:=1) m (by rfl) d17 d1
  have d21 := liftParent (k:=18) (a:=18) (b:=1) m (by rfl) d18 d1
  have d22 := liftParent (k:=19) (a:=18) (b:=2) m (by rfl) d18 d2
  have d23 := liftParent (k:=20) (a:=19) (b:=1) m (by rfl) d19 d1
  have d24 := liftParent (k:=21) (a:=20) (b:=1) m (by rfl) d20 d1
  have d25 := liftParent (k:=22) (a:=21) (b:=1) m (by rfl) d21 d1
  have d26 := liftParent (k:=23) (a:=21) (b:=2) m (by rfl) d21 d2
  have d27 := liftParent (k:=24) (a:=22) (b:=1) m (by rfl) d22 d1
  have d28 := liftParent (k:=25) (a:=22) (b:=2) m (by rfl) d22 d2
  have d29 := liftParent (k:=26) (a:=24) (b:=1) m (by rfl) d24 d1
  have d30 := liftParent (k:=27) (a:=27) (b:=1) m (by rfl) d27 d1
  have d31 := liftParent (k:=28) (a:=28) (b:=1) m (by rfl) d28 d1
  have d32 := liftParent (k:=29) (a:=30) (b:=1) m (by rfl) d30 d1
  have d33 := liftParent (k:=30) (a:=31) (b:=1) m (by rfl) d31 d1
  have d34 := liftParent (k:=31) (a:=33) (b:=1) m (by rfl) d33 d1
  have e3 := m 2 1 (by decide)
  have e4 := m 3 1 (by decide)
  have e6 := m 4 1 (by decide)
  rw [show PC.entry 2 1 = [3] by decide +kernel,PC.vcons] at e3
  rw [show PC.entry 3 1 = [4] by decide +kernel,PC.vcons] at e4
  rw [show PC.entry 4 1 = [6] by decide +kernel,PC.vcons] at e6
  simp only [show PC.value g [] = 1 by rfl,mul_one] at e3 e4 e6
  simp only [Engel.seq,e3,e4,e6,m 6 1 (by decide)]
  apply (LCS G 5).list_prod_mem
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  rcases entry61 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d11.descend (by decide)
  · exact d16.descend (by decide)
  · exact d19.descend (by decide)
  · exact d23.descend (by decide)
  · exact d24.descend (by decide)
  · exact d25.descend (by decide)
  · exact d26.descend (by decide)
  · exact d29.descend (by decide)
  · exact d30.descend (by decide)
  · exact d31.descend (by decide)
  · exact d32.descend (by decide)
  · exact d33.descend (by decide)
  · exact d34.descend (by decide)

section Small
variable {H : Type} [Group H]

theorem fourth_finite (s : PC.Step) [Finite H] (h : Five H) (a b : H) :
    Depth.At 5 (Engel.seq a b 4) := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite s H h b a
  exact fourth_depth m

theorem W_finite_depth (s : PC.Step) [Finite H] (h : Five H) (x y : H) :
    Depth.At 5 (W x y) :=
  W_follows h x y _ inferInstance le_rfl (fourth_finite s h _ _)

theorem test_depth {w : H} (hw : Depth.At 5 w) (t y : H) : Depth.At 12 (test w t y) := by
  rw [test,nest]
  exact (hw.conj_self (Depth.at_zero _)).reindex rfl

theorem finite_test (s : PC.Step) [Finite H] (h : Five H) {x y : H}
    (gen : closure ({x,y} : Set H) = ⊤) : test (W x y) (T x y) y = 1 := by
  have e : test (W x y) (T x y) y ∈ LCS H 12 :=
    test_depth (W_finite_depth s h x y) _ _
  obtain ⟨g,ex,ey,_,_,m⟩ := PC.Good.of_finite s H h x y
  have c := m.class_bound (by rw [ex,ey]; exact gen)
  unfold LCS at e
  rw [c,mem_bot] at e
  exact e

open Free in
theorem free_iff_of_step (s : PC.Step) :
    Finite B ↔ test (W x y) (T x y) y = 1 :=
  ⟨fun _ => finite_test s five generated,finite_free_of_test⟩

open Free in
theorem free_iff : Finite B ↔ test (W x y) (T x y) y = 1 :=
  free_iff_of_step PC.step

#print axioms free_iff_of_step
#print axioms free_iff

end Small
end Burnside.Mirror
