-- codex-2f29. Two explicit tests at the first return in the finite marking.
import MidpointTest

namespace Burnside5.Burnside.Descent
open Free Subgroup PC
private def iv (w : W) := let s := pcMul w w; pcMul s s
private def byW (u v : W) := pcMul (pcMul (iv v) u) v
private def loop : ℕ → W × W
  | 0 => ([1], iv (byW [1] [2]))
  | n+1 =>
    let (a,b) := loop n
    let d := pcMul a (iv b)
    let m := pcMul (pcMul d d) a
    (byW m (iv d),byW m d)
private def delta (n : ℕ) := pcMul (loop n).1 (iv (loop n).2)

theorem collected :
    pcMul (delta 2) (delta 3) = pcMul (delta 3) (delta 2) ∧ delta 4 = [] := by
  native_decide

variable {G : Type} [Group G]

theorem returns [Finite G] (law : Five G) (x y : G) :
    Commute (u x y 2) (u x y 3) ∧ u x y 4 = 1 := by
  obtain ⟨g,gx,gy,_,_,m⟩ := Good.of_finite PC.step G law x y
  have inv (w : W) : value g (iv w) = (value g w)⁻¹ := by
    simp only [iv,pcMul_ok law m,← pow_two]
    exact fourth law _
  have byV (a b : W) : value g (byW a b) = cj (value g a) (value g b) := by
    simp only [byW,pcMul_ok law m,inv,cj]
  have loopV (n : ℕ) :
      (value g (loop n).1, value g (loop n).2) = stage x y n := by
    induction n with
    | zero =>
      have one (i) : value g [i] = g i := by simp [value]
      simp only [loop,inv,byV,one,gx,gy,stage]
    | succ n ih =>
      rw [stage,← ih,loop]
      simp only [next,byV,inv,pcMul_ok law m,sq]
  have val (n : ℕ) : value g (delta n) = u x y n := by
    rw [u,← loopV,diff,delta,pcMul_ok law m,inv]
  obtain ⟨c,e⟩ := collected
  have k := congrArg (value g) c
  rw [pcMul_ok law m,pcMul_ok law m,val,val] at k
  exact ⟨k,by rw [← val,e]; rfl⟩

theorem smallFree (f : small x y) : Finite B := by
  unfold small at f
  rw [generated] at f
  exact Finite.of_surjective (⊤ : Subgroup B).subtype fun z => ⟨⟨z,mem_top z⟩,rfl⟩

theorem byCommutator : Finite B ↔ Commute (u x y 2) (u x y 3) :=
  ⟨fun _ => (returns five x y).1,fun e => smallFree (oneCommutes five x y 2 e)⟩

theorem byFourth : Finite B ↔ u x y 4 = 1 :=
  ⟨fun _ => (returns five x y).2,fun e => smallFree (oneVanishes five x y 4 e)⟩

#print axioms collected
#print axioms returns
#print axioms smallFree
#print axioms byCommutator
#print axioms byFourth
end Burnside5.Burnside.Descent
