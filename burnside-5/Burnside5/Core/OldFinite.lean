-- Burnside5/Core/OldFinite.lean
import Burnside5.Core.OldEvaluate

namespace Burnside5

namespace Burnside.PC.Short
def test (x y : E) : Bool :=
  (A (x^2) y).word == (A x y).word &&
  (U (x^2) y).word == (U x y).word &&
  (cj (U x (y^2)) (ell x y)).word == ((U x y)^2).word &&
  (L (x^2) y).word == (L x y).word &&
  (L x (y^2) * (M x y 1)⁻¹ * M x y 2).word == (L x y).word

theorem short_pass : test ⟨[1]⟩ ⟨[2]⟩ = true := by native_decide

theorem test_valid {G : Type*} [Group G] {g : ℕ → G} (h : Five G)
    (m : Matches g entry) (x y : E) (ok : test x y = true) :
    Old.Three (v g x) (v g y) ∧ Old.Two (v g x) (v g y) := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
  have move (s t : E) (ht : s.word = t.word) : v g s = v g t := congrArg (value g) ht
  have m1 := move _ _ a
  have m2 := move _ _ b
  have m3 := move _ _ c
  have m4 := move _ _ d
  have m5 := move _ _ e
  simp only [v_A h m, v_U h m, v_L h m, v_M h m, v_ell h m,
    vmul h m, vinv h m, vcj h m, vpow h m] at m1 m2 m3 m4 m5
  exact ⟨⟨m1,m2,m3⟩,m4,m5⟩

theorem finite {G : Type} [Group G] [Finite G] (h : Five G) (x y : G) :
    Old.Three x y ∧ Old.Two x y := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := Good.of_finite step G h x y
  have e := test_valid h m _ _ short_pass
  simpa only [v,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using e

end Burnside.PC.Short

end Burnside5
