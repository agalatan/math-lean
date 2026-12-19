-- burnside-5/Burnside5/Transport/Calc.lean
import Burnside5.Transport.RowCheck

namespace Burnside.Transport
open PC Engel Edge
variable {G : Type} [Group G]

def subst (r : G → G → G → G) (x y : G) := r (seq y x 1) (seq y x 2) (seq y x 3)

theorem collected [Finite G] (h : Five G) (x y : G) :
    cm (cj (actor x y) y) x = subst rhs x y ∧
    cm (cj (seq y x 4) y) x = subst rhs4 x y := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := Good.of_finite PC.step G h x y
  have one (i : ℕ) : value g [i] = g i := by simp [value]
  have br (a : W) (i : ℕ) (b : W) (e : bracket a i b) :
      cm (value g a) (g i) = value g b := by
    have d := congrArg (value g) e
    rw [vcons,pcMul_ok h m,pcMul_ok h m,one] at d
    unfold cm cj
    rw [mul_assoc (g i)⁻¹,d]
    group
  have sh (a b : W) (e : pcMul a [2] = 2::b) : cj (value g a) (g 2) = value g b := by
    have d := congrArg (value g) e
    rw [vcons,pcMul_ok h m,one] at d
    unfold cj
    rw [mul_assoc,d,inv_mul_cancel_left]
  obtain ⟨e1,e2,e3,b,c,m0,d,v,w⟩ := chains
  obtain ⟨pa,pb,pr,ps,pt,pu,pv⟩ := moves
  have c1 := m 2 1 (by decide)
  have c2 := m 3 1 (by decide)
  have c3 := m 4 1 (by decide)
  rw [e1,one] at c1
  rw [e2,one] at c2
  rw [e3,one] at c3
  have a0 : cj (g 6) (g 4)⁻¹ = value g A0 := by
    have e := congrArg (value g) pa
    rw [pcMul_ok h m,one,vcons,one] at e
    unfold cj
    rw [inv_inv,← e,mul_inv_cancel_right]
  have a1 : cj (g 6) ((g 4)⁻¹*(g 1)^2) = value g A1 := by
    have e := congrArg (value g) pb
    rw [pcMul_ok h m,vcons,one,vcons,vcons] at e
    rw [← act,a0,pow_two,cj,mul_assoc,e]
    group
  have ac : cm (g 6)⁻¹ ((g 4)⁻¹*(g 1)^2) = value g R0 := by
    have e := congrArg (value g) pr
    rw [pcMul_ok h m,one] at e
    rw [cm,inv_inv,← ev,map_inv,ev,a1,← e,mul_inv_cancel_right]
  have p := congrArg (value g) v
  have q := congrArg (value g) w
  simp only [fourth,cube,pcMul_ok h m] at p q
  simp only [subst,rhs,rhs4,partB,partC,partM,actor,seq,c1,c2,c3,
    m 6 1 (by decide),m 6 3 (by decide),m 6 4 (by decide),ac,sh _ _ ps,sh _ _ pu,
    br _ _ _ pt,br _ _ _ pv,br _ _ _ b,br _ _ _ c,br _ _ _ m0,br _ _ _ d]
  rw [← p,← q]
  simp only [pow_succ,pow_zero,one_mul,and_self]

end Burnside.Transport
#print axioms Burnside.Transport.collected
