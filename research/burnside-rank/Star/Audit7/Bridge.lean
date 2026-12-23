-- codex-2f29
import Audit7.TwoEdges
import Burnside5.Core.PCStep

namespace Wheel125.Table
open BurnsideFrontier Wheel125.Polygon Wheel125.Ordinary Wheel125.One
open Burnside5.Burnside

def A0 := mark 0 ++ mark 1
def B0 := mark 3
def M0 := mark 1 ++ mark 0
def F0 := rep A0 2 ++ mark 0
def G0 := op (rep A0 2) ++ mark 2 ++ rep B0 3
def cg (t l : W) := op t ++ l ++ t
def bracket (l r : W) := op l ++ op r ++ l ++ r
def U0 := bracket (bracket A0 M0) M0
def V0 := bracket (bracket (bracket (bracket A0 B0) B0) B0) B0
def D0 := op A0 ++ B0 ++ op A0 ++ rep B0 2
def D1 := op (op A0) ++ op B0 ++ op (op A0) ++ rep (op B0) 2
def E0 := cg F0 B0 ++ (D1 ++ cg G0 A0 ++ op D0)
def R0 := rep (cg F0 A0) 2
def S0 := A0 ++ cg G0 A0
def W0 := R0 ++ S0 ++ op R0 ++ op S0
def P0 := bracket F0 G0 ++ op W0

def digits : W → List ℕ
  | [] => []
  | (c,k)::w => List.replicate k (if c then 2 else 1) ++ digits w

def output (w : W) : List ℕ :=
  PC.collect PC.entry 350000000 [] (digits (nf w))

def values := [output U0,output V0,output E0,output P0]

theorem uword : val x y U0 = U := by
  simp only [U0,A0,M0,bracket,app,opp burnside25_exponent_five]
  rfl

theorem vword : val x y V0 = other := by
  simp only [V0,A0,bracket,app,opp burnside25_exponent_five]
  rfl

theorem eword : val x y E0 = byx f b * adj rho a b g := by
  have ea : val x y A0 = a := app x y _ _
  have eb : val x y B0 = b := rfl
  have ef : val x y F0 = f := by rw [F0,app,repeatWord,ea]; rfl
  have eg : val x y G0 = g := by
    rw [G0,app,app,opp burnside25_exponent_five,repeatWord,ea,repeatWord,eb];rfl
  simp only [E0,D1,D0,cg,app,opp burnside25_exponent_five,repeatWord,ea,eb,ef,eg,
    adj,byx,d,map_mul,map_inv,map_pow,ra,rb]

theorem pword : val x y P0 = One.comm f g * (One.w a f g)⁻¹ := by
  have ea : val x y A0 = a := app x y _ _
  have eb : val x y B0 = b := rfl
  have ef : val x y F0 = f := by rw [F0,app,repeatWord,ea]; rfl
  have eg : val x y G0 = g := by
    rw [G0,app,app,opp burnside25_exponent_five,repeatWord,ea,repeatWord,eb];rfl
  simp only [P0,bracket,W0,R0,S0,cg,app,opp burnside25_exponent_five,
    repeatWord,ea,ef,eg,One.comm,One.w,byx]

variable {G : Type} [Group G]

theorem read_digits (π : B →* G) (j : ℕ → G) (jx : j 1 = π x) (jy : j 2 = π y)
    (w : W) : PC.value j (digits w) = π (val x y w) := by
  induction w with
  | nil => simp [digits,val,PC.value]
  | cons u v ih =>
    obtain ⟨c,k⟩ := u
    rw [digits,PC.vcat,ih,val,map_mul,map_pow]
    cases c <;> simp [PC.value,letter,jx,jy]

theorem collected {π : B →* G} (h : IsExponentFive G)
    (e : PC.Good G (π x) (π y)) {w : W} (r : output w = []) : π (val x y w) = 1 := by
  obtain ⟨j,jx,jy,_,_,ok⟩ := e
  have t := congrArg (PC.value j) r
  rw [output,PC.collect_ok h ok,List.reverse_nil,show PC.value j [] = 1 by rfl,one_mul,
    read_digits π j jx jy,val_nf burnside25_exponent_five] at t
  exact t

def Check : Prop := values = [[],[],[],[]]
theorem laws (checked : Check) (step : PC.Step) [Finite G] (π : B →* G)
    (h : IsExponentFive G) :
    π U = 1 ∧ π other = 1 ∧ π (byx f b) * π (adj rho a b g) = 1 ∧
    π (One.comm f g) = π (One.w a f g) := by
  simp only [Check,values,List.cons.injEq,and_true] at checked
  obtain ⟨eu,ev,ee,ep⟩ := checked
  have applyRow := @collected G _ π h (PC.Good.of_finite step G h (π x) (π y))
  have p := applyRow ep
  have l := applyRow ee
  rw [pword,map_mul,map_inv] at p
  rw [eword,map_mul] at l
  rw [← uword,← vword]
  exact ⟨applyRow eu,applyRow ev,l,mul_inv_eq_one.mp p⟩

#print axioms laws

end Wheel125.Table
