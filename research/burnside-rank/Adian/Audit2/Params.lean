-- Four ordinary characters, following ADIANSTABILIZER §3.
import Audit.Bridge

namespace Wheel125.Polynomial

abbrev K := ZMod 5
structure Point where
  i : K
  j : K
  k : K
  l : K
  deriving DecidableEq

structure Cost where
  c : K
  e : K
  h : K
  d : K

structure Params where
  a : K
  b : K
  f : K
  r : K
  s : K
  t : K
  m : K
  n : K
  o : K
  p : K
  q : K

def start : Params := ⟨0,0,0,0,0,0,0,0,0,0,0⟩

def step (u : Cost) (letter : Bool) (x : Point) : Point :=
  let ⟨i,j,k,l⟩ := x
  if letter then
    ⟨i, j+3*(i-2)^2, k+j+2*i^3+i,
      l+u.c+u.e*i+u.h*i^3+u.d*(i^4+2*i*j+(i+3)*k)⟩
  else ⟨i+1,j,k+j,l⟩

def delta (a b f : K) := 3*f+3*a*b+4*(b^2-b)

def run (d : K) (z : Params) (x : Point) : Point :=
  let ⟨a,b,f,r,s,t,m,n,o,p,q⟩ := z
  let ⟨i,j,k,l⟩ := x
  ⟨i+a, j+3*b*i^2+(3*b+f)*i+r,
    k+(a+b)*j+2*b*i^3+delta a b f*i^2+s*i+t,
    l+d*b^2*i^4+m*i^3+n*i^2+o*i+p+
      (d*(2*b+f+3*(b^2-b))*i+q)*j+d*(b*i+3*b+f)*k⟩

def append (u : Cost) (letter : Bool) (z : Params) : Params :=
  let ⟨a,b,f,r,s,t,m,n,o,p,q⟩ := z
  if letter then
    ⟨a,b+1,f+a,r+3*(a-2)^2,s+3*b+f+6*a^2+1,t+r+2*a^3+a,
      m+u.h+u.d*(4*a+6*b+delta a b f+2*b*(a+3)),
      n+3*u.h*a+u.d*(6*a^2+2*(3*b+f+3*a*b)+s+(a+3)*delta a b f),
      o+u.e+3*u.h*a^2+u.d*(4*a^3+2*(r+a*(3*b+f))+t+(a+3)*s),
      p+u.c+u.e*a+u.h*a^3+u.d*(a^4+2*a*r+(a+3)*t),
      q+u.d*(2*a+(a+3)*(a+b))⟩
  else ⟨a+1,b,f,r,s+3*b+f,t+r,m,n,o,p,q⟩

theorem init (d : K) (x : Point) : run d start x = x := by
  cases x
  simp [run,start,delta]

set_option maxHeartbeats 1600000
theorem next (u : Cost) (c : Bool) (z : Params) (x : Point) :
    run u.d (append u c z) x = step u c (run u.d z x) := by
  cases z
  cases x
  cases c <;> simp only [run,append,step,delta,Bool.false_eq_true,ite_true,ite_false,Point.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind

end Wheel125.Polynomial
