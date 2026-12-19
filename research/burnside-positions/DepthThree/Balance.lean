-- codex-2f29. The symmetric pair of shifts gives a conserved coordinate.
import Wreath

namespace Burnside5.Burnside.Cover

def A (w : W) (i : K) := (w.r i).a
def B (w : W) (i : K) := (w.r i).b
def D (w : W) (i : K) := 2*(w.r i).c - A w i * B w i

def Good (w : W) : Prop :=
  (∀ i, B w i = A w (i+2) + A w (i-2)) ∧ S (D w) = 0

theorem Sadd (f g : K → K) : S (fun i => f i + g i) = S f + S g := by
  unfold S
  ring

theorem Sshift (f : K → K) (j : K) : S (fun i => f (i+j)) = S f := by
  have h := perm f j 1 (by decide)
  rw [← h]
  simp only [S,mul_one,zero_add]
  rw [add_comm 1 j,add_comm 2 j,add_comm 3 j,add_comm 4 j]
  ac_rfl

theorem Asum (u v : W) : S (A (u*v)) = S (A u) + S (A v) := by
  change S (fun i => A u (i+v.s) + A v i) = _
  rw [Sadd,Sshift]

theorem Bsum (u v : W) : S (B (u*v)) = S (B u) + S (B v) := by
  change S (fun i => B u (i+v.s) + B v i) = _
  rw [Sadd,Sshift]

private theorem cross (f g : K → K) :
    S (fun i => f i * (g (i+2) + g (i-2))) =
    S (fun i => (f (i+2) + f (i-2)) * g i) := by
  simp only [mul_add,add_mul,Sadd]
  rw [← Sshift (fun i => f i * g (i+2)) (-2), ← Sshift (fun i => f i * g (i-2)) 2]
  simp only [← sub_eq_add_neg,sub_add_cancel,add_sub_cancel_right]
  rw [add_comm]

theorem Good.mul {u v : W} (p : Good u) (q : Good v) : Good (u*v) := by
  constructor
  · intro i
    change B u (i+v.s) + B v i = A u (i+2+v.s) + A v (i+2) + (A u (i-2+v.s) + A v (i-2))
    rw [p.1,q.1,add_right_comm i v.s 2,show i+v.s-2 = i-2+v.s by ring]
    ring
  · have eq : D (u*v) = fun i => D u (i+v.s) + D v i +
        (A u (i+v.s)*B v i + -(B u (i+v.s)*A v i)) := by
      funext i
      simp only [D,A,B,wmul,pmul]
      ring
    have e : S (fun i => A u (i+v.s)*B v i) = S (fun i => B u (i+v.s)*A v i) := by
      simp only [p.1,q.1,add_right_comm _ v.s (2 : K),
        show ∀ k : K, k+v.s-2 = k-2+v.s by intro; ring]
      exact cross (fun i => A u (i+v.s)) (A v)
    have neg (f : K → K) : S (fun i => -f i) = -S f := by unfold S; ring
    rw [eq,Sadd,Sadd,Sshift,p.2,q.2,Sadd,neg,e]
    ring

#print axioms Good.mul
#print axioms Sadd
#print axioms Sshift
#print axioms Asum
#print axioms Bsum
end Burnside5.Burnside.Cover
