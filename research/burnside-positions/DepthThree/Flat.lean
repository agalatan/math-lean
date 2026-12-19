-- codex-2f29. Products of restricted fifth powers have constant coordinates.
import Power

namespace Burnside5.Burnside.Cover

def Flat (l : K) (w : W) : Prop :=
  w.s = 0 ∧ ∀ i, (w.r i).a = 0 ∧ (w.r i).b = 0 ∧ (w.r i).c = (w.r 0).c ∧
    (l = 0 → (w.r i).c = 0 ∧ (w.r i).d = (w.r 0).d)

theorem flat_one (l : K) : Flat l 1 := ⟨rfl,fun _ => ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩⟩

theorem Flat.mul {u v : W} {l : K} (p : Flat l u) (q : Flat l v) : Flat l (u*v) := by
  refine ⟨show u.s+v.s = 0 by rw [p.1,q.1,add_zero],fun i => ?_⟩
  obtain ⟨a,b,c,d⟩ := p.2 i
  obtain ⟨f,g,h,k⟩ := q.2 i
  simp only [wmul,pmul,q.1,add_zero,a,b,f,g,(p.2 0).1,zero_mul,mul_zero,
    zero_pow (by decide : 2 ≠ 0),c,h,true_and]
  intro hl
  simp only [(p.2 0).2.2.2 hl |>.1,(q.2 0).2.2.2 hl |>.1,(d hl).2,(k hl).2,add_zero,and_self]

private theorem uniform {s : K} (hs : s ≠ 0) (f : K → K)
    (step : ∀ i, f (i+s) = f i) (j : K) : f j = f 0 := by
  have add (i : K) : f (i*s) = f 0 := by
    rcases k_cases i with rfl|rfl|rfl|rfl|rfl
    · rw [zero_mul]
    · rw [show (1:K)*s = 0+s by ring,step]
    · rw [show (2:K)*s = 0+s+s by ring,step,step]
    · rw [show (3:K)*s = 0+s+s+s by ring,step,step,step]
    · rw [show (4:K)*s = 0+s+s+s+s by ring,step,step,step,step]
  simpa only [div_mul_cancel₀ _ hs] using add (j/s)

theorem flat_power (l : K) (w : W) (h : l = 0 → Good w)
    (a : S (A w) = 0) (b : S (B w) = 0) : Flat l (w^5) := by
  by_cases hs : w.s = 0
  · rw [zero_shift w hs]
    exact flat_one l
  have ha (i : K) : ((w^5).r i).a = 0 := by
    rw [row]
    exact (perm (A w) i w.s hs).trans a
  have hb (i : K) : ((w^5).r i).b = 0 := by
    rw [row]
    exact (perm (B w) i w.s hs).trans b
  have e (i : K) : (w^5).r (i+w.s) * w.r i = w.r i * (w^5).r i := by
    have e' := congrArg (fun z : W => z.r i) ((Commute.refl w).pow_left 5).eq
    simpa only [wmul,shift5,add_zero] using e'
  have hc : ∀ i, ((w^5).r i).c = ((w^5).r 0).c := by
    apply uniform hs (fun j => ((w^5).r j).c)
    intro i
    have u := congrArg P.c (e i)
    simp only [pmul,ha,hb,zero_mul,mul_zero,add_zero,add_comm (w.r i).c] at u
    exact add_right_cancel u
  refine ⟨shift5 w,fun i => ⟨ha i,hb i,hc i,fun hl => ?_⟩⟩
  have cz (k : K) := (hc k).trans (zero_c w hs (h hl) a)
  refine ⟨cz i,uniform hs (fun j => ((w^5).r j).d) ?_ i⟩
  intro k
  have u := congrArg P.d (e k)
  simp only [pmul,ha,hb,cz,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,
    add_zero,add_comm (w.r k).d] at u
  exact add_right_cancel u

#print axioms flat_power
#print axioms Flat.mul
#print axioms flat_one
end Burnside5.Burnside.Cover
