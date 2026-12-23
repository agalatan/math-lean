from Export import *
e,c=json.load(open('bigres.json'))
pad=[int(i) for i,a in c.items() for _ in range(a//5)]
use=e+[34375+int(i) for i,a in c.items()for _ in range(-a//5)]
print(len(use),len(pad),len(e),max(e),len(set(e)))

rr=Sweep(3125)
def chain(xs):
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    return "(combine "+chain(xs[:k])+" "+chain(xs[k:])+")"
head="""import Audit4.Parts
namespace Wheel125.Cubic
set_option linter.style.longLine false
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
"""
s=head
def pack(xs,k,tag,fn):
    global s
    ts=[]
    for j in range(0,len(xs),k):
        a=xs[j:j+k]
        x=[i for v in a for i in fn(v)]
        n=hex(sum(1<<(16*i)for i in x))
        sym=tag+str(j)
        s+=f'private theorem {sym} : Piece {tag} {n} {len(x)} :=\n  piece (unwide {len(a)} {enc(a,16)}) (by decide +kernel)\n'
        ts.append(sym)
    return chain(ts)
w=pack(use,250,'wide',lambda i:rr.words[i] if i<34375 else [i-34375]*5)
z=pack(pad,600,'unitRow',lambda i:[i])
s+=f"""theorem wideOK : ∃ t, accurate wide (route high 0 rho) t = true :=
  stitch {w} {z} (by decide +kernel)
#print axioms wideOK
end Wheel125.Cubic
"""
(out/'Bundle.lean').write_text(s)
reps=[rr.rep[i] for i in range(3125)]
print(max(map(len,reps)))
s=head.replace('import Audit4.Parts','import Audit4.Forest')
s=s.replace('32768','65536').replace('32000000','100000000')
s+=get('shapeH',[len(w)for w in reps],5)
s+=get('lettersH',[int('0'+''.join(str(int(c=='y'))for c in w[::-1]),2)for w in reps],24)
s+="""def hiRep (j : ℕ) : W := bits (shapeH (j%3125)) (lettersH (j%3125))
theorem hOrigin : hiRep 0 = [] := by rfl
theorem hReach (p : ℕ) : walk high 0 (hiRep p) = p % 3125 := by
  have h : ∀ i : Fin 3125, walk high 0 (hiRep i.val) = i.val := by decide +kernel
  have e := h ⟨p%3125,by omega⟩
  simp only [hiRep,Nat.mod_mod] at e ⊢
  exact e
#print axioms hReach
end Wheel125.Cubic
"""
(out/'Reps.lean').write_text(s)
