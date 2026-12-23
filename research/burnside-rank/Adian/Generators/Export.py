from Prep import *
out=Path(__file__).parent
def enc(s,n):
    assert all(0<=i<2**n for i in s)
    return hex(sum(i<<(n*j) for j,i in enumerate(s)))
def seq(s):
    if not s:return '[]'
    return 'unpack '+str(len(s))+' '+enc(s,14)
def get(f,arr,b):
    ns=[enc(arr[j:j+32],b)for j in range(0,len(arr),32)]
    return f'def {f} (i : ℕ) : ℕ :=\n  let packed := {branches(ns,"i/32")}\n  (packed >>> ({b}*(i%32))) % {2**b}\n'
def branches(a,x='i',depth=0,l=0):
    if len(a)==1:return a[0]
    k=len(a)//2
    return f'(if {x} < {l+k} then {branches(a[:k],x,depth+1,l)} else {branches(a[k:],x,depth+1,l+k)})'
def emit():
    s="""import Audit4.Actions
namespace Wheel125.Cubic
set_option linter.style.longLine false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
def unpack : ℕ → ℕ → Seq
  | 0, _ => []
  | n+1, z => (z%16384) :: unpack n (z >>> 14)
def bits : ℕ → ℕ → W
  | 0, _ => []
  | n+1, z => decide (z%2=1) :: bits n (z >>> 1)
"""
    rep=[r.rep[i] for i in range(625)]
    s+=get('shape',[len(w)for w in rep],5)
    s+=get('letters',[int('0'+''.join(str(int(c=='y'))for c in w[::-1]),2)for w in rep],20)
    s+=get('key',O,11)+get('addr',[posn.get(i,0)for i in range(1250)],10)
    s+=f'def twig (j : ℕ) := decide (j<1250) && Nat.testBit {enc([int(i in r.tree) for i in range(1250)],1)} j\n'
    s+='def deps (i : ℕ) : Seq := '+branches([seq(a[1:]) for a in sparse])+'\n'
    s+="""def rep (j : ℕ) : W := bits (shape j) (letters j)
def lowRow (j : ℕ) : Seq :=
  let t := if j<6875 then start low 625 j else route low 0 (mark (j-6875))
  t.filter fun i => !(twig i)
def tab : Table := ⟨key,deps,lowRow,626,10000⟩
theorem origin : rep 0 = [] := by rfl
theorem treeTest : ∀ i : Fin 1250, twig i.val = true →
    rep (low (i.val/2) (decide (i.val%2=1))) =
    rep (i.val/2) ++ [decide (i.val%2=1)] := by decide +kernel
theorem covering : ∀ i : Fin 1250, twig i.val = true ∨
    (addr i.val < 626 ∧ key (addr i.val) = i.val) := by decide +kernel
#print axioms covering
end Wheel125.Cubic
"""
    (out/'Forest.lean').write_text(s)

    groups=[]
    for j,(use,more,pad)in enumerate(R):
        pad=[t for t in pad if t not in r.tree]
        if not groups or groups[-1][1]+len(pad)>3500 or j-groups[-1][0]>59:groups.append([j,0,[]])
        groups[-1][2].append(f'  ⟨{seq(use)}, {seq(pad)}⟩')
        groups[-1][1]+=len(pad)
    s="""import Audit4.Forest
namespace Wheel125.Cubic
set_option linter.style.longLine false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000
"""
    names=[]
    for j,h,ls in groups:
        s+=f'private def chunk{j} : List Cert := [\n'+',\n'.join(ls)+' ]\n'
        s+=f'private theorem cert{j} : tab.valid {j} {j+len(ls)} :=\n  tab.batch _ _ chunk{j} (by decide +kernel) (by decide +kernel)\n'
        names.append(f'cert{j}')
    print('chunks',[(j,h)for j,h,ls in groups])
    s+='theorem swept : tab.valid 0 tab.bound :=\n  '+chain(names)+'\n#print axioms swept\nend Wheel125.Cubic\n'
    (out/'Swept.lean').write_text(s)
def chain(l):
    if len(l)==1:return l[0]
    k=len(l)//2
    return '(Table.join '+chain(l[:k])+' '+chain(l[k:])+')'
if __name__=='__main__':emit()
