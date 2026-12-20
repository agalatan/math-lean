// TwoTriples.mjs
// Adapted and extended from Support.mjs and Multiplicity.mjs of
// agalatan/math-lean at b7f4678. See README.md and LICENSE.
// Symmetric reference roots, projective moments, split labels and rank tests.
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
const degree=10
assert([10,11].includes(degree))
const N=2<<degree, rootCap=2<<(degree-4)
const width=i=>1<<(31-Math.clz32(i))
const mod=k=>(k%5+5)%5
function times(a,b,cap=N) {
  const out=new Uint8Array(cap)
  for(let i=1;i<a.length && i<cap;i++) if(a[i])
    for(let j=1;j<b.length && i*width(j)<cap;j++) if(b[j]) {
      const k=(i-1)*width(j)+j
      out[k]=(out[k]+a[i]*b[j])%5
    }
  return out
}
function series(w,cap) {
  const a=new Uint8Array(cap)
  a[1]=1
  for(const c of w){
    const bit=Number(c.toLowerCase()==='y')
    if(c==='x'||c==='y'){
      for(let i=cap/2-1;i>=1;i--)a[2*i+bit]=(a[2*i+bit]+a[i])%5
    }else{
      for(let i=1;i<cap/2;i++)a[2*i+bit]=mod(a[2*i+bit]-a[i])
    }
  }
  return a
}
const inv=w=>[...w].reverse().map(c=>c.toUpperCase()===c?c.toLowerCase():c.toUpperCase()).join('')
const comm=(a,b)=>inv(a)+inv(b)+a+b
const lyndon=w=>[...w].every((_,i)=>!i||w<w.slice(i))
function bracket(w) {
  if(w.length===1)return w
  let i=1
  while(!lyndon(w.slice(i)))i++
  return comm(bracket(w.slice(0,i)),bracket(w.slice(i)))
}
// Pairs (1,t) and (0,1). Using y^(t/2) x y^(t/2) sets the log area to zero.
const dirs=['x','yyyxyyy','yxy','yyyyxyyyy','yyxyy','y']
const gens=[]
for(let i=4;i<rootCap;i++) {
  const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
  if(lyndon(w))gens.push([w.length-1,series(bracket(w),rootCap)])
}
for(const c of ['x','y'])gens.push([4,series(c.repeat(5),rootCap)])
// Put the two fifth powers in weight order, alongside the weight-five brackets.
gens.sort((a,b)=>a[0]-b[0])
function fifth(a) {
  a=a.slice()
  a[1]=0
  const square=times(a,a)
  return times(times(square,square),a)
}
// Keep every coefficient from degree five onwards.
function project(a){return a.slice(32)}
function log5(a){
  const v=fifth(a),s=times(v,v)
  return project(v.map((k,i)=>(k+2*s[i])%5))
}
function span(previous) {
  const piv=new Map(previous)
  function push(v) {
    v=v.slice()
    for(let j=0;j<v.length;j++)if(v[j]){
      const row=piv.get(j)
      if(!row){
        const t=[0,1,3,2,4][v[j]]
        for(let i=j;i<v.length;i++)v[i]=v[i]*t%5
        piv.set(j,v)
        return true
      }
      const c=5-v[j]
      for(let i=j;i<v.length;i++)v[i]=(v[i]+c*row[i])%5
    }
    return false
  }
  return {push,piv}
}
// In degree n the additive coproduct splits a word in all ways preserving
// relative order in each of two subsequences. Keep multiplicities.
function checkPrimitives(n,expected){
  const m=1<<n, split=new Map()
  for(let col=0;col<m;col++)for(let mask=1;mask<m-1;mask++){
    let left=1, right=1
    for(let i=n-1;i>=0;i--){
      const bit=(col>>i)&1
      if(mask>>i&1) left=left*2+bit
      else right=right*2+bit
    }
    const key=left*(2*m)+right
    if(!split.has(key))split.set(key,new Uint8Array(m))
    const row=split.get(key)
    row[col]=(row[col]+1)%5
  }
  const rel=span(), lie=span()
  for(const row of split.values())rel.push(row)
  assert.equal(m-rel.piv.size,expected)
  for(const [cost,z] of gens)if(cost===n-1){
    assert.equal(z[1],1)
    assert(z.slice(2,m).every(t=>!t))
    const v=z.slice(m,2*m)
    for(const row of split.values())
      assert.equal(row.reduce((t,c,i)=>t+c*v[i],0)%5,0)
    assert(lie.push(v))
  }
  assert.equal(lie.piv.size,expected)
}
for(let n=2;n<=degree-4;n++)checkPrimitives(n,[0,0,1,2,3,8,9,18][n])
// Check the independent fifth tensor powers used for the factor count.
const tensors=span()
for(const s of dirs)assert(tensors.push(fifth(series(s,rootCap)).slice(32,64)))

// Visit the lower set of the Newton interpolation grid, including its origin.
function rows(s) {
  const {piv,push}=span()
  let ct=0
  function visit(a,k,budget) {
    ct++
    push(log5(a))
    for(let j=k;j<gens.length;j++){
      const [cost,b]=gens[j]
      let z=a
      for(let e=1;e<=4 && e*cost<=budget;e++){
        z=times(z,b,rootCap)
        visit(z,j+1,budget-e*cost)
      }
    }
  }
  visit(series(s,rootCap),0,degree-5)
  assert.equal(ct,degree===10?59:134)
  assert.equal(piv.size,s?(degree===10?57:128):(degree===10?1:3))
  return [...piv.values()]
}
const x='x', v='Yxy'
const d=x+v+inv(x)+inv(v)
function free(w) {
  const a=[]
  for(const z of w)if(a.length && a.at(-1)===inv(z))a.pop()
  else a.push(z)
  return a.join('')
}
const word=comm(comm(comm(x,d),d),d)
let cyclic=free(word)
assert.equal(cyclic.length,90)
assert.equal(cyclic.slice(0,19),'YxyxYXyXYxyxYXyXYxy')
while(cyclic[0]===inv(cyclic.at(-1)))cyclic=cyclic.slice(1,-1)
assert.equal(cyclic,'XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX')
console.log('Degree',degree,'cyclic word',cyclic.length,cyclic)
const target=series(comm(comm(comm('x',d),d),d),N)
target[1]=0
assert(target.slice(0,1024).every(x=>!x)&&target.some(x=>x))
const ids=dirs.map((_,i)=>i),digits=ids.slice(0,5),reference=s=>series(s,rootCap),multiply=(a,b)=>times(a,b,rootCap)
const cut = (v,d)=>v.slice(0,(2<<d)-32)
const subtract = (v,w)=>v.map((x,j)=>mod(x-w[j]))
const add = (v,w,k=1)=>v.map((x,j)=>mod(x+k*w[j]))
const size = S=>S.piv.size
const indices = (n,k)=>Array.from({length:k},(_,i)=>Math.floor(n/5**i)%5)
assert.deepEqual(gens.slice(0,7).map(g=>g[0]),[1,2,2,3,3,3,4])
const roots = dirs.map(s=>{
  let a=reference(s)
  return digits.map(()=>{
    const val=a
    a=multiply(a,gens[0][1])
    return val
  })
})
const logs = roots.map(row=>row.map(log5))

// Fixed initial labels cancel within a pair. Evaluate the difference
// from the prefix alone on the Newton lower set, retaining all other labels.
function differences(base,start,keep) {
  const S=span()
  function visit(a,prefix,k,budget) {
    if(k>start && gens[k-1][0]>keep)S.push(subtract(log5(a),log5(prefix)))
    for(let j=k;j<gens.length;j++){
      const [cost,b]=gens[j]
      let z=a
      for(let e=1;e<=4 && e*cost<=budget;e++){
        z=multiply(z,b)
        visit(z,cost<=keep?z:prefix,j+1,budget-e*cost)
      }
    }
  }
  visit(base,base,start,degree-5)
  return [...S.piv.values()]
}
function linear(base,cost,d) {
  const ref=log5(base)
  return gens.filter(g=>g[0]===cost).map(([,b])=>
    cut(subtract(log5(multiply(base,b)),ref),d))
}
const T=project(target), zero=rows('')
function space(vs,stage) {
 const S=span()
 for(let v of vs)S.push(stage?cut(v,stage):v)
 return S
}
const masks=n=>Array.from({length:64},(_,i)=>ids.filter(j=>i>>j&1)).filter(l=>l.length===n)
const without=(a,b)=>a.filter(i=>!b.includes(i))
const inv5=[0,1,3,2,4]
const conjugate=[]
// Include both possible degree-eleven directions from simultaneous conjugation.
if(degree===11)for(let bit=0;bit<2;bit++){
 let v=new Uint8Array(T.length)
 for(let i=1024;i<2048;i++){
   let l=i+1024+1024*bit-32, r=i*2+bit-32
   v[l]=mod(v[l]-target[i])
   v[r]=mod(v[r]+target[i])
 }
 conjugate.push(v)
}
const extra=[...zero,...conjugate]
const zeros=()=>new Uint8Array(T.length)
function label(a,p){
 for(let j=0;j<p.length;j++)for(let k=0;k<mod(p[j]);k++)a=multiply(a,gens[j+1][1])
 return log5(a)
}

// At either cutoff use all coordinates for the support test.
function support() {
  const lines=dirs.map(rows)
  const n=degree===10 ? 3 : 4
  const combinations=masks(n)
  for(const subset of combinations){
    const U=space([...zero,...subset.flatMap(i=>lines[i])])
    assert.equal(size(U),degree===10?154:364)
    assert(U.push(T))
  }
  console.log('Excluded smaller supports',n,combinations.length)
  return lines
}
const lines=support()

function fiveTriples(){
  const U = gens.slice(1,3), V = gens.slice(3,6)
  function act(b,g,t){
    for(let i=0;i<mod(t);i++)b=multiply(b,g)
    return b
  }
  const axes=ids.map(i=>i<5?[1,i]:[0,1])
  const base=roots
  const A=logs
  const B=base.map(row=>row.map(b=>U.map(([,u])=>subtract(log5(multiply(b,u)),log5(b)))))
  const C=base.map(row=>row.map(b=>V.map(([,v])=>subtract(log5(multiply(b,v)),log5(b)))))
  function difference(v){
    return add(add(v[1],v[4]),v[0],-2).map(t=>mod(3*t))
  }
  const drift=B.map(row=>U.map((_,j)=>subtract(row[1][j],row[0][j])))
  const shift=axes.map(([r,s])=>[mod(-3*r),mod(3*s)])
  const linear = ids.map(l=>axes.map(([r,s])=>l===5?r:mod(s-l*r)))
  for(const m of linear){
    const used=ids.filter(i=>m[i])
    const S=space(used.flatMap(i=>B[i][0]),7)
    assert.equal(size(S),10)
    const H=space(used.flatMap(i=>C[i][0].concat(drift[i])),8)
    assert.equal(size(H),23)
    let w=zeros()
    for(const i of used)w=add(w,difference(A[i]),m[i])
    assert(!cut(w,7).some(Boolean))
    for(const j of [0,1]){
      let h=zeros()
      for(const i of used){
        w=add(w,drift[i][j],m[i]*shift[i][j])
        h=add(h,drift[i][j],m[i])
      }
      assert(!cut(h,8).some(Boolean))
    }
    assert(!cut(w,8).some(Boolean))
  }
  // Restrict all vectors to the pivot coordinates of the full support space.
  const all=space([...lines.flat(),...zero,T])
  const cols=[...all.piv.keys()]
  const narrow=v=>Uint8Array.from(cols,j=>v[j])
  const target=narrow(T)
  const tails=base.map(row=>row.slice(0,2).flatMap(b=>
    gens.slice(6).map(([,g])=>narrow(subtract(log5(multiply(b,g)),log5(b))))))
  // Rows for each global slope and occupied line.
  // On each exceptional line keep the forced low means only.
  const variations=ids.map(i=>{
    const f=(a,u,v=[])=>narrow(label(roots[i][a],[...u,...v]))
    const cubics=[[1,0],[0,1],[1,1]],quartics=[[1,0,0],[0,1,0],[0,0,1]]
    const mixed=cubics.slice(0,2).flatMap(u=>quartics.map(v=>
      add(subtract(f(0,u,v),f(0,u)),subtract(f(0,[0,0]),f(0,[0,0],v)))))
    const quadratic=cubics.flatMap(u=>[0,1].map(a=>
      add(add(f(a,u),f(a,u.map(e=>-e))),f(a,[0,0]),-2)))
    const cubic=U.flatMap((_,j)=>{
      const r=B[i].map(z=>narrow(z[j]))
      return [difference(r),digits.reduce((v,a)=>add(v,r[a],a),new Uint8Array(target.length))]
    })
    const quartic=V.flatMap((_,j)=>{
      const r=C[i].map(z=>narrow(z[j]))
      return [subtract(r[1],r[0]),subtract(r[4],r[0])]
    })
    return [...mixed,...quadratic,...cubic,...quartic]
  })
  let trials=0
  const patterns=[]
  for(let n=0;n<25;n++){
    const Q=indices(n,2)
    const tables=ids.map(i=>{
      const R=digits.map(a=>U.reduce((b,[,g],j)=>act(b,g,a*(Q[j]+shift[i][j])),base[i][a]))
      const F=R.map(b=>narrow(log5(b)))
      const changes=[...U,...V,...V].map(([,g],k)=> {
        const plus=[0,1,4].map(a=>subtract(narrow(log5(act(R[a],g,k>=5?a:1))),F[a]))
        return difference([plus[0],plus[1],null,null,plus[2]])
      })
      const switcher=F.reduce((s,v)=>add(s,v))
      return {changes,offset:difference(F),switcher}
    })
    for(const m of linear){
      const used=ids.filter(i=>m[i])
      const S=space([...zero.map(narrow),...used.flatMap(i=>[
        ...tails[i],...tables[i].changes,tables[i].switcher
      ])])
      let offset=new Uint8Array(target.length)
      for(const i of used)offset=add(offset,tables[i].offset,m[i])
      S.push(offset)
      patterns.push(size(S))
      for(const mask of masks(3))if(mask.every(i=>used.includes(i))){
        const R=span(S.piv)
        for(const i of mask)for(const row of variations[i])R.push(row)
        assert.equal(size(R),143)
        assert(R.push(target))
        trials++
      }
      assert(S.push(target))
    }
  }
  assert.equal(trials,1500)
  console.log('Two triples and three unrestricted occupied lines. 1500 systems, rank 143 -> 144.')
  assert.deepEqual(patterns,Array(150).fill(118))
  console.log('Five triples, nonzero second moment. 150 systems, rank 118 -> 119.')
}
if(degree===10)fiveTriples()
