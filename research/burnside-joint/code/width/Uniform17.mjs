// Uniform17.mjs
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
const addTo=(v,w,k=1)=>{
  for(let j=0;j<v.length;j++)v[j]=mod(v[j]+k*w[j])
  return v
}
const subtract = (v,w)=>add(v,w,-1)
const add = (v,w,k=1)=>addTo(v.slice(),w,k)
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
const without=(a,b)=>a.filter(i=>!b.includes(i))
function label(a,p){
 for(let j=0;j<p.length;j++)for(let k=0;k<mod(p[j]);k++)a=multiply(a,gens[j+1][1])
 return log5(a)
}

// At either cutoff use all coordinates for the support test.
const all=space([...dirs.flatMap(rows),T])
const columns=[...all.piv.keys()].sort((a,b)=>a-b)
const narrow=v=>Uint8Array.from(columns,j=>v[j])
const goal=narrow(T)
function append(S,rows) {
  const A=span(S.piv)
  for(const z of rows)A.push(z)
  return A
}
function timesK(v,k){return v.map(x=>mod(k*x))}
function quotient(A){
  const piv=[...A.piv].sort(([i],[j])=>i-j)
  const keep=Array.from(goal.keys()).filter(j=>!A.piv.has(j))
  return v=>{
    v=v.slice()
    for(const [j,row] of piv)if(v[j]){
      const c=5-v[j]
      for(let l=j;l<v.length;l++)v[l]=(v[l]+c*row[l])%5
    }
    return Uint8Array.from(keep,j=>v[j])
  }
}
function hit(S,v=goal){return !span(S.piv).push(v)}
const table=roots.map(r=>r.map(b=>Array.from({length:25},(_,j)=>narrow(label(b,indices(j,2))))))
const F=(i,a,x,y)=>table[i][a][mod(x)+5*mod(y)]
const unit=i=>[0,1,2].map(j=>Number(j===i))
const valL=(i,a,x,y)=>[0,1,2].map(j=>narrow(subtract(label(roots[i][a],[x,y,...unit(j)]),label(roots[i][a],[x,y]))))
const next=roots.map(r=>r.map(b=>differences(b,3,3).map(narrow)))
const quarters=roots.map((r,i)=>r.map((_,a)=>valL(i,a,0,0)))
const mix=[[1,0],[0,1]].map(([x,y])=>roots.map((r,i)=>r.map((_,a)=>valL(i,a,x,y).map((w,j)=>subtract(w,quarters[i][a][j])))))
const d9=columns.filter(j=>j<(2<<9)-32).length
const dirs2=[[0,1],...digits.map(x=>[1,x])]
const central=(i,a,x,y)=>add(add(F(i,a,x,y),F(i,a,-x,-y)),F(i,a,0,0),-2)
const moments=roots.map((r,i)=>r.map((_,a)=>dirs2.map(([x,y])=>central(i,a,x,y))))
const powers=digits.slice(1)
const polys=Array.from({length:625},(_,p)=>{
  const [b,c,e,f]=indices(p,4)
  return digits.map(t=>mod(b*t+c*t*t)+5*mod(e*t+f*t*t))
})
// start.mjs
const diffBySlot=roots.map((r,i)=>r.map((_,a)=>quarters[i][a].map((w,j)=>subtract(w,quarters[i][0][j]))))
const cube=table.map((r,i)=>polys.map(p=>p.map((t,a)=>r[a][t]).reduce((a,b)=>add(a,b))))
const M=(i,a=0)=>mix.flatMap(m=>m[i][a])
const unrestricted=i=>[...cube[i],...M(i),...diffBySlot[i].flat(),...moments[i].flat()]
const compress=rows=>[...space(rows).piv.values()]
const allC=compress(next.flat(2))
const any=dirs.map((_,i)=>compress(unrestricted(i)))
const k0=dirs.map((_,i)=>compress([...moments[i][0],...M(i)]))
const ka=dirs.map((_,i)=>compress([...moments[i].flat(),...M(i),...diffBySlot[i].flat()]))
const stats={}
function count(...k){stats[k]=(stats[k]||0)+1}
// Final integer check for uniform lines, plus the five-line modular result.
const lo=rows=>space(rows.map(z=>z.slice(0,d9)))
const mh=(j,h)=>[0,1,2].map(b=>add(timesK(mix[0][j][0][b],dirs2[h][0]),mix[1][j][0][b],dirs2[h][1]))
const low8=v=>v.slice(0,columns.filter(j=>j+32<(2<<8)).length)
const quartic=ids.map(i=>quarters[i][0].map(low8))
assert.equal(size(space(quartic.flat())),15)
for(const j of [0,1,2])assert(quartic.map(m=>m[j]).reduce((a,b)=>add(a,b)).every(x=>!x))
for(const i of ids)for(const a of digits){
  assert.deepEqual(quarters[i][a].map(low8),quartic[i])
  assert.deepEqual(M(i,a),M(i))
  for(const h of ids)assert.deepEqual(moments[i][a][h].slice(0,d9),moments[i][0][h].slice(0,d9))
}
// S contains the unrestricted higher tails, arbitrary uniform profiles,
// all nonlinear cubic terms, all mixed terms and zero-total quartics on line i.
const survive=[]
for(const i of ids){
 const S=space([...allC,...any[i]])
 assert.equal(size(S),106)
 assert(!hit(S))
 const others=without(ids,[i])
 for(const j of others){
   // One mark with at most four roots. A split line has zero cubic
   // sums in each slot by the zeroth and first cubic moments.
   const A=append(S,ka[j])
   assert.equal(size(A),122)
   assert(!hit(A))
   count('one')
   for(const z of others)if(z>j){
     // Normalize the two single labels to zero by simultaneous conjugation.
     const B=append(S,[...k0[j],...k0[z]])
     assert.equal(size(B),124)
     assert(!hit(B))
     count('two')
   }
 }
 // Five marks with one 2+2 split and two triples. The two triple
 // quadratic tensors inject modulo arbitrary quartic differences on j.
 for(const j of others){
   const R=lo([...allC,...any[i],...M(j),...diffBySlot[j].flat()])
   for(const a of others)for(const b of others)if(a<b&&a!==j&&b!==j){
      const U=append(R,[...moments[a][0],...moments[b][0]].map(v=>v.slice(0,d9)))
      assert.equal(size(U)-size(R),6)
      count('split')
   }
 }
 // Four single-label marks. Any three quadratic tensors inject.
 const R=lo([...allC,...any[i]])
 const countRank=q=>size(append(R,q.map(v=>v.slice(0,d9))))-size(R)
 for(const omit of others){
   const marks=without(others,[omit])
   for(const j of marks){
     assert.equal(countRank(without(marks,[j]).flatMap(t=>moments[t][0])),9)
     count('three')
   }
   assert.equal(countRank(marks.flatMap(t=>moments[t][0])),9)
   for(const h of ids)assert.equal(countRank(marks.map(t=>moments[t][0][h])),3)
   // Nonzero tensors therefore have a common projective direction h.
   const W=space([...next[i].flat(),...any[i]])
   for(let n=0;n<25;n++){
     const a=[0,0,...indices(n,2)]
     const Z=append(W,marks.flatMap((t,j)=>next[t][a[j]]))
     const broad=append(Z,marks.flatMap((t,j)=>[...M(t),...moments[t][a[j]]]))
     if(!hit(broad))continue
     for(const h of ids){
        const P=append(Z,marks.flatMap((t,j)=>[...mh(t,h),moments[t][a[j]][h]]))
        if(hit(P)){
          assert.equal(i,0)
          assert.equal(h,1)
          survive.push({i,h,marks,a})
        }
     }
   }
 }
}
assert.deepEqual(stats,{one:30,two:60,split:180,three:120})
assert.equal(survive.length,125)
console.log('Degree ten with V = 0',stats,'four triples to refine',survive.length)
// At four triples the uniform line has no repeated slot. Use its actual
// prescribed cubic labels to restrict the 15 quartic columns.
let candidates=0
for(const {i,h,marks,a} of survive){
 const A=space([...next[i].flat(),...marks.flatMap((t,j)=>[...next[t][a[j]],...mh(t,h),moments[t][a[j]][h]])])
 const q0=quotient(A),T0=q0(goal)
 const quarters0=quarters[i].map(r=>r.map(q0))
 const mixed=mix.map(m=>m[i][0].map(q0))
 const tab0=table[i].map(r=>r.map(q0))
 const Z=append(A,[...diffBySlot[i].flat(),...M(i)])
 const q=quotient(Z),T=q(goal)
 const tab=table[i].map(r=>r.map(q))
 for(const p of polys){
   const v=p.map((t,a)=>tab[a][t]).reduce((a,b)=>add(a,b))
   const weights=powers.filter(k=>v.every((x,j)=>mod(k*x-T[j])===0))
   if(!weights.length)continue
   const f=p.map((t,a)=>tab0[a][t]).reduce((a,b)=>add(a,b))
   const B=space(quarters0.flatMap((r,a)=>r.map((v,j)=>add(add(
     subtract(v,quarters0[0][j]),mixed[0][j],p[a]%5),mixed[1][j],Math.floor(p[a]/5)))))
   for(const k of weights){
     assert(!hit(B,add(T0,f,-k)))
     candidates++
   }
 }
}
assert.equal(candidates,3700)
console.log('No refinements among',candidates,'weighted profiles.')
