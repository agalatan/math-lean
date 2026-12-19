// Five17.mjs
// Adapted from FourTriples.mjs, itself extended from Support.mjs and Multiplicity.mjs of
// agalatan/math-lean at b7f4678. See README.md and LICENSE.
// Symmetric reference roots, projective moments, split labels and rank tests.
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
const degree=11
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

function quotient(A,n){
 const piv=[...A.piv].sort(([i],[j])=>i-j)
 const keep=Array.from({length:n},(_,j)=>j).filter(j=>!A.piv.has(j))
 const q=v=>{
  v=v.slice()
  for(const [j,row] of piv)if(v[j]){
    const c=5-v[j]
    for(let i=j;i<v.length;i++)v[i]=(v[i]+c*row[i])%5
  }
  return Uint8Array.from(keep,j=>v[j])
 }
 return Object.assign(q,{n:keep.length,keep})
}
function comb(rows,c){
 const out=new Uint8Array(rows[0].length)
 for(let i=0;i<c.length;i++) if(c[i])for(let j=0;j<out.length;j++)out[j]=(out[j]+rows[i][j]*c[i])%5
 return out
}
function solve(rows,b){
 const s=span(),m=rows.length,n=b.length,ker=[]
 for(let i=0;i<=m;i++){
  const row=new Uint8Array(n+m+1)
  row.set(i===m?b:rows[i])
  row[n+i]=1
  s.push(row)
 }
 for(const [j,v] of s.piv)if(j>=n)ker.push(v.slice(n))
 const i=ker.findIndex(v=>v[m])
 if(i===-1)return
 const p=ker.splice(i,1)[0],c=p.slice(0,m).map(z=>mod(-inv5[p[m]]*z))
 return {c,ker:ker.map(v=>add(v.slice(0,m),c,v[m]))}
}
const nz=[1,2,3,4]
const targets=[]
for(const a of nz)for(const b of digits)for(const c of nz){
 const x='x'.repeat(a),l='x'.repeat(mod(3*b)),y=l+'y'.repeat(c)+l,v=inv(y)+x+y,d=x+v+inv(x)+inv(v)
 const scaled=series(comm(comm(comm(x,d),d),d),N)
 const f=project(scaled).map(t=>mod(t*inv5[mod(a**7*c**3)]))
 assert.deepEqual(cut(f,10),cut(T,10))
 if(!targets.some(t=>!space(conjugate).push(subtract(f,t))))targets.push(f)
}
console.log("Distinct targets up to conjugation",targets.length)
assert.equal(targets.length,16)
const code=L=>L.map(row=>row.join('')).sort().join('')
function append(S,rows){const R=span(S.piv);for(const v of rows)R.push(v);return R}
const range=n=>Array.from({length:n},(_,i)=>i)
const unit=(n,i)=>range(n).map(j=>+(j===i))
const all=space([...dirs.flatMap(rows),...extra,...targets])
const columns=[...all.piv.keys()].sort((a,b)=>a-b)
const project2=v=>Uint8Array.from(columns,j=>v[j])
const at=d=>columns.filter(j=>j+32<(2<<d)).length
const goal=project2(T), extra2=extra.map(project2)
const timesk=(v,k)=>v.map(t=>mod(t*k))
const vals=roots.map(r=>r.map(b=>{
 const f=p=>project2(label(b,p))
 const base=f([])
 const uv=range(5).map(j=>subtract(f(unit(5,j)),base))
 const vals=range(25).map(j=>f(indices(j,2)))
 const B=differences(b,1,2).map(project2)
 const C=differences(b,1,3).map(project2)
 return {base,f,uv,vals,B,C}
}))
const slots=L=>L.map(([i,a,k])=>({i,a,k,...vals[i][a]}))
const offset=R=>comb(R.map(r=>r.base),R.map(r=>r.k))
console.log('total',columns.length,range(degree-4).map(j=>at(j+5)))
const s10=v=>v.slice(0,at(10)),g10=s10(goal),z10=extra2.map(s10)
const grid=vals.map((r,l)=>r.map((v,a)=>{
 const h=(x,y)=>s10(v.vals[mod(x)+5*mod(y)])
 const tail=v.C.map(s10)
 const F=(x,y,j)=>subtract(s10(v.f([x,y,...unit(3,j)])),h(x,y))
 const V=range(3).map(j=>F(0,0,j))
 const M=[[1,0],[0,1]].map(([x,y])=>range(3).map(j=>subtract(F(x,y,j),V[j])))
 const Q=[[1,0],[1,1],[0,1]].map(([x,y])=>add(add(h(x,y),h(-x,-y)),h(0,0),-2))
 Q[1]=subtract(subtract(Q[1],Q[0]),Q[2])
 return {V,M,Q,tail,v}
}))
function* affine(sol){
 if(!sol)return
 const {c,ker}=sol
 if(!ker.length){yield c;return}
 for(let i=0;i<5**ker.length;i++)yield add(c,comb(ker,indices(i,ker.length)))
}

// Initial degree-ten screens for all cases outside the horizontal split.
const chooseSlots=(k,n)=>range(1<<n).map(j=>range(n).filter(i=>(j>>i)&1)).filter(s=>s.length===k)
const pairs17=chooseSlots(2,5),triples17=chooseSlots(3,5)
const maskD=chooseSlots(3,7).filter(z=>z[1]<3)
const maskT=chooseSlots(3,4)
function screen17(L,checks,cubic=[]){
  const r=L.map(([i,a])=>grid[i][a])
  const s=space([...z10,...r.flatMap(t=>t.B10??=[...space(t.v.B.map(s10)).piv.values()]),...cubic.flatMap(j=>r[j].v.uv.slice(0,2).map(s10))])
  function miss(allowed){return append(s,allowed.flatMap(j=>r[j].Q)).push(g10)}
  if(miss([...new Set(checks.flat())]))return true
  return checks.every(miss)
}
function gate(){
  for(const [a,b,m] of [[0,5,1],[5,1,0],[5,1,3],[5,1,2]]){
    const single=without(ids,[a,b,m])
    const checks=a?maskD:maskD.filter(z=>z[2]!==3&&z[2]!==4)
    let missed=0
    for(const t of digits)for(const d of pairs17)for(const e of pairs17){
      const L=[...single.map((i,j)=>[i,j===2?t:0]),...[a,b].flatMap((i,j)=>(j?e:d).map(k=>[i,k]))]
      assert(screen17(L,checks))
      missed+=checks.length
    }
    console.log("Two doubled lines",a,b,m,missed)
  }
  for(const [a,m] of [[0,5],[5,0],[5,1]]){
    const single=without(ids,[a,m])
    for(const t of digits)for(const h of digits){
      const stem=single.map((i,j)=>[i,[0,0,t,h][j]])
      for(const d of pairs17){
        const L=[...stem,...d.map(k=>[a,k])]
        if(a)assert(screen17(L,[range(6)],range(6)))
        else assert(screen17(L,maskT))
      }
      if(a)for(const d of triples17){
        const L=[...stem,...d.map(k=>[a,k])]
        assert(screen17(L,maskT.map(z=>[...z,4,5,6]),[4,5,6]))
      }
    }
    console.log("Single split line",a,m)
  }
}
gate()

// Solve for V and half the cubic second moment, then impose the mixed columns.
const allSlots=(k,n)=>range(1<<n).map(j=>range(n).filter(i=>(j>>i)&1)).filter(s=>s.length===k)
const cnt={},sum=(i,k=1)=>cnt[i]=(cnt[i]||0)+k
const saved=[]
function first17(L,z){
 const r=L.map(([l,a])=>grid[l][a])
 const p=quotient(space([...r.flatMap(t=>t.tail),...z10]),g10.length)
 const t=p(g10),vp=r.flatMap(t=>t.V).map(p),qp=z.flatMap(j=>r[j].Q).map(p)
 const M=r.map(t=>t.M.map(z=>z.map(p)))
 const mix=space(M.flat(2)),q=quotient(mix,p.n)
 const sol=solve([...vp,...qp].map(q),q(t))
 sum('lists '+r.length+' '+z.length)
 if(sol)sum('free '+r.length+' '+z.length+' '+sol.ker.length)
 if(sol)assert(sol.ker.length<=3)
 for(const x of affine(sol)){
   const h=[]
   let ptr=3*r.length
   for(let j=0;j<r.length;j++){
      if(!z.includes(j)){h.push(null);continue}
      const [a,b,c]=x.slice(ptr,ptr+3);ptr+=3
      if(mod(a*c-b*b)){h.push('two');continue}
      h.push(a?[a,b]:c?[0,c]:null)
   }
   let rhs=subtract(t,comb([...vp,...qp],x))
   for(const exc of (z.length===4?z:[-1])){
      if(h.some((e,j)=>j!==exc&&e==='two'))continue
      sum('rank '+r.length+' '+z.length+' '+h.filter(Boolean).length)
      let rows=[]
      for(let j=0;j<r.length;j++){
        const v=x.slice(3*j,3*j+3)
        rows.push(...M[j].map(z=>comb(z,v)))
        if(j===exc){rows.push(...M[j].flat());continue}
        if(h[j])for(let i=0;i<3;i++)rows.push(comb(M[j].map(z=>z[i]),h[j]))
      }
      const g=solve(rows,rhs)
      if(g){
        sum('pass '+r.length+' '+z.length+' '+h.filter(Boolean).length+' '+(h[exc]?'active':'inactive'))
        saved.push({L,z,x:[...x],h,exc})
      }
   }
 }
}
const seen=new Set()
function* all6(){
 for(const i of digits)for(const j of digits)for(const u of digits)for(const w of digits)if(u<w)for(const z of [...allSlots(5,6),...allSlots(4,6).filter(z=>z[2]<4)]){
    const L=[0,0,i,j,u,w].map((a,b)=>[b<4?b+1:0,a,+z.includes(b)])
    if(seen.has(code(L)))continue
    for(const A of nz)for(const C of nz){
       const l=L.map(([i,a,h])=>[mod(i*C*inv5[A]),mod(a*C),h])
       const x=l.find(t=>t[0]===1)[1],y=l.find(t=>t[0]===2)[1]
       seen.add(code(l.map(([i,a,h])=>[i,mod(a-x-(i-1)*(y-x)),h])))
    }
    yield {L:L.map(([i,a])=>[i,a]),z}
 }
}
for(const {L,z} of all6())first17(L,z)
assert.equal(seen.size,3750)
assert.equal(saved.length,15)
for(const v of saved)for(const h of v.h)if(h)assert(h[1]===0&&h[0])
for(const v of saved)assert(v.exc===-1||Array.isArray(v.h[v.exc]))
console.log("Six slots through ten",cnt,seen.size)


seen.clear()
for(const t of digits)for(const d of allSlots(2,5))for(const e of allSlots(2,5)){
  const L=[...[2,3,4].map((i,j)=>[i,j===2?t:0]),...[0,5].flatMap((i,j)=>(j?e:d).map(k=>[i,k]))]
  for(const z of allSlots(3,7).filter(z=>z[1]<3&&z[2]>=3&&z[2]<5)){
    let full=L.map(([l,a],i)=>[l,a,+z.includes(i)])
    if(seen.has(code(full)))continue
    for(const k of nz)seen.add(code(full.map(([l,a,b])=>[l,mod(a*k),b])))
    first17(L,z)
  }
}
assert.equal(seen.size,3000)
assert.equal(saved.length,15)
for(const v of saved)for(const h of v.h)if(h)assert(h[1]===0&&h[0])
assert.equal(cnt["lists 7 3"],750)
assert.equal(cnt["free 7 3 0"],630)
assert.equal(cnt["rank 7 3 1"],630)
console.log("Two doubled lines, 750 orbits, 630 rank-one inputs, all excluded.")

// Three paired slots on the horizontal line.
const counts3={},mark3=(x,k=1)=>counts3[x]=(counts3[x]||0)+k
const allSlots3=range(32).map(j=>digits.filter(i=>(j>>i)&1)).filter(s=>s.length===3)
const seen3=new Set()
function* lists3(){
 for(const i of digits)for(const j of digits)for(const trip of allSlots3){
    const L=[0,0,i,j,...trip].map((a,b)=>[b<4?b+1:0,a])
    if(seen3.has(code(L)))continue
    for(const k of nz)seen3.add(code(L.map(([l,a])=>[l,mod(a*k)])))
    yield L
 }
}
function triple17(L){
 const r=L.map(([l,a])=>grid[l][a])
 const p=quotient(space([...r.flatMap(t=>t.tail),...z10]),g10.length)
 const t=p(g10),vp=r.flatMap(t=>t.V).map(p),qp=r.slice(0,3).flatMap(t=>t.Q).map(p)
 const M=r.map(t=>t.M.map(z=>z.map(p)))
 const mix=space(M.filter((_,i)=>i!==3).flat(2)),q=quotient(mix,p.n)
 const y=r.slice(4).map(t=>t.v.vals.map(z=>p(s10(z))))
 const w=[1,-1].map((_,i)=>range(3).map(j=>subtract(vp[12+3*i+j],vp[18+j]))).flat()
 const a=L.slice(4).map(row=>row[1]),d=a.map((t,i)=>mod(a[(i+1)%3]-a[(i+2)%3]))
 mark3('lists')
 for(let i=0;i<25;i++){
   const h=indices(i,2),D=d.map(x=>timesk(h,x))
   const coef=[]
   let rhs=t
   for(let j=0;j<3;j++){
     const [a,b]=D[j]
     const v=y[j]
     const f=(a,b)=>v[mod(a)+5*mod(b)]
     const m=subtract(f(a,b),f(0,0))
     rhs=subtract(rhs,m)
     for(const [x,z] of [[1,0],[0,1]])coef.push(subtract(subtract(f(a+x,b+z),f(x,z)),m))
   }
   const rows=[...qp,...w,...coef]
   const sol=solve(rows.map(q),q(rhs))
   if(!sol)continue
   mark3('sol '+(+!!i)+' '+sol.ker.length)
   assert.equal(sol.ker.length,i?3:6)
   const ks=i?sol:{c:sol.c,ker:sol.ker.filter(u=>u.slice(0,15).some(Boolean))}
   if(!i)assert.equal(ks.ker.length,0)
   for(const v of affine(ks)){
     const hs=[]
     for(let j=0;j<3;j++){
        const [a,b,c]=v.slice(j*3,j*3+3)
        if(mod(a*c-b*b))break
        hs.push(a?[a,b]:c?[0,c]:null)
     }
     if(hs.length!==3)continue
     mark3('rank1 '+(+!!i))
     let res=subtract(rhs,comb(rows,v))
     const cols=[]
     hs.forEach((h,j)=>{if(h)for(let k=0;k<3;k++)cols.push(comb(M[j].map(row=>row[k]),h))})
     const V=[v.slice(9,12),v.slice(12,15),timesk(add(v.slice(9,12),v.slice(12,15)),4)]
     for(let j=0;j<3;j++){
        const z=v.slice(15+2*j,17+2*j)
        const mix=M[4+j]
        if(i){
          const c=add(z,timesk(D[j],3))
          res=subtract(res,comb(mix.map(row=>comb(row,V[j])),c))
          for(let k=0;k<3;k++)cols.push(comb(mix.map(row=>row[k]),D[j]))
        }else cols.push(...mix.map(row=>comb(row,V[j])))
     }
     assert(space(cols).push(res))
   }
 }
}
for(const L of lists3())triple17(L)
assert.equal(seen3.size,250)
assert.deepEqual(counts3,{lists:63,"sol 0 6":63,"rank1 0":63,"sol 1 3":244,"rank1 1":30500})
console.log("Tripled line through ten",counts3,seen3.size)

// Degree eleven. Restore the forced Hessians and the affine range of weight-five columns.
const Cmem=new Map()
function loadSlot(l,a){
 const label=l*5+a
 if(Cmem.has(label))return Cmem.get(label)
 const v=vals[l][a]
 const high=range(27).map(j=>subtract(v.f([...unit(13,-1),...unit(27,j)]),v.base))
 const d=([x,y],j)=>subtract(v.f([x,y,0,0,0,...unit(8,j)]),v.vals[x+5*y])
 const A=range(8).map(j=>d([0,0],j))
 const U=range(2).map(i=>A.map((v,j)=>subtract(d(unit(2,i),j),v)))
 const w=range(3).map(i=>unit(3,i)),us=range(2).map(i=>unit(2,i))
 const J=w.map(e=>v.f([0,0,...e]))
 const Q=w.map((e,i)=>w.map((f,j)=>add(subtract(subtract(v.f([0,0,...add(e,f)]),J[i]),J[j]),v.base)))
 const M=us.map(([x,y])=>w.map((e,i)=>add(subtract(subtract(v.f([x,y,...e]),v.vals[x+5*y]),J[i]),v.base)))
 function delta([a,b],[x,y]){
    return add(add(v.vals[mod(x+a)+5*mod(y+b)],v.vals[mod(x-a)+5*mod(y-b)]),v.vals[x+5*y],-2)
 }
 const S={high,A,U,Q,M,delta,J:J.map((y,i)=>add(subtract(y,v.base),Q[i][i],-3))}
 Cmem.set(label,S)
 return S
}
const counts={}, record=(k,n=1)=>counts[k]=(counts[k]||0)+n
function final17({L,x,z,exc}){
 const n=L.length
 const fixed=[...extra2],wide=[],linear=[],work=[]
 let rest=zeros2(),ptr=n*3
 function zeros2(){return new Uint8Array(goal.length)}
 for(let j=0;j<n;j++){
    const [l,a]=L[j],V=x.slice(3*j,3*j+3)
    const {A,U,Q,M,J,delta,high}=loadSlot(l,a)
    fixed.push(...high)
    wide.push(...A,...U.flat())
    rest=add(rest,comb(J,V))
    fixed.push(...Q.map(row=>comb(row,V)))
    let k=0,h
    if(z.includes(j)){
      const [a,b,c]=x.slice(ptr,ptr+3);ptr+=3
      assert.equal(mod(a*c-b*b),0)
      k=a||c
      if(k)h=a?[1,mod(b*inv5[a])]:[0,1]
      if(j===exc||!k)fixed.push(...Q.flat())
    }
    const tu=M.map(row=>comb(row,V))
    if(k){
      const base=delta(h,[0,0])
      rest=add(rest,base,k)
      for(let d=0;d<2;d++)tu[d]=add(tu[d],subtract(delta(h,unit(2,d)),base),k)
      for(let d=0;d<8;d++)fixed.push(comb(U.map(row=>row[d]),h))
    }
    const u=j<2?-1:linear.length
    if(j>=2)linear.push(...tu)
    const p=k?linear.length:-1
    if(k){
       for(let d=0;d<3;d++)linear.push(comb(M.map(row=>row[d]),h))
       wide.push(...Q.flat())
    }
    work.push({u,p,A,U,Q,b:k&&j!==exc?inv5[mod(4*k)]:0})
 }
 assert(L[0][0]!==L[1][0])
 const q=quotient(space([...fixed,...wide]),goal.length)
 const P=quotient(space(fixed),goal.length)
 const lin=linear.map(q), lp=linear.map(P)
 const data=work.map(({u,p,A,U,Q,b})=>({u,p,b,A:A.map(P),U:U.map(row=>row.map(P)),Q:Q.map(row=>row.map(P))}))
 let checked=0
 for(const g of targets.map(project2)){
   const t=subtract(g,rest)
   const sol=solve(lin,q(t))
   assert(sol)
   record("dim "+sol.ker.length)
   const fast=span()
   for(const {u,A,U} of data){
      for(let i=0;i<8;i++){
        const x=u<0?0:sol.c[u],y=u<0?0:sol.c[u+1]
        fast.push(add(add(A[i],U[0][i],x),U[1][i],y))
        if(u>=0)for(const d of sol.ker)fast.push(add(timesk(U[0][i],d[u]),U[1][i],d[u+1]))
      }
   }
   const fe=quotient(fast,P.n),df=data.filter(o=>o.b).map(({p,b,Q})=>({p,b,Q:Q.map(row=>row.map(fe))}))
   const x0=fe(P(t)),xl=lp.map(fe)
   const keep=[...space([x0,...xl,...df.flatMap(d=>d.Q.flat())]).piv.keys()]
   const mini=v=>Uint8Array.from(keep,i=>v[i])
   const y0=mini(x0),yl=xl.map(mini),gy=df.map(({p,b,Q})=>({p,b,Q:Q.map(row=>row.map(mini))}))

   function early(c){
      const r=subtract(y0,comb(yl,c))
      for(const {p,b,Q} of gy)for(let i=0;i<3;i++)if(c[p+i])for(let j=0;j<3;j++)if(c[p+j]){
         const k=mod(-b*c[p+i]*c[p+j]),v=Q[i][j]
         for(let l=0;l<v.length;l++)r[l]=(r[l]+k*v[l])%5
      }
      return !r.some(Boolean)
   }
   for(const c of affine(sol)){
     checked++
     assert(!early(c))
   }
 }
 return checked
}
const total=saved.map(final17).reduce((a,b)=>a+b,0)
assert.deepEqual(counts,{"dim 2":96,"dim 3":96,"dim 5":48})
assert.equal(total,164400)
console.log("Six slots through eleven",counts,total)
console.log("PASS. All zero-weight lists at width 17 on five lines with six or seven slots excluded.")
