// FourTriples.mjs
// Adapted and extended from Support.mjs and Multiplicity.mjs of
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
function screen5(doubled,missing){
 const singles=ids.filter(i=>i!==missing&&i!==doubled)
 const cnt=[0,0,0,0]
 for(const i of digits)for(const j of digits)for(const u of digits)for(const w of digits)if(u<w){
   const L=[0,0,i,j,u,w].map((a,b)=>[b<4?singles[b]:doubled,a])
   const r=L.map(([l,a])=>grid[l][a])
   const high=space([...r.flatMap(t=>t.v.B).map(s10),...z10])
   const qc=r.map(t=>t.Q)
   const broad=append(high,[...qc.flat(),...r.flatMap(t=>t.v.uv.slice(0,2).map(s10))])
   cnt[0]++
   if(broad.push(g10))continue
   cnt[1]++
   const q=space(r.flatMap(t=>t.v.uv.slice(2)).map(v=>v.slice(0,at(8))))
   assert.equal(size(q),15)
   const n=size(append(q,r.flatMap(t=>t.v.uv.slice(0,2)).map(v=>v.slice(0,at(8)))))
   assert.equal(n,27)
   if(append(high,qc.flat()).push(g10))continue
   cnt[2]++
   if(!append(high,qc.slice(0,4).flat()).push(g10))cnt[3]++
 }
 assert.deepEqual(cnt,doubled?[250,0,0,0]:[250,208,208,8])
 console.log('screen',doubled,missing,cnt)
}
for(const [i,j] of [[0,5],[5,0],[5,1]])screen5(i,j)
const seen5=new Set(),counts5={},save5=[]
const sum5=(v,k=1)=>counts5[v]=(counts5[v]||0)+k
function* all5(){
 for(const i of digits)for(const j of digits)for(const u of digits)for(const w of digits)if(u<w)for(const m of masks(4)){
    const L=[0,0,i,j,u,w].map((a,b)=>[b<4?b+1:0,a,+m.includes(b)])
    if(seen5.has(code(L)))continue
    for(const A of nz)for(const C of nz){
       const l=L.map(([i,a,h])=>[mod(i*C*inv5[A]),mod(a*C),h])
       const x=l.find(t=>t[0]===1)[1],y=l.find(t=>t[0]===2)[1]
       seen5.add(code(l.map(([i,a,h])=>[i,mod(a-x-(i-1)*(y-x)),h])))
    }
    yield L
 }
}
function* affine(sol){
 if(!sol)return
 const {c,ker}=sol
 if(!ker.length){yield c;return}
 for(let i=0;i<5**ker.length;i++)yield add(c,comb(ker,indices(i,ker.length)))
}
function first5(L){
 const r=L.map(([l,a,h])=>({...grid[l][a],h}))
 const p=quotient(space([...r.flatMap(t=>t.tail),...z10]),g10.length)
 const t=p(g10),vp=r.flatMap(t=>t.V).map(p),qp=r.filter(t=>t.h).flatMap(t=>t.Q).map(p)
 const M=r.map(t=>t.M.map(z=>z.map(p)))
 const mix=space(M.flat(2)),q=quotient(mix,p.n)
 const sol=solve([...vp,...qp].map(q),q(t))
 sum5('lists')
 if(sol)sum5('free '+sol.ker.length)
 for(const x of affine(sol)){
   const h=[]
   let ptr=18
   for(const s of r){
      if(!s.h){h.push(null);continue}
      const [a,b,c]=x.slice(ptr,ptr+3);ptr+=3
      if(mod(a*c-b*b))break
      h.push(a?[a,b]:c?[0,c]:null)
   }
   if(h.length!==6)continue
   sum5('rank1')
   let rhs=subtract(t,comb([...vp,...qp],x))
   let rows=[]
   for(let j=0;j<6;j++){
      const v=x.slice(3*j,3*j+3)
      rows.push(...M[j].map(z=>comb(z,v)))
      if(h[j])for(let i=0;i<3;i++)rows.push(comb(M[j].map(z=>z[i]),h[j]))
   }
   const g=solve(rows,rhs)
   if(g){
     sum5('pass '+g.ker.length+' '+h.filter(Boolean).length)
     save5.push({L,x:[...x],h})
   }
 }
}
for(const L of all5())first5(L)
console.log(counts5,seen5.size)
assert.equal(seen5.size,3750)
assert.deepEqual(counts5,{lists:249,'free 0':107,rank1:107,'pass 11 4':2})
for (const [j,{L,x,h}] of save5.entries()) {
  assert.deepEqual(L.map(r=>r[0]),[1,2,3,4,0,0])
  assert.deepEqual(L.map(r=>r[1]),[0,0,0,0,j,j+1])
  assert.deepEqual(L.map(r=>r[2]),[1,1,1,1,0,0])
  assert.deepEqual(x.slice(0,18),[...Array(12).fill(0),j+1,0,0,4-j,0,0])
  assert.deepEqual(x.slice(18),Array(4).fill([2+2*j,0,0]).flat())
}
let total=0
function final5({L,x,h},goal){
 const r=L.map(([l,a,b])=>({...grid[l][a],l,a,b}))
 const p=quotient(space([...r.flatMap(t=>t.v.C),...extra2]),goal.length)
 const t=p(goal)
 let rhs=t.slice(),cols=[],optional=[]
 for(const [j,{v,l,a,b}] of r.entries()){
    const F=(u,w)=>p(v.f([...u,...w]))
    const z=[0,0],zz=[0,0,0], u=range(2).map(i=>unit(2,i)), w=range(3).map(i=>unit(3,i))
    const y=x.slice(3*j,3*j+3)
    const M=(u,y)=>add(subtract(subtract(F(u,y),F(u,zz)),F(z,y)),F(z,zz))
    const P=(u,y)=>add(subtract(subtract(F(z,add(u,y)),F(z,u)),F(z,y)),F(z,zz))
    const Q=u=>add(add(F(add(u,[1,0]),zz),F(add(u,[-1,0]),zz)),F(u,zz),-2)
    if(b) {
       const k=x[18+3*j]
       assert(y.every(e=>!e)&&k)
       rhs=add(rhs,Q(z),-k)
       cols.push(...u.map(e=>timesk(subtract(Q(e),Q(z)),k)))
       cols.push(...w.map(e=>M([1,0],e)))
       optional.push(...w.flatMap((e,i)=>w.slice(i).map(f=>P(e,f))))
    }else{
       rhs=add(subtract(rhs,F(z,y)),F(z,zz))
       cols.push(...u.map(e=>M(e,y)))
       optional.push(...w.map(e=>P(e,y)))
    }
 }
 const q=quotient(space(optional),p.n)
 const sol=solve(cols.map(q),q(rhs))
 assert(sol)
 const lock=[0,1,5,6]
 const keep=solve(sol.ker.map(v=>Uint8Array.from(lock,j=>v[j])),Uint8Array.from(lock,j=>mod(-sol.c[j])))
 const u=range(2).map(i=>unit(2,i)), w=range(3).map(i=>unit(3,i))
 if(!cache.has(L)){
 const C=r.map(({v,b})=>{
   const high=range(27).map(j=>subtract(v.f([...unit(13,-1),...unit(27,j)]),v.base))
   const D=([a,b],j)=>subtract(v.f([a,b,0,0,0,...unit(8,j)]),v.vals[a+5*b])
   const A=range(8).map(j=>D([0,0],j))
   const U=u.map(e=>A.map((v,j)=>subtract(D(e,j),v)))
   const J=w.map(e=>v.f([0,0,...e]))
   const Q=w.map((e,i)=>w.map((f,j)=>add(subtract(subtract(v.f([0,0,...add(e,f)]),J[i]),J[j]),v.base)))
   return {high,A,U,Q}
 })
 const base=space([...extra2,...C.flatMap((c,j)=>[...c.high,...(j<4?c.U[0]:[])])])
 const q2=quotient(base,goal.length)
 const P=C.map(({A,U,Q})=>({A:A.map(q2),U:U.map(row=>row.map(q2)),Q:Q.map(row=>row.map(q2))}))
 const v2=r.map(({v},j)=>{
   if(j<4){
      const f=([i,k])=>v.vals[mod(i)+5*mod(k)]
      return range(25).map(i=>{
        const c=indices(i,2)
        return timesk(q2(add(add(f(add(c,[1,0])),f(add(c,[-1,0]))),f(c),-2)),x[18+3*j])
      })
   }
   return range(25).map(i=>q2(subtract(v.f([...indices(i,2),...x.slice(3*j,3*j+3)]),v.vals[i])))
 })
 const crosses=r.slice(0,4).map(({v})=>w.map(e=>q2(add(subtract(subtract(v.f([1,0,...e]),v.vals[1]),v.f([0,0,...e])),v.base))))
 cache.set(L,{q2,P,v2,crosses})
 }
 const {q2,P,v2,crosses}=cache.get(L)
 let count=0,passed=0
 for(const a of affine(keep)){
   count++
   const c=add(sol.c,comb(sol.ker,a)),Z=span()
   let t=q2(goal)
   for(let j=0;j<6;j++){
      const index=j<4?5*j:20+2*(j-4), [l,m]=c.slice(index,index+2)
      const {A,U,Q}=P[j]
      for(let i=0;i<8;i++)Z.push(add(add(A[i],U[0][i],l),U[1][i],m))
      t=subtract(t,v2[j][l+5*m])
      if(j<4){
        const z=c.slice(index+2,index+5)
        t=subtract(t,comb(crosses[j],z))
        t=add(t,comb(Q.map(row=>comb(row,z)),z),-inv5[mod(4*x[18+3*j])])
      }else{
        for(let i=0;i<3;i++)Z.push(comb(Q[i],x.slice(3*j,3*j+3)))
      }
   }
   if(!Z.push(t))passed++
 }
 assert.equal(count,L[4][1]?125:25)
 assert.equal(passed,0)
 total+=count
}
const cache=new Map()
for(const v of save5)for(const t of targets)final5(v,project2(t))

assert.equal(total,2400)
console.log("Four triples on five lines. All 2400 final systems excluded.")
