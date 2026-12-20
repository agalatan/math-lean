// codex-2f29. Cubic extension of Jet.mjs (PR #191), including Cost.mjs closure.
import assert from 'node:assert/strict'
import {rows as H} from '../../burnside-5/tools/hww.mjs'
const h=Array.from({length:35},()=>Array.from({length:35},()=>[]))
for(const [[j,i],w] of H) {
  assert(0<i && i<j && j<=34 && w.every(n=>n>j && n<=34))
  assert(!h[i][j].length)
  h[i][j]=w
}
const N=595, limit=3, width=(2<<limit)-1, dim=width*N
const idx=(i,j)=>j*(j-1)/2+i-1
const vector=()=>new Uint8Array(dim)

const pivots=[]
let rank=0
function insert(v){
  for(let i=0;i<dim;i++) if(v[i]){
    if(!pivots[i]){
      const normal=[0,1,3,2,4][v[i]], p=[]
      for(let j=i;j<dim;j++) if(v[j]) p.push(j,v[j]*normal%5)
      pivots[i]=p;rank++
      return true
    }
    const p=pivots[i], f=5-v[i]
    for(let k=0;k<p.length;k+=2)v[p[k]]=(v[p[k]]+f*p[k+1])%5
  }
  return false
}
// Noncommutative truncated augmentation polynomials, degree then lex.
const order=i=>31-Math.clz32(i+1)
const join=(p,q)=>p*(1<<order(q))+q
function times(v,d){
  const u=vector()
  for(let j=0;j+order(d)<=limit;j++){
    const block=1<<j
    u.set(v.subarray((block-1)*N,(2*block-1)*N),((d+1)*block-1)*N)
  }
  return u
}
function relation(v){
  for(let d=width-1;d>=1;d--)insert(times(v,d))
  insert(v)
}
function kill(i,j){
  const u=vector();u[idx(i,j)]=1;relation(u)
}
const weights=[0,1,1], definitions=[]
const seen=new Set()
for(let i=1;i<=34;i++) for(let j=i+1;j<=34;j++){
  const [k]=h[i][j]
  if(h[i][j].length!==1 || seen.has(k))continue
  definitions[k]=[i,j]
  seen.add(k);kill(i,j)
}
assert.equal(seen.size,32)
for(let k=3;k<=34;k++){
  const [i,j]=definitions[k]
  weights[k]=weights[i]+weights[j]
}
assert.deepEqual(weights.slice(3,6),[2,3,3])
assert(weights.slice(6).every(n=>n>=4))
assert.equal(weights[34],12)
assert(Math.max(...weights.slice(1,34))<12)
for(const [[j,i],w] of H)for(const k of w)assert(weights[k]>=weights[i]+weights[j])
for(const [i,j] of [[1,1],[2,2],[1,2]]){
  assert(pivots[idx(i,j)]||i===j);kill(i,j)
}
assert.deepEqual(h[1][2],[3])
assert(weights.slice(4).every(n=>n>=3))
// Compute truncated prefixes in the group algebra before each rewrite.
function prod(x,y){
  const u=Array(width).fill(0)
  for(let i=0;i<width;i++)if(x[i])for(let j=0;j<width&&join(i,j)<width;j++)if(y[j]){
     const k=join(i,j)
     u[k]=(u[k]+x[i]*y[j])%5
  }
  return u
}
const mon=i=>Array.from({length:width},(_,j)=>Number(j===i||j===0))
const one=mon(0), pc=[one,mon(1),mon(2)]
const pow=(g,n)=>n?prod(g,pow(g,n-1)):one
for(let k=3;k<=34;k++){
  const [i,j]=definitions[k]
  pc[k]=prod(pow(prod(pc[i],pc[j]),4),prod(pc[j],pc[i]))
}
const top=pc.findLastIndex(w=>w.some((e,i)=>e&&i))
assert.equal(top,5)
for(let i=1;i<=34;i++){
  assert.deepEqual(pow(pc[i],5),one)
  for(let j=i+1;j<=34;j++){
    const rhs=h[i][j].reduce((g,k)=>prod(g,pc[k]),prod(pc[i],pc[j]))
    assert.deepEqual(prod(pc[j],pc[i]),rhs)
  }
}
const cache=[]
function prefix(e,j,n){
  let key=0
  for(let k=1;k<=top;k++)key=5*key+(k<j?e[k]:k===j?n:0)
  if(cache[key])return cache[key]
  let g=one
  for(let k=1;k<=top;k++)g=prod(g,pow(pc[k],k<j?e[k]:k===j?n:0))
  return cache[key]=g
}
function collect(w,initial){
  const exps=new Uint8Array(35),extras=vector()
  function add(i,j,r=1,pre){
    if(j<=2)return
    const a=idx(i,j)
    for(let n=0;n<r;n++){
      const p=pre??prefix(exps,j,n)
      for(let d=0;d<width;d++)if(p[d])extras[d*N+a]=(extras[d*N+a]+p[d])%5
    }
  }
  function letter(i){
    const rebuild=[]
    for(let j=34;j>i;j--)if(exps[j]){
       add(i,j,exps[j])
       if(h[i][j].length) rebuild.push(j)
    }
    if(++exps[i]===5){exps[i]=0;add(i,i)}
    if(!rebuild.length)return
    const start=rebuild.at(-1),suffix=exps.slice(start);exps.fill(0,start)
    for(let j=start;j<=34;j++)for(let r=0;r<suffix[j-start];r++) {
       letter(j);for(const k of h[i][j])letter(k)
    }
  }
  if(initial)add(initial[0],initial[1],1,initial[2])
  for(const i of w)letter(i)
  return [exps,extras]
}
function compare([g,v],[g1,u]){
  assert.deepEqual(g,g1)
  for(let i=0;i<dim;i++)v[i]=(v[i]+5-u[i])%5
  relation(v)
}
const pre=(j,n=1)=>[pow(pc[j],n)]
for(let j=3;j<=top;j++){
 const u=vector()
 for(let d=1;d<width;d++)u[d*N+idx(j,j)]=pc[j][d]
 relation(u)
}
let count=0
for(let i=1;i<=34;i++) for(let j=i+1;j<=34;j++){
  compare(collect([j],[i,i,...pre(j)]),collect([i,j,...h[i][j],i,i,i,i],[i,j,one]));count++
  compare(collect([i],[j,j,one]),collect([j,j,j,j,i,j,...h[i][j]],[i,j,...pre(j,4)]));count++
  for(let k=j+1;k<=34;k++){
    compare(collect([j,k,...h[j][k],i],[j,k,one]),collect([k,i,j,...h[i][j]],[i,j,...pre(k)]));count++
  }
}
assert.equal(count,7106)
const Z='Ab AB Abb ABB ABab ABaB ABabb ABaBB ABBab ABBaB AAbaB AABab ABabAb ABaBab ABAbaB ABABab ABBabb ABBaBB AAbaBB AAbABB AABabb AABAbb AABaab AAbbaB AAbbAB ABabAbb ABaBabb ABabbAb ABAbaBB ABAbAbb'.split(' ')
function powers(w){
  const letters={a:[1],b:[2],A:[1,1,1,1],B:[2,2,2,2]}
  const [g,v]=collect([...w.repeat(5)].flatMap(c=>letters[c]))
  assert.deepEqual(g,new Uint8Array(35))
  return v
}

import {v} from '../code/Hww.mjs'
function insertMarks(){
 for(const g of v){
   const p=prefix(g,35,0)
   assert.deepEqual(g.slice(1,5),[0,1,0,1])
   for(let i=0;i<7*N;i++){
     const j=Math.floor(i/N),r=i%N
     const u=vector()
     for(let d=1;d<width;d++)if(p[d]&&join(d,j)<width)u[join(d,j)*N+r]=p[d]
     insert(u)
   }
 }
}
assert.equal(dim-rank,145)
insertMarks()
assert.equal(dim-rank,60)
const free=Array.from({length:dim},(_,i)=>i).filter(i=>!pivots[i])
const ranges=Array.from({length:limit+1},(_,i)=>free.filter(x=>x<((2<<i)-1)*N).length)
assert.deepEqual(ranges,[31,31,46,60])
console.log('Mixed overlaps',count,'dimensions after imposing marks',ranges)
assert.deepEqual([...new Set(v.map(g=>g[5]))].sort(),[0,1,2,3,4])
const m=free.length
const zeros=n=>Array(n).fill(0)
const plus=(x,y,k=1)=>x.map((a,i)=>(a+k*y[i])%5)
const map=[]
for(let i=dim-1;i>=0;i--){
  const col=new Uint8Array(m)
  if(!pivots[i])col[free.indexOf(i)]=1
  else{
   const p=pivots[i]
   for(let j=2;j<p.length;j+=2){
    const c=map[p[j]],z=5-p[j+1]
    for(let k=0;k<m;k++)col[k]=(col[k]+z*c[k])%5
   }
  }
  map[i]=col
}
function central(t){
 const z=zeros(m)
 for(let i=0;i<dim;i++)if(t[i]){
  const c=map[i],r=t[i]
  for(let k=0;k<m;k++)z[k]=(z[k]+r*c[k])%5
 }
 return z
}
function apply(p,v) {
 let z=zeros(m)
 for(let i=0;i<width;i++)if(p[i])z=plus(z,central(times(v,i)),p[i])
 return z
}
const cacheP=new Map()
function fifth(w){
 if(!cacheP.has(w))cacheP.set(w,powers(w))
 return cacheP.get(w)
}
const line=g=>g.flatMap((e,i)=>Array(e).fill(i))
const ext=g=>[g,zeros(m)]
const oneExt=ext(zeros(35))
function mul([x,a],[y,b]){
 const [g,t]=collect(line(x).concat(line(y)))
 return [[...g],plus(plus(a,b),central(t))]
}
const power=(a,n)=>Array(n).fill(a).reduce(mul,oneExt)
const inverse=a=>{const [g,z]=power(a,5)
 assert.deepEqual(g,oneExt[0])
 const [u,w]=power(a,4);return [u,plus(w,z,4)]
}
function bracket(x,y){return mul(inverse(mul(y,x)),mul(x,y))}
function reduced(B,a){
 let z=a
 for(let i=1;i<=34;i++)if(z[0][i]){
   if(!B[i])return [z,i]
   for(let j=0;z[0][i];j++){assert(j<5);z=mul(z,B[i])}
 }
 return [z,0]
}
const basis=[]
function extend(z){
 const [r,i]=reduced(basis,z)
 if(i)basis[i]=r
}
for(const g of v)extend(ext(g))
for(;;){
 const old=basis.filter(Boolean)
 for(const x of old)for(const y of old)extend(bracket(x,y))
 if(old.length===basis.filter(Boolean).length)break
}
const basisH=basis.filter(Boolean)
assert.equal(basisH.length,12)
const add=(B,x)=>{
 for(let i=0;i<x.length;i++)if(x[i]){
   if(!B[i]){B[i]=x.map(t=>t*[0,1,3,2,4][x[i]]%5);return true}
   x=plus(x,B[i],5-x[i])
 }
 return false
}
const size=B=>B.filter(Boolean).length
const W=[]
function offer(z){const [r,i]=reduced(W,z);if(i)W[i]=r}
const initial=basisH.map(x=>power(x,5))
for(const x of basisH)for(const y of basisH)initial.push(bracket(x,y))
initial.forEach(offer)
for(;;){
 const old=size(W)
 for(const x of W.filter(Boolean))for(const y of basisH)offer(bracket(x,y))
 if(old===size(W))break
}
const D=W.filter(Boolean)
assert.equal(D.length,8)
const tagged=[]
function consume(g){
 const [[,u],i]=reduced(W,g)
 assert.equal(i,0)
 add(tagged,u)
}
initial.forEach(consume)
for(const x of D) {
 consume(power(x,5))
 for(const y of basisH.concat(D))consume(bracket(x,y))
}
const U=tagged

console.log('Central intersection dimension',size(U))
const cs='243400000010000100444314111433'
const pass=Z.filter((_,i)=>+cs[i])
const cs2=[...cs].map(Number).filter(x=>x)
const act=['ABAb','AbAbb','AABaB']
const A=act.map(w=>central(fifth(w))).reduce((x,y)=>plus(x,y))
const target=pass.reduce((v,w,i)=>plus(v,central(fifth(w)),cs2[i]),A)
const cols={}
for(const w of pass){
 const t=fifth(w)
 const base=central(t)
 const trans=p=>plus(apply(p,t),base,4)
 const shift=[0,1,2,3,4,5].map(i=>trans(pc[i]))
 const coeff=Array.from({length:width},(_,i)=>central(times(t,i)))
 cols[w]={base,shift,coeff}
}
assert.equal(size(U),11)
assert.equal(pass[10],'AABaab')
for (const q of pass) {
  assert.deepEqual(cols[q].shift[5],zeros(m))
  const x=[...q].reduce((r,t)=>r+Number(t==='a')-Number(t==='A'),0)
  assert.equal(x%5===0,q==='AABaab')
}
const special=cols.AABaab
// For AABaab every nonconstant monomial other than X and XX dies.
for(let i=1;i<width;i++)if(i!==1&&i!==3)assert.deepEqual(special.coeff[i],zeros(m))
const moments=pass.map((q,i)=>cols[q].shift[i===10?1:3])
moments.push(special.coeff[3])
for(const q of pass)if(q!=='AABaab')moments.push(cols[q].shift[4])
assert.equal(moments.length,36)
// The type totals are forced even allowing all moment columns.
// add replaces its local vector while reducing, leaving the input unchanged.
const independence=U.slice()
for(const x of moments)add(independence,x)
assert.equal(size(independence),38)
for(const q of pass)assert(add(independence,cols[q].base))
assert.equal(size(independence),56)
console.log('18 independent type columns modulo the 38-dimensional span of U and moments')

// Solve with the proposed totals, including a consistency check in the first m slots.
const basisRows=U.map(r=>r.concat(zeros(36)))
moments.forEach((v,i)=>add(basisRows,v.concat(moments.map((_,j)=>Number(j===i)))))
let t=target.concat(zeros(36))
for(let i=0;i<m;i++)if(t[i]&&basisRows[i])t=plus(t,basisRows[i],5-t[i])
assert.deepEqual(t.slice(0,m),zeros(m))
const origin=t.slice(m),kernel=basisRows.slice(m).filter(Boolean).map(r=>r.slice(m))
assert.equal(kernel.length,9)
function pack(r){
 return cs2.map((c,i)=>{
    const x=r[i]*c**3%5
    const y=r[i===10?18:i<10?i+19:i+18]*c**3%5
    return x+5*y
 })
}
console.log("36 moment coordinates, 9-dimensional affine family")
console.log('Normalized pairs r+5s. First row is an origin, followed by a basis.')
for(const row of [origin,...kernel]) console.log(pack(row).join(' '))

// Enumerate without keeping the full list of vectors in memory.
const work=origin.slice()
let total=0,best=19,bestSingle=19,bestLow=19,bestLowSingle=19,single=0
const low=new Set()
function visit(i) {
  if(i<kernel.length) {
    for(let k=0;k<5;k++){
      visit(i+1)
      for(let j=0;j<36;j++)work[j]=(work[j]+kernel[i][j])%5
    }
    return
  }
  total++
  low.add(work.slice(0,19).join(''))
  let count=0,first=0
  for(let t=0;t<18;t++){
    const j=t===10?18:t<10?t+19:t+18
    if(work[t]||work[j])count++
    if(work[t]||(t===10&&work[18]))first++
  }
  best=Math.min(best,count)
  bestLow=Math.min(bestLow,first)
  if(work[18]===work[10]*(work[10]-1)/2%5){
    single++
    bestSingle=Math.min(bestSingle,count)
    bestLowSingle=Math.min(bestLowSingle,first)
  }
}
assert.equal(cs2[10],1)
visit(0)
assert.deepEqual(work,origin)
console.log({total,low:low.size,single,bestLow,bestLowSingle,best,bestSingle})
export {pass,cs2,act}
assert.deepEqual([total,low.size,single,bestLow,bestLowSingle,best,bestSingle],
                 [1953125,3125,390625,8,9,11,11])
