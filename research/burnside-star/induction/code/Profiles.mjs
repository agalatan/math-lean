// codex-2f29, research only. Cubic version of the relation module
// calculation in codex-2127's Jet.mjs (PR #191), including its collector.
// Use Node.js >= 20, no external package.
import assert from 'node:assert/strict'
import {rows as H} from '../../../burnside-5/tools/hww.mjs'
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

function insert(v){
  for(let i=0;i<dim;i++) if(v[i]){
    if(!pivots[i]){
      const normal=[0,1,3,2,4][v[i]], p=[]
      for(let j=i;j<dim;j++) if(v[j]) p.push(j,v[j]*normal%5)
      pivots[i]=p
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
assert.equal(weights[34],12)
assert(Math.max(...weights.slice(1,34))<12)
for(const [[j,i],w] of H)for(const k of w)assert(weights[k]>=weights[i]+weights[j])
for(const [i,j] of [[1,1],[2,2],[1,2]]){
  assert(pivots[idx(i,j)]||i===j);kill(i,j)
}
assert.deepEqual(h[1][2],[3])
assert(weights.slice(4).every(n=>n>=3))
// Prefixes act through the group algebra modulo the fourth augmentation power.
// Compute the higher PC letters by the singleton definitions in the marked group.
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
// v0 = (a b a^-1) b^-1 (a^-1 b a). Its action agrees with b through degree two.
const a0=pc[1],b0=pc[2]
const mark=[a0,b0,pow(a0,4),pow(b0,4),pow(a0,4),b0,a0].reduce(prod,one)
assert.deepEqual(mark.slice(0,7),b0.slice(0,7))
// Prefix for crossing the copy of j with n earlier copies of the same letter.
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
const P='111334400000044242100340314142033'
const D1='000140000000014302000401000000000'
const D2='000001000000020440000000000031100'
function powers(w){
  const letters={a:[1],b:[2],A:[1,1,1,1],B:[2,2,2,2]}
  const [g,v]=collect([...w.repeat(5)].flatMap(c=>letters[c]))
  assert.deepEqual(g,new Uint8Array(35))
  return v
}

// The remaining coordinates are a quotient basis, in filtration order.
const free=Array.from({length:dim},(_,i)=>i).filter(i=>!pivots[i])
const ranges=Array.from({length:limit+1},(_,i)=>free.filter(x=>x<((2<<i)-1)*N).length)
assert.deepEqual(ranges,[31,51,84,145])
console.log('Overlaps',count,ranges)
function reduce(v){
  for(let i=0;i<dim;i++) if(v[i]&&pivots[i]){
    const p=pivots[i],f=5-v[i]
    for(let j=0;j<p.length;j+=2)v[p[j]]=(v[p[j]]+f*p[j+1])%5
  }
  return free.map(i=>v[i])
}
// Only nonempty left translates of powers. The powers are never imposed.
const differences=Z.map(w=>{
  const v=powers(w)
  return Array.from({length:width-1},(_,i)=>reduce(times(v,i+1)))
})
const byY=free.map(i=>{
  const v=vector()
  v[i]=1
  return reduce(times(v,2))
})
function pivot(B,w){
  const v=w.slice()
  for(let i=0;i<v.length;i++) if(v[i]){
    if(!B[i]){
      B[i]=v.map(x=>x*[0,1,3,2,4][v[i]]%5)
      return
    }
    const f=5-v[i],p=B[i]
    for(let k=i;k<v.length;k++)v[k]=(v[k]+f*p[k])%5
  }
}
function check(s,exceptional){
  const B=[]
  const dims=()=>ranges.map(n=>n-B.slice(0,n).filter(Boolean).length)
  for(const i of s)for(const v of differences[i])pivot(B,v)
  const before=dims()
  assert.deepEqual(before,exceptional?[31,34,35,35]:[31,34,34,34])
  for(const v of byY)pivot(B,v)
  assert.deepEqual(dims(),[31,31,31,31])
  return before
}
// Input from StarCircuits §5. Indices in J count from 1, triple included.
assert.equal(new Set(Z).size,30)
const J=[8,9,10,11,12,13,20,21]
for(const row of [P,D1,D2]){
  assert.match(row,/^[0-4]{33}$/)
  assert(J.every(j=>row[j-1]==='0'))
}
const supports=[]
for(let a=0;a<5;a++)for(let b=0;b<5;b++){
  const c=[...P].map((x,i)=>(Number(x)+a*D1[i]+b*D2[i])%5)
  assert.deepEqual(c.slice(0,3),[1,1,1])
  const s=Z.map((_,j)=>j).filter(j=>c[j+3])
  const before=check(s,(a===0||a===3)&&b===0)
  supports.push(s)
  console.log(a,b,c.join(''),s.length,before)
}
assert.equal(new Set(supports.map(s=>s.join(','))).size,25)
const minimal=supports.filter(s=>!supports.some(t=>s!==t&&t.every(i=>s.includes(i))))
assert.equal(minimal.length,21)
assert.deepEqual(supports.map((s,i)=>minimal.includes(s)?-1:i).filter(i=>i>=0),[6,7,8,9])
const histogram=[18,19,20,21].map(n=>minimal.filter(s=>s.length===n).length)
assert.deepEqual(histogram,[4,11,6,0])
console.log('Inclusion-minimal supports by size 18 through 21',histogram)
