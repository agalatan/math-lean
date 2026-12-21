// research/burnside-star/code/circuits/Jet.mjs
// codex-2127 · research only, task #189
// First- and second-order relation module of R(2,5). Collection adapted from
// agalatan/math-lean, research/burnside-joint/code/Central.mjs.
// Use Node.js >= 20. No external package.
import assert from 'node:assert/strict'
import {rows as H} from '../../../burnside-5/tools/hww.mjs'
const h=Array.from({length:35},()=>Array.from({length:35},()=>[]))
for(const [[j,i],w] of H) {
  assert(0<i && i<j && j<=34 && w.every(n=>n>j && n<=34))
  assert(!h[i][j].length)
  h[i][j]=w
}
import {checkLift} from './Lift25.mjs'
function collector(second){
  const N=595, dim=(second?7:3)*N
  const idx=(i,j)=>j*(j-1)/2+i-1
  const vector=()=>new Uint8Array(dim)
  const lifts=[]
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
  function shift(v,d){
    const u=vector()
    u.set(v.subarray(0,N),d*N)
    if(second)u.set(v.subarray(N,3*N),(2*d+1)*N)
    return u
  }
  function relation(v){
    if(!second)lifts.push(v)
    v=v.map(t=>t%5)
    for(const d of [1,2]){
      const u=shift(v,d)
      if(second){
        insert(shift(u,1))
        insert(shift(u,2))
      }else lifts.push(u.slice())
      insert(u)
    }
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
  // Initial rewrite [i,j,prefix_x,prefix_y,prefix_g3]. During collection add
  // the signed rule with the first three exponents of its left prefix.
  // The three rules killed just above contribute no terms.
  function collect(w,initial){
    const exps=new Uint8Array(35),extras=vector()
    function add(i,j,r=1,x=exps[1],y=exps[2],z=exps[3],initialStep=false){
      if(j<=2)return
      const a=idx(i,j)
      if(second){
        // Blocks 3..6 are XX, XY, YX, YY. The g3 prefixes encountered
        // while crossing a whole run are r-1,...,0, unlike a single overlap.
        const k=j===3 && !initialStep ? r*(r-1)/2 : r*z
        extras[3*N+a]=(extras[3*N+a]+r*x*(x-1)/2)%5
        extras[4*N+a]=(extras[4*N+a]+r*x*y+25-k)%5
        extras[5*N+a]=(extras[5*N+a]+k)%5
        extras[6*N+a]=(extras[6*N+a]+r*y*(y-1)/2)%5
      }
      extras[a]=(extras[a]+r)%25
      extras[N+a]=(extras[N+a]+r*x)%5
      extras[2*N+a]=(extras[2*N+a]+r*y)%5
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
    if(initial)add(initial[0],initial[1],1,initial[2],initial[3],initial[4]??0,true)
    for(const i of w)letter(i)
    return [exps,extras]
  }
  function compare([g,v],[g1,u]){
    assert.deepEqual(g,g1)
    for(let i=0;i<dim;i++)v[i]=(v[i]+25-u[i])%25
    relation(v)
  }
  const pre=(j,n=1)=>[j===1?n:0,j===2?n:0,j===3?n:0]
  if(second){
    assert.deepEqual(h[1][2],[3])
    const self=vector()
    self[4*N+idx(3,3)]=1
    self[5*N+idx(3,3)]=4
    insert(self)
  }
  let count=0
  for(let i=1;i<=34;i++) for(let j=i+1;j<=34;j++){
    compare(collect([j],[i,i,...pre(j)]),collect([i,j,...h[i][j],i,i,i,i],[i,j,0,0]));count++
    compare(collect([i],[j,j,0,0]),collect([j,j,j,j,i,j,...h[i][j]],[i,j,...pre(j,4)]));count++
    for(let k=j+1;k<=34;k++){
      compare(collect([j,k,...h[j][k],i],[j,k,0,0]),collect([k,i,j,...h[i][j]],[i,j,...pre(k)]));count++
    }
  }
  assert.equal(count,7106)
  function stats(){
    const initial=n=>n-pivots.slice(0,n).filter(Boolean).length
    return second?[initial(N),initial(3*N),dim-rank]:[initial(N),dim-rank]
  }
  console.log('Overlaps and successive dimensions:', count,stats())
  const word=w=>[...w].flatMap(c=>({a:[1],b:[2],A:[1,1,1,1],B:[2,2,2,2]})[c])
  function fifth25(w){
    assert.match(w,/^[abAB]+$/)
    const [g,v]=collect(word(w.repeat(5)))
    assert.deepEqual(g,new Uint8Array(35))
    return v
  }
  const fifth=w=>fifth25(w).map(t=>t%5)
  assert.deepEqual(stats(),second?[31,51,84]:[31,51])

  const saved=pivots.slice()
  function reset(){
    pivots.splice(0,pivots.length,...saved)
    rank=dim-(second?84:51)
  }
  return {N,dim,vector,insert,relation,shift,lifts,pivots,stats,collect,word,fifth25,fifth,reset}
}
const {N,vector,insert,relation,lifts,pivots,stats,collect,word,fifth25,fifth,reset}=collector(false)
const saved=pivots.slice(), liftCount=lifts.length
function central(v){
  v=v.slice(0,N).map(t=>t%5)
  for(let i=0;i<N;i++) if(v[i]&&saved[i]){
    const p=saved[i],f=5-v[i]
    for(let k=0;k<p.length&&p[k]<N;k+=2)v[p[k]]=(v[p[k]]+f*p[k+1])%5
  }
  return [...v].filter((_,i)=>!saved[i])
}
const active=['abaB','aabb','aaB']
const dictionaries=['Ab AB Abb ABB ABab ABaB ABabb ABaBB ABBab ABBaB AAbab AABaB ABaBAb ABAbab ABBabb AABaab AAbabaB AAbaBaB AAbaBAb AAbABab AABabAB ABaBabAb ABAbabAb ABAbAbab ABAbABaB AAbabAbb AAbabABB AAbabbAB AAbAbabb AAbABaBB','Ab AB Abb ABB ABab ABaB ABabb ABaBB ABBab ABBaB AAbaB AABab ABabAb ABaBab ABAbaB ABABab ABBabb ABBaBB AAbaBB AAbABB AABabb AABAbb AABaab AAbbaB AAbbAB ABabAbb ABaBabb ABabbAb ABAbaBB ABAbAbb'].map(s=>s.split(' '))
import {wt,variance} from './VarianceControls.mjs'
for(const [n,Z] of dictionaries.entries()){
 const lambda=2*n
 const omega=w=>(wt(w)+lambda*variance(w))%5
 assert.equal(Z.length,30)
 assert.equal(new Set(Z).size,30)
 assert.equal(Math.max(...Z.map(w=>w.length)),8-n)
 const powers=Z.map(fifth25)
 for(const v of powers)for(const d of [1,2]){
   const u=vector();u.set(v.subarray(0,N).map(t=>t%5),d*N);insert(u)
 }
 console.log('After differences alone:',stats())
 assert.deepEqual(stats(),[31,33])
 for(const [i,w] of Z.entries()){
   assert.equal(omega(w),0,w)
   relation(powers[i])
 }
 console.log('After 30 roots for lambda',lambda,stats())
 assert.deepEqual(stats(),[3,3])
 checkLift(N,lifts)
 lifts.length=liftCount
 const weights=active.map(omega)
 assert.deepEqual(weights,n?[3,3,4]:[1,1,1])
 for(const w of active)assert(insert(fifth(w)))
 assert.deepEqual(stats(),[0,0])
 console.log('Three active columns complete the rank, weights',weights)
 reset()
}
export {central,collect,word,fifth,dictionaries,active,chosen,short}
import {checkColumn} from './check.mjs'
const chosen=['ABAb','AbAbb','AABaB']
const nu=w=>(wt(w)+2*variance(w))%5
const sum=(w,c)=>[...w].reduce((x,t)=>x+Number(t===c)-Number(t===c.toUpperCase()),0)
const slope=w=>(sum(w,'a')**3*sum(w,'b')%5+5)%5
assert.deepEqual(chosen.map(w=>[slope(w),nu(w)]),[[0,2],[1,1],[2,2]])
for(const w of dictionaries[1])for(let i=0;i<5;i++)checkColumn('a'.repeat(i)+w+'A'.repeat(i))
console.log('Verified 150 translated seed chains and the fixed active triple.')
const short=dictionaries[1].filter(w=>!['ABaB','ABBabb'].includes(w))
assert.equal(short.length,28)
for(const w of short)for(const d of [1,2]){
  const u=vector();u.set(fifth(w).subarray(0,N),d*N);insert(u)
}
assert.deepEqual(stats(),[31,33])
for(const w of short) relation(fifth25(w))
console.log('After 28 roots',stats())
assert.deepEqual(stats(),[5,5])
checkLift(N,lifts,5)

// Four extremal supports. The three active coefficients are 1,1,1.
export const masks18=[
 '100400000041033100043314123133',
 '103400000001203100043314111433',
 '240400000000330100444314123133',
 '243400000010000100444314111433'
]

// For each support the entire block of degree two dies. Killing just
// the Y differences next suffices to kill all remaining differences.
const second=collector(true)
const values=new Map()
for(const mask of masks18){
  assert.match(mask,/^[0-4]{30}$/)
  const S=dictionaries[1].filter((_,i)=>mask[i]!=='0')
  assert.equal(S.length,18)
  if(mask===masks18[3])assert.equal(S.join(' '),
    'Ab AB Abb ABB AAbaB ABABab AAbaBB AAbABB AABabb AABAbb AABaab AAbbaB AAbbAB ABabAbb ABaBabb ABabbAb ABAbaBB ABAbAbb')
  for(const q of S){
    if(!values.has(q))values.set(q,second.fifth(q))
    second.relation(values.get(q))
  }
  assert.deepEqual(second.stats(),[13,16,16])
  for(let i=0;i<N;i++){
    const u=second.vector()
    u[2*N+i]=1
    second.insert(u)
  }
  assert.deepEqual(second.stats(),[13,13,13])
  console.log('18-type support',mask,'dimensions 13,16,16 and 13,13,13 after Y')
  second.reset()
}

// Impose only translates of the differences, never the powers themselves.
const fixed='AB Ab AAB AAb ABB Abb AABB AAbb ABAb ABab AAbAB AAbaB ABaBB ABabb AABBAB AAbbAB'.split(' ')
assert.equal(fixed.length,16)
assert.equal(Math.max(...fixed.map(w=>w.length)),6)
for(const q of fixed){
  const c=second.fifth(q)
  for(const d of [1,2])second.relation(second.shift(c,d))
}
assert.deepEqual(second.stats(),[31,34,34])
for(let i=0;i<N;i++){
  const u=second.vector()
  u[2*N+i]=1
  second.insert(u)
}
assert.deepEqual(second.stats(),[31,31,31])
console.log('16 types, differences only: 31,34,34 and 31,31,31 after Y')

// codex-8e3d · #207. Reuse the collector for the four diagonal words.
export {second as secondJet}
