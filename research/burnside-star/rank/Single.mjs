// codex-8e3d · #213. From research/burnside-star run bash rank/Four.sh --single.
// See Single.md. The correction system, including E27, is checked on import.
import assert from 'node:assert/strict'
import * as h from '../code/Hww.mjs'
import {rows} from '../../burnside-5/tools/hww.mjs'
import {C,c,natural} from './E27.mjs'
import {central,collect,fifth} from '../code/circuits/Jet.mjs'

const [star]=natural
const {mod,zero,times}=h
const ks=[0,1,2,3,4], reciprocals=[0,1,3,2,4]
const add=(x,y,n=1)=>x.map((a,i)=>mod(a+n*y[i]))
class Space {
  constructor(rows) {
    this.b=[]
    this.rank=0
    for(const v of rows)this.reduce(v,true)
  }
  reduce(v,insert=false) {
    for(let i=0;i<v.length;i++)if(v[i]){
      const r=this.b[i]
      if(r)v=add(v,r,-v[i])
      else if(insert){
        this.b[i]=v.map(x=>mod(x*reciprocals[v[i]]))
        this.rank++
        break
      }
    }
    return v
  }
  has(v) {return !this.reduce(v).some(Boolean)}
}
const forced=new Space(C), shifted=new Space(C.concat([c]))
assert.equal(forced.rank,3)
assert.equal(shifted.rank,4)
assert(!shifted.has(star))

// Verify the layers of the index-five subgroup and its bases in the
// *original* coordinate system. The first is all positions except 1.
const gs=times(35,i=>{const e=zero();e[i]=1;return e})
const Y=gs.slice(2)
const B=[2,3,4,6], U=[5,7,9,11], V=[8,10,12,13,15,16,19,23]
const layers=[B,U,V,[14,17,18,20,21,24,25,29],[22,26,27,30,32],[28,31,33,34]]
const lead=x=>x.findIndex(Boolean)
let layer=Y
for(let d=0;d<6;d++){
  const indices=layers.slice(d).flat().sort((i,j)=>i-j)
  assert.deepEqual(layer.map(lead),indices)
  for(const x of layer)assert(x.every((a,i)=>!a||indices.includes(i)))
  layer=h.closure(layer.flatMap(x=>Y.map(y=>h.bracket(x,y))),Y)
}
assert.equal(layer.length,0)
console.log('Index-five layer ranks',layers.map(s=>s.length))

// The swapped basis uses only the automorphism downstairs. Never assume
// that the central extension itself has the required lift.
const swapped=[null,h.b,h.a]
for(const [[j,i],w] of rows)if(w.length===1 && !swapped[w[0]])swapped[w[0]]=[j,i]
function sigma(i){
  if(swapped[i].length===2){
    const [j,k]=swapped[i]
    swapped[i]=h.bracket(sigma(j),sigma(k))
  }
  return swapped[i]
}
function powerColumn(z){
  const s=z.flatMap((e,i)=>Array(e).fill(i))
  const [g,p]=collect(s.concat(s,s,s,s))
  assert(!g.some(Boolean))
  return central(p)
}
function model(g,t){
  const u=h.product(B.map((i,j)=>h.power(g[i],t[j])))
  const ev=(...ids)=>powerColumn(h.product([u,...ids.map(i=>g[i])]))
  const p=ev()
  const linear=U.concat(V).map(i=>add(ev(i),p,-1))
  const quad=[]
  for(let i=0;i<4;i++)for(let j=i;j<4;j++)
    quad.push(add(add(add(ev(U[i],U[j]),p,-1),linear[i],-1),linear[j],-1))
  const value=steps=>{
    let row=steps.reduce((r,n,i)=>add(r,linear[i],n),p)
    let k=0
    for(let i=0;i<4;i++)for(let j=i;j<4;j++){
      const n=steps[i]
      row=add(row,quad[k++],i===j?n*(n-1)/2:n*steps[j])
    }
    return row
  }
  return {p,u,linear,quad,value}
}

// Use scaling and conjugation to normalize the first nonzero coordinate
// to one and the following coordinate, if any, to zero.
const abel=[]
for(let i of ks)for(let j of ks)for(let k of ks)for(let l of ks){
  const t=[i,j,k,l],m=t.findIndex(Boolean)
  if(m<0||t[m]===1&&!t[m+1])abel.push(t)
}
assert.equal(abel.length,33)
function filter(g){
  const possible=[]
  for(const t of abel){
    const m=model(g,t)
    const s=new Space(C.concat([c],m.linear,m.quad))
    for(const k of ks.slice(1))if(s.has(add(m.p,star,k)))possible.push([t.join(''),k])
  }
  return possible
}
assert.deepEqual(filter(gs),[['1042',1]])
assert.deepEqual(filter(gs.map((_,i)=>i?sigma(i):null)),[])

const target=model(gs,[1,0,4,2])
const linearV=target.linear.slice(4)
const quotient=new Space(C.concat(linearV))
assert.equal(quotient.rank,6)
assert.equal(new Space(linearV).rank,4)
assert.equal(new Space(C.concat([c],linearV)).rank,6)
let possible=0
for(let i of ks)for(let j of ks)for(let k of ks)for(let l of ks){
  const row=add(target.value([i,j,k,l]),star)
  if(quotient.has(row))possible++
}
assert.equal(possible,125)
console.log('Normalized prefix 1042, 125 second-layer solutions, 5^5 completions each.')

// Collect only modulo the fourth term. Its eliminated coordinates form
// the kernel by the layer check. Below we only need powers of
// words with zero a-exponent and nonzero b-exponent.
const keep=[1,...B,...U,...V]
const tails=times(24,()=>times(24,()=>[]))
for(const [[j,i],w] of rows)if(j<=23)tails[j][i]=w.filter(x=>keep.includes(x))
function push(x,i){
  x[i]=mod(x[i]+1)
  let j=i+1
  while(j<24&&(!x[j]||!tails[j][i].length))j++
  if(j===24)return
  const rest=x.slice()
  x.fill(0,j)
  for(;j<24;j++)for(let m=0;m<rest[j];m++){
    push(x,j)
    for(const t of tails[j][i])push(x,t)
  }
}
function mul(x,y){
  const z=x.slice()
  for(let i=1;i<y.length;i++)for(let k=0;k<y[i];k++)push(z,i)
  return z
}
const power=(x,n)=>Array(mod(n)).fill(x).reduce(mul,zero().slice(0,24))
const inversePrefix=power(target.u.slice(0,24),-1)
function evaluate(s){
  const g=zero().slice(0,24)
  for(const a of s){
    const k=a.toLowerCase()==='a'?1:2
    for(let n=a===a.toLowerCase()?1:4;n;n--)push(g,k)
  }
  assert(!g[1] && g[2])
  const z=power(g,reciprocals[g[2]]), k=z[3]
  const normalized=mul(mul(power([0,1],k),z),power([0,1],-k))
  const tail=mul(inversePrefix,normalized)
  assert(![1,...B].some(i=>tail[i]))
  return add(target.value(U.concat(V).map(i=>tail[i])),star)
}

// Scan all alternating syllable strings through length 16. A b-syllable
// at a-height h contributes y*(1+s)^(-h) in the four-dimensional quotient.
const bin2=k=>k*(k-1)/2, bin3=k=>k*(k-1)*(k-2)/6
const spell=(a,k)=> (k<0?a.toUpperCase():a).repeat(Math.abs(k))
const invert=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const hits=[],syllables=[-2,-1,1,2],word=[]
let checked=0
function scan(len,height,y,z,t,r){
  if(height===0&&mod(y)){
    const k=mod(z*reciprocals[mod(y)])
    if(!mod(t-y*(bin2(k)+4))&&!mod(r-y*(bin3(k)+4*k+2))){
      const s=word.map((e,i)=>spell(i%2?'b':'a',e)).join('')
      const earlier=w=>[...w].some((c,i)=>c.toLowerCase()==='a'&&
        w[(i+len-1)%len].toLowerCase()==='b'&&w.slice(i)+w.slice(0,i)<s)
      if(!earlier(s)&&!earlier(invert(s))){
        checked++
        const v=evaluate(s)
        if(shifted.has(v)){
          hits.push([s,mod(y),v])
        }
      }
    }
  }
  if(len>=15)return
  for(const a of syllables){
    const l=len+Math.abs(a),h=mod(height+a),k=mod(-h)
    if(l>=16||Math.min(h,5-h)>16-l-1)continue
    for(const b of syllables){
      const size=l+Math.abs(b)
      if(size>16)continue
      word.push(a,b)
      scan(size,h,y+b,z+b*k,t+b*bin2(k),r+b*bin3(k))
      word.pop()
      word.pop()
    }
  }
}
scan(0,0,0,0,0,0)
assert.equal(checked,3311)
assert.equal(hits.length,14)
const exact=hits.filter(a=>forced.has(a[2]))
assert.equal(exact.length,8)
assert(exact.every(([s])=>s.length===16))
assert.deepEqual([14,15,16].map(k=>hits.filter(([s])=>s.length===k).length),[2,2,10])
for(const [s,y,v] of hits){
  assert.deepEqual(add(central(fifth(s)),star,y),v.map(n=>mod(n*y)))
  const labels=[]
  for(const i of ks)for(const j of ks)for(const k of ks)for(const l of ks){
    const z=[...C,c].reduce((r,x,n)=>add(r,x,-[i,j,k,l][n]),v)
    if(!z.some(Boolean))labels.push([i,j,k,l].join(''))
  }
  assert.equal(labels.length,1)
  console.log('Single root',s,'exponent',y,'normalized correction',labels[0])
}
const comparison=[3,3,4,0]
const leading=[...C,c]
for(const [q,d] of [['AAbaBabABABababb',0],['AABABaabAbbaab',2]]){
  const hit=hits.find(([s])=>s===q)
  assert.equal(hit[1],2)
  comparison[3]=d
  assert.deepEqual(hit[2],leading.reduce((r,x,i)=>add(r,x,comparison[i]),Array(31).fill(0)))
}

await import('./Measure.mjs')
