// research/burnside-factors/RusRank.mjs
// codex-2127. Independent-mark obstruction to the restricted pair calculus.
// Assumes the marked HWW table. All tests are in R, not in the ordinary group.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,b,mul,product,bracket,inv,closure,power} from '../burnside-star/code/Hww.mjs'

import {rows as hwwRows} from '../burnside-5/tools/hww.mjs'
const csv = new URL('../burnside-infinity/shlepkin/Shlepkin-89.csv', import.meta.url)
const [header,...lines] = readFileSync(csv,'utf8').trim().split(/\r?\n/)
const keys = header.split(',')
const words = new Map()
const old = new Set()
for (const line of lines) {
  const cells = line.split(',')
  assert.equal(cells.length,keys.length)
  const row = Object.fromEntries(keys.map((k,i)=>[k,cells[i]]))
  const id = Number(row.catalogue_id)
  if (row.lean_finiteness_criterion) old.add(id)
  const {left_vw:l,right_vw:r} = row
  assert.match(l+r,/^[vw]+$/)
  const evalAt = (s,x,y)=>product([...s].map(c=>c==='v'?x:y))
  words.set(id,(x,y)=>mul(evalAt(l,x,y),inv(evalAt(r,x,y))))
}
assert.equal(words.size,89)
const first = g=>g.findIndex(n=>n!==0)
function inside(g,pivots){
  for(const p of pivots){
    const j=first(p)
    for(let n=0;g[j];n++){
      assert(n<4)
      g=mul(g,p)
    }
  }
  return !g.some(n=>n!==0)
}
const orbit = f=>[1,2,3,4].flatMap(k=>[[a,b],[b,a]].map(
  ([x,y])=>f(power(x,k),power(y,k))))
const reps=[25,27,1,250,1998,29]
const names=[18,14,13,9,13,11]
const sizes=[25,10,47,4,2,1]
const upper=[[25,27,1,250,1998],[27,1998],[1,250],[250],[1998],[29]]
const groups = reps.map(i=>closure(orbit(words.get(i)),[a,b]))
assert.deepEqual(groups.map(v=>v.length),names)
for(const [k,cc] of groups.entries()){
  assert.deepEqual(reps.filter((r,i)=>groups[i].every(x=>inside(x,cc))),upper[k])
}
const classes = reps.map(()=>[])
for(const [id,f] of words){
  const n=closure(orbit(f),[a,b])
  const index=groups.flatMap((cc,k)=>cc.length===n.length &&
    n.every(x=>inside(x,cc)) ? [k] : [])
  assert.equal(index.length,1)
  classes[index[0]].push(id)
}
assert.deepEqual(classes.map(v=>v.length),sizes)
assert.deepEqual(new Set(classes[0].concat(classes[1])),
  new Set([...old,278,279,1733,1734,1936]))
for(let i=0;i<reps.length;i++){
  console.log('Row',reps[i],'log order',names[i],'rows',sizes[i],
    'permits representatives',upper[i].join(','))
}

const four=groups[3], last=groups[5]
const p=a,q=bracket(a,b),e=bracket(q,p)
const trial=k=>{
  const h=mul(power(q,k),p)
  assert.deepEqual(bracket(q,h),e)
  return bracket(e,bracket(e,h))
}
assert.deepEqual([0,1,2,3,4].map(k=>first(trial(k))),[19,19,19,24,19])
assert(inside(trial(3),last))
assert(!inside(trial(3),four))
console.log('First positions for [e,[e,q^k p]]:',[0,1,2,3,4].map(k=>first(trial(k))))

// Single-commutator definitions for each basis element.
function basis(x,y){
  const g=[null,x,y], w=[0,1,1]
  for(const [[j,i],tail] of hwwRows){
    if(tail.length!==1||tail[0]<g.length)continue
    assert.equal(tail[0],g.length)
    g.push(bracket(g[j],g[i]))
    w.push(w[j]+w[i])
  }
  assert.equal(g.length,35)
  return [g,w]
}
const [gen,weight]=basis(a,b)
assert.deepEqual(gen.slice(1).map(first),Array.from({length:34},(_,i)=>i+1))
for(let j=1;j<=34;j++)assert.equal(gen[j][j],1)
for(let j=2;j<=34;j++)assert(weight[j]>=weight[j-1])
for(const [[j,i],tail] of hwwRows)
  for(const t of tail)assert(weight[t]>=weight[j]+weight[i])
assert.deepEqual([8,9,10].map(n=>weight.indexOf(n)),[19,23,29])
const images=[[a,b],[b,a],[mul(a,a),b],[mul(a,b),b]].map(([x,y])=>basis(x,y)[0])
function vector(v,start){return v.slice(start,start===19?23:29).join('')}
function add(x,y,t){
  return [...x].map((d,j)=>(+d+t*y[j])%5).join('')
}
function span(rows){
  let s=new Set(['0'.repeat(rows[0].length)])
  for(const v of rows)s=new Set([...s].flatMap(x=>[0,1,2,3,4].map(t=>add(x,v,t))))
  return s
}
for(const [start,expected,coordinates] of [
  [19,['1332'],['1000','0003','0120']],
  [23,['212224','002413'],['011000','000140']]
]){
  const dim=expected[0].length,zero='0'.repeat(dim)
  const source=span(four.filter(g=>first(g)>=start).map(v=>vector(v,start)))
  assert.deepEqual(source,span(expected))
  const target=span(coordinates)
  assert.deepEqual([...source].filter(s=>target.has(s)),[zero])
  for(const k of [0,1,2,3,4]){
    const v=trial(k)
    if(first(v)>=start&&first(v)<start+dim)assert(target.has(vector(v,start)))
  }
  for(const g of images){
    const mapV=u=>[...u].reduce((z,t,j)=>add(z,vector(g[start+j],start),+t),zero)
    assert.deepEqual(new Set([...target].map(mapV)),target)
  }
  console.log(start,source.size,target.size)
}
const baseCom=bracket(b,a), top=bracket(bracket(baseCom,b),bracket(baseCom,a))
const special=bracket(bracket(top,mul(a,inv(b))),mul(a,b))
assert.equal(first(special),19)
assert.equal(vector(special,19),'1332')
assert.equal(first(words.get(250)(a,b)),19)
assert.equal(vector(words.get(250)(a,b),19),'1332')
for(const x of [0,1,2,3,4])for(const y of [0,1,2,3,4])for(const n of [0,1,2,3,4]){
  const c=x+y
  if((n*(n-1)*c+2*n*y)%5||(n*(n-1)*(n-2)*c+3*n*(n-1)*y)%5)continue
  const Y=(n*c+y)%5,X=(c-Y+5)%5
  if((x*Y-X*y)%5)assert((x===Y&&y===X&&x*y===0))
}

function bridge(u,v) {
  const d=mul(inv(u),v), z=bracket(bracket(d,u),d)
  return bracket(z,product([d,z,inv(d)]))
}
assert(orbit(bridge).every(g=>inside(g,groups[2])))
assert(!orbit(bridge).every(g=>inside(g,four)))

// A possible strengthening of the four-row identity on independent marks.
const F=k=>{
  const u=power(a,k),v=power(b,-k)
  return bracket(inv(mul(u,v)),inv(mul(v,u)))
}
const W=k=>bracket(F(k),F(-k))
assert.equal(first(W(1)),24)
assert.deepEqual(W(2),power(W(1),2))
console.log('In the independent marking W2 = W1^2, first W1 slot',first(W(1)))
const [X,U,Y,V]=[1,-1,2,-2].map(F)
const C=W(1),D=W(2)
assert.deepEqual(four.filter(g=>first(g)>=29).map(first),[29,30,31,32,33,34])
assert.deepEqual(D,power(C,2))
for(const x of [X,U])for(const y of [Y,V])assert(inside(bracket(x,y),four))
assert.equal(closure([X,U].flatMap(x=>[Y,V].map(y=>bracket(x,y))),[a,b]).length,four.length)
assert.deepEqual([[X,U],[Y,V]].map(v=>closure(v).length),[3,3])
assert.deepEqual([[X,U],[Y,V],[X,U,Y,V]].map(v=>
  closure(v.concat(four)).length-four.length),[3,3,5])
// Exclude a K-conjugate for each noncentral element of H, modulo gamma_7.
{
  const subgroup=closure([Y,V]), c=bracket(b,a)
  const times=[0,1,2,3,4], exponents=[a,b,c].map(x=>times.map(i=>power(x,i)))
  const trials=times.map(i=>mul(X,power(U,i))).concat([U])
  for(const z of trials){
    const j=weight[first(z)]
    assert(j===3||j===4)
    for(const i of exponents[0])for(const l of exponents[1])for(const k of exponents[2]){
      const g=product([i,l,k])
      let t=product([inv(g),z,g])
      for(const h of subgroup){
        const p=first(h)
        if(weight[p]>=j+3)break
        for(let r=0;t[p];r++){assert(r<4);t=mul(t,h)}
      }
      assert(first(t)>0&&weight[first(t)]<j+3)
    }
  }
}
{
  const cycle=k=>{
    const u=power(mul(a,b),k),v=power(mul(b,a),-k)
    return bracket(inv(mul(u,v)),inv(mul(v,u)))
  }
  const [X,U,Y,V]=[1,-1,2,-2].map(cycle)
  const H=closure([X,U]),K=closure([Y,V]),J=closure([X,U,Y,V])
  assert.deepEqual(H.map(first),[9,15])
  assert.deepEqual(K.map(first),[9,15])
  assert.deepEqual(J.map(first),[9,15,23,24])
  const matches=(z,stop)=>{
    for(const h of K){
      const p=first(h)
      if(weight[p]>stop)break
      for(let r=0;z[p];r++){assert(r<4);z=mul(z,h)}
    }
    const p=first(z)
    return p<0||weight[p]>stop
  }
  const counts=[]
  for(const z of [0,1,2,3,4].map(i=>mul(X,power(U,i))).concat([U])){
    const j=weight[first(z)]
    assert(j===5||j===7)
    let options=[z],row=[]
    for(let i=1;j+weight[i]<=9;i++){
      const n=j+weight[i],last=weight[i+1]>weight[i],t=gen[i]
      const next=[]
      for(let g of options)for(let k=0;k<5;k++){
        if(k)g=product([inv(t),g,t])
        if(!last||matches(g,n))next.push(g)
      }
      options=next
      if(last)row.push(options.length)
    }
    assert.equal(options.length,0)
    assert.deepEqual(row,j===5?[1,5,5,0]:[1,0])
    counts.push(row)
  }
  console.log('Six lines on conjugate marks, surviving conjugators',counts)
}
