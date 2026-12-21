// codex-8e3d, #410. See NineMaps.md. Reuse the marks and finite collector.
import assert from 'node:assert/strict'
import {inv,mul,pow,one}
  from '../burnside-pentagon/collect.mjs'

import {W,D,v,subgroup,derived} from './FifthCharacter.mjs'

const k=[0,1,2,3,4], mod=x=>(x%5+5)%5
const diff=(g,x)=>mul(g,x,inv(g),inv(x))
const m=[[D[0]]]
for(let j=1;j<=3;j++) m[0].push(diff(v,m[0].at(-1)))
for(let i=1;i<=3;i++) m.push(m.at(-1).map(x=>diff(W[0],x)))
const A=subgroup(D.flatMap(x=>k.map(j=>mul(pow(W[0],j),x,pow(W[0],mod(-j))))))
const A2=derived(A,A)
assert.deepEqual([A.length,A2.length],[14,6])
assert.deepEqual(m[3][2],one)

// Matrix entries on M_R. First compute on (P-1)^i(T-1)^j r.
const basis=[[0,0],[1,0],[0,1],[2,0],[1,1],[0,2],[3,0],[2,1]]
assert.equal(subgroup([...A2,...basis.map(([i,j])=>m[i][j])]).length,14)
for(let i=0;i<4;i++) for(let j=0;j<4;j++) if(i+j>=4||j===3)
  assert.equal(subgroup([...A2,m[i][j]]).length,6)
assert.equal(subgroup([...A2,mul(m[1][2],pow(m[2][1],2),pow(m[3][0],4))]).length,6)
console.log("Marked module dimension 8, cubic relation, weight-four vanishing checked")

// Scalars and polynomials on log coordinates p,q, truncated separately.
const dim=16, all=Array.from({length:dim},(_,i)=>i), zero=all.map(()=>0)
const mono=(i,j)=>zero.map((_,n)=>+(4*i+j===n))
const p=mono(1,0),q=mono(0,1),id=mono(0,0)
const add=(...terms)=>zero.map((_,i)=>mod(terms.reduce((n,x)=>n+x[i],0)))
const scale=(c,x)=>x.map(v=>mod(c*v))
function prod(x,y) {
  const z=zero.slice()
  for(const i of all) if(x[i]) for(const j of all) if(y[j]&&i+j<16&&i%4+j%4<4)
    z[i+j]=mod(z[i+j]+x[i]*y[j])
  return z
}
const exp=x=>add(id,x,scale(3,prod(x,x)),prod(x,prod(x,x)))
const P=exp(p),T=exp(q)
const power=(x,j)=>Array(j).fill(x).reduce(prod,id)
const R=j=>add(...k.slice(0,j).map(i=>power(T,i)))
const F=add(...k.map(i=>prod(power(P,i),R(2*i%5))))
const L=add(scale(3,mono(3,0)),scale(4,mono(2,1)),scale(2,mono(1,2)))
const f=add(L,mono(0,3)),U=mono(3,2)
const degree=i=>(i>>2)+i%4
assert.deepEqual(F.map((x,i)=>degree(i)<=3?x:0),f)
assert.deepEqual(prod(add(p,scale(2,q)),F),zero)
assert.deepEqual(prod(add(p,scale(2,q)),f),zero)
const dot=(x,y)=>mod(x.reduce((n,a,i)=>n+a*y[i],0))
const cubics=[...k.map(c=>add(scale(c,mono(1,2)),scale(1-2*c,mono(0,3)))),add(mono(1,2),scale(-2,mono(0,3)))]
const fourth=add(mono(3,1),scale(-2,mono(2,2)))
const last=k.slice(1).map(c=>add(U,scale(-2,mono(2,3)),scale(c,mono(0,3))))
assert.deepEqual([...cubics,fourth,...last].map(x=>dot(x,F)),[1,1,1,1,1,0,0,1,2,3,4])

for(const i of k) for(const j of k) {
  const x=prod(power(P,i),power(T,j))
  const values=[
    ...k.map(c=>3*c*i*j**2+(1-2*c)*j**3),
    3*i*j**2-2*j**3,
    i**3*j+2*i**2*j**2,
    ...k.slice(1).map(c=>3*i**3*j**2-6*i**2*j**3+c*j**3)
  ].map(mod)
  assert.deepEqual([...cubics,fourth,...last].map(y=>dot(x,y)),values)
}

// Enumerate all subspaces of each parity via reduced echelon bases.
function reduce(x,piv) {
  const z=x.slice()
  for(let i=0;i<16;i++) if(z[i]&&piv[i]) {
    const c=z[i]
    for(let j=i;j<16;j++) z[j]=mod(z[j]-c*piv[i][j])
  }
  return z
}
function span(rows) {
  const piv=[]
  for(const x of rows) {
    const z=reduce(x,piv),i=z.findIndex(Boolean)
    if(i>=0) piv[i]=scale([0,1,3,2,4][z[i]],z)
  }
  return piv
}
const inside=(x,b)=>!reduce(x,b).some(Boolean)
function spaces(basis) {
  const out=[]
  for(let mask=0;mask<16;mask++) {
    const pos=k.slice(0,4).filter(i=>mask>>i&1)
    const free=pos.flatMap((i,h)=>k.slice(i+1,4).filter(j=>!(mask>>j&1)).map(j=>[h,j]))
    for(let n=0;n<5**free.length;n++) {
      const rows=pos.map(i=>basis[i])
      let r=n
      for(const [h,j] of free) {
        rows[h]=add(rows[h],scale(r%5,basis[j]))
        r=Math.floor(r/5)
      }
      const images=span(rows.flatMap(x=>[prod(p,x),prod(q,x)])).filter(Boolean)
      out.push({rows,images,piv:span(rows)})
    }
  }
  assert.equal(out.length,1120)
  return out
}
const odd=spaces([L,mono(0,3),U,mono(2,3)])
const even=spaces([mono(3,1),mono(2,2),mono(1,3),mono(3,3)])
const lifts=k.slice(1).map(c=>add(f,scale(-c,U)))
const sizes=Array(9).fill(0)
let total=0,basic=0,hidden=0,extra=0
const degree4=all.filter(i=>degree(i)>=4).map(i=>mono(i>>2,i%4))
const s2=all.filter(i=>i>=8).map(i=>mono(i>>2,i%4))
for(const x of odd) for(const y of even) {
  if(y.rows.length<x.images.length||x.rows.length<y.images.length) continue
  if(!x.images.every(z=>inside(z,y.piv))||!y.images.every(z=>inside(z,x.piv))) continue
  const rows=x.rows.concat(y.rows),piv=span(rows),dim=16-rows.length
  const passes=z=>rows.every(r=>dot(z,r)===0)
  const survives=!inside(F,piv),low=cubics.slice(0,5).some(passes)
  assert.equal(low,!inside(F,span(rows.concat(degree4))))
  assert.equal(low,!inside(F,span(rows.concat(s2))))
  assert.equal(survives,low||last.some(passes))
  assert.equal(dim>8,cubics.some(passes)||passes(fourth))
  if(dim>8&&!cubics.some(passes)) {
    assert.equal(dim,9)
    extra++
  }
  if(survives&&!low) {
    assert.equal(dim,12)
    assert.equal(lifts.filter(z=>inside(z,piv)).length,1)
    assert.equal(last.filter(passes).length,1)
    assert(!inside(mono(0,3),piv))
    hidden++
  }
  basic+=+low
  sizes[dim-8]++
  total++
}
for(const [i,z] of lifts.entries()) {
  const ideal=all.map(j=>prod(z,mono(j>>2,j%4))),b=span(ideal)
  assert.equal(b.filter(Boolean).length,4)
  assert(inside(add(F,scale(-i-1,U)),b))
  assert(!inside(U,b))
  assert(inside(mono(3,3),b))
  assert(ideal.every(x=>!dot(last[i],x)))
}
assert.deepEqual([total,basic,hidden,extra],[114,99,4,1])
assert.deepEqual(sizes,[1,7,17,33,41,7,6,1,1])
console.log({total,basic,hidden,extra,sizes})
