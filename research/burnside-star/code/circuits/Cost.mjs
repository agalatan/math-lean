// research/burnside-star/code/circuits/Cost.mjs
// codex-2127 · research only, task #189
// Central quotient test on the 30 permitted types. Node.js >=20.
import {central,collect,fifth,dictionaries,active,chosen,short,masks18} from './Jet.mjs'
import {v} from '../Hww.mjs'
import assert from 'node:assert/strict'
const zeros=n=>Array(n).fill(0)
const plus=(x,y,k=1)=>x.map((a,i)=>(a+k*y[i])%5)
const line=g=>g.flatMap((e,i)=>Array(e).fill(i))
const ext=g=>[g,zeros(32)]
const one=ext(zeros(35))
function mul([x,a],[y,b]){
 const [g,t]=collect(line(x).concat(line(y)))
 return [[...g],plus(plus(a,b),central(t).concat(0))]
}
const power=(a,n)=>Array(n).fill(a).reduce(mul,one)
const inverse=a=>{const [g,z]=power(a,5)
 assert.deepEqual(g,one[0])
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
// Derived elements carry a central Heisenberg entry for the marking
// (1,0,0,0) and (0,1,1,1). Only the initial mark brackets need a tag.
for(const [i,x] of v.slice(0,4).entries())for(const y of v.slice(i+1,4)){
 const z=bracket(ext(x),ext(y))
 z[1][31]=Number(i===0)
 initial.push(z)
}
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
assert.equal(size(tagged),9)
assert(!tagged[31])
const U=tagged.map(r=>r.slice(0,31))
assert.equal(size(U),9)
console.log('Central part of the mod-5 derived subgroup',size(U))
for(const n of [0,1,2]){
 const Z=dictionaries[Math.min(1,n)]
 const kinds=(n===2?['ABAb','AbAbb','AABaB']:active).concat(Z)
 const col=kinds.map(w=>central(fifth(w)))
 const R=[]
 const ids=kinds.map((_,i)=>kinds.map((_,j)=>Number(i===j)))
 for(const c of U.filter(Boolean))add(R,c.concat(zeros(kinds.length)))
 col.forEach((c,i)=>add(R,c.concat(ids[i])))
 const C=R.slice(31).filter(Boolean).map(r=>r.slice(31))
 console.log('Projected kernel',C.length)
 assert.equal(C.length,11)
 const [point,...diffs]=C
 assert.deepEqual(point.slice(0,3),[[1,3,1],[1,3,2],[1,1,1]][n])
 assert(diffs.every(row=>row.slice(0,3).every(x=>!x)))
 const unit=diffs.filter(r=>r.filter(Boolean).length===1).map(r=>r.findIndex(Boolean))
 const params=diffs.filter(r=>r.filter(Boolean).length>1)
 let affine=[point]
 for(const d of params) affine=affine.flatMap(c=>Array.from({length:5},(_,i)=>plus(c,d,i)))
 const masks=affine.map(c=>c.map((x,i)=>unit.includes(i)?0:x))
 const mandatory=kinds.filter((_,i)=>masks.every(r=>r[i]))
 const minTypes=Math.min(...masks.map(r=>r.filter(Boolean).length))
 const minLength=Math.min(...masks.map(r=>r.reduce((s,x,i)=>s+(x?kinds[i].length:0),0)))
 assert.deepEqual([mandatory.length,minTypes,minLength],[[3,14,79],[12,19,103],[12,21,112]][n])
 if(n===2){
   const minimal=masks.filter(r=>r.filter(Boolean).length===21)
   assert.deepEqual(minimal.map(r=>r.slice(3).join('')),masks18)
   for(const [j,row] of minimal.entries()){
     const support=kinds.filter((_,i)=>row[i])
     assert.equal(support.join('').length,[118,116,116,112][j])
     const B=U.slice()
     for(let i=3;i<kinds.length;i++) if(row[i])assert(add(B,col[i]))
     assert.equal(size(B),27)
     let t=zeros(32)
     for(const [i,c] of row.entries())t=plus(t,col[i].concat(0),c)
     for(let i=0;i<31;i++)if(t[i]) t=plus(t,tagged[i],5-t[i])
     assert.deepEqual(t.slice(0,31),zeros(31))
     const value=(5-t[31])%5
     console.log('Support',j,'Heisenberg entry',value,'letters',support.join('').length)
     assert.equal(value,[2,0,3,1][j])
   }
 }
 console.log('Case',n,'mandatory',mandatory.length,mandatory.join(' '),'min',minTypes,minLength)
 console.log('Kernel basis',C.map(r=>r.join('')))
}

// Projection of the 28 selected roots in E/U. The active sum adds no rank.
const e=[],b=[]
for(const u of U.filter(Boolean))add(b,u)
for(const w of short){
  const c=central(fifth(w))
  add(b,c);add(e,c)
}
assert.equal(size(e),26)
assert.equal(size(b),29)
const target=chosen.map(w=>central(fifth(w))).reduce((x,y)=>plus(x,y))
assert.equal(add(b,target),false)
console.log('28-root ranks in E, E/U and after adjoining the target:',size(e),size(b)-size(U),size(b)-size(U))

// Class 13 of the shorter presentation. Test modulo the 26-dimensional span.
const edge=fifth('ABaB'), last=central(edge)
const c1=central(collect([34,1])[1]), c2=central(collect([34,2])[1])
assert.equal(add(e,plus(c1,last,2)),false)
assert.equal(add(e,plus(c2,last,3)),false)
assert(add(e,last))
assert(add(e,central(fifth('ABBabb'))))
console.log('Last two commutators are 3 and 2 times the nonzero ABaB power.')

// Single-column test. The ABaB correction belongs to U, with tag 1.
let row=last.concat(0)
for(let i=0;i<31;i++)if(row[i])row=plus(row,tagged[i],5-row[i])
assert.deepEqual(row,zeros(31).concat(4))
console.log('ABaB correction in U with Heisenberg entry 1')
