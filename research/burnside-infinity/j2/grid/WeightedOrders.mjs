// Run with node WeightedOrders.mjs.
// Finite quotient computation. Equalities in the finite image alone do not prove laws in B.
import assert from 'node:assert/strict'
import {a,h as b,inv,mul,pow,one} from '../../../burnside-pentagon/collect.mjs'

const c=mul(a,b,inv(a),inv(b))
function P(i,j) {
  const g=mul(pow(inv(b),i),a,pow(b,j))
  return mul(g,c,inv(g))
}
const cells=Array.from({length:25},(_,s)=>P(Math.floor(s/5),s%5))
const letters=[1,2,3,4].flatMap(m=>cells.map(cell=>pow(cell,m)))
const alphabet=letters.map((_,t)=>t)
const weight=t=>1+Math.floor(t/25)
const cell=t=>t%25
const encode=(i,j,m)=>25*(m-1)+5*(i%5)+(j%5)
const key=v=>v.join(',')
const pairs=new Map()
for(const x of alphabet) for(const y of alphabet) {
  const k=key(mul(letters[x],letters[y]))
  if(!pairs.has(k)) pairs.set(k,[])
  pairs.get(k).push([x,y])
}
// Test if the word cyclically reduces using just P(i,j)^5=1.
function elementary(w) {
  let a=w.map(t=>[cell(t),weight(t)])
  while(a.length>1) {
    const k=a.findIndex(([s],i)=>s===a[(i+1)%a.length][0])
    if(k<0) return false
    a=[...a.slice(k),...a.slice(0,k)]
    const s=a[0][0], m=(a[0][1]+a[1][1])%5
    a.splice(0,2)
    if(m) a.unshift([s,m])
  }
  return !a.length
}
const all=new Set(), plain=new Set()
let reduced=0
for(const x of [0,25,50,75]) for(const y of alphabet) for(const z of alphabet) {
  const k=key(inv(mul(letters[x],letters[y],letters[z])))
  for(const [u,v] of pairs.get(k)??[]) {
    const w=[x,y,z,u,v]
    assert.deepEqual(mul(one,...w.map(t=>letters[t])),one)
    if(w.every(t=>weight(t)===1)) plain.add(key(w))
    if(elementary(w)) {reduced++; continue}
    all.add(key(w))
  }
}
const lin=new Set(), pos=new Set()
for(let m=1;m<=4;m++) for(let p=0;p<5;p++) for(let q=0;q<5;q++) {
  if(p*q && (p+q+m)%5!==0) continue
  const w=[0,1,2,3,4].map(n=>encode(n*p,n*q,m))
  if(m===1) pos.add(key(w))
  if(p||q) lin.add(key(w))
}
assert.deepEqual(all,lin)
assert.deepEqual(plain,pos)
assert.equal(plain.size,12)
assert.equal(reduced,5964)
assert.equal(all.size,44)
console.log({unweighted:plain.size,elementary:reduced,weighted:all.size})
