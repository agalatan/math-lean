import assert from 'node:assert/strict'
import {one,a,h as b,mul,pow,inv,first,bracket} from '../../../burnside-pentagon/collect.mjs'

const u=mul(a,b), v=mul(b,a)
const g={1:u, 3:mul(inv(u),v)}
const keys=()=>Object.keys(g).map(Number).sort((a,b)=>a-b)
function strip(w) {
  const c=[]
  for(const p of keys()){
    if(!w[p]) continue
    if(first(w)!==p) break
    const e=w[p]
    c.push([p,e])
    w=mul(pow(g[p],5-e),w)
  }
  return [c,w]
}
// Each triple (p,j,i) specifies the next pivot and its input [g_j,g_i].
const steps=[[4,3,1],[6,4,1],[9,4,3],[11,6,1],[15,6,3],[19,6,4],
             [23,9,1],[16,9,3],[24,9,4],[29,9,6],[32,11,1],[34,15,3]]
for(const [p,j,i] of steps) {
  const [,r]=strip(bracket(g[j],g[i]))
  assert.equal(first(r),p)
  g[p]=pow(r,[0,1,3,2,4][r[p]])
}
const pivots=keys()
assert.equal(pivots.length,14)
assert.deepEqual(mul(g[1],g[3]),v)
for(const p of pivots) {
  assert.equal(first(g[p]),p)
  assert.equal(g[p][p],1)
  assert.deepEqual(pow(g[p],5),one)
  console.log('g'+p, g[p].slice(1).join(''))
}
assert.notDeepEqual(mul(u,v),mul(v,u))
console.log('[ab,ba]',bracket(u,v).slice(1).join(''))
let count=0,nontrivial=0
for(const j of pivots) for(const i of pivots) if(i<j){
  const [c,r]=strip(bracket(g[j],g[i]))
  assert.deepEqual(r,one)
  assert(c.every(([p])=>p>j))
  const tail=c.map(([p,e])=>pow(g[p],e))
  assert.deepEqual(mul(g[j],g[i]),mul(g[i],g[j],...tail))
  if(c.length) {
    ++nontrivial
    console.log('['+j+','+i+']',c.map(([p,e])=>'g'+p+'^'+e).join(' '))
  }
  ++count
}
assert.equal(count,91)
assert.equal(nontrivial,25)
assert.equal(first(bracket(u,v)),4)
assert.equal(bracket(u,v)[4],4)
console.log('Pair equations checked',count,'nontrivial',nontrivial)
console.log('Pivots',pivots.join(','))
console.log('Order 5^'+pivots.length+' = '+5**pivots.length)
