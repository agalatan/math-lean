// codex-8e3d, #437. Rotation identities and the 125-coset orbit.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,h as u,inv,mul,pow,first,one} from '../burnside-pentagon/collect.mjs'
import {v,subgroup as sub,derived} from './FifthCharacter.mjs'

// Free product on u,w and v, imposing only v^5. V denotes v inverse.
const swap=c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()
const reverse=s=>[...s].reverse().map(swap).join('')
function reduce(s) {
  let r=''
  for(const c of s) {
    if(r.endsWith(swap(c))) r=r.slice(0,-1)
    else if(c.toLowerCase()==='v' && r.endsWith(c+c)) r=r.slice(0,-2)+swap(c+c)
    else r+=c
  }
  return r
}
const k=[0,1,2,3,4], V=i=>'v'.repeat((i%5+5)%5)
const block=i=>V(i)+'W'+V(-i)+'uvv'
const f=i=>reduce('W'+V(-2*i)+'u'+V(2*i-1))
const phi=s=>reduce('VV'+s.replaceAll('w','vvwVV').replaceAll('W','vvWVV')+'vv')
const S=reduce(k.map(i=>block(2*i)).join(''))
assert.equal(S,reduce(k.map(f).join('')))
assert.equal(phi(S),reduce(reverse(f(0))+S+f(0)))
for(const i of k) {
  assert.equal(phi(f(i)),f(i+1))
  assert.equal(reduce(reverse(f(0))+f(i)),reduce('v'+'U'+V(-2*i)+'u'+V(2*i-1)))
}

// Read exactly the four generators whose index is bounded by Coset125.py.
const text=readFileSync(new URL('./Coset125.py',import.meta.url),'utf8')
const words=JSON.parse('['+text.match(/^GENERATORS = \((.*)\)$/m)[1]+']')
assert.deepEqual(words,['v','Uvu','uvvuvUU','uVuvuVVuu'])
const conj=(x,y)=>mul(inv(y),x,y)
const w=conj(v,a), H=sub(words.map(s=>mul(...[...s].map(c=>({u,v,U:inv(u),V:inv(v)})[c]))))
const J=sub([v,conj(v,u),mul(inv(u),w)])
assert.deepEqual([sub([u,v]).length,sub([u,v,w]).length,J.length,
  sub([...J,...H]).length,H.length,derived(H,H).length],[14,31,24,24,11,7])

// Reduce a right coset Jx on the left in increasing HWW pivot order.
const pivots=J.slice().sort((x,y)=>first(x)-first(y))
function sift(x) {
  for(const t of pivots) {
    const i=first(t)
    assert.equal(t[i],1)
    if(x[i]) x=mul(pow(t,5-x[i]),x)
    assert.equal(x[i],0)
  }
  return x
}
const reps=[one], seen=new Set([one.join(',')])
for(const x of reps) for(const t of [u,v]) {
  const y=sift(mul(x,t)), key=y.join(',')
  if(!seen.has(key)) {
    seen.add(key)
    reps.push(y)
    assert(reps.length<=125)
  }
}
assert.equal(reps.length,125)
console.log('Rotation identities, index 125 and abelian rank 4 checked')
