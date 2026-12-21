// research/burnside-factors/FiveRows.mjs
// codex-2127 · #438
import './PairCores.mjs'
import './DisjointRows.mjs'
import assert from 'node:assert/strict'
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w) {
  const s=[]
  for(const c of w) if(s.at(-1)===inv(c)) s.pop()
  else s.push(c)
  return s.join('')
}
const pow=(w,i)=>i<0?inv(w).repeat(-i):w.repeat(i)
const z='Yxy'
for(let i=-2;i<=2;i++) {
  assert.equal(reduce('y'+pow(z,i)),pow('x',i)+'y')
  assert.equal(reduce(pow(z,i)+'Y'),inv(pow('x',-i)+'y'))
}
const F=[0,1,2,3,4], nz=F.slice(1)
let cases=0
for(const a of F) for(const b of F) for(const k of nz) {
  const p=k*b%5,q=k*a%5
  if((a*q-b*p)%5===0) continue
  assert((a+b)%5 && (p+q)%5)
  if(a*b) {
    assert(nz.some(i=>i*q%5===b))
    assert(nz.some(i=>i*p%5===a))
  } else assert((a===0)===(q===0))
  cases++
}
// Coordinates h, B0, D0, t. Recover h from the first difference.
for(const m of nz) for(const i of F) {
  const B=[i*m,1,0,0],D=[0,0,1,i]
  const value=B.map((v,j)=>2*D[j]-2*Number(j===0)-v-i*m*D[j])
  assert.deepEqual(value,[-2-i*m,-1,2-i*m,2*i-i*i*m])
}
assert.equal(5*625-4*5,3105)
assert.equal(625**2/5,78125)
console.log(cases,'independent reflected coefficient choices, 20 quadratic checks')
