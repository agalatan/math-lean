// Pass the path to the math-lean checkout as the sole argument.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
const {mul,one,pow,a,h} = await import(resolve(process.argv[2], 'research/burnside-pentagon/collect.mjs'))
const generators = [1,2,4].map(i => mul(pow(h,i), a, pow(h,5-i)))
const value = w => mul(one,...[...w].map(c => generators['abc'.indexOf(c)]))
function squareFree(w) {
  for (let k=1; 2*k<=w.length; k++)
    for (let j=0; j+2*k<=w.length; j++)
      if (w.slice(j,j+k) === w.slice(j+k,j+2*k)) return false
  return true
}
const p='abacbabcacbcabcbacbcacbabcabac'
const q='abcbacabacbcabcbacbcabacabcbac'
assert.deepEqual(value(p+q), value(q+p))
let u=p+q, v=q+p
assert.notEqual(u,v)
while (u[0]===v[0]) {
  u=u.slice(1)
  v=v.slice(1)
}
while (u.at(-1)===v.at(-1)) {
  u=u.slice(0,-1)
  v=v.slice(0,-1)
}
assert.equal(u.length,55)
assert.equal(v.length,55)
assert.equal([...u].reverse().join(""),v)
assert.notEqual(u,v)
assert(squareFree(u) && squareFree(v))
assert.deepEqual(value(u),value(v))
console.log("U",u)
console.log("V",v)
console.log("Common marked coordinates from 1 to 34",value(u).slice(1).join(''))
