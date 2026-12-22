// codex-8e3d · #550. Run node research/burnside-5/code/shear/midpoint-pair.mjs
import assert from 'node:assert/strict'
import { a as x, h as y, bracket, first, inv, mul, one, pow }
  from '../../../burnside-pentagon/collect.mjs'

const by = (a,b) => mul(inv(b),a,b)
const U = by(x,y), V = by(x,inv(y))
const m = (u,v) => mul(pow(mul(u,inv(v)),2),u)
const powers = [1,2,3,4]

function check(g) {
  // Left-normed generator brackets, omitting identities and the inverse start.
  let row = [bracket(x,g)]
  for (let weight = 2; weight <= 6; ++weight) {
    assert.ok(row.some(t => first(t) > 0))
    row = row.flatMap(t => [bracket(t,x),bracket(t,g)])
  }
  assert.ok(row.every(t => first(t) === -1))
  for (const [seed,step] of [[g,x],[x,g]]) {
    let v = seed
    for (let i=1; i<=4; ++i) v = bracket(v,step)
    assert.notDeepEqual(v,one)
    assert.deepEqual(bracket(v,step),one)
  }
}

for (const r of powers) for (const s of powers) {
  const u = pow(U,r), v = pow(V,s)
  const z = m(u,v)
  check(z)
  if (r === s) {
    const f = mul(inv(pow(x,r)),z)
    assert.equal(first(f),5)
    assert.equal(f[5],2*r % 5)
  }
  for (const q of [0,...powers]) check(mul(u,v,pow(U,q)))
}
console.log('16 midpoints and 80 block words. Class 6, both Engel depths 5.')
