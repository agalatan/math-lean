// codex-8e3d, #550. The restricted marking for the doubly fixed word.
import assert from 'node:assert/strict'
import { a as x, h as y, first, inv, mul, one, pow }
  from '../../../burnside-pentagon/collect.mjs'

const by = (a,b) => mul(inv(b),a,b)
const m = (a,b) => mul(pow(mul(a,inv(b)),2),a)
const T = (a,t) => m(by(a,t),by(a,inv(t)))
const P = (a,t) => by(m(a,inv(by(a,t))),pow(t,2))
const E = (a,b) => m(mul(a,b),mul(inv(a),inv(b)))

const slots = []
let a = x
for (let i=0; i<=5; ++i) {
  const b = T(a,y)
  const w = E(a,b)
  assert.deepEqual(m(mul(y,b,y),mul(inv(y),b,inv(y))),a)
  assert.deepEqual(P(a,inv(y)),inv(P(a,y)))
  assert.deepEqual(P(inv(a),y),inv(P(a,y)))
  assert.deepEqual(E(inv(a),inv(b)),w)
  slots.push([first(a),first(w)])
  if (i===3) assert.deepEqual(w,one)
  a = P(a,y)
}
assert.deepEqual(slots, [[1,7],[3,14],[5,31],[8,-1],[17,-1],[-1,-1]])
console.log('First HWW slots of A and W, from index 0 through 5:',slots)
