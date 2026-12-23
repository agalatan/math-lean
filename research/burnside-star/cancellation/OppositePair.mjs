// research/burnside-star/cancellation/OppositePair.mjs
// codex-c94b, #741. Independent normal closures in the marked HWW group.
import assert from 'node:assert/strict'
import { a as X, h as Y, mul, pow, inv, bracket, first }
  from '../../burnside-pentagon/collect.mjs'

const conj = (x,y) => mul(inv(y),x,y)
function W(x,y) {
  const P = mul(y,x,pow(y,3),inv(x),y)
  return bracket(x,conj(x,conj(x,P)))
}
function closure(words) {
  // Everything below lies in the elementary abelian seventh term.
  const queue = words.slice(), basis = new Map()
  for (const v of queue) {
    const j = first(v)
    if (j === -1) continue
    assert.ok(j >= 15)
    if (basis.has(j)) {
      queue.push(mul(v,pow(basis.get(j),5-v[j])))
      continue
    }
    const p = pow(v,[0,1,3,2,4][v[j]])
    assert.equal(p[j],1)
    basis.set(j,p)
    for (const z of [X,Y]) queue.push(bracket(p,z))
  }
  return [...basis.keys()].sort((a,b) => a-b)
}
const D = W(X,Y), E = W(inv(X),inv(Y))
const pivots = [16,20,24,26,29,30,31,32,33,34]
for (const initial of [[D],[E],[D,E]]) assert.deepEqual(closure(initial),pivots)
console.log('First, inverted and joint normal closures in R:',pivots)
console.log('Quotient order 5^'+(34-pivots.length))
