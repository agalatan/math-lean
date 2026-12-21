// codex-8e3d · #248. Optional comparison with the marked finite quotient.
import assert from 'node:assert/strict'
import {times, power, product, ad, inv, a, b} from '../code/Hww.mjs'

const x = ad(inv(a), b), w = ad(power(a, -2), b)
const survivors = []
for (let c=1; c<=4; ++c) {
  for (let d=1; d<=4; ++d) {
    const v = times(5, i => product([power(b, c*i), power(x, d*i), power(w, -i)]))
    const result = product(times(5, i => product([v[(i+1)%5], inv(v[i])])))
    if (result.some(Boolean)) survivors.push([c, d])
    assert.equal(result.some(Boolean), (2*c-d+1)%5 !== 0)
  }
}
assert.equal(survivors.length, 13)
console.log('Marked R: 13 nontrivial, 3 trivial on the sixteen full-support triples.')
