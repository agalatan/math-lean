// research/burnside-star/rank/RegularSection.mjs
// codex-2127 · #226. Read the loops from FixedSection.py --loops.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,b,ad,inv,mul,power,product,closure,bracket} from '../code/Hww.mjs'

const loops = JSON.parse(readFileSync(0,'utf8'))
const x = [-1,0,1,2,3].map(i => ad(power(a,-i),b))
const read = w => product(w.map(i => i>0 ? x[i-1] : inv(x[-i-1])))
const U = closure(loops.map(read))
assert.equal(U.length,28)
const h = read([-2,1,3])
const c = [-4,-3,4,3] // [b_2,b_1] in the ordinary loop subgroup too
assert(loops.some(w => JSON.stringify(w)===JSON.stringify(c)))
assert.deepEqual(read(c),bracket(x[3],x[2]))

function contains(basis,g) {
  for (const u of basis) {
    const i = u.findIndex(Boolean)
    while (g[i]) g = mul(g,u)
  }
  return !g.some(Boolean)
}

const good = g => contains(U,ad(h,g))
const bad = U.find(g => !good(g))
assert(bad)
const generators = U.map(g => {
  const candidates = [0,1,2,3,4].map(i => mul(g,power(bad,i))).filter(good)
  assert.equal(candidates.length,1)
  return candidates[0]
})
const P = closure(generators)
assert.equal(P.length,27)
assert(P.every(g => contains(U,g)))
assert(P.every(g => contains(P,ad(h,g))))
assert(contains(P,read(c)))
console.log('P has order 5^27, lies in the loop image, is normalized by h and contains [b₂,b₁].')
console.log('The loop image itself is moved by h.')
