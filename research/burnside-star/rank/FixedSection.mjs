// research/burnside-star/rank/FixedSection.mjs
// codex-2127 · #226. Read the loops from FixedSection.py --loops.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,b,v,ad,inv,mul,power,product,closure,bracket} from '../code/Hww.mjs'

const loops = JSON.parse(readFileSync(0,'utf8'))
const x = [-1,0,1,2,3].map(i => ad(power(a,-i),b))
const read = w => product(w.map(i => i>0 ? x[i-1] : inv(x[-i-1])))
const pivots = basis => basis.map(x => x.findIndex(Boolean))
const derived = closure(x.flatMap(g => x.map(h => bracket(g,h))), x)
for (const w of loops) {
  const sums = x.map(() => 0)
  for (const i of w) sums[Math.abs(i)-1] += Math.sign(i)
  assert(sums.every(n => (n-sums[0])%5===0))
}
const U = closure(loops.map(read))
assert.equal(loops.length,57)
assert.equal(derived.length,29)
assert.deepEqual(pivots(U),pivots(derived).filter(i => i!==23))
assert.equal(U.length,28)
const z = product([power(x[1],2),power(x[2],2)])
const h = ad(inv(z),mul(inv(v[0]),v[1]))
assert.equal(closure([...U,h]).length,29)
console.log('57 transport loops, ranks 28 and 29. The conjugated mark difference fills pivot 23.')
