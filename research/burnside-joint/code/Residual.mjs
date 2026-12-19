// research/burnside-joint/code/Residual.mjs
// Free cancellations only. The finite-residual argument is in notes/RESIDUAL.md.
import assert from 'node:assert/strict'

const flip = a => a === a.toLowerCase() ? a.toUpperCase() : a.toLowerCase()
const inv = w => [...w].reverse().map(flip).join('')
function product(...words) {
  const stack = []
  for (const w of words) for (const a of w) {
    if (stack.at(-1) === flip(a)) stack.pop()
    else stack.push(a)
  }
  return stack.join('')
}
const by = (x, y) => product(inv(y), x, y)
const comm = (x, y) => product(inv(x), by(x, y))

// The letters c,d,s,h are independent here.
const E = by('d', 's')
const V = product(inv(E), by('C', 's'))
const E1 = by(E, 'h')
const V1 = by(V, 'h')
assert.equal(by(E1, V1), by('d', 'Csh'))
assert.equal(comm(E, V), by('DcdC', 's'))
assert.equal(comm(E, product(E, E, V)), comm(E, V))

// Here e,v denote E1,V1. Keep g and t free.
const P = by('e', 'v')
const J = z => comm('e', product('v', comm(P, z)))
const r = product(by(P, 'g'), inv(P))
assert.equal(r, product('G', by('g', inv(P))))
assert.equal(product(by(P, 'gg'), inv(P)), product(by(r, 'g'), r))
assert.equal(product('e', J('z')), by(P, by(P, 'z')))
for (const i of [1, 2]) for (const j of [0, 1]) {
  const s = 'g'.repeat(i), u = 'g'.repeat(j)
  const z = product('t', inv(u)), B = by(P, z)
  const ri = product(by(P, s), inv(P))
  const ratio = product(inv(J(z)), J(product(s, z)))
  const expected = by(comm(by(P, u), by(ri, 't')), product(inv(u), B))
  assert.equal(ratio, expected)
}
console.log('Marking, two increments and four comparison ratios verified by free reduction.')
