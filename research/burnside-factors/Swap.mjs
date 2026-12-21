// research/burnside-factors/Swap.mjs
// codex-2127 · #400. Literal replay for Swap.md.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const path = new URL('../burnside-5/Burnside5/Core/SecondFortyTwo.lean', import.meta.url)
const word = readFileSync(path, 'utf8').match(/def letters := "([xyXY]+)"/)[1]
const inv = w => [...w].reverse().map(c => ({a:'A', A:'a', b:'B', B:'b'})[c]).join('')
const swap = w => w.replace(/./g, c => ({a:'b', b:'a', A:'B', B:'A'})[c])
const expand = w => w.replace(/./g, c => ({x:'ab', X:'BA', y:'B', Y:'b'})[c])

// Only adjacent inverse cancellation in the free group.
function reduce(w) {
  const out = []
  for (const c of w) {
    if (out.at(-1) === inv(c)) out.pop()
    else out.push(c)
  }
  return out.join('')
}

const p = 'abbaBAABABBABAABABBAbaab'
const k = 'ABBA'
const t = 'ABBAbaab'
const h = 'abbaBAABABBABAABABBAbaabbaababbabaabABBA'
const u = p + t.repeat(2) + k
assert.equal(word.length, 42)
assert.equal(reduce(expand(word)), p + inv(swap(p)))
assert.equal(t, k + inv(swap(k)))
assert.equal(swap(t), inv(t))
assert.equal(reduce(p + t + inv(p)), h)
assert.equal(reduce(h.repeat(5)), reduce(u + inv(swap(u)) + swap(p) + inv(p)))
assert.equal(reduce(p + inv(swap(p)) + swap(h) + swap(p) + inv(p)), inv(h))

const mod = n => (n % 5 + 5) % 5
const digits = w => w.match(/a+|b+|A+|B+/g).map(s =>
  mod(s[0] === s[0].toLowerCase() ? s.length : -s.length))
const height = w => mod(digits(w).reduce((a,b) => a+b, 0))
assert.equal(height(u), mod(height(p)+1))
for (const [w,d] of [[p,'121434434434434121'],[t,'434121'],
                     [h,'12143443443443412221121121434']]) {
  assert.equal(reduce(w), w)
  assert.equal(w[0].toLowerCase(), 'a')
  assert.equal(digits(w).join(''), d)
}
console.log('Free identities checked. Root syllables', digits(h).length)
console.log('Heights of p and u', height(p), height(u))

// First row of UT4. At each a-syllable record the departing and
// arriving point. Index one is the edge traversed back to pa^{-1}.
const d = digits(t.repeat(5))
let x = 0, y = 0, z = 0
const endpoints = []
assert.equal(d.length, 30)
for (const [i,n] of d.entries()) {
  if (i % 2) y = mod(y+x*n)
  else {
    endpoints.push([x,y,z])
    x = mod(x+n)
    z = mod(z+y*n)
    endpoints.push([x,y,z])
  }
}
assert.deepEqual([x,y,z], [0,0,0])
const first = [[0,0,0],[4,0,0],[4,2,0],[3,2,3],[3,0,3],[0,0,3]]
for (let j=0; j<5; ++j) {
  assert.deepEqual(endpoints.slice(6*j,6*j+6),
    first.map(([a,b,c]) => [a,b,mod(c+3*j)]))
}
assert.equal(endpoints.filter(([a,b,c]) => a===4 && b===0 && c===0).length, 1)
console.log('Distinguished a-edge unique among all', endpoints.length, 'occurrences')
