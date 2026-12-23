// research/burnside-star/cancellation/WalkTen.mjs
// codex-c94b, task #717. Direct certificate of the signed-walk formula.
import assert from 'node:assert/strict'

const mod = n => (n % 5 + 5) % 5
const inverse = [0, 1, 3, 2, 4]
const words = ['']
for (const w of words) {
  for (const c of 'ab') if (w.split(c).length - 1 < 5) words.push(w + c)
}
assert.equal(words.length, 923)
const index = new Map(words.map((w, i) => [w, i]))

// A solution found by elimination over F_5. Unlisted coefficients are zero.
const weights = new Uint8Array(words.length)
const entries = [
  'aaaab:3 aaabb:1 abbbb:1 aaaabb:3 aaabbb:2 aabbbb:3',
  'aaaabab:2 aaaabbb:1 aaababb:2 aababbb:3 aabbbab:4 ababbbb:2',
  'abbabbb:3 aaaababb:3 aaaabbab:3 aaaabbbb:1 aaabaabb:3 aaababab:1',
  'aaababbb:2 aaabbaab:1 aaabbabb:2 aaabbbab:4 aabaabbb:2 aabababb:4',
  'aababbbb:2 aabbabbb:2 aabbbabb:2 aabbbbab:4 abababbb:1 aaaababbb:3',
  'aaaabbabb:3 aaaabbbab:4 aaabaabbb:1 aaabababb:4 aaababbab:4 aaababbbb:2',
  'aaabbaabb:4 aaabbabab:1 aaabbabbb:2 aaabbbaab:3 aaabbbabb:3 aabaababb:4',
  'aabaabbbb:3 aabababab:4 aabababbb:4 aababbabb:1 aababbbab:1 aabbaabbb:3',
  'aabbbabab:3 ababababb:4 aaaababbbb:4 aaaabbabbb:4 aaaabbbabb:1 aaaabbbbab:1',
  'aaabaabbbb:1 aaabababbb:2 aaababbbab:2 aaabbaabbb:4 aaabbababb:1 aaabbbaabb:4',
  'aaabbbabab:2 aabaababbb:4 aabaabbabb:4 aabaabbbab:2 aababaabbb:2 aababababb:1',
  'aababbaabb:1 aababbabab:3 ababababab:2',
].join(' ').split(' ')
for (const entry of entries) {
  const [word, weight] = entry.split(':')
  const i = index.get(word)
  assert.equal(weights[i], 0)
  assert.match(weight, /^[1-4]$/)
  weights[i] = Number(weight)
}
assert.equal(entries.length, 69)

// Products of the degree-five parts of two fifth-power differences.
const masks = new Uint32Array(6)
for (const [w, i] of index) if (w.length === 10) {
  masks[w.slice(0, 5).split('a').length - 1] += weights[i]
}
for (const sum of masks) assert.equal(sum % 5, 0)

// Append 1+A or 1+B, updating longer words before shorter ones.
const steps = {}
for (const c of 'ab') {
  steps[c] = []
  for (const [w, i] of index) if (w.endsWith(c)) {
    steps[c].push([i, index.get(w.slice(0, -1))])
  }
  steps[c].reverse()
}
function fifth(w) {
  const poly = new Uint8Array(words.length)
  poly[0] = 1
  for (const c of w.repeat(5)) {
    for (const [i, j] of steps[c]) poly[i] = (poly[i] + poly[j]) % 5
  }
  poly[0] = 0
  return poly.reduce((sum, value, i) => sum + value * weights[i], 0) % 5
}

function polynomial(w) {
  let x = 0, y = 0, U = 0, A02 = 0, A11 = 0, A21 = 0, A12 = 0, A03 = 0
  for (const c of w) {
    if (c === 'b') { ++y; continue }
    U += y
    A02 += y*y
    A11 += x*y
    A21 += x*x*y
    A12 += x*y*y
    A03 += y**3
    ++x
  }
  const H = mod(U - 3*y*(x-1))
  const V = mod(x*A02 - 2*y*A11 + y*y*(x-1)*(2*x-1))
  const W = mod(x*x*A03 - 3*x*y*A12 + 3*y*y*A21 - 4*y**3*x*(x-1)**2)
  const C = mod(W - 3*H*V + 2*H**3)
  return mod((3*(H*H - V) - x*x)*C - 3*U*(1 - x**4)*(1 - y**4))
}

// Independent signed-walk expression, here on the positive spanning words.
function walk(w) {
  const x = mod(w.split('a').length - 1), y = mod(w.length - x)
  const heights = []
  let X = 0, Y = 0
  for (const c of w) {
    if (c === 'a') {
      if (x || !y) heights.push(Y - y*inverse[x]*X)
      ++X
    } else {
      if (!x && y) heights.push(-X)
      ++Y
    }
  }
  const s = x || y
  if (!s) return mod(-2*heights.reduce((u, h) => u+h, 0))
  const moment = (j, t) => mod(inverse[s]*heights.reduce((u, h) => u + mod(h-t)**j, 0))
  const mean = moment(1, 0)
  return mod(-s*(1 + 3*moment(2, mean))*moment(3, mean))
}

for (const w of words) {
  assert.equal(fifth(w), polynomial(w), w)
  assert.equal(polynomial(w), walk(w), w)
}
console.log('Walk formula verified on 923 spanning words and six product masks.')
