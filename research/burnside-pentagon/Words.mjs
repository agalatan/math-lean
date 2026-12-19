// research/burnside-pentagon/Words.mjs
import assert from 'node:assert/strict'

// Capital letters denote inverses. Work in the free group until the final interpretation.
const inverse = { a: 'A', A: 'a', b: 'B', B: 'b' }
const inv = w => [...w].reverse().map(c => inverse[c]).join('')
function reduce(w) {
  const stack = []
  for (const c of w) {
    assert(Object.hasOwn(inverse, c))
    if (stack.at(-1) === inverse[c]) stack.pop()
    else stack.push(c)
  }
  return stack.join('')
}
function beta(w, sign = 1) {
  const a = sign === 1 ? 'ab' : 'aB'
  return reduce(w.replace(/[aA]/g, c => c === 'a' ? a : inv(a)))
}

// u_i = L_i s for the signed representatives i = 0,1,2,-2,-1.
const [, L1, L2, L3, L4] = ['', 'a', 'aa', 'AA', 'A'].map(w => reduce(inv(w) + beta(w, -1)))
const G = reduce(L3 + beta(L2 + L2 + inv(L4), -1))
const H = reduce(L1 + beta(L2 + inv(L3), -1) + inv(L4))
const h = 'AbAbbAbAA'
assert.equal(G, 'aabAbAbABaBABaBBaBA')
assert.equal(H, 'ABaBBaBBaBAA')
const commutator = reduce(beta(inv(G) + inv(H) + G) + H)
const action = first => reduce(beta(inv(G) + 'a' + G) + inv(first + 'aaa' + h + 'aaa' + h + h))

// The two tables in Burnside-Period.tex, sections 2 and 3.
const ten = [
  'abAbAbabAbaabAbAbabababABABABABaBaBAABaBABaBaBA',
  'abAbAbabAbaabAbAbaaBaBAABaBABaBaBA', 'abAA', 'aaBaBAA',
  'aabAbbAbbAbbAbaaBaBBaBBaBAA', 'aabAbbAbbAbABaBBaBBaBAA',
  'aabAbbAbbAbaaaBaBAABaBAbAbaabAbAAABaBBaBBaBAA',
  'aabAbbAbbAbaaaBAABaBBaBBaBAA', 'aabAbbAbbAbaabAbAbABaBaBAABaBBaBBaBAA',
  'aabAbbAbbAbaabAbAbaaBABaBaBAABaBBaBBaBAA',
]
const nine = [
  'abAbAbabAbaBaBABaBaBA', 'abAbAbabAABaBaBA', 'abAbAbaaBaBAABaBABaabAbaabAbAABaBaBA',
  'abAbAbaaBaBAAAABaBaBA', 'abAbAbaBaBaBA', 'abAA', 'a', 'AbAbaBaBa', 'ABaBa',
]
assert.equal(reduce(H + inv(h)), reduce(nine.at(-1).repeat(5)))

// The 31 roots of Burnside-31Powers.tex, with x = a and y = b^{-1}.
const alphabet = { x: 'a', X: 'A', y: 'B', Y: 'b' }
const allowed = `
X Y Xy XY XXy XXY Xyy XYY
XXyy XXYY XYxy XYxY XYXy
XXyxy XXyxY XXyXy XXyXY XXYxy
XXYXY XYxyy XYxYY XYXyy XYYxy
XXyxyy XXyxYY XXyXyy XXyXYY
XXyyxY XXyyXY XXYxxy XXYxYY
`.trim().split(/\s+/).map(w => w.replace(/./g, c => alphabet[c]))
assert.equal(allowed.length, 31)
for (const w of [...ten, ...nine]) {
  let core = reduce(w)
  while (core.length && core.at(-1) === inverse[core[0]]) core = core.slice(1, -1)
  assert(allowed.some(s => s.length === core.length &&
    ((s + s).includes(core) || (s + s).includes(inv(core)))))
}

// Coordinates of A, B, AB, AAB, ABB for a -> exp(A), b -> exp(B) through degree three.
const size = 5 ** 5
const state = (...xs) => xs.reduce((i, x) => 5 * i + x % 5, 0)
const step = { a: [], b: [], A: [], B: [] }
for (let i = 0; i < size; i++) {
  const [x, y, z, t, u] = i.toString(5).padStart(5, '0').split('').map(Number)
  step.a[i] = state(x + 1, y, z, t, u)
  step.b[i] = state(x, y + 1, z + x, t + 3 * x * x, u + z + 3 * x)
  step.A[step.a[i]] = step.B[step.b[i]] = i
}
for (const c of ['a', 'b']) {
  for (let i = 0; i < size; i++) assert.equal(step[inverse[c]][step[c][i]], i)
}

// A signed edge is indexed from 1, with sign recording orientation.
function circuit(word, start) {
  const edges = []
  let i = start
  for (const c of word) {
    const j = step[c][i]
    if (c === 'a' || c === 'b') edges.push(1 + 2 * i + Number(c === 'b'))
    else edges.push(-(1 + 2 * j + Number(c === 'B')))
    i = j
  }
  assert.equal(i, start)
  return edges
}
const loops = []
for (const w of allowed) {
  // Starting at successive copies of w merely rotates the circuit.
  const seen = new Set()
  for (let i = 0; i < size; i++) {
    if (seen.has(i)) continue
    const loop = circuit(w.repeat(5), i)
    assert.equal(new Set(loop.map(Math.abs)).size, loop.length)
    loops.push(loop)
    let j = i
    for (let r = 0; r < 5; r++) {
      seen.add(j)
      for (const c of w) j = step[c][j]
    }
  }
  assert.equal(seen.size, size)
}

function score(edges, weight) {
  let sum = 0
  for (const e of edges) sum += e > 0 ? weight[e] : -weight[-e]
  return sum
}

// Seek a separating cochain by successively correcting violated inequalities.
// The search may be replaced by any source of integer weights.
function findWeights(target, count) {
  const w = Array(1 + 2 * size).fill(0)
  const scale = 100000
  function adjust(edges, gap) {
    const delta = Math.round(gap / edges.length)
    for (const e of edges) w[Math.abs(e)] += e > 0 ? delta : -delta
  }
  for (let pass = 0; pass < 500; pass++) {
    adjust(target, (count - 0.5) * scale - score(target, w))
    for (const loop of loops) {
      const v = score(loop, w)
      if (Math.abs(v) > scale) adjust(loop, Math.sign(v) * scale - v)
    }
    const cap = loops.reduce((m, loop) => Math.max(m, Math.abs(score(loop, w))), 0)
    if (score(target, w) > (count - 1) * cap) return w
  }
  assert.fail('Weight search failed')
}
const factors = [G]
while (factors.length < 5) factors.push(beta(factors.at(-1), -1))
for (const [label, target, roots, length, count, scoreCheck, boundCheck] of [
  ['commutator', commutator, ten, 48, 10, 921017, 102165],
  ['action', action(h), nine, 56, 9, 815876, 101008],
  ['mixed action', action(H), nine.slice(0, -1), 41, 8, 718965, 101225],
  ['lift of g^5', reduce(factors.join('')), null, 127, 47, 4613640, 100295],
]) {
  assert.equal(length, target.length)
  if (roots) {
    assert.equal(count, roots.length)
    assert.equal(reduce(roots.map(w => w.repeat(5)).join('')), target)
  }
  const path = circuit(target, 0)
  const flow = Array(1 + 2 * size).fill(0)
  for (const e of path) flow[Math.abs(e)] += Math.sign(e)
  assert(flow.every(x => Math.abs(x) <= 2))
  const weights = findWeights(path, count)
  // Final certificate. Every score here is an integer of magnitude below 10^9.
  assert(weights.every(x => Number.isSafeInteger(x) && Math.abs(x) <= 1e6))
  const value = score(path, weights)
  const bound = loops.reduce((m, loop) => Math.max(m, Math.abs(score(loop, weights))), 0)
  assert.equal(value, scoreCheck)
  assert.equal(bound, boundCheck)
  assert(value > (count - 1) * bound)
  if (roots) assert(value <= count * bound)
  console.log(`${label}: ${length} letters, ${value} > ${count - 1} * ${bound}, ${roots ? 'minimum' : 'at least'} ${count}`)
}
