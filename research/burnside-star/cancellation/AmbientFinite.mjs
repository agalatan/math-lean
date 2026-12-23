// research/burnside-star/cancellation/AmbientFinite.mjs
// codex-c94b, task #717. 31 visible roots, tested also for projective minimality.
import assert from 'node:assert/strict'
import { centralData } from '../lifts/ZeroPair.mjs'

const roots = [
  'ab abb aB aBB aab aabb aaB aaBB',
  'ababb abaB abaBB abaabb abaaB abaaBB abAb abAbb abABB abAAb',
  'abAAbb abAAB abAABB abbaBB abbaab abbaaB abbaaBB abbAb abbAAB',
  'abAABab baBBAba abbAABBabb baaBBAAbaa',
].join(' ').split(' ')
const periods = [2, 4, 6]
function period(w) {
  const v = w.toLowerCase()
  return [...v].filter((c, i) => c !== v[(i+1) % v.length]).length
}
assert.deepEqual(periods.map(n => roots.filter(w => period(w) === n).length), [8, 19, 4])

// In the free associative algebra through degree four, index the words in
// length-lex order, starting at zero. Append A, B by j -> 2j+1, 2j+2.
// Prepend by adding 2^length, 2*2^length instead. Inverses are fourth powers.
const one = new Uint8Array(31)
one[0] = 1
function step(poly, letter, left = false) {
  const next = poly.slice()
  const t = letter.toLowerCase() === 'a' ? 1 : 2
  const reps = letter.toLowerCase() === letter ? 1 : 4
  for (let r = 0; r < reps; ++r) {
    for (let j = 14; j >= 0; --j) {
      const i = left ? j + t * 2**Math.floor(Math.log2(j+1)) : 2*j + t
      next[i] = (next[i] + next[j]) % 5
    }
  }
  return next
}
const evaluate = w => [...w].reduce((v, c) => step(v, c), one)
function closure(words) {
  const seen = new Set()
  const queue = words.map(evaluate)
  for (const v of queue) {
    const key = v.join('')
    if (seen.has(key)) continue
    seen.add(key)
    for (const c of 'ab') queue.push(step(step(v, c), c.toUpperCase(), true))
  }
  return seen
}

const a = ['a','aa','A','AA'], b = ['b','bb','B','BB']
const pairs = a.flatMap(x => b.map(y => x+y))
const layers = [['', ...a, ...b], pairs, pairs.flatMap(x => pairs.map(y => x+y))]
for (const w of roots) {
  assert.match(w, /^(?:a+|A+|b+|B+)+$/)
  assert.ok(!/aA|Aa|bB|Bb|a{3}|A{3}|b{3}|B{3}/.test(w+w))
  const [, x, y] = evaluate(w)
  assert.ok(x || y)
  if (period(w) === 6) {
    assert.equal(x*y, 0)
    const slots = w.match(x ? /a+|A+/g : /b+|B+/g)
    assert.equal(slots.length, 3)
    assert.ok(slots.every(s => s.length === slots[0].length))
  }
}
for (const [j, words] of layers.entries()) {
  const seen = closure(words)
  assert.equal(seen.size, [5001, 10000, 70200][j])
  for (const w of roots) if (period(w) > 2*j) {
    for (let r = 1; r <= 4; ++r) assert.ok(!seen.has(evaluate(w.repeat(r)).join('')), w)
  }
  console.log('Shorter image closure through conjugation, layer', j, 'size', seen.size)
}

// Start from the overlap pivots BEFORE imposing any of ZeroPair's 31 powers.
const basis = new Map(centralData.overlaps)
assert.equal(basis.size, 595-31)
for (const w of roots) {
  const row = centralData.fifth(w).slice()
  assert.equal(row.length, 595)
  for (let i = 0; i < row.length; ++i) if (row[i]) {
    const pivot = basis.get(i)
    if (!pivot) {
      const inverse = [0,1,3,2,4][row[i]]
      basis.set(i, row.map(x => inverse*x % 5))
      break
    }
    assert.equal(pivot[i], 1)
    const factor = 5-row[i]
    for (let j = i; j < row.length; ++j) row[j] = (row[j]+factor*pivot[j]) % 5
  }
}
assert.equal(basis.size, 595)
console.log('All 31 projectively shortest visible powers span the overlap quotient.')
