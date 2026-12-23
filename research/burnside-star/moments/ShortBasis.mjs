// research/burnside-star/moments/ShortBasis.mjs
// codex-2127, #743. External replay on the HWW table.
import assert from 'node:assert/strict'
import {coords} from '../../burnside-joint/code/Central.mjs'

const roots = `
A B ABaB ABAb AAbab AAbAB AABaB AABAb ABaBB ABAbb ABBaB ABBAb
AAbaBB AAbbAb AABABB AABBab AABBAB ABaBAb ABAbaB ABABab
AbAbAbb AAbabAB AAbaBAb AAbbaBB AAbAbAB AAbABab AAbABaB
AAbABAB AABaabb AABabAB AABaBAb ABabAbb ABaBBAb
`.trim().split(/\s+/)
const j1 = 'aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
const j2 = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
const mark = w => w.replace(/./g, c => ({a:'x', b:'y', A:'X', B:'Y'})[c])
const vector = w => [...coords(mark(w))].map(Number)
const fifth = w => vector(w.repeat(5))
function space() {
  const basis = new Map()
  function reduce(v) {
    for (const [i, row] of basis) {
      const t = v[i]
      if (t) v = v.map((x, j) => (x + (5 - t) * row[j]) % 5)
    }
    return v
  }
  function add(v) {
    const row = reduce(v)
    const i = row.findIndex(x => x)
    if (i < 0) return
    const scale = [0, 1, 3, 2, 4][row[i]]
    basis.set(i, row.map(x => (x * scale) % 5))
  }
  return {add, rank: () => basis.size, has: v => reduce(v).every(x => x === 0)}
}

const inverse = w => [...w].reverse().map(c => c === c.toUpperCase()
  ? c.toLowerCase() : c.toUpperCase()).join('')
function canonical(w) {
  if (inverse(w[0]) === w.at(-1)) return false
  for (const u of [w, inverse(w)]) {
    for (let i = 0; i < u.length; i++) {
      const z = u.slice(i) + u.slice(0, i)
      if (z < w || (i && u === w && z === w)) return false
    }
  }
  return true
}
function* reduced(n, w = '') {
  if (!n) yield w
  else for (const c of 'abAB') if (inverse(c) !== w.at(-1)) yield* reduced(n-1, w+c)
}
const span = space(), targets = [vector(j1), vector(j2)]
let count = 0
for (let n = 1; n <= 7; n++) {
  for (const w of reduced(n)) if (canonical(w)) {
    span.add(fifth(w))
    count++
  }
  assert.equal(count, [0, 2, 4, 8, 17, 41, 99, 255][n])
  assert.equal(span.rank(), [0, 2, 4, 8, 13, 23, 32, 33][n])
  assert.deepEqual(targets.map(span.has), [n >= 6, n >= 6])
  console.log(n, count, span.rank(), targets.map(span.has))
}
const selected = space()
assert.equal(roots.length, 33)
assert.deepEqual(roots.slice(0,2), ['A','B'])
for (const w of roots) {
  assert(/^[aAbB]{1,7}$/.test(w) && !/aA|Aa|bB|Bb/.test(w) && canonical(w))
  selected.add(fifth(w))
}
assert.equal(selected.rank(), 33)

function action(a, b, order) {
  const id = a.map((_, i) => i)
  const inv = p => id.map(i => p.indexOf(i))
  for (const p of [a,b]) assert.deepEqual([...p].sort((x,y) => x-y), id)
  const g = {a, b, A:inv(a), B:inv(b)}
  const run = (w, start = id) => [...w].reduce((p, c) => p.map(i => g[c][i]), start)
  const seen = new Set(), queue = [id]
  for (const p of queue) {
    const key = p.join(',')
    if (seen.has(key)) continue
    seen.add(key)
    queue.push(run('a',p), run('b',p))
  }
  assert.equal(seen.size, order)
  for (const w of roots) assert.deepEqual(run(w.repeat(5)), id, w)
  assert.notDeepEqual(run('aB'.repeat(5)), id)
  return run
}

const affine = t => Array.from({length:11}, (_, i) => (9*i + t) % 11)
const small = action(affine(0), affine(1), 55)
assert.deepEqual(small(j1), Array.from({length:11}, (_, i) => (i+1) % 11))
assert.deepEqual(small(j2), Array.from({length:11}, (_, i) => i))
const alt = action([1,2,3,4,0,5], [2,5,4,3,1,0], 360)
assert.deepEqual(alt(j1), [3,1,0,5,2,4])
assert.deepEqual(alt(j2), [5,0,2,4,1,3])
console.log('33 independent classes, all fifth powers killed in orders 55 and 360')
