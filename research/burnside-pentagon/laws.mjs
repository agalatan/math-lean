// research/burnside-pentagon/laws.mjs
import assert from 'node:assert/strict'
import { a, h, one, mul, pow, inv, first, bracket } from './collect.mjs'
import { vanishes } from './substitutions.mjs'

const pairs = [
  ['abbabAbbAbabba', 'ababa', 'BABAB', 'ab'],
  ['bAAbABAABAbAAb', 'aBaBa', 'bAbAb', 'aB'],
]
const laws = pairs.map(([prefix, left]) => prefix + left)
const dict = {a, b:h, A:inv(a), B:inv(h)}
const seeds = laws.map(w => {
  assert.equal(w.length, 19)
  vanishes(w)
  return mul(one, ...[...w].map(c => dict[c]))
})

// Eliminate by right multiplication in ascending pivot order. Do not
// stop at an unoccupied column. That column belongs to the transversal.
function normalClosure(generators) {
  const rows = []
  function reduce(v) {
    for (const {p, cancel} of rows) if (v[p]) {
      v = mul(v, cancel[v[p]])
      assert.equal(v[p], 0)
    }
    return v
  }

  const queue = [...generators]
  for (let i = 0; i < queue.length; ++i) {
    const v = reduce(queue[i])
    const p = first(v)
    if (p === -1) continue
    const unit = [0,1,3,2,4][v[p]]
    const cancel = [0,1,2,3,4].map(t => pow(v, (4 * unit * t) % 5))
    for (const g of [a,h,...rows.map(r => r.v)]) queue.push(bracket(v,g))
    rows.push({p,v,cancel})
    rows.sort((x,y) => x.p-y.p)
  }

  // Check normality, power and interchange relations on the final basis.
  const values = rows.map(r => r.v)
  for (const g of generators) assert.deepEqual(reduce(g), one)
  for (const {v,p} of rows) {
    assert.deepEqual(pow(v,5), one)
    for (const w of [a,h,...values]) {
      const t = bracket(v,w)
      assert(first(t) === -1 || first(t) > Math.max(p, first(w)))
      assert.deepEqual(reduce(t), one)
    }
  }
  return {values, pivots: rows.map(r => r.p), reduce}
}

const K = normalClosure(seeds)
assert.equal(K.pivots.length, 23)
const D = normalClosure(K.values.flatMap(g => [bracket(g,a), bracket(g,h)]))
assert.equal(D.pivots.length, 21)
const extra = K.pivots.filter(p => !D.pivots.includes(p))
assert.deepEqual(extra, [9,18])
console.log('normal closure and commutator ranks', K.pivots.length, D.pivots.length)
console.log('surviving coordinates', extra, seeds.map(v => {
  const r = D.reduce(v)
  return extra.map(p => r[p])
}))

// A collision of two radius-nine words gives a loop of length at most
// eighteen. The ball in R is enumerated before projecting to R/K.
const key = v => {
  assert(v.every(n => n < 5))
  return v.join('')
}
const seen = new Map([[key(one), ['']]])
let layer = [one]
const lengths = [1]
const steps = Object.entries(dict)
for (let d = 1; d <= 9; ++d) {
  const next = []
  for (const x of layer) for (const [letter,y] of steps) {
    const v = mul(x,y)
    const k = key(v)
    if (!seen.has(k)) {
      seen.set(k, [])
      next.push(v)
    }
    const words = seen.get(k)
    if (words.length && words[0].length < d) continue
    for (const prefix of seen.get(key(x))) words.push(prefix + letter)
  }
  layer = next
  lengths.push(layer.length)
}
const projected = new Map()
for (const k of seen.keys()) {
  const v = Uint8Array.from(k, Number)
  projected.set(key(K.reduce(v)), k)
}
assert.deepEqual(lengths, [1,4,12,32,88,236,632,1688,4476,11896])
assert.equal(seen.size, 19065)
assert.equal(projected.size, seen.size)
console.log('radius-nine ball maps injectively:', seen.size, 'points')

// Every shortest extra law has two geodesic ends of length nine.
// Join the ends with each possible letter and keep precisely those
// which close in the quotient and fail to close upstairs.
const reverse = w => [...w].reverse().map(c => ({a:'A',b:'B',A:'a',B:'b'})[c]).join('')
function canonical(w) {
  const rotations = t => [...t].map((_,i) => t.slice(i) + t.slice(0,i))
  return [...rotations(w), ...rotations(reverse(w))].sort()[0]
}
const shortest = new Set()
const sphere10 = new Map()
for (const x of layer) for (const [letter,y] of steps) {
  const v = mul(x,y)
  if (!seen.has(key(v)) && !sphere10.has(key(v)))
    sphere10.set(key(v), seen.get(key(x))[0] + letter)
  const k = projected.get(key(K.reduce(v)))
  if (!k || k === key(v)) continue
  for (const left of seen.get(key(x))) for (const right of seen.get(k)) {
    assert.equal(right.length, 9)
    shortest.add(left + letter + reverse(right))
  }
}
const classes = new Set([...shortest].map(canonical))
assert.equal(shortest.size, 152)
assert.deepEqual(classes, new Set([
  'AABABAABBABaBBaBABB', 'ABABabbabAbbAbabbaB',
  'AABAbAAbaBaBabAAbAB', 'AABAbAAbbAbAbbAAbAB',
]))
const pairedClasses = new Set()
for (const [prefix, left, right, root] of pairs) {
  assert.equal(left + reverse(right), root.repeat(5))
  for (const suffix of [left,right]) {
    const word = prefix + suffix
    assert(shortest.has(word))
    pairedClasses.add(canonical(word))
  }
}
assert.deepEqual(pairedClasses, classes)
console.log('shortest laws', shortest.size, 'classes', classes.size)

// Cross-check directly as permutations applied to the marked generator,
// without using the automorphism compositions or the kernel reducer.
for (const w of classes) {
  let x = a
  for (const c of [...w].reverse()) {
    const y = c === 'a' || c === 'b' ? h : inv(h)
    x = c === 'a' || c === 'A' ? mul(x, y) : pow(mul(pow(x,3),y),2)
  }
  assert.deepEqual(x, a)
  const r = D.reduce(mul(one, ...[...w].map(c => dict[c])))
  console.log(w, extra.map(p => r[p]))
}

const sigma = w => [...w].map(c => ({a:'b', b:'A', A:'B', B:'a'})[c]).join('')
const flip = w => [...w].reverse().join('')
const balanced = (w,c) => [...w].reduce((n,t) =>
  n + Number(t === c) - Number(t === c.toUpperCase()), 0) % 5 === 0
for (const w of shortest) {
  assert(balanced(w, 'a') && balanced(w, 'b'))
  assert(shortest.has(sigma(w)))
}
const starts = [
  ['bAbabbaab','a'], ['bAbabbaBA','B'],
]
const orbits = new Set()
for (const [prefix, letter] of starts) {
  const w = prefix + letter + flip(prefix)
  const t = prefix + reverse(letter).repeat(2)
  assert(shortest.has(w))
  assert(balanced(t,'a') && balanced(t,'b'))
  console.log(w, t, canonical(w), canonical(sigma(w)))
  const defect = mul(one, ...[...(t+flip(t))].map(c => dict[c]))
  assert.notDeepEqual(defect, one)
  assert.deepEqual(K.reduce(defect), one)
  orbits.add(canonical(w))
  orbits.add(canonical(sigma(w)))
}
assert.deepEqual(orbits, classes)

// Reversal descends to an anti-automorphism of R. Check one word for
// each element, including the final sphere not covered by injectivity.
assert.equal(sphere10.size, 31528)
let checked = 0
for (const [k,t] of sphere10) {
  const x = Uint8Array.from(k,Number)
  if (x[1] || x[2]) continue
  const defect = mul(x, ...[...flip(t)].map(c => dict[c]))
  if (first(defect) !== -1) assert.notDeepEqual(K.reduce(defect), one)
  ++checked
}
assert.equal(checked, 1476)
console.log('sphere ten', sphere10.size, 'balanced points', checked)

// Necessary condition for an inversion identity. In the semidirect
// product from laws.md, A^t e_0 has coordinates (1,t,binom(t,2)).
const residues = [0,1,2,3,4]
const mod = n => ((n % 5) + 5) % 5
const column = t => [1, t, t*(t-1)/2].map(mod)
for (const t of residues) {
  for (const k of [0,1,2])
    assert.equal(mod(residues.reduce((n,r) => n + column(r*t)[k], 0)), 0)
}
for (const i of residues) for (const j of residues) {
  const defect = [0,1,2].map(k => mod(
    (i+j)*(column(-1)[k]+column(0)[k]) + j*(column(-3)[k]+column(2)[k])))
  assert.deepEqual(defect, [2*i+4*j, -i+3*j, i+3*j].map(mod))
  assert.equal(defect.every(n => n === 0), i === 0 && j === 0)
}
console.log('inversion forces both signed sums to vanish modulo five')
