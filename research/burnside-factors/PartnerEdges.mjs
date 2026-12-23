// research/burnside-factors/PartnerEdges.mjs
// codex-2127 · #641. Partial matchings, free identities and the S136 lift.
import assert from 'node:assert/strict'
import { a as x, h as y, apply, extend, checkImages, bracket, first,
  inv, mul, one, pow } from '../burnside-pentagon/collect.mjs'

const field = [0,1,2,3,4]
const mod = i => (i % 5 + 5) % 5
const counts = [0,0,0,0,0,0]
function matching(a, pairs) {
  if (a < 5) {
    matching(a+1, pairs)
    for (const b of field) if (!pairs.some(p => p[1] === b))
      matching(a+1, [...pairs, [a,b]])
    return
  }
  ++counts[pairs.length]
  if (pairs.length < 3) return
  const seen = new Set()
  let badOnly = true, repeated = false
  for (const [i,j] of pairs) for (const [k,l] of pairs) if (k !== i) {
    const u = mod(k-i), v = mod(l-j)
    assert(u && v)
    if (u === v || mod(u+v) === 0) badOnly = false
    const key = 5*u + v
    if (seen.has(key)) repeated = true
    seen.add(key)
  }
  if (pairs.length >= 4 || badOnly) assert(repeated)
}
matching(0, [])
assert.deepEqual(counts, [1,25,200,600,600,120])
console.log('matchings by size', counts)

function inverse(w) {
  return [...w].reverse().map(c => c===c.toLowerCase() ?
    c.toUpperCase() : c.toLowerCase()).join('')
}
function free(w) {
  const stack = []
  for (const c of w) {
    if (stack.at(-1) === inverse(c)) stack.pop()
    else stack.push(c)
  }
  return stack.join('')
}
const eq = (a,b) => assert.equal(free(a+inverse(b)), '')
const by = (v,t) => inverse(t)+v+t
const B = 'ayB'
const C = 'auyVB'
eq(B+inverse(C), by('yvYU','A'))
eq(inverse(B)+C, by('YuyV','B'))
eq('uyuyY', 'uyu')
const V = (a,t) => by(a,t)+by(a,t+t)
eq('y'+V('y','t')+by(V('y','t'),'tt'), 'yT'.repeat(5)+'ttttt')
const s = 'YxyX'
const d = inverse(s)+by(s,'x')
function subst(w, a, b) {
  return [...w].map(c => ({x:a, y:b, X:inverse(a), Y:inverse(b)})[c]).join('')
}
for (const i of field) for (const r of field) {
  const w = 'x'.repeat(i)+'y', t = 'x'.repeat(r)
  const f = u => V('y',V('y',u))
  eq(subst(f(by(d,t)),'x',w), V(w,V(w,by(d,t))))
  const a = t+w+inverse(t)
  eq(by(V(w,V(w,by(d,t))),inverse(t)), V(a,V(a,d)))
}
console.log('two ratios, norm and all shear placements checked')

// S136 §3 pivot construction with two different substitution choices.
// Every pivot has a lift built from y,p using only the two maps and
// subgroup operations. Target reduction is a recipe for a product of pivots.
const act = (a,t) => mul(inv(t),a,t)
const target = t => mul(act(y,t),act(y,pow(t,2)))
const D = bracket(mul(act(x,y),inv(x)),x)
const maps = [extend(x,pow(y,2)), extend(mul(x,y),y)]
for (const A of maps) checkImages(A)
const rows = new Map()
function reduce(g, factors = []) {
  while (first(g)>0 && rows.has(first(g))) {
    const i = first(g), r = rows.get(i)
    assert.equal(r[i],1)
    factors.push(pow(r,g[i]))
    g = mul(pow(r,5-g[i]),g)
    assert(first(g)===-1 || first(g)>i)
  }
  return g
}
function add(g) {
  const r = reduce(g), i = first(r)
  if (i>0) rows.set(i,pow(r,[0,1,3,2,4][r[i]]))
}
add(y)
add(target(D))
const earlier = []
for (const r of rows.values()) {
  for (const A of maps) add(apply(A,r))
  for (const t of earlier) add(bracket(r,t))
  earlier.push(r)
}
assert.equal(rows.size,19)
for (const r of field) {
  const v = target(act(D,pow(x,r))), w = target(v)
  const factors = []
  assert.equal(first(mul(inv(pow(y,2)),w)),10)
  assert.deepEqual(reduce(w,factors),one)
  assert.deepEqual(mul(...factors),w)
  console.log('column, first remainder for single V, double V factors',
    r,first(reduce(v)),factors.length)
}
