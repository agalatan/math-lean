// research/burnside-star/cancellation/MinimalDelta.mjs
// codex-c94b, #733. All finite comparisons use the existing marked HWW input.
import assert from 'node:assert/strict'
import { a, h as b, one, mul, pow, inv, bracket, first }
  from '../../burnside-pentagon/collect.mjs'

const conj = (x, y) => mul(inv(y), x, y)
const commute = (x, y) => first(bracket(x, y)) === -1
const midpoint = (x, y) => mul(x, pow(mul(inv(x), y), 3))
const D = (u, H) => {
  const v = conj(u, H)
  return mul(u, v, u, v, u)
}
const E = bracket
const E2 = (u, H) => E(E(u, H), H)
const E3 = (u, H) => E(E2(u, H), H)
const start = (X, Y) => {
  const r = pow(mul(X, Y), 3)
  const u = mul(inv(r), X)
  const k = pow(u, 3)
  return [conj(r, k), u, k]
}

// Check the actual midpoint iteration, including the changing conjugator.
const c = bracket(b, a), d0 = mul(b, pow(c, 3))
let X = mul(c, pow(d0, 2)), Y = mul(c, pow(d0, 3))
let [H, u, k] = start(X, Y)
const orbit = []
for (let i = 0; i <= 4; ++i) {
  assert.deepEqual(conj(X, k), mul(H, u))
  assert.deepEqual(conj(Y, k), mul(inv(u), H))
  const v = D(u, H)
  assert.deepEqual(v, midpoint(u, inv(conj(u, H))))
  const h = j => conj(H, pow(u, j))
  assert.deepEqual(v, mul(inv(h(4)), h(3), inv(h(2)), h(1)))
  assert.equal(first(v) === -1, commute(X, Y))
  assert.equal(first(D(v, H)) === -1, commute(H, conj(H, u)))
  orbit.push(first(u))
  if (i === 3) {
    assert.notDeepEqual(X, Y)
    assert.ok(commute(X, Y))
  }
  if (i === 4) assert.deepEqual(X, Y)
  const q = mul(inv(X), Y), z = midpoint(X, Y)
  if (i === 0) {
    assert.deepEqual(q, d0)
    assert.deepEqual(z, c)
  }
  k = mul(inv(q), k)
  X = conj(z, q)
  Y = conj(z, inv(q))
  u = v
}
assert.deepEqual(orbit, [2, 5, 10, 17, -1])
console.log('First coordinates of normalized errors at stages 0 to 4:', orbit)

// Independent marks and mixed iterations, in the order written.
let w = b
const pure = []
for (let n = 1; n <= 5; ++n) {
  w = D(w, a)
  pure.push(first(w))
}
assert.deepEqual(pure, [3, 4, 6, 16, -1])
console.log('First coordinates for pure D at independent marks:', pure)
const mixed = { DDD: -1, DDE: -1, DED: 29, DEE: 29,
                EDD: -1, EDE: -1, EED: 23, EEE: 23 }
for (const [pattern, expected] of Object.entries(mixed)) {
  const value = [...pattern].reduce((x, op) => (op === 'D' ? D : E)(x, a), b)
  assert.equal(first(E2(value, a)), expected, pattern)
}
console.log('Mixed three steps followed by E twice:', mixed)
assert.deepEqual(D(E(b, a), a), mul(inv(midpoint(b, conj(b, pow(a, 2)))), conj(b, a)))

// Enumerate all alternating strings beginning and ending on the second mark.
const units = [1, 2, 3, 4]
const mod = n => (n % 5 + 5) % 5
const half = n => mod(3 * n)
function* words(n, prefix = []) {
  if (n === 0) yield prefix
  else for (const i of units) yield* words(n - 1, [...prefix, i])
}
const evaluate = (s, x, y) => mul(one, ...s.map((e, i) => pow(i % 2 ? x : y, e)))
const expectedHits = new Set()
const adjacent = conj(a, b)
for (const p of units) for (const r of units) {
  const I = [p, r, p, r, mod(-2*p)]
  const II = [mod(-2*p), r, p, r, p]
  const III = [p, r, mod(-2*p), mod(-r), p]
  for (const s of [I, II, III]) expectedHits.add(s.join(''))
  const A = pow(adjacent, half(-p)), L = pow(a, half(r))
  assert.deepEqual(mul(evaluate(I, a, adjacent), L), D(mul(inv(A), L), L))
  assert.deepEqual(evaluate(II, a, adjacent), inv(evaluate(I.map(x => 5-x), a, adjacent)))
  const g = pow(adjacent, p), f = pow(a, r)
  assert.deepEqual(evaluate(III, a, adjacent), mul(conj(f, inv(g)), inv(conj(f, g))))
}
assert.equal(expectedHits.size, 48)
const counts = {
  1: { 11: 4 },
  3: { 11: 48, 23: 16 },
  5: { 11: 832, 23: 144, '-1': 48 }
}
for (const n of [1, 3, 5]) {
  const hits = new Set(), tally = {}
  for (const s of words(n)) {
    const P = evaluate(s, a, adjacent)
    const index = first(E3(P, a))
    tally[index] = (tally[index] ?? 0) + 1
    assert.equal(index === -1, commute(a, conj(a, conj(a, P))))
    if (index === -1) hits.add(s.join(''))
  }
  assert.deepEqual(tally, counts[n])
  assert.deepEqual(hits, n === 5 ? expectedHits : new Set())
  console.log('Adjacent scan at length', n, tally)
}
const independent = {}
for (const s of words(5)) {
  const index = first(E3(evaluate(s, a, b), a))
  independent[index] = (independent[index] ?? 0) + 1
}
assert.deepEqual(independent, { 6: 832, 11: 144, 16: 48 })
console.log('Independent scan at length 5:', independent)
