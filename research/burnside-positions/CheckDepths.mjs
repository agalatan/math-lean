// codex-2f29, ordinary Burnside problem. Run with Node 20 and the math-lean checkout path.
// This is an independent diagnostic on the marked finite quotient. It is not a Lean premise.
import { resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import assert from 'node:assert/strict'

const root = process.argv[2]
if (!root) throw new Error('Pass the path to the math-lean checkout.')
const modulePath = resolve(root, 'research/burnside-pentagon/collect.mjs')
const { one, a: t, h: a, mul, inv, pow, bracket, first } = await import(pathToFileURL(modulePath))
const conjugate = (u, v) => mul(inv(v), u, v)
const b = conjugate(a, t)
const c = conjugate(b, t)

// Build a triangular generating sequence for E. A vector at pivot k has coefficient 1
// there and no earlier coordinates. Each division advances the first nonzero coordinate.
const pivots = []
function sift(v) {
  while (first(v) > 0 && pivots[first(v)]) {
    const k = first(v)
    v = mul(pow(pivots[k], 5 - v[k]), v)
    assert(v[k] === 0)
  }
  return v
}
const pending = [b, c]
while (pending.length) {
  const v = sift(pending.shift())
  const k = first(v)
  if (k < 0) continue
  const p = pow(v, [0, 1, 3, 2, 4][v[k]])
  assert(p[k] === 1)
  for (const w of pivots.filter(Boolean)) pending.push(bracket(p, w))
  pivots[k] = p
}
// The marked table has exponent five. The commutators of all pairs sift to the identity,
// so we can collect any product in pivot order, starting at its earliest coordinate.
const basis = pivots.filter(Boolean)
assert.deepEqual(sift(b), one)
assert.deepEqual(sift(c), one)
for (const v of basis) {
  assert.deepEqual(pow(v, 5), one)
  for (const w of basis) assert.deepEqual(sift(bracket(v, w)), one)
}
console.log('Pivots of the adjacent subgroup in the finite marking',
  pivots.flatMap((p, i) => p ? [i] : []))
console.log('Depth    First nonzero coordinate of the input / remainder of its conjugate')
let d = inv(b)
for (let n = 1; n <= 6; n++) {
  d = bracket(d, c)
  const target = conjugate(d, a)
  const rem = sift(target)
  assert.equal(first(rem), [null, 12, 20, 27, -1, -1, -1][n])
  if (n === 4) {
    assert.equal(first(d), 28)
    assert.deepEqual(target, d)
  }
  const pos = w => first(w) < 0 ? 'identity' : first(w)
  console.log('  ', n, '     ', pos(d), '/', pos(rem))
}

// Right cosets E w^a are equal exactly when (w_i w_j⁻¹)^a belongs to E.
// The Lean file uses the equivalent left cosets (w^a)⁻¹ E.
console.log('Depth    Equal pairs of cosets in the finite marking')
d = inv(b)
for (let n = 1; n <= 6; n++) {
  d = bracket(d, c)
  const cells = Array.from({ length: 25 }, (_, r) =>
    conjugate(mul(pow(d, r % 5), pow(conjugate(d, c), Math.floor(r / 5))), a))
  const sum = r => (r % 5 + Math.floor(r / 5)) % 5
  let count = 0
  for (let i = 1; i < 25; i++) {
    for (let j = 0; j < i; j++) {
      const match = first(sift(mul(cells[i], inv(cells[j])))) === -1
      if (n === 3) assert.equal(match, sum(i) === sum(j))
      if (match) count++
    }
  }
  assert.equal(count, [null, 0, 0, 50, 300, 300, 300][n])
  console.log('  ', n, '     ', count)
}
