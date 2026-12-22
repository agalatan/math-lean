// codex-8e3d · #48. A finite obstruction to the fixed-element twist.
// From the repository root run node research/burnside-5/code/shear/norm-twist.mjs
import assert from 'node:assert/strict'
import {
  a as x, h as y, one, basis, mul, pow, inv, bracket, apply, extend, checkImages, first
} from '../../../burnside-pentagon/collect.mjs'

const shear = extend(mul(x, inv(y)), y), flip = extend(x, inv(y))
checkImages(shear)
checkImages(flip)
const T = g => apply(shear, g), tau = g => apply(flip, g)
const lift = g => mul(pow(mul(g, inv(tau(g))), 2), g)
const delta = g => mul(inv(g), T(g))
const defect = (g, h) => delta(mul(g, h, inv(T(g))))
const inTail = (g, i) => first(g) === -1 || first(g) >= i
const F = [0, 1, 2, 3, 4], slots = (a, b) => Array.from({length: b-a+1}, (_, i) => a+i)

// Write D_i for the HWW tail beginning at i. Work modulo D_25.
// Check normality, preservation by T,tau and the two linear windows.
const positive = []
for (const i of slots(1, 34)) {
  const u = basis(i)
  assert.deepEqual(tau(tau(u)), u)
  assert.equal(first(flip[i]), i)
  assert.ok([1, 4].includes(flip[i][i]))
  assert.ok(inTail(shear[i], i))
  if (flip[i][i] === 1 && i >= 3 && i <= 24) {
    const z = lift(u)
    assert.deepEqual(tau(z), z)
    assert.equal(first(z), i)
    assert.equal(z[i], 1)
    positive.push(i)
  }
  for (const j of slots(1, i-1)) {
    const v = bracket(u, basis(j))
    assert.ok(inTail(v, i+1))
    if (i >= 7) assert.ok(inTail(v, 9))
    if (i >= 9) assert.ok(inTail(v, 11))
    if (j >= 6) assert.ok(inTail(v, 11))
    if (j >= 9) assert.ok(inTail(v, 25))
  }
}
assert.deepEqual(positive, [5,7,9,11,14,17,18,20,21,24])

// Left multiplication by a fixed element merely conjugates g h T(g)^(-1).
// Clear slots 2,3,5,8,10 in order.
const u = mul(x, y, inv(x), inv(y)), r = bracket(y, u)
const clear = [y, u, r, bracket(y, r), bracket(u, r)]
assert.deepEqual(clear.map(first), [2,3,5,8,10])
for (const z of clear) assert.deepEqual(T(z), z)

const fixedTail = positive.slice(2).map(i => lift(basis(i)))
const conjugatorTail = slots(9,24).filter(i => i !== 10).map(i => basis(i))

// Eliminate each new row against earlier pivots. Return the first
// contradictory HWW slot in q0 + sum t_j column_j = 0 over F_5.
function firstFailure(q0, columns) {
  const pivots = []
  for (const i of slots(11,24)) {
    const row = [...columns.map(c => c[i]), q0[i]]
    for (let j = 0; j <= columns.length; ++j) {
      if (!row[j]) continue
      if (j === columns.length) return i
      if (!pivots[j]) {
        const a = row[j] ** 3 % 5
        pivots[j] = row.map(v => v*a % 5)
        break
      }
      const a = 5-row[j]
      for (let k=j; k<row.length; ++k) row[k] = (row[k]+a*pivots[j][k]) % 5
    }
  }
  assert.fail('consistent twist through slot 24')
}

const counts = {}
for (const i of F) for (const j of F) {
  if (!i && !j) continue
  // Every tau-fixed f in R' has this form times a fixed D_9 tail.
  // The tail changes h only in D_11.
  const f = mul(pow(lift(basis(5)),i), pow(lift(basis(7)),j))
  const h = bracket(x, f)
  assert.equal(first(h), i ? 7 : 9)
  assert.equal(first(delta(h)), i ? 8 : 10) // T(h) cannot be conjugate to h
  for (const a of F) for (const b of F) {
    const t = mul(pow(x,a), pow(basis(4),b))
    const z = defect(t,h)
    if (!inTail(z,6)) continue
    // Modulo D_11, D_6 is abelian. Substituting t*d for t
    // changes the defect affinely, with no contribution from slot 9.
    const col = k => mul(inv(z), defect(mul(t,basis(k)),h))
    const c6 = col(6), c7 = col(7)
    assert.ok(inTail(col(9),11))
    for (const l of F) for (const m of F) {
      if (slots(6,10).some(k => (z[k]+l*c6[k]+m*c7[k]) % 5)) continue
      const g = mul(t,pow(basis(6),l),pow(basis(7),m))
      const q = defect(g,h)
      assert.ok(inTail(q,11))
      // Now both tails vary in D_9, abelian modulo D_25. Each
      // occurrence in this word contributes a fixed linear map.
      const columns = [
        ...conjugatorTail.map(v => defect(mul(g,v),h)),
        ...fixedTail.map(v => defect(g,bracket(x,mul(f,v))))
      ].map(v => mul(inv(q),v))
      assert.ok(columns.every(v => inTail(v,11)))
      const k = firstFailure(q,columns)
      counts[k] = (counts[k] ?? 0)+1
    }
  }
}
assert.deepEqual(counts, {20:296,21:16,24:8})

// Include all nonzero powers of the S21 input letters. Left x-powers
// do not change h. Right x-powers can be moved to the left by conjugation.
for (const j of F.slice(1)) for (const k of F.slice(1)) {
  const f = lift(mul(pow(y,j),x,pow(y,k),inv(x)))
  assert.deepEqual(tau(f), f)
  for (const l of F) {
    const v = mul(inv(pow(x,l)), f, pow(x,l))
    assert.equal(first(v), 5)
    assert.equal(v[5], 3*j*k % 5)
  }
}
console.log('No fixed twist. First contradictory slots:', counts)
