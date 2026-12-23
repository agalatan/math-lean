// research/burnside-star/cancellation/EngelMap.mjs
// codex-c94b, #741. Independent X,Y in the marked HWW group.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { a as X, h as Y, one, basis, mul, pow, inv, bracket, first,
  extend, apply, checkImages } from '../../burnside-pentagon/collect.mjs'

const rows = JSON.parse(readFileSync(new URL('../../burnside-pentagon/hww.json', import.meta.url)))
const w = [0,1,1,2,3,3,4,4,4,5,5,6,6,6,6,7,7,7,7,8,8,8,8,
           9,9,9,9,9,9,10,10,10,11,11,12]
const Jp = i => i >= 4 && i !== 5 && i !== 8
const defined = new Set([1, 2]), derived = new Set()
for (const [[j, i], tail] of rows) {
  for (const k of tail) {
    assert.ok(w[k] >= w[j]+w[i])
    if (i !== 2 && j !== 2) assert.ok(Jp(k))
  }
  if (tail.length === 1) {
    const [k] = tail
    assert.equal(w[k], w[j]+w[i])
    defined.add(k)
    if ((i !== 2 && j !== 2) || Jp(j)) derived.add(k)
  }
  assert.ok(i < 11)
}
assert.equal(defined.size, 34)
const domain = w.map((_, i) => i).filter(Jp)
assert.deepEqual(derived, new Set(domain))
const E = u => bracket(u, X)
const F = u => E(E(E(u)))
const conj = (x, y) => mul(inv(y), x, y)
const mod = n => (n % 5 + 5) % 5
const vector = values => Object.assign(one.slice(), values)
const sparse = v => Object.fromEntries([...v.entries()].filter(([, x]) => x))
assert.equal(first(F(basis(3))), 11)

// Mixed difference at the identity. Equal letters still occupy distinct places.
function difference(indices) {
  let total = one
  for (let mask = 0; mask < 2 ** indices.length; ++mask) {
    let v = one, sign = 1
    indices.forEach((j, i) => {
      if (mask & (1 << i)) v = mul(v, basis(j))
      else sign *= -1
    })
    total = mul(total, pow(F(v), mod(sign)))
  }
  return total
}
const counts = [0,0,0,0,0], nonzero = [0,0,0,0,0], coeff = new Map()
const pivots = [3,5,8,12,14,17,22,28], outputs = [31,11,16,23,25,29,32,34]
function scan(indices, weight) {
  if (indices.length) {
    ++counts[indices.length]
    const v = difference(indices)
    if (first(v) !== -1) {
      ++nonzero[indices.length]
      assert.ok(w[first(v)] >= 3 + weight)
      coeff.set(indices.join(','), v)
      for (const k of Object.keys(sparse(v)).map(Number)) {
        const pos = outputs.indexOf(k)
        if (pos === -1) assert.ok(indices.every(j => [3,5,8].includes(j)))
        else if (indices.includes(pivots[pos])) {
          assert.deepEqual(indices, [pivots[pos]])
          assert.equal(v[k], 1)
        } else assert.ok(indices.every(j => !pivots.slice(pos).includes(j)))
      }
    }
  }
  for (let j = indices.at(-1) ?? 3; j <= 34 && weight+w[j] <= 9; ++j)
    scan([...indices, j], weight+w[j])
}
scan([], 0)
assert.deepEqual(counts, [0,26,49,21,3])
assert.deepEqual(nonzero, [0,11,14,6,0])
pivots.forEach((j, i) => assert.equal(coeff.get(String(j))[outputs[i]], 1))
console.log('Mixed differences:', counts.slice(1), 'nonzero:', nonzero.slice(1))
if (process.argv.includes('--table'))
  for (const [indices, v] of coeff) console.log(indices, JSON.stringify(sparse(v)))

// Compare coefficients through weight eight. Only 3, 5 and 8 can occur.
for (const [key, v] of coeff) if (!key.split(',').every(i => [3,5,8].includes(+i)))
  assert.ok(first(v) >= 23)
const alpha = extend(inv(X), Y), beta = extend(X, inv(Y))
checkImages(alpha)
checkImages(beta)
const low = m => [m[3], mod(3*m[3]+m[5]), mod(m[3]+m[5]+m[8])]
for (let t=0; t<5; ++t) for (let s=0; s<5; ++s) for (let r=0; r<5; ++r) {
  const m = vector({3:t,5:s,8:r}), [,A,D] = low(m)
  assert.deepEqual(F(m).slice(0,23), vector({11:A,16:mod(D-A),19:mod(-t*A)}).slice(0,23))
}
for (let i=3; i<=34; ++i) {
  const [t,A,D] = low(basis(i))
  assert.deepEqual(low(alpha[i]), [mod(-t),mod(-A),mod(-D)])
  assert.deepEqual(low(beta[i]), [mod(-t),A,mod(-D)])
}
function signs(v, x, y, cut=35) {
  assert.deepEqual(apply(alpha,v).slice(0,cut), pow(v,mod(x)).slice(0,cut))
  assert.deepEqual(apply(beta,v).slice(0,cut), pow(v,mod(y)).slice(0,cut))
}
signs(vector({11:1,16:4}), 1, 1, 23)
signs(basis(16), 1,-1, 23)
signs(basis(19),-1,-1, 23)

// On J' all higher differences vanish. Verify linearity under every swap.
for (const key of coeff.keys())
  if (key.includes(',')) assert.ok(!key.split(',').every(i => Jp(+i)))
const linear = v => vector({
  23:mod(2*v[4]+v[12]), 25:v[14], 29:mod(4*v[4]+v[7]+v[17]),
  32:mod(2*v[4]+v[7]+v[22]), 34:mod(2*v[10]+v[28])
})
for (const i of domain) {
  const x = basis(i)
  assert.deepEqual(F(x), linear(x))
  assert.deepEqual(F(alpha[i]), inv(apply(alpha, F(x))))
  assert.deepEqual(F(beta[i]), apply(beta, F(x)))
  for (const j of domain) if (j > i)
    assert.deepEqual(linear(bracket(basis(j), x)), one)
}
signs(vector({23:1,29:3,32:4,34:2}), 1,-1)
signs(vector({25:1,29:1,32:4}),-1, 1)
signs(vector({29:1,32:3,34:1}), 1, 1)
signs(vector({32:1,34:2}), 1,-1)
signs(basis(34), 1, 1)
console.log("Triangular pivots, weight-eight formula, J' homomorphism and signs verified.")

// Opposite conjugates. Distinguish the Engel word from the commutator.
const P = mul(Y,X,pow(Y,3),inv(X),Y)
assert.deepEqual([P[3],P[5],P[8]], [2,4,1])
assert.deepEqual(F(P).slice(0,23), pow(basis(16),2).slice(0,23))
const A = conj(X,P), W = bracket(X,conj(X,A))
assert.deepEqual(F(P), conj(inv(W),mul(inv(X),inv(A),X,X)))
assert.deepEqual(W.slice(0,23), pow(basis(16),3).slice(0,23))
const adj = extend(X,conj(X,Y))
checkImages(adj)
for (let i=15; i<=34; ++i) assert.deepEqual(adj[i], one)
assert.deepEqual(adj[11], vector({23:4,29:3,32:4}))
assert.deepEqual(apply(adj, F(P)), one)
const C = mul(Y,X,inv(Y),inv(X))
assert.deepEqual(P, mul(C,conj(C,Y)))
for (let j=0; j<5; ++j) {
  const c = conj(C,pow(Y,j))
  assert.equal(low(c)[1], mod(j+2))
  assert.deepEqual(apply(adj,F(c)), pow(adj[11], mod(j+2)))
}
console.log('Independent P, adjacent specialization and five coefficients verified.')
