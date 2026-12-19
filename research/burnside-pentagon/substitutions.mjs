// research/burnside-pentagon/substitutions.mjs
import assert from 'node:assert/strict'
import { a, h, basis, size, mul, pow, extend, apply, checkImages } from './collect.mjs'

// A substitution fixes h and is recorded by its value at a. Composition
// is right to left. Only the left operand needs expansion on all generators.
const cache = new Map()
function images(f) {
  if (!cache.has(f)) cache.set(f, extend(f, h))
  return cache.get(f)
}
function compose(...fs) {
  return fs.reduceRight((x, f) => apply(images(f), x))
}
function power(f, n) {
  let x = a
  for (let i = 0; i < n; ++i) x = compose(f, x)
  return x
}
const h2 = pow(h, 2)
const L = mul(h, a, h)
const M = pow(mul(h2, pow(a, 2), h2), 3)
// Evaluation reverses products. Send the permutation letters to the
// inverse substitutions, so both products use right-to-left composition.
const u = mul(a, pow(h, 4))
const v = pow(mul(pow(a, 3), pow(h, 4)), 2)
for (const f of [a, L, M, u, v]) {
  const values = images(f)
  checkImages(values)
  for (let i = 1; i <= size; ++i)
    assert.deepEqual(values[i].slice(0, i+1), basis(i).slice(0, i+1))
  assert.deepEqual(power(f, 5), a)
}

function pivot(f) {
  assert.equal(f[1], 1)
  return f.findIndex((v,i) => i > 1 && v !== 0)
}
function rank(vectors) {
  const basis = []
  for (const v of vectors) {
    for (let i=0; i<v.length; ++i) if (v[i]) {
      if (!basis[i]) {
        basis[i] = v.map(n => (n * [0,1,3,2,4][v[i]]) % 5)
        break
      }
      const c = v[i]
      for (let j=i; j<v.length; ++j) v[j] = (v[j] + 4*c*basis[i][j]) % 5
    }
  }
  return basis.filter(Boolean).length
}

function certify(name, left, right, secondPivot) {
  const rows = []
  function strip(f) {
    const exponents = []
    for (const r of rows) {
      if (pivot(f) !== -1 && pivot(f) < r.p) break
      const n = [0,1,3,2,4][r.f[r.p]] * f[r.p] % 5
      exponents.push(n)
      for (let k = 0; k < n; ++k) f = compose(r.inverse, f)
      assert(f.slice(2,r.p+1).every(x => x === 0))
    }
    return { f, exponents }
  }
  function insert(word, depth) {
    const { f } = strip(word)
    const p = pivot(f)
    if (p === -1) return
    const inverse = power(f, 4)
    assert.deepEqual(compose(f, inverse), a)
    rows.push({f, p, depth, inverse})
    rows.sort((u,v)=>u.p-v.p)
  }
  function comm(x, y) {
    return compose(x.inverse, y.inverse, x.f, y.f)
  }
  insert(left, 1)
  insert(right, 1)
  for (let d=2; d<=7; ++d) {
    for (const x of rows.filter(r=>r.depth===d-1))
      for (const y of rows.slice(0,2)) insert(comm(x,y),d)
  }
  // Commute and check the proposed filtration independently of discovery depth.
  const expected = [[2,secondPivot], [5], [10,15], [17,18,24], [26], [28,33]]
  assert.deepEqual(rows.map(r => r.p), expected.flat())
  rows.forEach(r => { r.wt = 1 + expected.findIndex(ps => ps.includes(r.p)) })
  for (const f of [left, right]) assert.deepEqual(strip(f).f, a)
  const pairs = []
  for (const x of rows) for (const y of rows) if (x.p > y.p) {
    const {f, exponents} = strip(comm(x,y))
    assert.deepEqual(f, a)
    assert.equal(exponents.length, rows.length)
    for (const [i,n] of exponents.entries()) if (n) assert(rows[i].wt >= x.wt + y.wt)
    pairs.push({x,y,exponents})
  }
  for (const [i, pivots] of expected.entries()) {
    const d = i+1
    if (d > 1) {
      const matrix = pairs.filter(({x,y}) => x.wt === d-1 && y.wt === 1)
        .map(({exponents}) => exponents.filter((_,k) => rows[k].wt === d))
      assert.equal(rank(matrix), pivots.length)
    }
  }
  const [x,y] = rows
  const z = comm(x,y)
  let count = 0
  for (let i=0; i<5; ++i) for (let j=0; j<5; ++j) for (let k=0; k<5; ++k) {
    const word = [...Array(i).fill(x.f), ...Array(j).fill(y.f), ...Array(k).fill(z)]
    assert.deepEqual(compose(...Array(5).fill(word).flat(), a), a)
    ++count
  }
  assert.equal(count, 125)
  console.log(name, 'pivots by weight', expected.map(ps => ps.join(',')).join(' / '), 'cosets', count)
}

certify('L,M', L, M, 4)
certify('U,V', u, v, 3)
export function vanishes(word) {
  const dict = {a:u, b:v, A:power(u,4), B:power(v,4)}
  assert.match(word, /^[abAB]+$/)
  assert.deepEqual(compose(...[...word].map(c => dict[c])), a)
}
