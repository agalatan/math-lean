// codex-8e3d. Exact finite countermodel for the short relations of the index-25 subgroup.
// Run with Node.js 20+ from any directory. See ../../notes/COUNTERMODEL.md.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'

// Reconstruct the signed Schreier equations before using any input data.
const letters = 'abcdeABCDE'
const tree = [10, 14, 4, 22]
const families = [
  ['A', 4], ['A', 3], ['A', 2], ['A', 1], ['AA', 4], ['AA', 2],
  ['AB', 0], ['Ac', 1], ['d', 0], ['aD', 2], ['ac', 1], ['aC', 1], ['ad', 2]
]
function trace(start, w) {
  let i = start
  const path = []
  for (const a of w) {
    const l = letters.indexOf(a)
    assert(l >= 0)
    const j = l % 5, k = (i + (l < 5 ? j : 5 - j)) % 5
    const code = l < 5 ? 5 * i + j + 1 : -(5 * k + j + 1)
    if (!tree.includes(Math.abs(code))) path.push(code)
    i = k
  }
  assert.equal(i, start)
  return path
}
const rows = []
for (const [root, step] of families) {
  let w = ''
  for (let i = 0; i < 5; i++) for (const a of root) {
    const j = letters.indexOf(a)
    w += letters[(j + i * step) % 5 + (j < 5 ? 0 : 5)]
  }
  for (let i = 0; i < 5; i++) rows.push({ i, w, word: trace(i, w) })
}
const markers = ['a', 'BAba', 'DcDe', 'EdEa', 'AeAb'].map((w, j) => [...trace(0, w), -26-j])
const laplacian = [{w: [], n: 8}]
for (const i of [28, 29]) for (const w of [[i], [-i], [i,i], [-i,-i]]) laplacian.push({w, n: -1})
const seed = {tree, markers, rows, laplacian, polynomial: [0,-8,3]}
const digest = createHash('sha256').update(JSON.stringify(seed, null, 2) + '\n').digest('hex')
assert.equal(digest, '2701bfd13c101aa8f24af730386876bfee03ccc10e7bc1e6fafa9d58b95e9a7a')
const equations = rows.map(r => r.word).concat(markers)
const edges = Array.from({ length: 25 }, (_, j) => j + 1).filter(j => !tree.includes(j))
const letters5 = [26, 27, 28, 29, 30]
console.log('Verified 65 translated norms, 5 marker definitions and 4 tree edges.')

// J has no constant term. Slot zero is unused. Multiplication concatenates
// base-five strings, discarding degrees > 4. All residues are in 0..4.
const start = Array.from({ length: 6 }, (_, j) => (5 ** j - 1) / 4)
const size = start[5]
const zero = () => new Uint8Array(size)
const degree = zero()
for (let d = 1; d <= 4; d++) degree.fill(d, start[d], start[d+1])
function add(x, y, a = 1) {
  for (let i = 1; i < size; i++) x[i] = (x[i] + a * y[i]) % 5
  return x
}
function mul(x, y) {
  const z = zero()
  for (let j = 1; j < size; j++) if (y[j]) {
    const p = 5 ** degree[j], end = start[5 - degree[j]]
    for (let i = 1; i < end; i++) if (x[i]) z[i*p+j] = (z[i*p+j] + x[i] * y[j]) % 5
  }
  return z
}
// A unit 1+x is represented by x. Evaluate the inverse by its finite geometric series.
function product(x, y) { return add(add(mul(x, y), x), y) }
function inverse(x) {
  let z = zero()
  for (let i = 0; i < 4; i++) z = add(zero(), add(mul(z, x), x), 4)
  return z
}
const value = Array.from({ length: 31 }, () => zero())
for (const j of letters5) value[j][j - 25] = 1
let inverted
function word(w) {
  return w.reduce((v, i) => product(v, i > 0 ? value[i] : inverted[-i]), zero())
}

// Row-reduce the 21 edge exponent-sum columns, keeping the operations on
// the right. This gives a left inverse supported on the first independent rows.
const reciprocal = [0, 1, 3, 2, 4]
const pivots = []
for (const [j, w] of equations.entries()) {
  const v = new Uint8Array(edges.length + equations.length)
  for (const i of w) if (Math.abs(i) < 26) {
    const k = edges.indexOf(Math.abs(i))
    assert(k >= 0)
    v[k] = (v[k] + 5 + Math.sign(i)) % 5
  }
  v[edges.length + j] = 1
  for (let k = 0; k < edges.length; k++) if (v[k]) {
    const a = v[k]
    if (!pivots[k]) {
      pivots[k] = v.map(x => x * reciprocal[a] % 5)
      break
    }
    for (let t = k; t < v.length; t++) v[t] = (v[t] + (5-a) * pivots[k][t]) % 5
  }
}
assert.equal(pivots.filter(Boolean).length, 21)
for (let i = edges.length - 1; i >= 0; i--) {
  const v = pivots[i]
  for (let j = i + 1; j < edges.length; j++) if (v[j]) {
    const a = 5 - v[j]
    for (let t = j; t < v.length; t++) v[t] = (v[t] + a * pivots[j][t]) % 5
  }
}
// Correct the whole tuple simultaneously. The final model is checked against
// every equation, so no uniqueness assumption on the edge assignment is used.
for (let step = 0; step < 4; step++) {
  inverted = value.map(inverse)
  const errors = equations.map(word)
  for (const [i, edge] of edges.entries()) {
    for (const [j, error] of errors.entries()) {
      const a = pivots[i][edges.length + j]
      if (a) add(value[edge], error, 5 - a)
    }
  }
}
inverted = value.map(inverse)
for (let i = 1; i <= 30; i++) {
  assert.deepEqual(product(value[i], inverted[i]), zero())
  assert.deepEqual(product(inverted[i], value[i]), zero())
}

// Sparse support lists speed up exact elimination. A stored row is normalized
// to coefficient one at its first nonzero entry.
const basis = [], support = []
function inSpan(v, insert = false) {
  for (let i = 1; i < size; i++) if (v[i]) {
    const a = v[i], r = basis[i]
    if (!r) {
      if (insert) {
        const u = [], row = zero()
        for (let j = i; j < size; j++) if (v[j]) {
          u.push(j)
          row[j] = v[j] * reciprocal[a] % 5
        }
        basis[i] = row
        support[i] = Uint16Array.from(u)
      }
      return false
    }
    const indices = support[i]
    for (let k = 0; k < indices.length; k++) {
      const j = indices[k]
      v[j] = (v[j] + (5-a) * r[j]) % 5
    }
  }
  return true
}
function rank() { return basis.filter(Boolean).length }
function addToIdeal(v) {
  if (inSpan(v, true)) return
  if (degree[v.findIndex(x => x)] === 4) return
  for (const i of letters5) {
    addToIdeal(mul(v, value[i]))
    addToIdeal(mul(value[i], v))
  }
}
function fifth(w) { return Array(5).fill(w).flat() }
const relations = equations.concat(value.slice(1).map((_, i) => fifth([i+1])))
for (const w of relations) addToIdeal(word(w))
assert.equal(rank(), 459)
const dims = [1, 2, 3, 4].map(d => 5 ** d - basis.slice(start[d], start[d+1]).filter(Boolean).length)
assert.deepEqual(dims, [5, 20, 70, 226])
for (const w of relations) assert(inSpan(word(w)))
// Independently check closure of the final echelon basis. Degree-four
// rows have zero product with J in either order.
for (const row of basis.slice(1, start[4])) if (row) {
  for (const i of letters5) {
    assert(inSpan(mul(row, value[i])))
    assert(inSpan(mul(value[i], row)))
  }
}
console.log('Ideal rank', rank(), 'and quotient dimensions by degree', dims)

// Check the subgroup presentation. The images of c,d stay independent
// modulo degree two by dims[0] = 5. K is noncentral because T is nontrivial.
const invWord = w => [...w].reverse().map(i => -i)
const bracket = (a, b) => [...invWord(a), ...invWord(b), ...a, ...b]
const c = [28], d = [29], K = bracket(c, d)
const T = bracket(K, c), D = bracket(K, d)
assert(inSpan(word([...T, ...invWord(D)])))
for (const v of [c, d]) assert(inSpan(word(bracket(T, v))))
const remainder = word(T)
assert(!inSpan(remainder))
const pivot = remainder.findIndex(x => x)
assert.equal(pivot, 279)
console.log('[K,c] = [K,d] is central in the pair, with nonzero remainder starting at', pivot)

// Exponents of the fifth-root phases of the fixed vector and of the
// weighted shift d. The commutator is diagonal with entries zeta^(p_j-p_{j+1}).
const indices = [0, 1, 2, 3, 4]
const phase = indices.map(j => (j ** 3 - j) % 5)
function difference(f) { return indices.map(j => (5 + f[(j+1)%5] - f[j]) % 5) }
const p = difference(phase)
const diagonal = difference(p).map(x => (5-x)%5)
assert.equal(p.reduce((a, b) => a+b, 0) % 5, 0)
assert.deepEqual(difference(diagonal), [4, 4, 4, 4, 4])
assert.deepEqual(phase, [0, 0, 1, 4, 0])
// Count all reduced nonconstant cubic phases in the sharpness argument.
const cosines = indices.map(s => indices.map(j => (j ** 3 + s*j) % 5))
const sumClasses = cosines.map(row => {
  const count = indices.map(i => row.filter(j => j === i).length)
  assert.equal(count[1], count[4])
  assert.equal(count[2], count[3])
  // Twice the unnormalized real sum as A+B sqrt(5).
  return [2*count[0] - count[1] - count[2], count[1] - count[2]]
})
assert.deepEqual(sumClasses, [[0, 0], [5, -1], [0, -2], [0, 2], [5, 1]])
console.log('Twice the cubic sums as A+B sqrt(5)', sumClasses)

// Compare (7 sqrt(5) - 5) / 2 with the proposed positive error bounds.
for (const [num, den] of [[625n, 179n], [88219n, 20000n], [2444981n, 500000n]]) {
  const gap = 245n * den * den - (5n * den + 2n * num) ** 2n
  assert(gap > 0n)
  console.log('Excluded error bound', String(num) + '/' + String(den), 'squared comparison margin', String(gap))
}

// One ambient norm that excludes this model is (y (y^x)^-1 x^-3)^5.
const missing = Array.from({length: 5}, (_, i) =>
  letters[3*i % 5] + letters[5 + (1+3*i) % 5]).join('')
for (let s = 0; s < 5; s++) {
  const path = trace(s, missing)
  if (s === 0) assert.deepEqual(path, [1, 24, -20, 17, -13, 15, -6, 8])
  assert(!inSpan(word(path)))
  assert(inSpan(word([...path, ...Array(3).fill(invWord(T)).flat()])))
  console.log('Ambient row', missing, 'at', s, path.join(' '), 'maps to T^3.')
}
