// research/burnside-pentagon/midpoint.mjs
// Sparse arithmetic over F_5, truncated by ordinary or weighted degree.
import assert from 'node:assert/strict'

const mod = n => ((n % 5) + 5) % 5
const mon = w => new Map([[w, 1]])
const one = mon('')

function accumulate(row, w, n) {
  const c = mod((row.get(w) ?? 0) + n)
  if (c) row.set(w, c)
  else row.delete(w)
}
function plus(x, y, scale = 1) {
  const z = new Map(x)
  for (const [w, c] of y) accumulate(z, w, c * scale)
  return z
}
const tail = x => plus(x, one, -1)
const ring = [0, 1, 2, 3, 4]

function algebra(bound, weight) {
  function times(x, y) {
    const z = new Map(), right = Array.from({length: bound + 1}, () => [])
    for (const entry of y) right[weight(entry[0])].push(entry)
    for (const [u, c] of x) {
      for (let d = 0; d <= bound - weight(u); d++) {
        for (const [v, e] of right[d]) accumulate(z, u + v, c * e)
      }
    }
    return z
  }
  const product = (...xs) => xs.reduce(times, one)

  function inverse(x) {
    assert.equal(x.get(''), 1)
    const t = tail(x)
    let z = one
    for (let i = 0; i < bound; i++) z = plus(one, times(t, z), -1)
    return z
  }
  const pow = (x, n) => n < 0 ? pow(inverse(x), -n) : product(...Array(n).fill(x))
  const conjugate = (x, y) => product(inverse(y), x, y)
  const comm = (x, y) => product(inverse(x), inverse(y), x, y)
  const norm = (q, z, y) => product(...ring.map(i => product(y, conjugate(z, pow(q, i)))))
  return {product, pow, inverse, conjugate, comm, norm}
}

const {product, pow, inverse, conjugate, comm, norm} = algebra(8, w => w.length)
const [a, q, z] = [...'AQZ'].map(c => plus(one, mon(c)))
const p = conjugate(q, z), r = conjugate(q, a)
const E = (t, j) => norm(pow(q, 4 - t), inverse(p), product(pow(q, j), pow(r, t)))
const M = norm(q, inverse(p), pow(product(q, r), 3))

// In the quotient by the two-sided annihilator of lambda, a polynomial
// vanishes iff all its context coefficients vanish, including ('','').
function example(weights, bracket, expectedSplits, expectedKeys, expectedBracket) {
  const entries = Object.entries(weights), n = bracket.length
  const keys = new Map()
  let splits = 0
  for (const [w, c] of entries) {
    assert.equal(w.length, n)
    // Choose six boundaries in [0,n]. The five inner pieces are nonempty.
    function cut(points, start) {
      if (points.length < 6) {
        for (let i = start; i <= n; i++) cut([...points, i], i + 1)
        return
      }
      const blocks = ring.map(i => w.slice(points[i], points[i+1])).sort()
      const key = [w.slice(0, points[0]), ...blocks, w.slice(points[5])].join('|')
      splits++
      keys.set(key, mod((keys.get(key) ?? 0) + c))
    }
    cut([], 0)
  }
  assert.equal(splits, expectedSplits)
  assert.equal(keys.size, expectedKeys)
  for (const c of keys.values()) assert.equal(c, 0)
  function project(poly) {
    const result = new Map()
    for (const [w, c] of entries) {
      for (let i = 0; i < n; i++) for (let j = i + 1; j <= n; j++) {
        const value = poly.get(w.slice(i, j)) ?? 0
        accumulate(result, w.slice(0, i) + '|' + w.slice(j), c * value)
      }
    }
    return result
  }
  const check = (word, expected = 0) => {
    assert.equal(word.get(''), 1)
    assert.deepEqual(project(tail(word)), expected ? new Map([['|', expected]]) : new Map())
  }
  const letters = {A:a, Q:q, Z:z}
  check([...bracket].map(c => letters[c]).reduce(comm), expectedBracket)
  console.log(`degree ${n}: ${splits} splits, ${keys.size} keys, bracket ${expectedBracket}`)
  return check
}

const check5 = example({QAQZQ:1, QAZQQ:4}, 'QAQZQ', 2, 1, 2)
for (const y of [a, product(q,a)]) check5(norm(q,z,y))
check5(norm(q,z,pow(product(q,a,a),3)), 3)

const weights = {
  AQQQAQZQ:1, AQQQAQQZ:4, AQQAQZQQ:3, AQQAQQZQ:1, AQQAQQQZ:1,
  AQAQZQQQ:1, AQAQQZQQ:1, AQAQQQZQ:3, AAQQZQQQ:4, AAQQQZQQ:1
}
const check8 = example(weights, 'AQQQAQZQ', 840, 161, 3)
for (const w of Object.keys(weights)) assert(!/AZ|ZA/.test(w))
for (const k of [1,2,3,4]) {
  const Q = pow(q,k), Z = pow(p,-k), A = pow(r,3*k), D = product(Q,A)
  check8(norm(Q,Z,A))
  check8(norm(Q,Z,D))
  check8(norm(Q,Z,pow(product(D,A),3)), k)
}
console.log('midpoint values: 3 in degree five, 1,2,3,4 in degree eight')

const ends = [E(1,0), E(1,3), E(2,2), E(3,1)]
const diff = ends.reduce((v, e, i) => plus(v,tail(e),i === 0 ? -2 : 1),tail(M))
assert.equal(diff.size, 318)
for (const w of [M, ...ends]) for (const u of tail(w).keys()) assert(u.length >= 5)

const C = product(inverse(q),p), D = product(inverse(q),r)
const powers = []
for (const i of ring) for (const j of ring) {
  const x = pow(C,i), y = pow(D,j)
  for (const g of [product(q,x,y), product(q,y,x)]) {
    powers.push(pow(tail(g), 5))
  }
}

// A true return value means the input was already in the span.
// insert consumes its argument. Each basis row has leading coefficient one.
function elimination() {
  const basis = new Map()
  function insert(row) {
    while (row.size) {
      let pivot
      for (const w of row.keys()) {
        if (pivot === undefined || w.length < pivot.length || (w.length === pivot.length && w < pivot)) pivot = w
      }
      const c = row.get(pivot), b = basis.get(pivot)
      if (!b) {
        const inv = [0,1,3,2,4][c]
        basis.set(pivot, plus(new Map(), row, inv))
        return false
      }
      for (const [v, d] of b) accumulate(row, v, -c * d)
    }
    return true
  }
  return {basis, insert}
}

function bridge(n, target, firstRank, finalRank) {
  const {basis, insert} = elimination()
  function context(poly, left, right) {
    const row = new Map()
    for (const [w,c] of poly) {
      if (left.length + w.length + right.length <= n) row.set(left+w+right, c)
    }
    return row
  }
  // All contexts of total length <= n-5.
  let words = ['']
  for (let d = 0; d <= n-5; d++) {
    for (const w of words) for (let k = 0; k <= d; k++) {
      for (const f of powers) insert(context(f, w.slice(0,k), w.slice(k)))
    }
    words = words.flatMap(w => [...'AQZ'].map(c => w+c))
  }
  assert.equal(basis.size, firstRank)
  // Linear terms in (Q + sT)^5. Each context has total length n-5.
  for (const [T,U] of [['A','Z'], ['Z','A']]) {
    const sym = new Map(ring.map(i => ['Q'.repeat(i)+T+'Q'.repeat(4-i), 1]))
    for (let i = 0; i < n-5; i++) {
      const w = 'Q'.repeat(i)+U+'Q'.repeat(n-6-i)
      for (let k = 0; k <= n-5; k++) insert(context(sym,w.slice(0,k),w.slice(k)))
    }
  }
  assert.equal(basis.size, finalRank)
  assert(insert(context(target, '', '')))
  if (n === 8) {
    // M = E(2,4)^2 E(1,0)^(-2) in the same layer.
    const extra = E(2,4)
    for (const w of tail(extra).keys()) assert(w.length >= 5)
    assert(insert(plus(plus(tail(M), tail(extra), -2), tail(ends[0]), 2)))
  }
  console.log(`degree ${n}: ranks ${firstRank} and ${finalRank}, zero remainder`)
}
bridge(7,tail(M),30,38)
bridge(8,diff,131,143)

// A weighted version. Q, C, D stand for q-1, q^{-1}p-1, q^{-1}r-1.
// It only requires the last two elements to have augmentation order >= 2.
function weighted(n, expectedStart, expectedEnd) {
  const weight = w => w.length + w.replaceAll('Q', '').length
  const {product, pow, inverse, norm} = algebra(n, weight)
  const [q,C,D] = [...'QCD'].map(c => plus(one, mon(c)))
  const p = product(q,C), r = product(q,D)
  const {basis, insert} = elimination()
  // Map iteration includes new rows. Multiplication on the two sides by
  // each letter generates all two-sided contexts in the truncated algebra.
  function close() {
    for (const row of basis.values()) for (const c of 'QCD') {
      insert(product(mon(c),row))
      insert(product(row,mon(c)))
    }
  }
  for (const i of ring) for (const j of ring) {
    const x = pow(C,i), y = pow(D,j)
    const groupWords = [product(q,x,y), product(q,y,x)]
    if (n === 10) groupWords.push(product(x,y), product(q,x,y,q), product(q,x,q,y))
    for (const g of groupWords) insert(pow(tail(g), 5))
  }
  close()
  assert.equal(basis.size, expectedStart)
  const endpoints = [[1,0],[1,3],[1,4],[2,0],[2,4],[3,0]]
  if (n === 10) endpoints.push([2,2],[3,1],[3,4])
  for (const [t,j] of endpoints) {
    insert(tail(norm(pow(q,4-t),inverse(p),product(pow(q,j),pow(r,t)))))
  }
  close()
  assert.equal(basis.size, expectedEnd)
  assert(insert(tail(norm(q,inverse(p),pow(product(q,r),3)))))
  console.log(`weight ${n}: ranks ${expectedStart} and ${expectedEnd}, zero remainder`)
}
weighted(9,111,144)
weighted(10,294,380)
