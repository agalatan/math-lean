// codex-8e3d · #350. Exact finite check for FixedRadius.md.
// The table collector and fixed-tail reduction adapt burnside-5/tools/FixedLift.mjs.
import assert from 'node:assert/strict'
import { rows } from '../burnside-5/tools/hww.mjs'
import { a as t, h as n, one, basis, mul, inv, pow, bracket } from '../burnside-pentagon/collect.mjs'

const blank = () => new Uint32Array(35)
const tab = Array.from({length: 35}, () => Array(35).fill([]))
for (const [[j, i], w] of rows) {
  assert(0 < i && i < j && j <= 34 && w.every(k => j < k && k <= 34))
  assert(i <= 10) // A = <g11,...,g34> is abelian.
  tab[j][i] = w
}
// Compare the two collectors' table markings, including the omitted trivial brackets.
for (let j = 2; j <= 34; ++j) for (let i = 1; i < j; ++i) {
  assert.deepEqual(mul(basis(j), basis(i)), mul(basis(i), basis(j), ...tab[j][i].map(basis)))
}

// Upper bound. Digit 2i means n_i = n^(t^i), digit 2i+1 its inverse.
const conjugate = (v, g) => mul(inv(g), v, g)
const letters = Array.from({length: 10}, (_, j) => conjugate(j % 2 ? inv(n) : n, pow(t, j >> 1)))
const evaluate = w => mul(one, ...Array.from(w, j => letters[+j]))
const left = '2943696', right = '2747094'
const W = mul(evaluate(left), inv(evaluate(right)))
const g = mul(n, pow(t, 3), inv(n), inv(t))
let E = inv(n)
for (let j = 0; j < 4; ++j) E = bracket(E, t)
assert.equal(left.length + right.length, 14)
assert.notDeepEqual(W, one)
assert.deepEqual(bracket(W, t), one)
assert.deepEqual(E, mul(pow(W, 3), pow(conjugate(W, g), 3)))
console.log('W =', [...W.entries()].filter(([, k]) => k).map(([j, k]) => [j, k]))
console.log('W commutes with t and the two factors give E4(n^-1,t).')

// The balanced product spelling uses only free reduction and n^5=t^5=1.
// A run of four copies represents the inverse of that generator.
function reduceWord(w) {
  const stack = []
  for (const x of w) {
    const y = x.toLowerCase(), count = x === y ? 1 : 4
    for (let j = 0; j < count; ++j) {
      stack.push(y)
      if (stack.length >= 5 && stack.slice(-5).every(c => c === y)) stack.length -= 5
    }
  }
  return stack.join('')
}
const inverseWord = w => [...w].reverse().map(x => String.fromCharCode(x.charCodeAt(0)^32)).join('')
const by = (w, v) => inverseWord(v) + w + v
function spell(w) {
  return [...w].map(j => by(j % 2 ? 'N' : 'n', 't'.repeat(j >> 1))).join('')
}
const S = by('t', 'N'), R = by('t', S), H = R + R, P = 'TT'
const product = by(P, inverseWord(H)) + by(P, H) + inverseWord(P + P)
assert.equal(reduceWord(spell(left) + inverseWord(spell(right))), reduceWord(by(product, S + S + 't')))
console.log('Balanced product spelling verified in the free product.')

// A second marking interchanges the blocks and inverts the common centralizer target.
const same = (v, w) => assert.equal(reduceWord(v), reduceWord(w))
const block = (h,p) => h + p + inverseWord(h + h)
const A = block(H,P), B1 = block(P,H), V = P + inverseWord(H)
const C = by('t',inverseWord(S+S))
same(A+B1, product)
same(B1+A, by(A+B1,A))
same(A, by(V,inverseWord(H)))
same(inverseWord(B1), by(A,inverseWord(V)))
const newT = by('T',S), newN = 'n' + S
const newS = by(newT,inverseWord(newN))
same(newS, inverseWord(S))
same(inverseWord(newT + newT), H)
same(by(newT + newT, newS), P)
same(by(newT,inverseWord(newS + newS)), inverseWord(C))
same(by('t',inverseWord(S+S+'t')), C)
console.log('Reversed marking, centralizer target and adjacent descent verified.')

// Append g_i on the right, caching the conjugated block on g_(i+1),...,g_10.
// Recursion strictly increases i. The tail on g_11,...,g_34 is added linearly.
const work = Array.from({length: 11}, blank)
const cache = work.map((_, i) => i ? new Uint8Array(35 * 5**(10-i)) : null)
function append(v, i) {
  if (i > 10) {
    v[i] = (v[i]+1) % 5
    return
  }
  let key = 0
  for (let j = i+1; j <= 10; ++j) key = key*5 + v[j]
  const p = cache[i], idx = key*35, z = work[i]
  if (!p[idx]) {
    z.fill(0)
    for (let j = i+1; j <= 10; ++j) for (let r = 0; r < v[j]; ++r) {
      append(z, j)
      for (const k of tab[j][i]) append(z, k)
    }
    z[0] = 1
    p.set(z, idx)
  }
  for (let j = 11; j <= 34; ++j) z[j] = p[idx+j]
  for (let j = 11; j <= 34; ++j) if (v[j]) {
    z[j] += v[j]
    for (const k of tab[j][i]) z[k] += v[j]
  }
  v[i] = (v[i]+1) % 5
  for (let j = i+1; j <= 10; ++j) v[j] = p[idx+j]
  for (let j = 11; j <= 34; ++j) v[j] = z[j] % 5
}

// Echelon basis of A fixed by t. First show that all fixed vectors in N
// have prefix g_2,...,g_10 trivial. The first four entries are forced by
// the leading coordinates 3, 4, 6, 7. Check the remaining 5^5 prefixes.
for (let i = 2; i <= 5; ++i) {
  const pivot = tab[i][1][0]
  assert.equal(pivot, [3, 4, 6, 7][i-2])
  for (let j = i+1; j <= 34; ++j) assert(tab[j][1].every(k => k > pivot))
}
const image = new Map()
function reduce(v) {
  for (const [j, row] of image) if (v[j]) {
    const k = [0,1,3,2,4][row[j]] * v[j] % 5
    for (let i = j; i <= 34; ++i) v[i] = (v[i] + (5-k)*row[i]) % 5
  }
  return v.findIndex(x => x)
}
for (let i = 11; i <= 34; ++i) {
  const v = blank()
  for (const j of tab[i][1]) v[j]++
  const j = reduce(v)
  if (j >= 0) image.set(j, v)
}
assert.equal(image.size, 16)
for (let code = 1; code < 5**5; ++code) {
  const p = blank()
  for (let i = 6, c = code; i <= 10; ++i, c = Math.floor(c / 5)) p[i] = c % 5
  const d = bracket(p, t)
  assert(reduce(d) >= 0)
}
const fixed = [[11,24,24,24,24,30,30,30,30], [16,33,33,33], [23], [25],
  [26,31,31,31,33,33,33,33], [29], [32], [34]]
const omit = new Set(fixed.map(c => c[0]))
assert.equal(omit.size, 24 - image.size)
for (const c of fixed) {
  assert(c.every(i => i >= c[0] && i >= 11))
  assert.equal(c.filter(i => i === c[0]).length, 1)
  assert.deepEqual(bracket(mul(one, ...c.map(basis)), t), one)
}

// Strip left fixed vectors across a prefix to get a right coset key C_R(t) v.
const u = blank(), correction = blank()
function strip(v) {
  u.set(v)
  for (const c of fixed) {
    const i = c[0]
    if (!u[i]) continue
    correction.fill(0)
    for (const j of c) correction[j]++
    for (let j = 2; j <= 10; ++j) for (let r = 0; r < v[j]; ++r) {
      for (let k = 34; k >= i; --k) if (correction[k]) {
        for (const q of tab[k][j]) correction[q] = (correction[q] + correction[k]) % 5
      }
    }
    const a = 5-u[i]
    for (let k = i; k <= 34; ++k) u[k] = (u[k] + a*correction[k]) % 5
    assert.equal(u[i], 0)
  }
}

// Store all reduced halves of length <= 6. Only a bucket selection uses a
// hash. Equality of both key parts checks every nonpivot digit exactly.
const capacity = 1 + 10 * (9**6 - 1) / 8
const bucket = new Uint32Array(2**20)
const array = () => new Uint32Array(capacity+1)
const key1 = array(), key2 = array(), tag = array(), link = array()
const digits = Array.from({length: 33}, (_, i) => i+2).filter(i => !omit.has(i))
assert.equal(digits.length, 25)
assert(5**13 < 2**32)
let count = 0, distinct = 0, matched = 0
function visit(v, store) {
  count++
  assert.equal(v[1], 0)
  strip(v)
  let a = 0, b = 0, c = 0
  for (let j = 0; j < 12; ++j) a = 5*a + u[digits[j]]
  for (let j = 12; j < 25; ++j) b = 5*b + u[digits[j]]
  for (const j of omit) c = 5*c + v[j]
  const k = (Math.imul(a,1597334677)^Math.imul(b,3812015801)) >>> 12
  for (let j = bucket[k]; j; j = link[j]) if (key1[j] === a && key2[j] === b) {
    assert.equal(tag[j], c, 'matching cosets must have identical representatives before stripping')
    matched++
    return
  }
  if (store) {
    distinct++
    assert(distinct <= capacity)
    key1[distinct] = a
    key2[distinct] = b
    tag[distinct] = c
    link[distinct] = bucket[k]
    bucket[k] = distinct
  }
}

// A prefix stops just before the trailing t^i of its last translate.
// Complete it to visit a half and combine powers of t to start the next letter.
const levels = Array.from({length: 8}, blank)
const full = blank()
function enumerate(depth, prev, limit) {
  const v = levels[depth], last = depth ? prev >> 1 : 0
  if (limit === 6 || depth === limit) {
    full.set(v)
    for (let i = 0; i < last; ++i) append(full, 1)
    visit(full, limit === 6)
  }
  if (depth === limit) return
  const p = levels[depth+1]
  const end = depth === 0 && limit === 7 ? 2 : 10
  for (let j = 0; j < end; ++j) if (!depth || j !== (prev^1)) {
    p.set(v)
    for (let i = 0; i < (last - (j >> 1) + 5) % 5; ++i) append(p, 1)
    for (let i = 0; i < (j % 2 ? 4 : 1); ++i) append(p, 2)
    enumerate(depth+1, j, limit)
  }
}
enumerate(0, -1, 6)
assert.equal(count, capacity)
console.log({shortHalves: count, distinct, matched})
matched = 0
enumerate(0, -1, 7)
assert.equal(count - capacity, 2 * 9**6)
console.log({longHalves: count - capacity, matched})
console.log('P13 verified in the marked table.')
