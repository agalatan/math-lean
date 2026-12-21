// codex-8e3d · #354. The 60 shortest zero-sum cores and the 64 selections.
import assert from 'node:assert/strict'
import { a, h as x, mul, pow, inv, first, bracket, one } from '../burnside-pentagon/collect.mjs'

const units = [1, 2, -2, -1]
const indices = Array.from({length: 12}, (_, j) => j)
const rotations = indices.slice(0, 6)
const mod = i => (i % 5 + 5) % 5
const raise = (w, n) => pow(w, mod(n))
const conjugate = (w, t) => mul(inv(t), w, t)
function row(p, q) {
  const parts = [p, q, pow(p, 3), q, p, pow(q, 3)]
  return rotations.map(n => mul(...parts.slice(n), ...parts.slice(0, n)))
}

// Full marked table scan, with y = g1 and x = g2.
const b = conjugate(a, x)
const shift = i => conjugate(a, raise(b, i))
let hits = 0
for (let i = 0; i < 5; ++i) for (const r of units) for (const s of units) {
  const words = row(raise(shift(i), r), raise(shift(i+1), s))
  for (const w of words) {
    const fixed = first(bracket(w, a)) < 0
    assert.equal(fixed, 1 <= i && i <= 3 && mod(r) === mod([0,-2,-1,2,0][i]*s))
    if (fixed) {
      assert.notEqual(first(w), -1)
      ++hits
    }
  }
}
assert.equal(hits, 72)
console.log('Fixed in the marked table:', hits, 'of', 5 * units.length**2 * rotations.length)

// Signed letters x = 1, y = 2. Reduce only in C5 * C5.
const inverse = w => [...w].reverse().map(c => -c)
const power = (w, n) => Array(Math.abs(n)).fill(n < 0 ? inverse(w) : w).flat()
const cj = (w, t) => [...inverse(t), ...w, ...t]
function reduce(w) {
  const runs = []
  for (const c of w) {
    const j = Math.abs(c)
    const n = mod(Math.sign(c) + (runs.at(-1)?.[0] === j ? runs.pop()[1] : 0))
    if (n) runs.push([j, n])
  }
  return runs.flatMap(([j, n]) => n <= 2 ? Array(n).fill(j) : Array(5-n).fill(-j))
}
function spell(p, q, n) {
  const parts = [p, q, power(p, -2), q, p, power(q, -2)]
  return reduce([...parts.slice(n), ...parts.slice(0, n)].flat())
}
function lift(i, r, s, n, X, Y) {
  const B = cj([Y], [X])
  const p = cj(power([Y], r), power(B, i))
  const q = cj(power([Y], s), power(B, i+1))
  const w = spell(p, q, n)
  assert.equal(w.length, 31)
  assert.equal(mod(w.reduce((h, c) => h + (Math.abs(c) === 2 ? Math.sign(c) : 0), 0)), 0)
  const value = mul(one, ...w.map(c => raise(Math.abs(c) === 1 ? x : a, Math.sign(c))))
  assert.deepEqual(bracket(value, a), one)
  assert.ok(value[11] || value[16] || value[26])
  return w
}
const key = w => [w.join(','), inverse(w).join(',')].sort()[0]
const literal = new Set(), symmetric = new Set(), last = new Set()
for (const X of [1, -1]) for (const Y of [2, -2]) {
  // The original list in burnside-5/tools/FixedLift.mjs.
  for (const [i,r,s,ns] of [
    [1,-2,1,rotations], [1,-1,-2,[0,1,4,5]], [1,1,2,[2,3]],
    [2,1,-1,[0,2]], [2,-1,1,[4]]
  ]) for (const n of ns) literal.add(key(lift(i,r,s,n,X,Y)))

  for (const [i,r,s] of [[1,-2,1], [1,1,2], [2,1,-1]]) for (const n of rotations) {
    const w = lift(i,r,s,n,X,Y)
    symmetric.add(key(w))
    if (i === 2) {
      last.add(key(w))
      assert.deepEqual(w, lift(i,r,s,(n+3)%6,X,-Y))
    }
  }
}
assert.equal(literal.size, 60)
assert.deepEqual(literal, symmetric)
assert.equal(last.size, 12)
console.log('Signed cores up to inversion:', literal.size, 'of which paired by y inversion:', last.size)

// Here the letters 1,2 mean arbitrary P,Q.
// Positions 0..5 and 6..11 use the original and doubled weights.
const W = indices.map(j => spell(power([1], j < 6 ? 1 : 2), power([2], j < 6 ? 1 : 2), j%6))
const marked = [...row(a, x), ...row(pow(a,2), pow(x,2))]
const opposite = j => j%6 < 3 ? j+3 : j-3
const roots = [[1], [2]]
for (const k of units) for (const l of units) {
  const u = power([1],k), v = power([2],l)
  roots.push([...u,...v], [...v,...u])
}
const fifths = roots.map(q => power(q,5))

// Partial right coset graph of the selected subgroup. Distinct names
// may represent the same coset. A merge only records forced equality.
function forced(selected) {
  const parent = [], edges = []
  function fresh() {
    const i = parent.length
    parent.push(i)
    edges.push(new Map())
    return i
  }
  const base = fresh()
  function find(x) {
    while (parent[x] !== x) {
      parent[x] = parent[parent[x]]
      x = parent[x]
    }
    return x
  }
  const read = (x, c) => {
    const y = edges[find(x)].get(c)
    return y === undefined ? undefined : find(y)
  }
  function merge(x, y) {
    const pending = [[x,y]]
    for (const [i,j] of pending) {
      const r = find(i), s = find(j)
      if (r === s) continue
      parent[s] = r
      for (const [c,t] of edges[s]) {
        if (edges[r].has(c)) pending.push([t,edges[r].get(c)])
        else edges[r].set(c,t)
      }
    }
  }
  function link(x,c,y) {
    assert.equal(read(x,c), undefined)
    assert.equal(read(y,-c), undefined)
    edges[find(x)].set(c,y)
    edges[find(y)].set(-c,x)
  }
  function step(x,c) {
    if (read(x,c) === undefined) link(x,c,fresh())
    return read(x,c)
  }
  function scan(x,w) {
    let i = 0, j = w.length, l = x, r = x
    while (i < j && read(l,w[i]) !== undefined) l = read(l,w[i++])
    while (j > i && read(r,-w[j-1]) !== undefined) r = read(r,-w[--j])
    if (i === j && find(l) !== find(r)) { merge(l,r); return true }
    if (i+1 === j) { link(l,w[i],r); return true }
    return false
  }
  function close(words) {
    let changed
    do {
      changed = false
      for (let i = 0; i < parent.length; ++i) if (find(i) === i) {
        for (const w of words) if (scan(i,w)) changed = true
      }
    } while (changed)
  }
  for (const j of selected) merge(base,W[j].reduce(step,base))
  // Fill generator cycles touching the graph. Expand twice by one cycle.
  for (let depth = 0; depth <= 2; ++depth) {
    const n = parent.length
    for (let i = 0; i < n; ++i) if (find(i) === i) for (const c of [1,2]) {
      if (depth || read(i,c) !== undefined || read(i,-c) !== undefined) {
        merge(i,power([c],5).reduce(step,i))
      }
    }
    close(fifths.slice(0,2))
  }
  close(fifths)
  return indices.filter(j => {
    let p = base
    for (const c of W[j]) {
      p = read(p,c)
      if (p === undefined) return false
    }
    return p === find(base)
  })
}

// Independent P = g1, Q = g2 in R. Echelon rows generate the subgroup,
// with one pivot per coordinate. Check closure under powers and collecting swaps.
function possible(selected) {
  const basis = new Map(), pending = selected.map(j => marked[j])
  function remainder(v) {
    while (first(v) !== -1 && basis.has(first(v))) {
      const j = first(v)
      v = mul(v,basis.get(j)[5-v[j]])
      assert.equal(v[j], 0)
    }
    return v
  }
  for (const w of pending) {
    const r = remainder(w), j = first(r)
    if (j === -1) continue
    const v = pow(r,[0,1,3,2,4][r[j]])
    assert.equal(v[j],1)
    for (const powers of basis.values()) pending.push(bracket(v,powers[1]))
    basis.set(j,[one,v,pow(v,2),pow(v,3),pow(v,4)])
  }
  for (const p of basis.values()) {
    assert.deepEqual(pow(p[1],5),one)
    for (const q of basis.values()) assert.deepEqual(remainder(bracket(p[1],q[1])),one)
  }
  return indices.filter(j => first(remainder(marked[j])) === -1)
}

const excluded = []
for (let mask = 0; mask < 64; ++mask) {
  const selected = [0,1,2,6,7,8].map((j,i) => (mask >> i)&1 ? opposite(j) : j)
  const lower = forced(selected), upper = possible(selected)
  assert.deepEqual(lower, upper, 'selection ' + mask)
  assert.ok(selected.every(j => lower.includes(j)))
  if (lower.length > 6) {
    assert.equal(lower.length,7)
    excluded.push(mask)
  }
}
console.log('Masks forcing a companion:', excluded.join(','))
assert.equal(excluded.length,24)
console.log('Other masks separated in R on independent marks:', 64-excluded.length)

const pairs = [[0,2],[2,4],[1,3],[3,5]]
for (const left of pairs) for (const right of pairs) {
  const selected = [...left, ...right.map(j => j+6)]
  assert.deepEqual(possible(selected), selected)
}
console.log('Four-rotation selections with no extra member on independent marks:', pairs.length**2)
