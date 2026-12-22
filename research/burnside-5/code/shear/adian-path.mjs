// codex-8e3d, #566. Exact finite part of ADIANPATH.md.
import assert from 'node:assert/strict'
import { a as x, h as y, bracket, first, inv, mul, one, pow }
  from '../../../burnside-pentagon/collect.mjs'

const letter = {x, y, X: inv(x), Y: inv(y)}
const value = w => mul(one, ...Array.from(w, c => letter[c]))
const reverse = {x:'X', y:'Y', X:'x', Y:'y'}

// Triangular basis. Only operations within the generated subgroup add rows.
function subgroup(gens) {
  const piv = new Map(), rows = []
  function add(g) {
    for (let i = first(g); i > 0; i = first(g)) {
      if (!piv.has(i)) {
        const v = pow(g, [0,1,3,2,4][g[i]])
        assert.equal(v[i], 1)
        rows.push(v)
        piv.set(i, v)
        return
      }
      g = mul(pow(piv.get(i), 5 - g[i]), g)
    }
  }
  gens.forEach(add)
  // Process newly discovered rows too.
  for (let i = 0; i < rows.length; i++)
    for (let j = 0; j < i; j++) add(bracket(rows[i], rows[j]))
  rows.sort((u,v) => first(u) - first(v))
  function reduce(g, start = 0) {
    for (let j = start; j < rows.length; j++) {
      const v = rows[j], k = g[first(v)]
      if (k) g = mul(pow(v, 5-k), g)
    }
    return g
  }
  for (const g of gens) assert.deepEqual(reduce(g), one)
  for (let i = 0; i < rows.length; i++) {
    assert.deepEqual(pow(rows[i], 5), one)
    for (let j = 0; j < i; j++)
      assert.deepEqual(reduce(bracket(rows[i], rows[j]), i+1), one)
  }
  return {rank: rows.length, rows, coset: g => reduce(g).join(',')}
}

// Capitals in the decorated alphabet mark even positions.
// Capitals X,Y in graph paths denote inverses.
const alphabet = 'abcABC'
const images = ['aBc','bCa','cAb','CbA','AcB','BaC']
const code = ['xy','xyx','xyyx','xy','xyx','xyyx']
const subst = (blocks, join) => images.map(w =>
  join(Array.from(w, c => blocks[alphabet.indexOf(c)])))
const pairs = v => v.slice(0,3).flatMap(a => v.slice(3).map(b => mul(a,b)))
const stages = [code.map(value)]
for (let i = 0; i < 66; i++) stages.push(subst(stages[i], a => mul(...a)))
assert.deepEqual(stages[6], stages[66])
const orders = stages.slice(0,7).map(v => subgroup(pairs(v)).rank)
assert.deepEqual(orders, [34,33,31,30,30,30,30])
console.log('log5 orders', orders.join(' '), 'and stage 6 repeats at 66')

let blocks = code
for (let k = 0; k < 3; k++) blocks = subst(blocks, a => a.join(''))
assert.deepEqual(blocks.map(value), stages[3])
const H = subgroup(pairs(stages[3]))
const ids = new Map(), graph = []
function vertex(v) {
  const k = H.coset(v)
  if (!ids.has(k)) {
    ids.set(k, graph.length)
    graph.push({})
  }
  return ids.get(k)
}
function edge(i,c,j) {
  if (c in graph[i]) assert.equal(graph[i][c], j)
  graph[i][c] = j
}
const base = vertex(one), other = vertex(stages[3][0])
assert.equal(base, 0)
for (const [i,w] of blocks.entries()) {
  assert.equal(w.length, 81)
  let v = i < 3 ? one : stages[3][0]
  for (const c of w) {
    const a = vertex(v)
    v = mul(v, letter[c])
    const b = vertex(v)
    edge(a,c,b)
    edge(b,reverse[c],a)
  }
  assert.equal(vertex(v), i < 3 ? other : base)
}
assert.equal(graph.length, 258)
assert.equal(graph.reduce((n,r) => n + Object.keys(r).length, 0), 2*282)
console.log('prefix cosets', graph.length, 'values', 258n * 5n**30n)

function walk(T,i,w) {
  for (const c of w) {
    if (i === undefined) break
    i = T[i][c]
  }
  return i
}
function common(T,j,words) {
  for (const w of words) {
    assert.equal(walk(T,0,w), 0)
    assert.equal(walk(T,j,w), j)
  }
}
// Loops at both base and the end of u, obtained from the product graph.
const u = 'Yxyxxyxyyxy'
const end = walk(graph,0,u)
assert.equal(end, 68)
const both = [
  "YxyxyyxxyxxyxyXYXXYYXYXXYXy",
  "xyxxyyxxyxyxxyxyyxxyxyxxyyxy",
  "Yxyxxyxyyxxyxxyyxxyxyyxxyxxy",
  "xyyxxyxyxxyyxxyxyxxyyxxyxYXYXXYXy",
  "xyyxxyxyxxyyxxyxxyxyxxyyxxyXYYXYXXYXy",
  "xyyxxyxyxxyyxxyXYYXYXXYYXXyyxxYXYXXYXXYYXXXYXXYYXYXXYXy",
  "YxyxxyxyyxxyxxxyyxxyxxyxyyxxyxyxxyyxxyxyyxYXXYYXXYXYXXYYX",
  "YxyxxyxyyxxyyxxyxxyxyyxxyxyxxyxxxyyxxyxyyxYXXYYXXYXYXXYYX"
]
common(graph,end,both)
assert.equal(subgroup(both.map(value)).rank, 30)
assert.equal(subgroup([...pairs(stages[3]), value(u)]).rank, 31)
console.log('common loops before folding', both.length, 'log5 orders 30 and 31')

// Work only with equalities of cosets of the enlarged subgroup in B.
// Store both directions of every edge, including newly forced edges.
const labels = 'xyXY'
const edges = graph.flatMap((r,i) => Object.entries(r).map(([c,j]) => [i,c,j]))
const parent = graph.map((_,i) => i)
function root(i) {
  while (parent[i] !== i) i = parent[i]
  return i
}
function join(i,j) {
  const a = root(i), b = root(j)
  parent[Math.max(a,b)] = Math.min(a,b)
}
function fold() {
  for (;;) {
    let changed = false
    const T = graph.map(() => ({}))
    for (const [i,c,j] of edges) {
      const row = T[root(i)]
      if (c in row && root(row[c]) !== root(j)) {
        join(row[c],j)
        changed = true
      } else row[c] = root(j)
    }
    if (!changed) return T
  }
}
function vertices() {
  return new Set(parent.map(root)).size
}
join(0,end)
let T = fold()
assert.equal(vertices(), 116)
for (;;) {
  const before = edges.length
  for (const s of ['x','y','xy','xxy','xYx']) {
    const path = s.repeat(5).slice(0,-1), c = s.at(-1)
    for (let i = 0; i < T.length; i++) {
      const j = walk(T,i,path)
      if (j === undefined || T[j][c] === i) continue
      edges.push([j,c,i], [i,reverse[c],j])
    }
  }
  if (edges.length === before) break
  T = fold()
}
assert.equal(vertices(), 107)
assert.equal(walk(T,0,'yxyxyXX'), 0)
const last = [
  "yxyxxYxxxyxyXYXYxyxyXYXYxyxyXYXYXXYYXyXyxxyxxyXYXYXXYYYXYXXYXXYYXYXXYYXYXYXXXyXXYXY",
  "yxyxxYxxxyxyXYXYxyxxyyxxyxyxxyxYYXXyyxxxyxyxyXyxxyyxxyxyyxxyxxyyxyxxYYXXYXYXXYYXyXYXYXXXYYxxyyXYXXYXYXXYYXXYXyxyxYXYXXXyXXYXY"
]
assert.notEqual(T[0].x, undefined)
common(T,T[0].x,last)
const four = last.flatMap(s => [value(s),value('x'+s+'X')])
assert.equal(subgroup(four).rank, 31)
console.log('folded vertices', vertices(), 'loop lengths', last.map(s=>s.length), 'log5 order 31')

// The last four levels above level three contain every letter.
let decor = Array.from(alphabet)
for (let i=0; i<4; i++) decor = subst(decor, a => a.join(''))
assert.equal(new Set(decor[0]).size, 6)
assert.deepEqual(Array.from(decor[0]).flatMap((a,i) => a==='a' ? [i] : []),
  [0,26,28,32,44,62,64,68,74,76,78])

// Central filtration for the finite prefix bound.
const series = [H]
for (let i = 0; i < 6; i++) {
  const C = series[i]
  const D = subgroup(H.rows.flatMap(a => C.rows.map(b => bracket(a,b))))
  for (const v of D.rows) assert.equal(C.coset(v), C.coset(one))
  series.push(D)
}
const dims = series.map(C => C.rank)
assert.deepEqual(dims, [30,27,24,17,9,4,0])
for (const [i,C] of series.entries())
  for (const [j,D] of series.entries()) {
    const E = series[Math.min(i+j+1, 6)]
    for (const a of C.rows) for (const b of D.rows)
      assert.equal(E.coset(bracket(a,b)), E.coset(one))
  }
const bound = 4 * dims.reduce((a,b) => a+b)
assert.equal(bound, 444)
console.log('series', dims.join(' '), 'sufficient substitution level', 7+4*bound)

// Original prefix graph, also used in S111.
export { graph, blocks, value }

// S121. Membership across the first three level transitions. codex-8e3d, #595.
// H_k in the finite image is constant from k=3 by the order check and period above.
for (let k=0; k<3; k++) {
  const upper = stages[k+1], w = upper[0], J = subgroup(pairs(upper))
  const S = [mul(upper[1],inv(w)), mul(upper[2],inv(w)),
             mul(w,upper[3]), mul(w,upper[5])]
  const inside = u => J.coset(u) === J.coset(one)
  assert(S.every(inside))
  for (const p of stages[k].slice(0,2)) {
    const t = mul(p,inv(w))
    for (let i=1; i<=4; i++) {
      const r = pow(t,i)
      for (const [j,d] of S.entries()) {
        const c = mul(inv(r),d,r)
        assert.equal(inside(c), k !== 1 || j < 2)
        assert(inside(bracket(d,c)))
      }
    }
  }
}
console.log('S121: 96 commutator memberships, 16 failures for direct conjugates')

// S123. One linear relation in the finite image of level two. codex-8e3d, #599.
{
  const [a,b,c,f,g,h] = stages[2]
  const basis = [mul(b,inv(a)), mul(c,inv(a)), mul(a,f), mul(a,g), mul(a,h)]
  const L = subgroup(basis)
  const derived = subgroup(L.rows.flatMap((u,i) => L.rows.slice(0,i).map(v => bracket(u,v))))
  assert.equal(L.rank, 31)
  assert.equal(derived.rank, 27)
  for (const v of derived.rows) for (const u of basis)
    assert.equal(derived.coset(bracket(v,u)), derived.coset(one))
  const exponents = [2,1,2,2,1]
  assert.equal(derived.coset(mul(...basis.map((w,i) => pow(w,exponents[i])))), derived.coset(one))
  console.log('S123: level two, abelian rank 4, relation', exponents.join(' '))
}

// S125. Rotation and two deeper memberships, codex-8e3d, #600.
{
  const u = value('XyxY'), short = value('XyxyXYxY')
  assert.deepEqual(inv(mul(inv(u), short, u)),value('yXYxyXyxYY'))
  const row = Array.from({length:5},(_,i) => mul(inv(pow(u,i)),short,pow(u,i)))
  assert.equal(new Set(row.map(w => w.join(','))).size,5)
  for (const w of row) assert.equal(H.coset(w),H.coset(one))
  const discrepancy = (k,delta,offset) => stages[k].map((w,j) => {
    const target = 3*Math.floor(j/3) + ((j+offset)%3)
    return first(mul(stages[k+delta][target],inv(w)))
  })
  assert(discrepancy(6,20,1).every(i => i===-1))
  assert(discrepancy(5,20,1).every(i => i===33))
  const failures = [12,20,30].map(d=>discrepancy(6,d,0)[0])
  assert.deepEqual(failures,[20,3,2])
  // H above is the stable image of H_k for k >= 3.
  for (let k=1; k<=65; k++) {
    const p = stages[k], d = mul(p[0],p[4])
    for (const [t,n] of [[x,3],[y,2]]) {
      let u = mul(inv(t),d,t)
      for (let j=0;j<n;j++) u = bracket(d,u)
      assert.equal(H.coset(u),H.coset(one))
    }
  }
  console.log('S125: five distinct marks in H3, rotation from 6, least period 60, 130 memberships')
}
