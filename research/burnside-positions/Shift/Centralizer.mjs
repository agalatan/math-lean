// research/burnside-positions/Shift/Centralizer.mjs
// codex-2127, #726. A single twelve-turn relation. Node 20+, no packages.
import assert from 'node:assert/strict'

const inv = w => [...w].reverse().map(c => c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()).join('')
const comm = (u, v) => u + v + inv(u) + inv(v)
function free(w) {
  const out = []
  for (const c of w) {
    if (out.at(-1) === inv(c)) out.pop()
    else out.push(c)
  }
  return out.join('')
}

// Prove w=1 modulo fifth powers of the individual letters. On reading
// pc³ replace it with (pcP)^5 pC², with capitals denoting inverses.
// Check the resulting factorization in the free group from scratch.
function fifths(w) {
  let s = '', product = ''
  for (const c of w) {
    if (s.endsWith(inv(c))) s = s.slice(0, -1)
    else if (s.endsWith(c+c)) {
      s = s.slice(0, -2)
      product += (s + c + inv(s)).repeat(5)
      s += inv(c).repeat(2)
    } else s += c
  }
  assert.equal(s, '')
  assert.equal(free(product), free(w))
}

const W = 'xYYxxYYxxYxyyxxyyxxy'
const s = w => [...w].map(inv).join('')
const mid = w => (w + inv(s(w))).repeat(2) + w
const p = 'xY', q = 'YX'
assert.equal(free(mid(p) + inv(mid(q))), W)
for (const w of [p, q]) {
  assert.equal(free(mid(w) + inv(s(mid(w)))), free((w + inv(s(w))).repeat(5)))
}
function digits(w) {
  return w.match(/(.)\1*/g).map((u,i) => {
    assert.equal(u[0].toLowerCase(), 'xy'[i % 2])
    return u[0] === u[0].toLowerCase() ? u.length : 5 - u.length
  }).join('')
}
assert.equal(digits(W), '132324122221')
const rows = 'abcdeABCDE'
const word = u => [...u].map(z => {
  const i = rows.indexOf(z)
  assert(i >= 0)
  return 'X'.repeat(i % 5) + (i < 5 ? 'YY' : 'yy') + 'x'.repeat(i % 5)
}).join('')
const r = 'ad', h = 'BBd', t = 'aCC'
const R = free(comm(r,h)), S = free(comm(inv(r),inv(t)))
assert.equal(R, 'adBBADbb')
assert.equal(S, 'DAccdaCC')
fifths(W + inv('x' + word(R) + 'X'))
fifths('XXX' + s('X' + W + 'x') + 'xxx' + inv(word(S)))

// Multiply the signed spelling in the noncommutative truncation of degree 4.
let terms = new Map([['',1]])
for (const z of W) {
  const a = z.toUpperCase()
  const next = new Map()
  for (const [m,k] of terms) {
    for (let i=0; i<=(z===a ? 4-m.length : Math.min(1,4-m.length)); ++i) {
      const n = m + a.repeat(i)
      next.set(n, ((next.get(n) ?? 0) + (i%2 && z===a ? 5-k : k)) % 5)
    }
  }
  terms = next
}
assert.deepEqual(Object.fromEntries([...terms].filter(([,k])=>k)),
  {'':1, XYXY:2, XXYY:4, YXYX:3, YYXX:1})

// A row norm of stride i is (u X^-i)^5 X^(5i). Include all shifts,
// inverses and rotations. Never promote a subgroup loop to a relator.
const phi = (u, i) => [...u].map(c => {
  const k = rows.indexOf(c)
  return rows[(k < 5 ? 0 : 5) + (k + i) % 5]
}).join('')
const rels = new Set()
function add(u) {
  let z = free(u)
  while (z && z[0] === inv(z.at(-1))) z = z.slice(1,-1)
  for (let i=0; i<5; ++i) {
    const w = phi(z,i)
    for (let j=0; j<w.length; ++j) {
      const v = w.slice(j) + w.slice(0,j)
      rels.add(v)
      rels.add(inv(v))
    }
  }
}
add(R)
add(S)
for (const u of ['a','aa','ab','ac','ad','ae','aB','aC','aD','aE']) {
  for (let i=0; i<5; ++i) add([0,1,2,3,4].map(j=>phi(u,i*j)).join(''))
}

// Zero means unknown. Keep both orientations of every known edge.
// Fresh names need not represent distinct cosets.
const encode = w => [...w].map(c => {
  const x = rows.indexOf(c)
  assert(x >= 0)
  return x
})
const rev = x => x < 5 ? x+5 : x-5
const scans = Array.from({length:10}, () => [])
for (const w of [...rels].sort()) scans[rows.indexOf(w[0])].push(encode(w))
assert(['', '--sharp'].includes(process.argv.slice(2).join(' ')))
const sharp = process.argv[2] === '--sharp'
const cap = sharp ? 8500000 : 60000
const parent = new Int32Array(cap+1)
const edges = new Int32Array(10*(cap+1))
let count = 1
function root(i) {
  while (parent[i]) {
    const j = parent[i]
    if (parent[j]) parent[i] = parent[j]
    i = j
  }
  return i
}
const step = (i,x) => root(edges[10*root(i)+x])
const queue = []
function connect(i,x,j) {
  const pending = [i,x,j]
  while (pending.length) {
    const b = root(pending.pop()), c = pending.pop(), a = root(pending.pop())
    const p = step(a,c), q = step(b,rev(c))
    if (!p && !q) {
      edges[10*a+c] = b
      edges[10*b+rev(c)] = a
      queue.push(10*a+c, 10*b+rev(c))
      continue
    }
    // Functionality (or inverse functionality) forces u=v.
    const u = p || q, v = p ? b : a
    if (u === v) continue
    const l = Math.min(u,v), m = Math.max(u,v)
    parent[m] = l
    for (let y=0; y<10; ++y) {
      const d = edges[10*m+y]
      if (!d) continue
      edges[10*m+y] = 0
      if (edges[10*d+rev(y)] === m) edges[10*d+rev(y)] = 0
      pending.push(l,y,d)
    }
  }
}
function fresh(i,x) {
  if (++count > cap) throw Error('Name cap reached')
  connect(i,x,count)
  return count
}
function drain() {
  while (queue.length) {
    const key = queue.pop(), i = Math.floor(key/10)
    for (const w of scans[key%10]) {
      if (root(i) !== i) break
      // Leave at least one edge to check, even on a complete path.
      let a=i, b=i, l=0, j=w.length-1, d
      while (l<j && (d=step(a,w[l]))) { a=d; ++l }
      while (l<j && (d=step(b,rev(w[j])))) { b=d; --j }
      if (l===j) connect(a,w[l],b)
    }
  }
}

const loops = (sharp ? [r,h] : [r,h,t]).map(encode)
for (const w of loops) {
  const a = w.slice(0,-1).reduce((p,x)=>step(p,x) || fresh(p,x),1)
  connect(a,w.at(-1),1)
}
drain()
for (let i=1; i<=count; ++i) {
  for (let x=0; x<10 && root(i)===i; ++x) {
    if (!step(i,x)) { fresh(i,x); drain() }
  }
}
for (const w of loops) assert.equal(w.reduce(step,1),1)
let live = 0
for (let i=1; i<=count; ++i) if (root(i)===i) {
  ++live
  for (let x=0; x<10; ++x) {
    assert(step(i,x))
    assert.equal(step(step(i,x),rev(x)),i)
    for (const w of scans[x]) assert.equal(w.reduce(step,i),i)
  }
}
console.log({oriented:rels.size, count, live})
assert.equal(live, sharp ? 625 : 125)
