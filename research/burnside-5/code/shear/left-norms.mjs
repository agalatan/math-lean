// codex-8e3d, #121. Exact left generators of a two-sided norm ideal.
// Run with --list to print the pairs [h,w] defining w^{-1} h w.
// The group used for the elimination is C5 * C5. No collection in R there.
import assert from "node:assert/strict"
import {a as x,h as y,extend,basis,first,size,bracket} from "../../../burnside-pentagon/collect.mjs"

// Letters in a monomial are X=x-1 and Y=y-1. Runs of length four
// are obligations, not zero by convention. A ninth run must never occur.
const runs = w => (w.match(/X+|Y+/g) || []).length
const words = []
function generate(w) {
  if (runs(w)>8 || /XXXX|YYYY/.test(w)) return
  words.push(w)
  generate(w+'X')
  generate(w+'Y')
}
generate('')
words.sort((v,w)=>runs(v)-runs(w) || v.length-w.length || (v>w)-(v<w))
const n = words.length
assert.equal(n,19681)
const ids = new Map(words.map((w,i)=>[w,i])), level = words.map(runs)
const next = ['X','Y'].map(a=>words.map(w=>{
  const z = a+w
  if (/XXXX|YYYY/.test(z)) return -1
  return ids.get(z) ?? -2
}))

// A pivot at i is a relation on the cyclic vector, with last entry [i,1].
// The only new hypotheses are the literal group-word tests in pure and mixed.
const pure = new Set(), mixed = []
const rows = Array(n), todo = [], scratch = new Int32Array(n)
const done = new Set(), expanded = new Set(), drops = []
let bound = 4, low = 0

// Require N_a times every strict submonomial of w to kill the vector.
// This recursion includes deletions that join runs.
function subsets(a,w) {
  if (expanded.has(a+w)) return
  for (let i=0; i<w.length; ++i) {
    const u = w.slice(0,i)+w.slice(i+1)
    requirePure(a,u)
    subsets(a,u)
  }
  expanded.add(a+w)
}

// Certify A^4 w = 0 on the vector, where A is X or Y.
// Each recursive requirement has a smaller monomial in the chosen order.
function requirePure(a,w) {
  if (w.startsWith(a) || done.has(a+w)) return  // A^5=0
  const i = ids.get(w)
  if (i===undefined) {
    const j = Math.max(w.lastIndexOf('XXXX'),w.lastIndexOf('YYYY'))
    assert(j>=0)
    requirePure(w[j],w.slice(j+4))
  } else if (rows[i]) {
    const row = rows[i]
    for (let k=0; k<row.length-2; k+=2) requirePure(a,words[row[k]])
  } else {
    subsets(a,w)
    pure.add(a+w)  // N_a times the group word (replace X,Y by 1+X,1+Y)
  }
  done.add(a+w)
}
function charge() {
  for (const z of drops) requirePure(z[0],z.slice(1))
  drops.length = 0
}

// Sparse rows are flat pairs of column and coefficient. Accumulate at
// most five rows, then at most one pivot subtraction per column.
// Every accumulator stays below 20 + 16*n, within signed 32 bits.
function add(r,side=-1) {
  let hi = -1
  for (let j=0; j<r.length; j+=2) {
    const idx = side===-1 ? r[j] : next[side][r[j]]
    assert(idx!==-2)
    if (idx===-1) drops.push("XY"[side]+words[r[j]].slice(3))
    else {
      scratch[idx] += r[j+1]
      hi = Math.max(hi,idx)
    }
  }
  return hi
}
function reduce(hi,insert=false) {
  const reduced = []
  for (let i=hi; i>=0; --i) {
    const t = scratch[i]%5
    scratch[i] = 0
    if (!t) continue
    const row = rows[i]
    if (row) {
      for (let k=0; k<row.length-2; k+=2) scratch[row[k]] += (5-t)*row[k+1]
    } else if (insert) {
      const out = [], c = [0,1,3,2,4][t]
      for (let j=0; j<i; ++j) {
        const f = scratch[j]*c%5
        if (f) out.push(j,f)
        scratch[j] = 0
      }
      out.push(i,1)
      if (level[i]<=7) ++low
      charge()  // earlier pivots only
      rows[i] = out
      if (level[i]<bound) todo.push(i)
      return true
    } else reduced.push(i,t)
  }
  if (insert) drops.length = 0  // no conclusion used from this trial
  return insert ? false : reduced
}
function close() {
  // Iterating the array includes all newly appended entries.
  for (const i of todo) for (const t of [0,1]) reduce(add(rows[i],t),true)
  todo.length = 0
}

// Act by a positive GROUP word on a sparse vector, from right to left.
function act(h,p) {
  for (const a of [...h].reverse())
    p = reduce(Math.max(add(p),add(p,a==='X'?0:1)))
  return p
}
function seed(h,w) {
  const p = act(w,[0,1]), terms = [p]
  const i = h.indexOf('Y'), j = h.length-i
  assert(i>=1 && i<=4 && j>=1 && j<=4)
  const inv = 'Y'.repeat(5-j)+'X'.repeat(5-i)
  for (const z of [h,inv]) {
    const q = act(z,p)
    terms.push(q,act(z,q))
  }
  // h^(-2) N_h w, with no assumption h^5=1.
  if (reduce(Math.max(...terms.map(t=>add(t))),true)) {
    mixed.push([h,w])
    close()
  }
}
const roots = ['X','XX','XXX','XXXX'].flatMap(a=>['Y','YY','YYY','YYYY'].map(b=>a+b))
for (; bound<=8; ++bound) {
  for (let i=0; level[i]<bound; ++i) if (rows[i]) todo.push(i)
  close()
  for (let i=0; level[i]<=bound-4 && low<6297; ++i) {
    if (rows[i]) continue
    if (bound<8 && level[i]!==bound-4) continue
    if (bound===7 && words[i].length>4) continue
    if (bound===8 && level[i]<3) continue
    for (const h of roots) if (low<6297) seed(h,words[i])
  }
}

// Justify the final spanning space by all its one-letter products.
const live = words.map((_,i)=>i).filter(i=>level[i]<7 && !rows[i])
const gaps = Array.from({length:8},(_,r)=>level.filter((t,i)=>t===r && !rows[i]).length)
assert.deepEqual(gaps,[1,6,18,54,114,63,6,0])
assert.equal(live.length,262)
assert.equal(live[0],0)
const pos = new Map(live.map((i,j)=>[i,j]))
const actions = [0,1].map(side=>live.map(i=>{
  const row = reduce(add([i,1],side))
  charge()
  for (let j=0; j<row.length; j+=2) {
    assert(pos.has(row[j]))
    row[j] = pos.get(row[j])
  }
  return row
}))
assert.equal(drops.length,0)

// The formal space maps onto the cyclic quotient. These operators
// intertwine with left multiplication. Only the upper bound is needed.
function apply(letter,v) {
  const M = actions[letter==='X'?0:1], u = v.slice()
  for (let i=0; i<v.length; ++i) if (v[i]) {
    const row = M[i]
    for (let j=0; j<row.length; j+=2) u[row[j]] += v[i]*row[j+1]
  }
  for (let j=0; j<u.length; ++j) u[j] %= 5
  return u
}
for (const h of ['X','Y',...roots]) for (let i=0; i<live.length; ++i) {
  let p = new Int32Array(live.length)
  p[i] = 1
  const total = p.slice()
  for (let j=1; j<=4; ++j) {
    for (const a of [...h].reverse()) p = apply(a,p)
    for (let k=0; k<p.length; ++k) total[k] += p[k]
  }
  assert(total.every(t=>t%5===0))
}
assert.equal(pure.size,812)
assert.equal(mixed.length,499)
const list = [...Array.from(pure,z=>[z[0],z.slice(1)]),...mixed]
  .map(pair=>pair.map(w=>w.toLowerCase()))
assert.equal(list.length,1311)
assert.equal(new Set(list.map(z=>z.join(','))).size,1311)
assert.equal(Math.max(...list.map(([h,w])=>w.length)),14)
assert.equal(Math.max(...list.map(([h,w])=>h.length+2*w.length)),29)
console.log("checked norm actions",18*live.length,"tests",pure.size,mixed.length)
console.log("max lengths w and w^-1 h w",Math.max(...list.map(([h,w])=>w.length)),
  Math.max(...list.map(([h,w])=>h.length+2*w.length)))
if (process.argv.includes('--list')) console.log(JSON.stringify(list))

// Separate marked HWW input for the product bound.
const wt = [0,1,1]
extend(x,y,(a,b)=>{
  wt.push(wt[first(a)]+wt[first(b)])
  return basis(wt.length-1)
})
assert.equal(wt.length,size+1)
assert.equal(size,34)
assert.equal(wt.at(-1),12)
assert.deepEqual(extend(x,y).slice(1),wt.slice(1).map((_,i)=>basis(i+1)))
for (let j=1; j<=size; ++j) {
  assert(wt[j]>=wt[j-1])
  for (let i=1; i<j; ++i) {
    const c = bracket(basis(j),basis(i))
    for (let k=1; k<=size; ++k) if (c[k]) assert(wt[k]>=wt[i]+wt[j])
  }
}
const total = wt.reduce((a,b)=>a+b)
assert.equal(total,234)
assert.equal(1+4*total,937)
assert.equal(Math.ceil((1+4*total)/4),235)
console.log("HWW weight sum",total,"norm product length",235)
