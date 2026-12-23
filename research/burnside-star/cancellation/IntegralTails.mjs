// research/burnside-star/cancellation/IntegralTails.mjs
// codex-c94b, task #725. Check the elementary divisors using coefficients modulo 25.
import assert from 'node:assert/strict'
import { centralData } from '../lifts/ZeroPair.mjs'
const {table} = centralData
const index = (i,j) => j*(j-1)/2+i-1
const unit = new Map(), pending = [], dim = 595
function reduce(v, basis, modulus) {
  for (const [i,row] of basis) if (v[i]) {
    const d = modulus-v[i]
    for (let j=0; j<dim; j++) v[j] = (v[j]+d*row[j]) % modulus
  }
  const i = v.findIndex(x => x%5 !== 0)
  if (i < 0) return false
  let scale = 1
  while (scale*v[i]%modulus !== 1) ++scale
  basis.set(i, v.map(x => scale*x%modulus))
  return true
}
function relation(v) {
  if (!reduce(v, unit, 25) && v.some(Boolean)) pending.push(v)
}
function zero(i,j) {
  const v = new Uint8Array(dim)
  v[index(i,j)] = 1
  relation(v)
}
zero(1,1)
zero(2,2)
const defined = new Set([1,2])
for (let i=1; i<=34; i++) for (let j=i+1; j<=34; j++) {
  const w = table[i][j]
  if (w.length===1 && !defined.has(w[0])) {
    defined.add(w[0])
    zero(i,j)
  }
}
assert.equal(defined.size,34)

// Insert into the normal prefix, tallying every swap and every carry.
// Restart collection at the first displaced letter which creates a tail.
function collect(w, i, j) {
  const e = new Uint8Array(35), t = new Uint8Array(dim)
  function use(p,q,n=1) {
    const k = index(p,q)
    t[k] = (t[k]+n)%25
  }
  use(i,j)
  function insert(p) {
    let first = 35
    for (let q=34; q>p; --q) if (e[q]) {
      use(p,q,e[q])
      if (table[p][q].length) first=q
    }
    if (++e[p]===5) { e[p]=0; use(p,p) }
    if (first===35) return
    const saved = e.slice(first)
    e.fill(0,first)
    for (let q=first; q<=34; ++q) for (let n=0; n<saved[q-first]; ++n) {
      insert(q)
      for (const s of table[p][q]) insert(s)
    }
  }
  for (const p of w) insert(p)
  return [e,t]
}
let checked = 0
function ambiguity([e,t],[f,p]) {
  assert.deepEqual(e,f)
  relation(t.map((a,i) => (a+25-p[i])%25))
  ++checked
}
for (let i=1; i<=34; i++) for (let j=i+1; j<=34; j++) {
  const swap = [i,j,...table[i][j]]
  ambiguity(collect([j],i,i),collect([...swap,i,i,i,i],i,j))
  ambiguity(collect([i],j,j),collect([j,j,j,j,...swap],i,j))
  for (let k=j+1; k<=34; k++) {
    ambiguity(collect([j,k,...table[j][k],i],j,k),collect([k,...swap],i,j))
  }
}
assert.equal(checked,7106)
const five = new Map()
for (const v of pending) {
  assert.ok(!reduce(v, unit, 25))
  assert.ok(v.every(x => x%5===0))
  reduce(v.map(x => x/5),five,5)
}
console.log('Modulo 25:',checked,'overlaps,',unit.size,'unit pivots,',five.size,'pivots of valuation one.')
assert.equal(unit.size,564)
assert.equal(five.size,31)
