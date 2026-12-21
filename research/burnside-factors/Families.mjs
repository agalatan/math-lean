// research/burnside-factors/Families.mjs
// codex-2127 · #418
import assert from 'node:assert/strict'

let edges = 0n
for (let j = 1n; j <= 35n; j++) edges += (4n + 6n*j)*4n**j
const rank = 1n + 3n*5n**33n
assert.equal(edges, 333713898122788261767848n)
assert.equal(rank, 349245965480804443359376n)
assert(edges + 2n <= rank)
const monomials = 8*7*6/6
const radius = monomials - 1 + 2*5
assert.equal(radius*2157, 140205)
assert.equal((radius + 2)*2157, 144519)
console.log({edges, rank, monomials, radius})

const range = n => Array.from({length:n}, (_,i) => i)
function cycle(n, points) {
  const a = range(n)
  points.forEach((v,i) => { a[v] = points[(i+1)%points.length] })
  return a
}
const mul = (a,b) => b.map(i => a[i])
const inv = a => a.map((_,i) => a.indexOf(i))
const power = (a,k) => k === 0 ? range(a.length) :
  k%2 ? mul(a,power(a,k-1)) : power(mul(a,a),k/2)
const odd = a => a.reduce((r,x,i) => r+a.slice(i+1).filter(y => y<x).length,0)%2
const factorial = v => v < 2 ? 1 : v*factorial(v-1)

// Old y has a cycle of length h. Subdivide its edge h-1 -> 0.
// A third letter cycles the old vertices, guaranteeing connectivity.
let cases = 0
for (let v=2; v<=10; v++) for (let h=1; h<=v; h++) for (const flip of [0,1]) {
  const p = [3,5,7,11].find(q => q>v)
  assert(p < 2*v)
  const k = (h+p+2)%2 ? p+2 : p+3
  const n = v+k, fresh = range(k).map(i => v+i)
  const y = cycle(n, range(h).concat(fresh))
  assert.equal(odd(y),0)
  assert.equal(y[h-1],v)
  assert.equal(y[n-1],0)
  const even = a => odd(a) ? mul(a,cycle(n,[n-2,n-1])) : a
  const old = cycle(n,flip ? [0,1] : [])
  const c = cycle(n,fresh.slice(0,p))
  const x = even(mul(c,old)), t = even(cycle(n,range(v)))
  assert.equal(odd(x)+odd(t),0)
  assert.deepEqual(x.slice(0,v),old.slice(0,v))
  const d = factorial(v)
  const e = range(p).find(i => (i*d)%p===1)
  assert.deepEqual(power(x,d*e),c)
  const triple = mul(c,inv(mul(y,mul(c,inv(y)))))
  assert.deepEqual(triple, cycle(n,[v,v+1,v+p]))
  // Check connectivity of the triples by closing their supports under
  // y and then translating the resulting large set by t.
  let support = new Set([v,v+1,v+p])
  function close(g) {
    for (const i of support) support.add(g[i])
  }
  close(y)
  assert.equal(support.size,h+k)
  assert(support.size > n/2)
  close(t)
  assert.equal(support.size,n)
  cases++
}
console.log({cases})
