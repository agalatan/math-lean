// codex-8e3d, #99. Fixed locus in the marked finite quotient only.
// node research/burnside-5/code/shear/midpoint.mjs
import assert from "node:assert/strict"
import {
  a as x, h as y, one, size, basis, mul, pow, inv, bracket, first
} from "../../../burnside-pentagon/collect.mjs"

const by = (v,t) => mul(inv(t),v,t)
const mid = (a,b) => mul(pow(mul(a,inv(b)),2),a)
const step = (y,h) => mid(by(h,inv(y)),by(h,y))
const ret = h => step(y,step(pow(y,2),h))
const edge = (a,b) => mid(mul(a,b),mul(inv(a),inv(b)))
const defect = (a,b) => mul(edge(a,b),inv(edge(pow(a,2),pow(b,3))))
const increment = h => edge(by(y,h),y)

const h = by(y,x)
assert.deepEqual(ret(h),h)
assert.deepEqual(defect(by(y,h),y),one)
assert.equal(first(defect(by(y,x),y)),17)
assert.notDeepEqual(ret(x),x)
assert.equal(first(defect(by(y,h),pow(y,2))),28)
const h1 = increment(x), h2 = increment(h1)
assert.equal(first(h1),5)
assert.equal(first(h2),14)
assert.deepEqual(increment(h2),one)

// The tail on g_6,...,g_34 is normal and has nilpotency class at most two.
// Every commutator from this tail is in the sub-tail on g_19,...,g_34.
const tail = Array.from({length:size-5},(_,i) => basis(i+6))
for (let j=6; j<=size; j++) for (let i=1; i<j; i++) {
  const k = first(bracket(basis(j),basis(i)))
  if (k === -1) continue
  assert.ok(k > j)
  if (i>=6) assert.ok(k>=19 && j<19)
}

// Strip the initial y^r by left equivariance. For fixed leading g_3,g_4,g_5,
// h = p*t. The return discrepancy is quadratic in the ordered exponents of t.
// Use the origin, the unit vectors and all pairs with repetition.
let count = 0
for (let i=0; i<5; i++) for (let j=0; j<5; j++) for (let k=0; k<5; k++) {
  const p = mul(pow(basis(3),i),pow(basis(4),j),pow(basis(5),k))
  function check(t) {
    const v = mul(p,t)
    assert.deepEqual(ret(v),v)
    count++
  }
  check(one)
  for (const [n,t] of tail.entries()) {
    check(t)
    for (const u of tail.slice(n)) check(mul(t,u))
  }
}
assert.equal(count,58125)
console.log(count,"return tests passed. The fixed locus in R has index 5.")
console.log("First nonzero defect positions for h=x and the other slope at y^x: 17, 28.")
console.log("The first three S17 increments start at 5, 14 and the identity.")
