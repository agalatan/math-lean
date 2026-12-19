// codex-8e3d · finite calculation for notes/MIRROR.md, not a proof in B.
// node research/burnside-5/code/shear/reflection.mjs
import assert from "node:assert/strict"
import {
  a as x, h as y, one, size, basis, mul, pow, inv, bracket,
  apply, extend, checkImages, first
} from "../../../burnside-pentagon/collect.mjs"

// Use the shear s rather than D. Conjugation by x^2 preserves the fixed
// subgroup and the derived subgroup and sends s to D.
const s = extend(mul(x,y),y)
const tau = extend(x,inv(y))
const backward = extend(mul(x,inv(y)),y)
checkImages(backward)
checkImages(s)
checkImages(tau)
const shear = v => apply(s,v)
const flip = v => apply(tau,v)
const lift = v => mul(pow(mul(v,inv(flip(v))),2),v)
// (v s)^5 expands in the order v, v^{s^-1}, ..., v^{s^-4}.
function norm(v) {
  let n = one
  for (let j = 0; j < 5; j++) n = mul(v,apply(backward,n))
  return n
}

const pivots = [], tail = []
let heads = [one]
for (let j = 1; j <= size; j++) {
  const b = basis(j)
  const u = flip(b)
  assert.deepEqual(flip(u), b)
  assert.deepEqual(shear(shear(shear(shear(shear(b))))), b)
  assert.deepEqual(shear(flip(shear(b))), u)
  assert.deepEqual(apply(backward,s[j]), b)
  assert.equal(first(u), j)
  if (j >= 11) {
    assert.ok(first(s[j]) >= 11 && first(backward[j]) >= 11)
    for (let k=1; k<j; ++k) {
      const c = bracket(basis(k),b)
      if (k >= 11) assert.deepEqual(c,one)
      else assert.ok(first(c) === -1 || first(c) >= 11)
    }
  }
  assert.ok([1,4].includes(u[j]))
  if (j < 3 || u[j] !== 1) continue
  const f = lift(b)
  assert.deepEqual(flip(f),f)
  assert.equal(first(f),j)
  assert.equal(f[j],1)
  pivots.push(j)
  if (j >= 11) tail.push(f)
  else heads = heads.flatMap(v => [0,1,2,3,4].map(t => mul(v,pow(f,t))))
}
assert.deepEqual(pivots,[5,7,9,11,14,17,18,20,21,24,25,28,29,31,33,34])
assert.equal(heads.length,125)
assert.equal(tail.length,13)
let checks = 0
for (const p of heads) for (const q of [one,...tail]) {
  const h = mul(p,q)
  assert.deepEqual(flip(h),h)
  assert.deepEqual(norm(h),one)
  checks++
}
// Relaxing the derived condition permits x. Dropping reflection permits g6.
for (const [v,j] of [[x,5],[basis(6),22]]) {
  assert.equal(first(norm(v)),j)
  assert.notDeepEqual(bracket(norm(v),x),one)
  assert.notDeepEqual(bracket(norm(v),y),one)
}
assert.equal(first(norm(bracket(x,basis(4)))),22)
// S7. The projected prefix alone cannot predict the next projection.
const k = mul(inv(x),y,x)
assert.deepEqual(lift(k),one)
assert.deepEqual(lift(y),one)
assert.equal(first(lift(mul(k,y))),5)
for (const v of [one,x,y,k,mul(k,y),mul(x,y,k),...tail]) {
  const f = lift(v)
  const p = pow(mul(inv(flip(v)),v),3)
  assert.deepEqual(mul(f,p),v)
  assert.deepEqual(flip(p),inv(p))
  for (const t of [x,inv(x)]) {
    assert.deepEqual(lift(mul(v,t)),mul(f,t))
    assert.deepEqual(mul(f,t,inv(t),p,t),mul(v,t))
  }
  for (const t of [y,inv(y)]) {
    const e = mul(p,pow(mul(t,t,p,p),2),t)
    const next = pow(mul(t,p,p,t),3)
    assert.deepEqual(lift(mul(v,t)),mul(f,e))
    assert.deepEqual(mul(f,e,next),mul(v,t))
    assert.equal(first(e) === -1,first(bracket(p,t)) === -1)
  }
}
console.log("Prefix updates passed on sample inputs. Appending y separates 1 and y^x.")
console.log("Fixed derived pivots:",pivots.join(","))
console.log(checks,"evaluations cover 5^16 fixed elements by abelian-tail linearity.")
console.log("Norm one in R. Without one of the two conditions x and g6 fail.")
