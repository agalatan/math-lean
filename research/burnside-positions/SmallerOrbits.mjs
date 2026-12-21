// codex-8e3d, #350. Free word checks and the marked HWW comparison.
import assert from 'node:assert/strict'
import { a,h as x,inv,mul,bracket,first,one } from '../burnside-pentagon/collect.mjs'

const flip = c => String.fromCharCode(c.charCodeAt(0) ^ 32)
const inverse = w => [...w].reverse().map(flip).join('')
function reduce(w) {
  const s = []
  for (const c of w) {
    if (s.at(-1) === flip(c)) s.pop()
    else s.push(c)
  }
  return s.join('')
}
const u = 'xyXXYxyxYXXyxY'
const v = 'yxY', p = 'x'+inverse(v), p1 = inverse(v)+'x'
assert.equal(u,reduce(p+p1+inverse(p)+inverse(p1)))
const reflect = {x:inverse(v), y:'Y', X:v, Y:'y'}
assert.equal(reduce([...u].map(c=>reflect[c]).join('')),inverse(u))
const cj = (w,t) => mul(inv(t),w,t)
const y = cj(x,inv(a)), z = cj(y,inv(a))
const marks = {x,y,X:inv(x),Y:inv(y)}
const U = mul(one,...[...u].map(c=>marks[c]))
let R = x
for (let i=0;i<4;i++) R = bracket(R,y)
assert.equal(first(U),22)
assert.equal(first(R),28)
assert.deepEqual(bracket(R,z),one)
assert.deepEqual(bracket(U,mul(y,z,inv(y),inv(z))),one)
assert.deepEqual(cj(U,z),cj(U,mul(y,z,inv(y))))
console.log({u,firstU:first(U),firstR4:first(R),comparisons:'verified in R'})
