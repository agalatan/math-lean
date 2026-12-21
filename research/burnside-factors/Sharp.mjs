// research/burnside-factors/Sharp.mjs — codex-2127. Class nine blocks extending the class-eight correction.
import assert from 'node:assert/strict'
import {a,b,mul,product,bracket,inv,power,zero} from '../burnside-star/code/Hww.mjs'

const by = (x,g)=>product([inv(g),x,g])
function rho(x,y,z) {
  const basis = {a:x,b:y,c:by(x,z),d:by(y,z)}
  return product([...('bDDCdAccddBADABadbaCDcACbaBa')].map(t=>
    t<'a'?inv(basis[t.toLowerCase()]):basis[t]))
}
function C(x,y,z) {
  const E = mul(rho(x,y,z),rho(z,y,x))
  return bracket(y,bracket(y,bracket(y,E)))
}
const z = zero()
const c = C(a,b,z)
const defect = mul(C(power(a,2),power(b,2),z),inv(by(c,power(mul(a,z),3))))
for(const x of [c,defect]) {
  assert(x.slice(0,27).every(v=>v===0))
  assert.deepEqual(x.slice(27,29),[1,1])
}
console.log('The class-eight correction has nonzero slots 27 and 28 at class nine.')
