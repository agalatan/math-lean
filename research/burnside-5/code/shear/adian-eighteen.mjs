// codex-8e3d, #593. Five translations and three consecutive positions.
import assert from 'node:assert/strict'
import { a, h, one, mul, pow, inv, bracket } from '../../../burnside-pentagon/collect.mjs'

const value = w => mul(one, ...Array.from(w, c => c === 'x' ? a : h))
const U = value('xyxyyxxyx'), V = value('yyxxyxxyxy')
const D = mul(V,U,U,V), X = pow(D,2), Y = pow(V,3)
const cj = (p,q) => mul(inv(q),p,q)
const b = cj(X,Y), c = cj(b,Y)
for (let k=0; k<5; ++k) {
  const y = mul(pow(X,k),Y)
  const row = Array.from({length:5}, (_,i) => cj(X,pow(y,i)))
  assert.deepEqual(row[1],b)
  assert.deepEqual(row[2],cj(c,pow(b,k)))
  const m = mul(row[2],pow(b,3),X)
  const z = mul(inv(X),y)
  assert.deepEqual(m,bracket(z,cj(z,X)))
  for (const step of row)
    assert.deepEqual(bracket(m,cj(m,step)),one)
  console.log('k',k,'all five translated commutators vanish in R')
}
