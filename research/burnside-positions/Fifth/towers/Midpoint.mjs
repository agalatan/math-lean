import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
import {resolve} from 'node:path'
const {a:x,h:y,mul,inv,pow,bracket,first} = await import(
  pathToFileURL(resolve(process.argv[2], 'research/burnside-pentagon/collect.mjs')))
const by = (g,h)=>mul(inv(h),g,h)
const d=mul(x,by(x,y),inv(x),inv(by(x,y)))
assert(first(d)>0)
console.log("First nonzero coordinate of the conjugate d of P",first(d))
let A=x,B=inv(by(x,y))
for(let k=0;k<=7;k++){
  const u=mul(A,inv(B)),v=mul(pow(u,2),A)
  const C=by(v,inv(u)),D=by(v,u)
  const next=mul(C, inv(D))
  assert.deepEqual(next,mul(u, pow(by(u,inv(v)),3),u))
  const row = [first(u),first(bracket(next,u)),first(v)]
  assert.deepEqual(row,[[1,6,3],[4,19,3],[9,-1,3],[15,-1,3]][k] ?? [-1,-1,3])
  console.log(k, ...row)
  A=C; B=D
}
