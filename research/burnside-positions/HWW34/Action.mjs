// codex-2f29. One changed input in the reversal that defines the 42-letter word.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'

const {a:x,h:y,bracket:cm,mul,pow,inv,extend,one,basis} = await import(
  pathToFileURL(resolve(process.argv[2], "research/burnside-pentagon/collect.mjs")))
const line=w=>[...w].flatMap((t,i)=>t?['g'+i+'^'+t]:[]).join(' ')||'1'
for(const [name,X,Y] of [['swap',y,x],['invert both',inv(x),inv(y)],['invert x',inv(x),y],['invert y',x,inv(y)],['x -> x y',mul(x,y),y],['y -> x y',x,mul(x,y)],['x -> x^2',pow(x,2),y],['y -> y^2',x,pow(y,2)]]){
 const u=extend(X,Y)
 console.log(name,'|',...[32,33,34].map(i=>line(u[i])+' |'))
}
const u=extend(y,x)
assert.deepEqual(u[32],pow(basis(33),2))
assert.deepEqual(u[33],pow(basis(32),3))
assert.deepEqual(u[34],basis(34))
const r=(a,b)=>mul(a,inv(b),inv(a),inv(b),inv(a),b,inv(a),b,a,b,a,inv(b))
function words(a,b){
  const p=cm(b,a), d=cm(p,a)
  const w=r(p,mul(p,d)), k=r(p,d), t=cm(cm(k,b),b)
  return {p,d,k,w,t}
}
const {p,d,k,w,t}=words(x,y)
assert.deepEqual(k,mul(basis(29),pow(basis(34),2)))
assert.deepEqual(cm(k,p),one)
assert.deepEqual(cm(k,d),one)
assert.deepEqual(cm(k,pow(y,2)),u[33])
assert.deepEqual(cm(words(y,x).k,pow(x,2)),basis(33))
assert.deepEqual(t,pow(basis(34),3))
assert.deepEqual(mul(t,words(inv(x),inv(y)).t,w),basis(34))
console.log("Checked swap, both commutators, double brackets, and the lift of g34")
