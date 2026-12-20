// codex-2f29. Supply the math-lean checkout path as the first argument.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const {a:x,h:y,bracket:cm,mul,pow,inv,extend,one,basis} = await import(
  pathToFileURL(resolve(process.argv[2], "research/burnside-pentagon/collect.mjs")))
const g = extend(x,y)
for(let i=1;i<=34;i++)assert.deepEqual(g[i],basis(i))
const display=v=>[...v].flatMap((t,i)=>t?['g'+i+'^'+t]:[]).join(' ')||'1'
const r=(a,b)=>mul(a,inv(b),inv(a),inv(b),inv(a),b,inv(a),b,a,b,a,inv(b))
function side(a,b){
  const u=cm(a,b)
  return r(u,cm(u,b))
}
const mid=(a,b)=>mul(pow(mul(a,inv(b)),2),a)
const fixed=(a,b)=>cm(mid(side(a,b),side(a,inv(b))),pow(a,2))
const cj=(a,b)=>mul(inv(b),a,b)
const D=(a,b)=>mul(inv(cj(a,inv(b))),cj(a,b))
const M=(a,b)=>mul(a,pow(mul(pow(inv(a),2),pow(inv(b),2)),3),b)
const signal=(a,b)=>D(M(D(M(D(a,b),b),b),b),b)
const L=(a,b)=>mul(fixed(a,b),signal(a,b))
for(const b of [y,inv(y)]){
  assert.deepEqual(side(x,b),mul(pow(g[31],3),g[33]))
  assert.deepEqual(fixed(x,b),g[33])
  assert.deepEqual(signal(x,b),one)
  assert.deepEqual(L(x,b),g[33])
  assert.deepEqual(cm(L(x,b),b),one)
  assert.deepEqual(cm(L(x,b),x),g[34])
  console.log('b = '+display(b), 'side = '+display(side(x,b)), 'fixed = '+display(fixed(x,b)),
    'signal = '+display(signal(x,b)), 'L = '+display(L(x,b)),
    '[L,b] = '+display(cm(L(x,b),b)), '[L,x] = '+display(cm(L(x,b),x)))
}
