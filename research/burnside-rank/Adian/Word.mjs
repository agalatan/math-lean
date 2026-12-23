// Independent check via the repository's JavaScript collector.
import {pathToFileURL} from 'node:url'
import {resolve} from 'node:path'
import assert from 'node:assert/strict'
const {a:x,h:y,one,mul,inv,first} = await import(
  pathToFileURL(resolve(process.argv[2],'research/burnside-pentagon/collect.mjs')))
let p=[mul(x,y),mul(x,y,x),mul(x,y,y,x)],q=p
for(let r=0;r<2;r++){
  const t = [0,1,2].map(i=>mul(p[i],q[(i+1)%3],p[(i+2)%3]))
  q = [0,1,2].map(i=>mul(q[(i+2)%3],p[(i+1)%3],q[i]))
  p=t
}
const marks=[mul(p[1],inv(p[0])),mul(p[2],inv(p[0])),...q.map(t=>mul(p[0],t))]
function value(w){
  const ex=Array(5).fill(0)
  let v=one
  for(const c of w){
    const i='abcde'.indexOf(c.toLowerCase()), sign=c===c.toLowerCase()?1:-1
    assert(i>=0)
    ex[i]=(ex[i]+5+sign)%5
    v=mul(v,sign===1?marks[i]:inv(marks[i]))
  }
  console.log(w.length,w,'residues',ex.join(' '),'HWW',v.slice(1).join(''))
  return {v,ex}
}
const near=value('bEAeeCadcEdeaCaCC')
assert.equal(first(near.v),25)
assert.deepEqual(near.ex,[2,1,2,2,1])
const parts=['cAeccdBDBEEDbDA','ecBDcbDeDEEAEcdAB','badaEBDaCeADBEDaC']
const images=parts.map(w=>value(w).v)
assert(images.every(v=>first(v)===19||first(v)>19))
assert.deepEqual(mul(one,...images),one)
const w='eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED'
const letters=[]
for(const c of parts.join('')){
  if(letters.length && (letters.at(-1).charCodeAt(0)^32)===c.charCodeAt(0))letters.pop()
  else letters.push(c)
}
assert.equal(letters.join(''),'cA'+w+'aC')
const target=value(w)
assert.equal(w.length,41)
assert.deepEqual(target.ex,[4,2,4,4,2])
assert.deepEqual(target.v,one)
const longer='abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc'
const target2=value(longer)
assert.equal(longer.length,43)
assert.deepEqual(target2.ex,[2,1,2,2,1])
assert.deepEqual(target2.v,one)
