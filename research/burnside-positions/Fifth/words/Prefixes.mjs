// Exact prefix comparison in the repository's marked finite collector.
// The empty prefix is included. Each key contains all 34 coordinates.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const {one, a:x, h:y, mul, pow} = await import(
  pathToFileURL(resolve(process.argv[2], 'research/burnside-pentagon/collect.mjs')))
const tau=[1,2,4].map(i=>mul(pow(y,i),x,pow(y,5-i)))
const nu=[[x,y],[x,y,x],[x,y,y,x]]
let s=[0]
for(let k=1;k<13;++k) {
  const out=[]
  for(let i=0;i<s.length;++i)
    for(let j=0;j<3;++j) out.push((s[i]+(i%2 ? 2-j : j))%3)
  s=out
}
assert.equal(s.length,531441)
function scan(name,blocks,limit) {
  let v=one,n=0
  const key=()=>Buffer.from(v).toString('latin1')
  const seen=new Set([key()])
  outer: for(const i of s)for(const letter of blocks[i]) {
    v=mul(v,letter)
    ++n
    const code=key()
    if(seen.has(code))throw new Error(name+' first repeated image at '+n)
    seen.add(code)
    if(n===500000) console.log(name,seen.size,'distinct prefixes through 500000')
    if(n===limit)break outer
  }
  assert.equal(n,limit)
  console.log(name,seen.size,'distinct prefixes including empty, final vector',v.slice(1).join(''))
}
scan('tau',tau.map(v=>[v]),s.length)
scan('nu',nu,3*s.length)
