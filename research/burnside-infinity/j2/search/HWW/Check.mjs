import {a,h as b,basis,one,mul,pow,inv,bracket,extend,checkImages} from '../../../../burnside-pentagon/collect.mjs'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const J=readFileSync(new URL('../J2.txt',import.meta.url),'utf8').trim()
const blocks=['aabABAB','aBBabAbAB','ababABBAB','aBabAAB','abbabAbbAB']
assert.equal(J,blocks.join(''))
const g={a,b,A:inv(a),B:inv(b)}
const coords=v=>Array.from(v.slice(1))
const collect=w=>mul(one,...Array.from(w,c=>g[c]))
const show=v=>coords(v).map((e,i)=>e?'x'+(i+1)+(e>1?'^'+e:''):'').filter(Boolean).join(' ')||'1'
const chain=s=>Array.from(s,c=>g[c]).reduce(bracket)
const imgs=extend(a,b)
checkImages(imgs)
for(let i=1;i<=34;i++)assert.deepEqual(imgs[i],basis(i))
assert.deepEqual(chain('babbababbaaa'),basis(34))
assert.deepEqual(bracket(b,a),basis(3))
console.log('All 561 collection relations and 34 generator orders checked.')
console.log('[b,a] =',show(bracket(b,a)), '  [b,a,b,b,a,b,a,b,b,a,a,a] =',show(chain('babbababbaaa')))
console.log('J2 =',J)
let t=one
const rows=[['length','signed prefix',...Array.from({length:34},(_,i)=>'x'+(i+1))]]
for(let n=0;n<=J.length;n++){
  if(n)t=mul(t,g[J[n-1]])
  rows.push([n,J.slice(0,n),...coords(t)])
  if(n>=38)console.log(n,show(t))
}
const blockprod=blocks.map(collect).reduce((x,y)=>mul(x,y))
assert.deepEqual(blockprod,t)
assert.deepEqual(t,one)
console.log('J2 coordinates',coords(t).join(' '))
console.log('J2 x34 coordinates',coords(mul(t,basis(34))).join(' '))
assert.equal(readFileSync(new URL('prefix.csv',import.meta.url),'utf8'),rows.map(r=>r.join(',')).join('\n')+'\n')
