import {a,h as b,inv,mul,one} from '../../../../burnside-pentagon/collect.mjs'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const g={a,b,A:inv(a),B:inv(b)}
let lines=readFileSync(new URL('../J2orbit.txt',import.meta.url),'utf8').trim().split('\n')
assert.equal(new Set(lines).size,3943)
for(const word of lines){
  const v=mul(one,...Array.from(word,c=>g[c]))
  assert.deepEqual(v,one)
}
console.log(lines.length,'automorphic representatives collected to the identity.')
