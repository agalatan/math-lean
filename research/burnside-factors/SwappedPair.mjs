// codex-8e3d, #431. Free product spellings and marked HWW evaluations.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,h as u,mul,inv,bracket,first,one} from '../burnside-pentagon/collect.mjs'

const flip=s=>s===s.toUpperCase()?s.toLowerCase():s.toUpperCase()
const inverse=s=>[...s].reverse().map(flip).join('')
function reduce(...words) {
  let out=''
  for(const s of words.join('')) {
    assert('abAB'.includes(s))
    if(out.endsWith(flip(s))) out=out.slice(0,-1)
    else if(out.endsWith(s+s)) out=out.slice(0,-2)+flip(s)+flip(s)
    else out+=s
  }
  return out
}
function cyclic(s) {
  while(s.length>1 && s[0].toLowerCase()===s.at(-1).toLowerCase())
    s=reduce(s.slice(1),s[0])
  return s
}
const conj=(x,t)=>reduce(inverse(t),x,t)
const comm=(x,t)=>reduce(inverse(x),conj(x,t))
const gap=(x,t)=>reduce(x,inverse(conj(x,t)))
const V=conj('b','a'),W=conj(V,'a')
const r=gap(V,'b'),q=conj(r,V),c=comm(r,q),y=comm(c,r)
const literal=readFileSync(new URL('./PrimitivePrefix.cpp',import.meta.url),'utf8')
  .match(/const string J2 = "([aAbB]+)"/)[1]
const S=conj(literal,'baa')
const b3=conj('b','aaa')
function swap(s) {
  const sub={a:'A',A:'a',b:b3,B:inverse(b3)}
  return reduce(...[...s].map(t=>sub[t]))
}
assert.equal(swap(V),W)
assert.equal(swap(W),V)
const R=gap(V,W)
assert.equal(swap(comm(comm(R,conj(R,V)),R)),conj(y,'a'))
assert.equal(swap('abAb'),conj('Abab','aaa'))
const dict={a,b:u,A:inv(a),B:inv(u)}
const evalWord=s=>[...s].reduce((z,t)=>mul(z,dict[t]),one)
const cj=(x,t)=>mul(inv(t),x,t)
const v=cj(u,a),d=mul(v,inv(cj(v,u))),e=cj(d,v),f=bracket(d,e)
assert.deepEqual([d,e,f,bracket(f,d)],[r,q,c,y].map(evalWord))
assert.equal(first(d),5)
assert.equal(first(f),22)
assert.deepEqual(evalWord(S),one)
assert.deepEqual(evalWord(y),one)
assert.deepEqual(bracket(cj(f,a),e),one)
for(const [word,n] of [[comm(conj(c,'a'),q),66],[reduce(inverse(conj(y,'a')),S),86]]) {
  const z=cyclic(word)
  assert.equal(z.length,n)
  assert.deepEqual(evalWord(z),one)
  console.log(n,z)
}
