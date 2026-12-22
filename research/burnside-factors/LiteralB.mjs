// codex-8e3d, #528. LiteralB.md. Only b^5 used here.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const J='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
assert(readFileSync(new URL('ShortPartners.mjs',import.meta.url),'utf8').includes("const J='"+J+"'"))
const I=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w) {
  let s=''
  for(const c of w) {
    assert('abAB'.includes(c))
    if(s.endsWith(I(c))) s=s.slice(0,-1)
    else if('bB'.includes(c)&&s.endsWith(c+c)) s=s.slice(0,-2)+I(c+c)
    else s+=c
  }
  return s
}
const cj=(u,g)=>reduce(I(g)+u+g)
const k='babaBAA'
const a=cj('aBB',k), b=cj('b',k)
const psi=w=>reduce([...w].map(c=>({a,b,A:I(a),B:I(b)})[c]).join(''))
const e=cj('b','A'), d=cj('b','AA'), v=reduce(e+I(d))
assert.equal(psi(J),J)
assert.equal(cj(d,'a'),e)
assert.equal(cj(e,'a'),'b')

assert.equal(reduce('b'+v),k)
assert.equal(v,'abaBAA')
let z='', step='b', diff=v, q=''
for(let i=0;i<5;i++) {
  const t=reduce(e.repeat(2*i)+'b'.repeat(i))
  assert.equal(z,reduce('b'.repeat(i)+q))
  assert.equal(diff,cj(v,e.repeat(2*i)+z))
  assert.equal(reduce(q+diff),reduce(cj(v,t)+q))
  q=reduce(q+diff)
  diff=psi(diff)
  const inc=reduce('b'+cj(v,e.repeat(2*i)))
  const next=reduce(k+psi(z))
  assert.equal(next,reduce(inc+z))
  z=next
  step=psi(step)
  assert.equal(step,cj('b',z))
  console.log(i+1,2*i%5,z.length)
}
assert.equal(z,I(J))
assert.equal(q,I(J))
const p=reduce(e+e+'b')
assert.equal(cj(p,'b'),reduce(I(p)+e.repeat(4)+'bb'))
console.log('Five placements, increments and literal inverse checked')

export {I,reduce,cj,k,e,d,v,psi,J}
