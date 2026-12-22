// codex-8e3d, #505. Word checks in C5*C5 and finite HWW checks.
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'
import {a as y,h as x,mul,inv,pow,bracket,first} from '../burnside-pentagon/collect.mjs'

const I = w => [...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w) {
  let a=''
  for (const c of w) {
    if (a.endsWith(I(c))) a=a.slice(0,-1)
    else if (a.endsWith(c+c)) a=a.slice(0,-2)+I(c+c)
    else a+=c
  }
  return a
}
const conj=(w,t)=>reduce(I(t)+w+t)
const sub=(w,s,t)=>reduce([...w].map(c=>({x:s,y:t,X:I(s),Y:I(t)}[c])).join(''))
const c=(w,t)=>mul(inv(t),w,t)
const pc=w=>mul(...[...w].map(ch=>({x,y,X:inv(x),Y:inv(y)}[ch])))

function row(word,expected) {
  const d=pc(word)
  const data=[word.length,first(d),first(bracket(y,d)),first(bracket(y,c(y,d))),first(bracket(d,c(d,y)))]
  assert.deepEqual(data,expected)
  console.log(word,data)
}

for(const k of [1,2]) {
  const b=conj('y','x')
  const u=conj('y',b.repeat(k))
  const v=conj('y',I(b).repeat(k))
  const S=reduce(u+v),T=reduce(v+u)
  const w=reduce(S+I(T))
  assert.equal(conj(u,I(b).repeat(2*k)),v)
  assert.equal(conj(S,u),T)
  assert.equal(sub(u,'x','Y'),I(v))
  assert.equal(sub(v,'x','Y'),I(u))
  assert.equal(sub(w,'x','Y'),conj(I(w),S))
  if (k===2) assert.equal(w,'XYYxyXYxyXyxYXYxYXYYx')
  row(w,[k===1?22:21,6,11,-1,-1])
}

const z='Yxy',s='x'+z,t=z+'x'
const r=sub('xyxxyyXYXXYY','x',z)
assert.equal(r,'xYxyxxYxxyXYXyXXYXXy')
assert.equal(sub(r,'x','xy'),r)
row(r,[20,14,18,21,-1])

const p=sub('yXYXYx',s,t),q=sub('xYXYXy',s,t)
const h=reduce(q+I(p))
const lean = readFileSync(new URL('../burnside-5/Burnside5/Core/SecondFortyTwo.lean',
  import.meta.url),'utf8').match(/def letters := "([xyXY]+)"/)[1]
assert.equal(h,lean)
for (const w of [p,q]) {
  assert.equal(sub(w,'X','y'),I(w))
  assert.equal(sub(w,'x','xy'),w)
}
assert.equal(sub(h,'X','y'),conj(I(h),p))
assert.deepEqual(pc(p),pc(q))
console.log('Adjacent placements, inversion, shear and the six-letter pair verified.')
