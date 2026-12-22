// codex-8e3d, #513. CentralDifference.md, outside Lean.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a as x,h as y,mul,inv,bracket,first} from '../burnside-pentagon/collect.mjs'

// Right collection in the finite HWW group. A stored pivot need not
// have coefficient one. Keep stripping until its index increases.
const cj=(u,v)=>mul(inv(v),u,v), z=cj(x,y), pivots=new Map()
function strip(w) {
  while (pivots.has(first(w))) {
    const k=first(w), pivot=pivots.get(k)
    for (let i=0; i<4 && first(w)===k; ++i) w=mul(w,inv(pivot))
    assert(first(w)===-1 || first(w)>k)
  }
  return w
}
function add(v) {
  const u=strip(v)
  if (first(u)===-1) return
  pivots.set(first(u),u)
  add(bracket(u,x))
  add(bracket(u,y))
}
const e=bracket(x,z)
add(bracket(e,x))
add(bracket(e,z))
const result=[pivots.size,first(strip(e)),first(strip(bracket(e,cj(e,y))))]
assert.deepEqual(result,[24,4,-1])
console.log('Pivots, residual indices for e and [e,e^y]',result)

// Free reduction only. Capital letters denote inverses.
const I=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function product(...words) {
  const s=[]
  for (const c of words.join('')) {
    if (s.at(-1)===I(c)) s.pop()
    else s.push(c)
  }
  return s.join('')
}
const p=(w,i)=>(i<0?I(w):w).repeat(Math.abs(i))
const conj=(u,v)=>product(I(v),u,v)
const b=(u,v)=>product(I(u),conj(u,v))
const sub=(w,u,v)=>product(...[...w].map(c=>({x:u,y:v,X:I(u),Y:I(v)})[c]))
const h=readFileSync(new URL('../burnside-5/Burnside5/Core/SecondFortyTwo.lean',
  import.meta.url),'utf8').match(/def letters := "([xyXY]+)"/)[1]
const Z=conj('x','y'), tau=w=>sub(w,Z,'Y')
assert.equal(h.length,42)
assert.equal(tau(h),I(h))
const D=i=>conj(h,p('x',i)+'y')
for (let i=-2; i<=2; ++i) {
  const t=p('x',i)+'y', A=conj(h,I(t))
  assert.equal(sub(h,'x',t),h)
  assert.equal(A,conj(conj(h,'Y'),p('x',-i)))
  assert.equal(conj(D(i),Z),D(i+1))
  assert.equal(conj(b(D(i),h),I(t)),b(h,A))
  assert.equal(b(D(i),h),b(b(h,t),h))
}
const B=b(h,'y'), c=b(B,'y'), k=I(h)+'Y'
assert.equal(tau(B),conj(B,k))
assert.equal(conj('Y',I(k)),product(B,'Y'))
assert.equal(tau(c),conj(I(c),'Y'+k))
for (let j=1; j<=4; ++j) {
  const T=product(p(conj(h,'Y'),j),p(D(0),j),p(h,-2*j))
  assert.equal(tau(T),conj(I(T),p(h,2*j)))
}
console.log('Literal shear, shifted brackets and all involution identities verified.')
